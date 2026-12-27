import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61dc3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe45c1380)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043c841) (leaf 0x13466127c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xcad8e240)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x150870))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xffdf83ee)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1942a835) (leaf 0x125643484))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbbd702de)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd9dac248)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1338b6)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb2d5e2ba)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7)) (.fork (leaf 0x1b22844c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xea5cd252)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd259d338)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844e891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x105e04262)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da39452865)) (.fork (leaf 0x1021e434839) (leaf 0x12d653278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc357f2fc)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12e8ac)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13625449883) (leaf 0x144858))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdfdb824c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba36c4e89b)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x110e1a432)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc39833) (leaf 0x1378be))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c728e3)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10d197) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe75c7250)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd214424809) (leaf 0xced96242)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x102dfe3fa)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce38c51863)) (.fork (leaf 0xee1cc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744d81d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf5de4258)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023c4768e9)) (.fork (leaf 0x14224447889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdcdb224a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d22e454889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10e615266)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d639c728e3)) (.fork (leaf 0xea1cc32855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb6d66234)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x610a212422843084)) (.fork (leaf 0x1762744d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xee5d5254)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd5da4346)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10960b414)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1422741081d)) (.fork (leaf 0x13e26c4b81f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfcdf23e2)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe25bd24e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1722dc5a8b3)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x113e2043e)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 28 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3ac678cb)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe65c5250)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23a473869)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x121892)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1622b41882d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x101dfc260)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d639c718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbdd742e6)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf3de0258)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdbdb024a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722a453889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x10d613266)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21d439865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6604c)) (.fork (leaf 0x13e2744d88b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12a8a4)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2444688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd45a1246)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c62cc51883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x107607262)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11f80e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be2844f88f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfbdf025c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe0dba24c)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c5b8a7)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x111e1c436)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61cc29833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb0d5a2b2)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1722644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x129822)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1922a444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844e899) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x103e003fe)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea39471865)) (.fork (leaf 0xee19c2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11e80c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf7de825a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1a224446889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12681c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x17e2dc4f897)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10fe18268)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d432855) (leaf 0x13a844))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb8d6a236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12b8a6)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x15e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xea1cc32863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x120810)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x15a29416825)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfedf63ea)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe35bf37c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3946a8c5)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x114e22442)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23746689d)) (.fork (leaf 0xf61d439863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac668cb)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1288a0)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23a473869)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcbd9031e)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x130830)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21dc39857) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbcd722e2)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12c828)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12589a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11a804)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x4f01e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xeb5cf252)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15626c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x123816)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xde1ac2784b)) (.fork (leaf 0x15629c51883) (leaf 0x154878))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x106605262)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc4581300)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4d897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a625c49883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe05b924c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17e2dc578a7)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11161b434)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13225c4a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe7dc8250)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x122814)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844f89d) (leaf 0x152874))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1035ff3fc)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc0d7a2f2)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12d8aa)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1a224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x134838)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb7d68236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x1762744d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xeedd63aa)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc214427849) (leaf 0x124818)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x20238440861)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x185703604))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3585b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc7d8830e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7a0d416825)) (.fork (leaf 0x13e25c4781f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfe5f525e)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2744c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe37a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba354668c5)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x114621440)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 28 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e27c4b817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe6dc6250)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d239c54869)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcdd94242)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1025fd3f8)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11d88a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf4de2258)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x114a27)) (.fork (leaf 0x11318f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdc5b124a)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3345688d)) (.fork (leaf 0x1722c454889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10de14266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x202384688a1)) (.fork (leaf 0xf21d439835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb5d64234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x6a054)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xed5d3254)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744688b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x108e0a264)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be2844f81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfc5f13e0)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a2644a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12781e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac568ab)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11361f26a)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb1d5c2b6)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x5)) (.fork (leaf 0x1422644a889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe95cb252)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd1d9c244)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xea1942a845)) (.fork (leaf 0x1422744c821) (leaf 0x153876))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1318b2)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3a472865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e638c69873)) (.fork (leaf 0x1a22c448889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdf5b724c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee35c5b897)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110619430)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb9d6c236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf0dda256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23bc758af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd8daa248)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61cc35863)) (.fork (leaf 0x16e2bc538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10ae0e41a)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc9d8c240)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be27c4781f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xff5f73ec)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2744a815) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe3dc037e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de39c678c7)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x108a0f) (leaf 0x115623444)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba36c668cb)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x128820)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23a4738a9)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcb58f240)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1005f93f0)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbc5712e0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14b866))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf25dd256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12581a)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10c611266)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be36c4f85f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb355f2bc)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x87)) (.fork (leaf 0x1b22e44c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeadce252)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19623c45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd2d9e33a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xee19c2b847)) (.fork (leaf 0x14227448821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x105e04406)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca31452865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc3d802fe)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13625c49883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdfdb836e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c4f89b)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11161b268)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf61cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10ea1b)) (.fork (leaf 0x114197) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe75c738c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822844f89d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1035ff260)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xde13c1780f)) (.fork (leaf 0x13a26c4681d) (leaf 0x14c868))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12d82a)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023c4768d1)) (.fork (leaf 0x16224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdcdb2362)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de33c5788f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10e615428)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc32835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11b806)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62744d893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xee5d53a8)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141852))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd65a5348)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x109e0c264)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc758730c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12f82e)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14585a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11462126a)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf61dc39863) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba36c6a8d3)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe65c5388)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c64869)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcd593242)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1518f2))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1025fd260)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11d80a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf45e1258)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de39c678af)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb035e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22a453889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d439855) (leaf 0x139842))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb5563234)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x6704e)) (.fork (leaf 0x17627c4e89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xecdd2254)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd4da2246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb215c2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1328b4)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfbdf03de)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe0dba372)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1622bc568ab)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1358ba)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22644b889) (leaf 0x148860))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1298a2)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x20230440841)) (.fork (leaf 0x1c22844e899) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x131832)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11e88c)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xea1541a815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1a228448889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdedb624c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be35c4f897)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x110619268)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d432835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb956b236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x1b62744d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf05d9256)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd85a9248)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xee1cc33863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10ae0e264)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x120890)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xea1941a825)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f725e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xe3dc024e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be35c678c7)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11562326a)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61d439853) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1be36c678cb)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe5dc4250)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd212423809) (leaf 0x121812)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1308b0)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbd5732e4)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d81b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e27c4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdb5af24a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622a453889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10ce12422)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb4561234)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x5b036)) (.fork (leaf 0x13e2744d893) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12a824)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x123896)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1c62ac51883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x106e06262)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2844f897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfb5ef3dc)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16626c49883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe05b9370)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c578a7)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c268)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61ec39853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee3cc738e3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1422644b889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe7dc838e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x122894)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4e821) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x103e00260)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da39471865)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13c848))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc157b2f4)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf75e725a)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdd5b3364)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762bc568ab) (leaf 0x63e))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1348b8)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ce394718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb8569236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62744d88b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12b826)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15e2444788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x124898)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd219c32863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x10a60d264)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61cc3583b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc8589310)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xda19416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfedf625e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da394668c5)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x114e2226a)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x13783e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1be36c6b8d3)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14785e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe6dc638a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3b47586b)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xce595242)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4e899) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd219422825) (leaf 0x102dfe260)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbf57723a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf55e3258)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023c4778d1)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b1360)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d22c454889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10de14426)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d439855) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb6565234)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x13e2744d81b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xeddd4254)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4246)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc6d8623e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xf616c1d81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfcdf225c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12789e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac578ab)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x113e2026a)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 6 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x85)) (.fork (leaf 0x1722644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe9dcc252)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623445883) (leaf 0x140850))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd1d9c336)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbe15c27847)) (.fork (leaf 0x1822844e891) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105603262)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239462865)) (.fork (leaf 0x1021e434859) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc357f23c)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf95eb25a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e634c59873)) (.fork (leaf 0x340580a012223846010) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdf5b736c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14227c4e89b)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x110e1a268)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d639471863)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643274))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xba56d236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x1b627c4d893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf15db256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x142854))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd95ab248)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239434865)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x133836)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d239c728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xca58d240)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xee19c1b827)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xffdf825e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e2644b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe45c124e)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13683c)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 14 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d046174f1f9e3e2d427c6cf1f169d3e2e78f8b4c9f133c7c5a54f879e3e2d2278ccf1916853e1678c8b409f073c6459f4f819e322cf27bfcf1916753c7678e8b249efb3c745914f7b9e3a2c827bccf1d163d3dde78e8b1c9eeb3ccc58a4f739e362afa7b8cf1b15793dbe78d8aba9edb3c6c55c4f6b9e4e2a72790cf2115193da67908a8a9e473c8c53f4f179e4629f2796ca6f1e5a3c5c5304f679e5a29727b2c9230dfd3d8e48f86e89ec3248c2654f5f923a01fa7aec7ed140e1fc27adc9011eb31bec4364f57924a02447aac35f01c53d4e3cd8f51902e1faa7a7c61d13a6186a7a6c2d71dd13d2e13f82a89c4f389c7744f499de613cc3c884ea9e8f039c4924f459892312c7a1c6fd050224aa7a0cc2b1dee30b279fc6730cea19dc33c8eef0efe1e0449c4f3d924a24ac02282b11c12039a79dc92704aa170c3334dfd924a038c6fe80e89e7301c40354f3790a621547754f3585820c5c139830e9e272a5454b8f0d89fa01f44964f0f8a1a02544934f1d96323bd458d4f19966e171459c4f15964e25e45944f1196a6054c5aa4f1f968a3bf45a34f31960a2c0c4b88ad89e572bb406e8aee9e673ccc57f8aed15de3c947998f291e362bfc7958aaf157e2b447998f1b1e4e2bfc7958b0115ca2b9c56c8acd157a3cc45564f25958625b45624f2b95de2bb45528961154d3cce7998f2b1e362b047948ab31e4a2a8c7908a931e3e3c4478a8f191e3a3c3c7868dd51ba6288a786cf0d14613c3e7878a3e9e3b3c745244f199e32295a78acf1514cd3c467888a769e3f3c7c5424f2b9e363ca47938f211e462b5456b8ac3158a2afc5578ab1154a2a9c54f8a8d14fe3cac78b8f1314be298452d8a4f1cee2932795ca6f14d229ac06f8f2a9e673c6c7948f2715d22bac56c8f2f15a22afc5588f31953a2a544ac8a969e5f2b64561896915893cb67968a4b1de22932796cf13149d3cae2b789249e372ad477d8ab69e533c9c7928aa09e4f3c9c7948f1b1e2e3c4c5388a7314d6297c5308a5b149e39d45264f299e462a02793cf21151d3c967928f231e3e2a0a792cf2115213c8e53c8ef914f53c865438ef315113c7e7888f1b14e93c4678a8f1114c93c5678c8f1514a93c6678e8f19148d3c7678e8f1f1ba637445104f1f9e1a28ba78ecf0f14793c6e7888f1714c53c4678a8f1114a53c5678c8f1514893c6678c8f1b1ba2373c50f4f1b9e1a28b278ccf0f14753c5e7888f1314a13c4678a8f1114853c5678a8f171b9e373450e4f179e1a28aa78acf0f14713c4e7888a411e263c546e58dc914313c567868a269e273c3c51a4f119e223c4c6e68dcb14353c4e7868a289e2328dc787c92114653c3648e8a249e1700244e3800a9e1300244e2800a9e0f00244e1800a9e0b00244e0800a9e0700244da800a9e0300244cd800a9dff00144a480069dfb00144a380069df700144a280069df300144a180069def00044a080029deb000449f80029de7000449e80029de3000449d80029ddf248c48f89349ddb248448e89329dd7247c49189309dd32474490892e9dcf24640054ee5922e002a771c90f00153b86469800a9dbf23440054edd919e002a76dc82d00153b66415800a9daf1c3c0034ed58e1a001a769c70b000d3b4638480069d9f1c1c0034ecd8e0a001a765c703000d3b2636980029d8f1b440014ec58d9e000a761c6cd00053b0636580029d7f1b240014ebd8d8e000a75dc5d1000d3ae62e780069d6f17340034eb58b96001a759c5c9000d3ac62e380069d5f16a40014ead8b4e000a755c5a500053aa629180069d4f14840034ea58a3e001a751c51d000d3a8628d80069d3f14640034e9d8a2e001a74dc515000d3a6627480029d2f139c0014e9589ca000a749c4e300053a4627080029d1f13740034e8d89b6001a745c4d9000d3a2626b80069d0f13540034e8589a6001a741c4d1000d3a0626780069cff12940014e7d8946000a73dc4a1000539e624f80029cef12740014e758936000a739c00709320012738c007092e0012737c007092a0012736c00709260012735c00709220012734c007091e0012733c003091a0002732c00309160002731c00309120002730c003090e000272fc003090a000272ec0030906000272dc0090902002a72cc4610011395e22f80089cab0a4c0024e5385220012728c28f0009393e14680049c9b0a2c0024e4b85120012724c2870009391e14280049c8b0a0c0024e4384ca0002720c263000138fe13080009c7b097c0044e3b8286001271cc141000938de09f80049c6b04f40024e3382760012718c139000938be09b80049c5b04d40024e2b82660012714c10f0001389e08680009c4b042c0004e23814e0012710c0a50009387e05180049c3b02840024e1b813e001270cc09d0009385e04d80049c2b02640024e13812e0012708c0690001383e03380009c1b01940004e0b80c60012704c0610009381e02f80049c0b01740024e0380b60012700c059000937fe02b80049bfb01540024dfb80a600126fcc02d000137de01580009beb00a40004df3804e00026f8c025000137be0028023000d37b60028021000d37ae002801f000d37a6002801d000d379e002801b000d37960028019000d378e00080170005378600080150005377e00080130005377600080110005376e000800f00053766000800d0005) (ReplayFast.packedGroup 6 0x3cc45704f739eea3cc47b98ae515fa3ccc58b4f159e222d7a8a2cb7116de451478a8b60a28b3df45988f851f1a3c8e7888b5c9efb3df47918f2115fa45147b98ae69e472c4c7908af715da2bbc5888b0512e62c0a790d14515c62b8479791479ede2b228a2cf6f1ee22b3a7b7cf6f228a451c7908f2322863cb28a3cf13153545168968aaaa287450c4928a6b098e29a28a1ca69215a29aa8a0cc1d1e02307a89fcc571dfe316289ecc650e62319a89dd13b124a34441b28d0ea277343c8258d10a27335b485d8d6ea26f365c21a8d949ed736dc7848db8a26b36fc7858dc09ee73dc45698f73225a3ca45574f719ee244d47898f6aa26b44b4556513383be249a898c3691f9d44be49385c30d6619b2896caa51e1e2a9a895cb03160a168c2ce8eeea25312d448e80389fcf249c2e186b31fcd449e039806aa24b24a4259912390024092890cefb1dd9447e13c829704cd44763708746a23719dc33a8fb8a2331ddc49c511792561d643b184bb22223bbc3b98938a2231dc488851159146282444e51139aa60eec6aa51118eea3bba887c8ad1141443629484ab094d442e49290f12213149c2948eeaa20f1dbc49451058c2e43f47478eeea20724b48808a0d0f6d3a9e4928ea11d4e160a880c7af125943fe0ce8936a1fb184c7588616a1f702247764f4d85a63d3287cc1e9124d43de7098e17039543d644e89ef1149391e1838e47061943ce41d883d1dd543c64928585219a43be2c88eeea1db256c0e750eb829243a608d818502e1439e0f6811b03a1439609781dea1c7068c03550e18e4a1cac77550df87ca0dcc1cb50dd86da0e6486dc3b107663bb286cc0b5016e3ba286bc38507063ba286ac92b055e0acc4a8904b1249434e3be87831ddd434649686e50ff61e3c47690caa19f24b43da89f90f6d433649285851d3a1602865c7b1125943262188371084d431e0ef81e51c5e43160f78eeca187354c4408d54a1831f5c3ed8eeea17f212c44d50bd839625540e750bb916624a285cc11d1fe542de1d9811d073942d612890b3828e3f0a858c5fb02de260c0b45037858640da857c80f103a24e2856c051099224aa813c451204d3f963d28fe4a1571c6477550a9924e42242e189031f7621b2853d04910ed428e3d190a2a14b367422e8d9e9d8b24a476290a38e321fb2850c52d0fed427e29987a50fd9402e460900aa13b21244238eeaa1372e2c5d0509997aa07cc5eb5097903e1fda84ac5010cd5424e36d87b6a1231b84777508f81d62492846c7b91259422e37d88cb1fe13b164948ebf1d8a1cfa844c9270d7614143279014a10f13b47f5505190024142842c87113fa21d2841c92504a203b2840cd811e0a360a829c80120a541fe4c982209daf3a8476b507d8496401a83dc371084941e6670831d19c541de6a98d5511162234777507581da2492839ceef20e31b843dc506f8586107a836c2c3084141ae492895d01cd41a62ed88a09e1f024c7878924a0cf32f466650658bb6232438a889ea0c7346c7818d1ca0c32324453504f9b42413a82fc433083d4176492825101cd416e1bd841aa0b326b421150578cde249a82ac3710839414e3898ffea0a314e438987eea047408c6d5504fa04636a2817d02f1259413643d88791271412e41483611255412647f88fb1271411e38e873ea08b10944c8841aa07f40fc2c350438446263c10f50418d3e14ac2ad503f939e162281ec6750cdd40ee4378a1710e5405680a8926a073149c27550378862107a81ac437206706942105031886e1082817c2f5133a0bda816c8c9113d40ae6a983b51aa940a63b189d30ec1409e0d28426a04b24a439f8a010e79408e6d28f071b4d40862e1886ca03f1aec80a500fa01e2492809c8010a5a208c809501d90023ffa80dc47b10021c4c7ff500b91621c54805501991621c542f1889ea02f194c3288eeaa02b240c2e18664a0271c743f750038f42400a808c9290ed622d43a0500f8b02277c2c1500d8c9e1934775500b908a22927adc8451eb540263898fe8a00f06dc10f50058bb6229a801c79f1dd54006493866f13e6199a7ffc52d1ffb207c3f74ffb835608827fcc61313d618527fbc55913be155a7fac6f50eb13fce1cd899d07393fb60d28fec9daf3b5c7774ff192561d6c50087589fdf1a7c7e84faf9f5e24b27f6c43308453fae3d2864f0a6613aa7f4c79b102e1fd27f3c9270c96240c3324fe58f463baa7f1c8b10bb63f864648fdf8e2a227a7eec92b1fb226841564fdb8e3a227a7ecc2b112553f5e78384629fab09441144fd38db61cfa7e8c8010a7215627e7c397073e38d41d88eec9f9b249c48286649f9708cc0d582249f9316fc3094fc79dea16b42ef85aa9f8b067c1144fc38452265c1114fc186360c5c7764fbf9f7e24dc0cb81870c293efe0c5819d0c293ef63ae89fd0ec13eee426884f1dd53ee63b687671ddd3ede7648eeb10a2213c218841c9f6b0dac2134fb3901a206449c4fad8f9e3eb27d8c2df05c23ba27d7ced50f6a3eb63e98eee9f5718744f386169f5303c40798eec9f4f23e447884229f4b114420d4fa38f0e1e2c7754fa188363e7e16d82d91dd13e7649381e912fe07927cdc75f12553b5649687b11daa1ed27ccc2d1059e3ba27a8c7851ea13e5e6e38dd69e833d0461b4f959e8230d27c9cf4118653e467a08c309f1f)) (q (ReplayFast.packedGroup 6 0x2e02791d23316fd4516919914517053e267c48b68a46748cc7918f8d1f0a3dec7be8b32a4673e245b652319f122daa7cbcdb11f2d408e6d19022a26f364c89b522f9b2244da8c3cd8f230d48b66c69186a10335ac840513b9ad242028a1cd6722853d9e6b28f669e2f343478b4f699a163da2831cd0920c644ec68a5063a0c634828b7cc8d1e8b44f463b4f79988e3de27c0cc451f013e0e6218f82a27f30fc7c5513d9f1e44f489f8c3d1e8a313289fd13f18b544f689e8c689e8330347a04f9598163e527c9cc091f2545066028f909f1f48ac7c79141180645bc6095141a2823082915cbed24532f64913cbc3244b2eb488ccb9f22232e247bbcb751eff3c445b14f87961244b2788d1391e223e1c7bf8b2b160e3dda788cf1116ad44e65788f6b958e2b6a7b6ca5b1ed944d652c8f6c9f2f3e5c89a8f6b1b7944d689a8dc49f2f3e5c89c8f6b1b7544e689a8dc2a10342046bf91391ae942068408d88a287450c6be91391ae5450e8408d869ecf3d9c6bd91391ae13d9e8408d849e2f3c5c89d8d189e2f418c6924f699ed244ec68b4f69a0c6348a789cf132276344a789d0631a3d3de67bc8f131e8a3152789d13f18c53de689e8c709f033e047bc8f4518a53de689f8c609f0344f46374f839f063e047a28c509f0344fc62f4f83a27a31b27c5cf8b1f063d146274f83a27e31727c5d13d18d53d067a08f8b22de306a7c5d14118513e567ca8f8b22de30627c5d141184d3e4e7c98f8b22de305a7c5d14118493e467c88f8b22de30527c5d14118453e267c48f8b1ef62cbc7c14f899e222d6a896d12d1f123e047bc8b2ca25b3c445ac4f6d9eda44b47898f691e2e3d9c8a1504ba0960d9449251178ce624ac33b86790cea445c3788eef09761d748889118a18f431c4934fa188a23e82871cef30116438a911c2310242073a910cef70e461bdc36a521f82a2454290ecef300de01aa88fcef7223d486e77a836f022e0442873cef30156022c03550ed83da046c87690e6a0f710c483d5219858610c481b899708494436778910ca1730ecc85c52179dea055c0968110a117422c49552159de640e27f5cef31fd53cee1268f3a9f4b0b747d2521384663f12908cb050b2e2c0a907c30d13460c3a893c0bd1de6023416281a9224d3d262a5863d1e914836188895f061544a68948928a4171fb44f187f4a41308844c28224a40f392c729839aa40b05b44ba816ea407108c4d9841ea40310944cb841ea0d741ac8475029a05224aa8ffcefb015147f63368926a3f719a449351f98cd6249a8fbc667124d3c0678086c4a3eb0bc449651f39dee1b52783cf07122147c63ac892a9e133c2423e51ef9df614928f6c7b7125947ae3d9892ca3d33bdc13351e79e1e248c28751e58f6a24b28f1cef909bd4786781882ea3bf1d1c49451dd8e8a24a27decfbd1255476e3b1892aa3b31d7449551d79dea04428eac2f31259474e17a892ca3a30be449651cf9e060d9a8e6c2f71259472e77e85d2a3933bcc03551c79de200ba8e2cf0507fd470e77a85aaa383078c49351bf83ca249a8dec1e1124d46ee0f38926a3730aac49551b78e7a24a28dac73f125146ce7848914a3631d0c49451af856624aa8d6c2a912553c2e785891aa357039449251a981c624928d3c5871249469677984eaa347162c49251a18b022492792c5891249451e2c18924a30b3c2c23f5001924e19d48004f7b9ef646145868f3116062c145878597124a2bbc5798add228e2b0c0638ac49e432b0c2a48ac4a30b46147908aef15da3c947908aed230a46848a38adf158e3db48968f131ed23c5c8a18f6714b2253452d4f2595b22b747929146a3432b0c0598ac4a33f067c8cec24d0455466e3fe85391eb9466614b829d1dd1465e34d84fb0ab941062599040a32b1fac50187f09ebf3c347af5193924a095c02480e2a3232e143128b86a31f0dd4774518d81d224928c5c8c32313228c502889aa287450c5364f219e422bda89bd1371b35461e89b8d98a30b3c8457c4f139e262a62896d12d1551460e493809104ae44ca8c0c741125145fe6bb88c51af145f608f8e3b039d45ee77982cd224d3d8e5ea867b17ad3b2e49682711d7a3b2c7b1517999c21f5467151779002428c3f6871f1dd545d625a8744a2e71cc414c87eca2e318b40cd8eef1dfe3bb28b7cc1122a6303a8b6cbe317ca2f545eb8bc913322f028b5cc9f0ede32828b4c665124d459e7cf8401060d44767dc911d1ddd459606284790455458e47588e51271458646490e11135457e3e887cd127145760a88231044d456e493850b1f9945661fc814907b9455e257873ea2ab177c2f28eeaa2a7093c12a89270d8224928a8c2350441453e11a8221229b07040df8ee8a297170c309514982a20882796c8c31f913dd64948e891d1a1cf2795c2af12553cbe2f985f51dd53c6e77884a69e5317bc2f48eea9e4f0ebc7f94e299c52390c7744f33924e16ec33a8668a03f407c4934f718f221e347754f73924a3d1c4af80ec9e3b22ac41f90f49e330c6418a89369e3f327c15e8ca09e2b1fbc50587eaa28b451478a8f1f1e323df459a8f1d1ee63dc47998f271e523c6c58a8b03162e2b0c7978f2b158a2c142a78a969e572a745588f2b158a2b0c5828b03154a2a9c06d856512493cae55f8aad157a2b4c5728f2b15f53dc67b88acd1eea) (ReplayFast.packedGroup 6 0x4e7e45589289d4f202c4944e8b9d1a3a2c2ab500f924a142c807532b81064caa768ced110d9451e8a38ea6a73b08d40a88222a73738e4776539992523ee477786e323bd4e5e4938903266d4cee99d91dea72b0adc7765393889e109a994c24b26514e463108eeea71f356c6ae902b1a86351a9c6c6d923e54e2e03d9366a28f3a8c74d9146a7132f5433e8bd69faf10e47eb512d998a33546735095924e3ee488d90949e6314148b44f7d9efa3cc4896538798fa324a9c2c14726f94e0e4968077063640ba9c0cb85031a2e1a9bfcce1065a338a9beceed250e4dee01a92c8a6374c6c495537992561db498453778b7221d475c861aa6eb34dc6a35373a1764d62742d14b0b863a129b8cb850c5a2e1a9b7cbab17653ade49385b70c363adc82b536d91b2226a800d001124d4dae7a18310a6d3249c2db91fd1d6e186a9b3c12103914d962198426a6c7423c7238fa8a6c33a9482b535f90a64d529aecbd50cfe2f5a860cce12182338a9adc73321953a967508e9b23c93aa67548ea523c94d66090839c9d6747e47599168a6af22c444e50018b6e40029aac6db23e54d4e14d82951dd14d460d981b51dd14d3e1238222a69b069c0d48ee8a69724ac8ec89fb1f354d2625d91d8a0cb22c48325347970a18ac5c35345987209c461d5343987249ec61d5315875e4c529a0c5c31186452c742ce850c354cfe495904b06ae3ef425d8924a67b3c3c183532f8ce64cba99dc9cd23b94ce626289249d4f3a9c8f25337924e19d477053359bea4b22999d1c31dd54cc6492825123514cbe33c8938a65b3364675532b80da4722882ce6d1cd23a1c882532982b6087a803c24d200d4c9e4958fb91dde1bbc8ed5325a2aa2272984d30912554c8e2849168a643230c8a5531f9a764c766a58d5aa6371bec46091daa63344ec8a19023245a3e348278f7aa62f231c7855315875a24da989c23521694c4633b8eeea3df19dc8f7530f849a2492986c29b052a4532985c8b10bb6230c44f5309a60627ec983c92b097a23247cd5305a30227d48d85303925612f446491d8a117131484553018cee47e297fc6770a0647e297ec925104a249428584c523414bee27791a4a5f3087c4c18224a5ef12a478d52f5924e16dc33a91fca5e73aec75a91fca5e324a445592ef8dca41ce8da8e8b23bd3ebe4968faf1f5a13e483952ed896216442af52eb9f5a3bbc37091eca5d306ac973c437083945661f29158a5cb24b437288f721954b8e49484b3117246d2970c3ed07b94b7e40384b309f61a942ac52dd8be2454296dc22f048a3f0a96cc9270b86142c4859168a5af1a7c9655183924e11640989182a5434a8449352d588364b4e2288926a38347044be91bea5a33bac95e8f1a9dc316ec8fe5283836e4a0a76ecedd1dc2227a967c8a911494b3634c92cb8bae1a4a771cee312714b260b6897702e54b1e496826f062e4742959c65325664ac480b504588a24112962c45120694b0e280858f0b194b06465914aa57f12b478d52bd8bd6179c77552bb829a3ba295cc35701620cf295bc24b04554ad68f891d91d9a4412959c5e10bba3baa958c4af1e354abe08a812d23ad4ab62f688c911354aae49684f311ee49d649686e524e940f649385bb20794aa67778fb90de2476a953c835106e3baa952c6992547178c349511da23a24a2950c5010cee4a7e82b89e923f14a7636d9220a50702e494150f990fa21fc77751bb924e46ec4b190f8a31f0dcc8c7529b88a24a664818926a52f24b4946928700ee40ba94ac11d02e14a4e35a8926a523114420d81bd03763ba2947c26b23d14a360c281891f814a2e09591d6a51305a44c0816aa50f06140c48eeca50b0de42188426a507092c11a814704554a0614f82a11dd149fe42088431dd549f640189289d833b04763886c9d933b24761886ca4f71b9c494527999d633b483c8cd5197e331293bc26b04da49d649687fb219549ce3be8928a4e334d46a4526f9a6a3512789cd2b1a0e3c4a936cce519e949ae6618cd6a4d3330c6695267994632da89ed13d191d499663c8c8ea27f31e464a5141a28244fa931cbdb17dd49865ed8bf4a4bf44445e25119975e2f12915cbaf17953dde7bb8ba09e233c445be4f8f96ca2df27c5cf1116ed3e465b28b76a2df3d148b78ca49e8b44f47a28c90a27b44f47c88f8b1f1e310289ed13d18f53e469148f912456301a914d22724522fc2913d225244e2f72912d111244a2f1a888d11122322ec2888cf7722222e8a7bbcf7f1eee2e327bfcf111efe2de279ccef31bbe3e6479c4f119f0e3c445b3525d9de602d403881b500d545c6315819322e140e63d084ef1de619142839038a10f3bcc27f9086a26f23342664f6b92261baa89cc9130c613dbe1fe803a9efb3df47b7512d9efa2bcc896913916153e1e7be8f871ed62bd2840d081226d48be840922ea27744ec917525b9a9e358292ccd511abd495e6a78d5ea4ab34c46a052539a6234fa928ccff1e2d493e66e8cf0a49b337c677524b99ba33ba924ccbd199d491e64d8caea48b32746575243993a32c2920cf7919093d065fd8f40a47f2ff47a0523d97a62f9a91dcbd117cd48e65e98be8a46f2ea45dd5145a28a2e6291ad145172d3dbe5798f869efb3df47b78aca9efb2b1c56f4f979b5e3e5a7bdcdad1f2d3e166d78db29f1b36b46d95233a466))) (q (q (ReplayFast.packedGroup 6 0x466a728ce511dd938760e48e1d039d53ae4938bbf1ec653a65e48bdea503032494054e7888201ec0e9531fa286515c98f54e59ab6450aa71c81f1249521e29d94869ea73d4c4f08fe8a9c31fec49454df8fea27843f554dd9e6e1cb48f950c583da4312a6dc437084d536622781a524053f3649385090c9e3f32a6bc79d0a124692898c44104de44c2a6ac545299945b65f2916d177e2f22a69c2c308a24322a68c22712ce087aa67d0f910e953363cd881b232940fe81f8924a99709e4160928ea993249c12681f1089202448df54c78182471aa0ac78f2829531626185d909563c6aa61d38926ba3bbaa60c8010966156aa5fc78f297b1ff43f6510d8bb24432872c92708b24392a5dc0bd296952e611a816ca96f06540cc8936a96b02348e454b3815602b4774548f87863bb4445948ea963515c69d54af80f64342a56c54d0a963baaa55c92d04de528aa54d1a912ca46aaa53cf4324195296186899f0615528e49691d112ae4752a50c26f1dd94dae37c936aa93f1ad48b4549d90ee279c438549b81220c32835c04520d5526634d84fb0ab1525e31f88f111c15256325890311c1524e77c83271dd9424e49687fb2125524678780911fcd523e77c8eeea91b1be48f9548b84760722a44c539290f20043f654859186520e38e93aea90322c4453547f9dd63eec37c871923e551f68a991fc9e5724ac79591af21aa25448ca854512493fbe2598feea8f7381c700816e9c2b3d1c70a91a8a8f351dc6fe8e471dd951de49280f1010e4632a3ac3df25c151ce15f80b906a64f42a38cb85170e064c0cd8eeca8df0d7ca36c091060d43be2c790ee9c6305ac718816ca8d71c4ca34c8010fdd519e0e48e330399519607a80f7126d518e72a8eeca59b1adc966505588624152a30c52f0ab9517e7108e1b038d51760a7816aa44f07140e18396a46310cc9c94f13886e47d2928cefd1ddd4c6693d940323e545fe8bf9318a7f74fec9285345a68a4fec7894f67a2fe3d9a831d3fb20c544d689a9230a2834d0c8a04f83a6863e0a7b6d1351eda489c5fa4f81a6863e02920d34324813c8e89a8f229f1344d47c44f119eda44d47885233a26a48ca7a2d13526863db47a2513d9eda44d49a1913ca4bf44d47b6925ea44b44d47b69224a2df3db489a934322de32da7c5cf6d226a3e2a914d1351eda48a2a2dcf6d226a489c5f74f77a26a3db47bb4f7fa26a3db47bf4f87a26a3db47c34f7da26a3db47be5111a26a3db48888bcaa46f48d491b513ba2fe44ea840d17f210148be8bf922ea28745fc8a15255a68a4952929d34524a53da69fd8f689e2f4fec6808f16a8b34d146965457a68a34baa2ac5310a6a3baaa29c809236549ee93d82711259514622a83f106b6096c2379184a89f14c429a8f36a89b04bc8eb5213849a484aa25c27d060d512634d94389c0705ac7018170a88f055c0ac8ee8a88b089c4b78228a88714a42f792bea883057c0b08ee8a2c317c48b0543fa1322f8aa1ec9251cda12e48784e7d8e4e24aa760c6470c921acc2e18ec11dd64af473e914aa87708d40a8816aa8731adc2f68692a6ab1bdc9aa51eba3d627d48f254378f2a1e5c775542da85a39347765435925a0afca19cfc1205d50c649584c5119647c2a17cbd503fe2f5aa16c321065224da819c451206550ae0a59150a853249c48185c323f9509e5828597160550964968cc120f244b28dec92708b204c48de5423a1f220cc842542182b6507e1258226a83b09340578224a8371ff429b87eca833205c3fb5417a4f60bbc78690caa82b1fec3f6538b88824e2aa09c6390c7e249c0dc824b04515046649940f98e631f2a06cca918e649929fcd023245a413c9fc540ba3ee27c48b45407918221b437b9406a8131ad43248f30a80f500ca02cf2f1135500e38887171dd54c964589324a80302e4119847924114ffe1a982bf060d4ff6825881f2359451645588a4a46b44d491a914527022dca8a2cf2322894d16693884b1a5144d6593812316513db64948f6d096a44d29a1d343268a24b29fdcd051d4e340a9fccdb51f2d4bae975892ca7ef14fc28291a4a7eb02bc0a793c6a7e705441f983dca7e324ac40f93b8a7df150c25f92b0a7db46445b053eb824205aa880c92d09f21f6c88053e9808200c48e353e786920d2c49b5295830a4a529f2d27d068a482a989c0af26254c1e495876d260d4f8e9c192c71dd94f86787850b06154f7e481884511c14f767758f2927b14f6e825881b06214f662a184bf1e354f5e13b831724194f5636b86ed23e53b467688874a7a701240268925103e24aa9e8c34506794f3e05d80b90fd94f3613f835306214f2e29f85431dd54c8e49393410b864c8c7944fc79dd642742e08fc6a5ff4bfc49353c780964f1a9e4c83911c14f1e01991c6a34f469c74191a0a78b241422d8310a787164425892ed278327542ad5301924e140498053bf8a0a4bea9dec5930b2a24e28efc9290ef622a48ef53bb924a3bbc25d90f0a77324ac46484c51e524ad29dbc9250b1e14048d353b5806200fc8e3533f86a624ac8258fb9267e4aa29d9c3f507b94dce4559372a76324a48ee91df096a42ec0b552158a0a48529d7c8b120094eb60ad93ab84a2410a9d4c929116646029d3c26b27414e9649588c9098a47c2769d1811da646d29d1c4b5029e471a9d0c27b23d1) (ReplayFast.packedGroup 6 0x587e219844d05aa06ac213561d88820722994d0bb10ae212c1cb5421a842259c99455578e52555ab0dc4c50d6e43f2b0cd09917bd4bf697e86bb1249585e39484c323e158564368a1110dd584e3fd87130fe9584635d85c30ce149be6ab8d59218634cc937560fa79653329cacd531aaa2234af14f1f993e328478f9394ac1b3bfc77752cd8c7e4b32b05c927049a46fc7179132ac13457c8f0560783da073a8d0c5072341567625f959cac0b43e43798876a4ff397c73185d50b5e16f493f560384623872710ce21237d54b6042952cac031c743fd920aabff17c4afec2312b2957ee45488bd114d57e632186451dd5434e64f90d3194157de49583fb009e46b2afad1530d663f2a984d105261157ce29b8f36a38717048e155f18e3a5052a8dd0bb2a362272af7c54b1e5d57b631c93de9ea31c9c7a855eb81220d5c18355e98b32167c83b51fb924e23f433c91faa467300411f8bfea4ab495491995e716f548ce9198b92abcf2e145c3898b16e5579665a8cb3058e1e4c49655e39aa6523c6aa53338a6a4afa93fd27f2665384e35d8e12abc308c40628151233d577e1378394abbb06841be944cabb726340e355d99bfe37ec0b95293a2a608ac821819f2525469e28591a6abaf0cf41a38341126d575638e8831118622ac4534f399f324b9a9e3c155278d52cea598f38aba73c3c7a187c906be0c1aae8c53d0a823baaae7c18b030e24daae6c4f12349384e06289249c3f3bb486280792a5f54bc70f8e1323fd572e45289ed113557268a6954723ad571e05c823520ff41fc11154bd9ee252f2ae2c2c32a2252f449655c3920e3c2a9e4c9030c7223bc9e455c184624d3411055bf921a113443655bd8db63dc48f955bb85863c6418752e187c24b82adcc927120618e499b931123f956de7948612ab6b1314ace52b7833e4adaad9d153049647e2951c6b50a564a8aad8c52b0d2545e66738ce922f2334493455af8466436411055adab46412c4d794dea15b131c8568924ab57170c461886cab534afc49455a7924a1ac42c991a2ab4b01ec0e455a3858e1e3c49655a1846602e4110559f92521b74971559d8d76452aacdc4f70b1e157aaccc1cf12b607428e8c0c52759473649691cd12b64742acbd04b10363f049075595844225ac11352398866542a91ed23d24722f545eb8bcd178226645df5593aa8e10c49005591858e0afc8ca558f8ff61e3c3fb558d8e5e2272751c55b1d461562ac5c2331ef306ac1154ee3836e5072772cee51dc53e0e22188ed29b1515e08c92169e2f3c5ca2b52539e2e494a7c9cf931f053c8e7918b92a4ab48cc5ca5457a8ae49529a1d4571a79418e8318ce519f13e067c093431ef2321aac4cf81190551667c08c80a0c7418ca2c4f6999fa3da2aaac0c92aa9561e063852f1249561606385491249560e063854712494aa6954892aab03398472e872f29e14ebe4618845275d532e8cc8ee9231e532aa24c52b289155fe1a9904b06be55d449253a7852a0b249d3557d8196521aa76c2d529d94fbe2ec93eea87b39aca1e53c7815a4f1a9aac71126a94d7e38d935ea5bb17b496e528388f24a0a96ac63f0c8218cc96a52af828a4aba94ec78d253955ee1b6827d251d45d68ba89289e73376479c54438e42510a7e3ce671f8d443625f910ca91f0f14a47511f86e60b04135911ea3d747ac4965409a812249a982d30512513e3e89a8f8eaaf3454c35a8fc2aaef13c47f5c5091fd555d63fe852d0fe1535e31b94d69f3b3e744935573a2a60934a05d40b124d55c6397872d1dd555be492908f12d646aaab6c8b11da555ae84f8f36aad34af4349556788ee1072ab2c4b123b9558e09081c6aac31acc32592d6aabf1b94494555d99f63da2aadc84b108a1072aacc929116212cc8da555789864ad2aaac0cb1dd1554e2d891c2a88712fca2155519da23bba9dcc92b27724e92aa7c47908414ee637a93b89f3b09347ce554d91ea46caaa5c6f326823bba9c9c1b7272555267e38eeaaa8f0ddc1bc8ee8aa8b551449254d789e6535aaa2c0492105550e1ac833c9f8f398c72f86351f8d550605e80c11dd154fe37292e2a31b24948c6894f211d54f687990f4a7f74fec929553b98ea31f2a8dc71d12515466a8c951b126d54e67bf8f7721364e045b95537924a46344a890749c27384c70b81ccaa6b339c8b9d45919ee418aa70d4e122e554ce07f8597124954c6492804f20b947068e089269c3f387c71181ccaa5f386c71081ccaa5b37b46f28927049a431aa95c55d1392157a9c8c623272154a62f1869f2a4a1a4aa93c6b50d25549632486471dd5548e5828b0301fe509c492550faa221fb43fe950eaa431c9c40f87eaaa1b386ca86551faa223d743fd950eaa3b1c9ca6f551b993e441c65055199942327c15c9517925645ac4945515993e26a4650534585720aec49b5107a20e0aec495526da4da4d12a88c7932a21544e78a9511858624b2a87c2c3125942ae38f90aaaa1b38840e5550b883a26c421151d99256207c26291d8aa1315342a5909caa0f249440f91a0aa0b17cc424889aaa07207ca80c7fd0fed53fe38a90bb114953f649385030cfe53ee8fc89e523f54b4e28092d2a9f318dc28492faa9ef2494126918c9eb323047ac54f58a6613bc31b94d6a9e7052c0a78ee8a9e3230ca77cf29113553b6161892d0f26)) (q (ReplayFast.packedGroup 6 0x52548138926ae0b08e40c38170a0c317b445588390e2a4182b81cf2f114d4b9640392e4ae03048421983a0adff24ac37892a913a23e6ab7ed09d2df7170443656f98852111421256f7879a0f3cb6456f58df621dab79c03d238d5bc6212899508395bbe2dc8ebb2cdd5bb62dc887f2cdd4c4633a9310add71ff429c87ecadd3045c8eb56e7921656aab72c12108660e5ab71c12723ad45be29c86929e8b5b14af28f211e8a499ca8a916ea7f3429491793f8adc342645df56df97c22eac88c56dd903e5b6e39387eeadb3111c22995ceadaf21148c55261a4c248cab0ec1192c394a9635a863325495b56494871d21e95b4e86692b4ada30484b0e55159912545464550a5a14a36744868d9ea14b4294493516d979e45b2b67d2bd0d6e1a4a746c55d139615827bac9291eea3a3450291dcad9b07fc0fd8eecad97113448695aaad9306ac91c56c7822e4a2ab62cb9b035a2e72a1fc92717822f34a1f56c388620b2c20e56c185aa1144b3c56bf88ea0b2c82a5273993e49cc6505679acf2106ab5ec39f12f60e6ab5dc10523555ae67038eecad6f339cb2556b584f23ba2b59c4512cf55ac6a588d4aad5f1c8c3948eeaad5b0dc4b55c451206d41a64589068ad533f048ea56a78bda462aa60c6a329815a96126954104494aee0aa92baad3743b4b4d56a3a4c6450292ec08f058a4972b50c24d2a824be2b4fc53710021c7c3f7569d8a6e1ca4a62569ba18a3bb403c81d0ad330c3c4b18310ad2f3c84a3895232a715a5612680c525f15a4e21981cead2309340a88235015e11dc115568f86e210cc9ac568d9e42249457694271efd59fe85d88b12446048411881472cfd3e1e7c38f2195862b1479080c7124958665da8bc92c3141b6228906cad1711441619592ad131fecb43cf7124155a16a2c8c96ad0710c41b89055132a109298fd55d263d4d661f29358ad031c6c3908eeaacff380c862503588a20b0c21b841f137a40d2b3ec08f060d59ee1b8847505aa4d92b3cc9b9084159de1b892389f0f3e1c7be942715dd59d649687fb211959ce0d69566a7df1c7c9f7567188820f94090962d231e0e72ad0c4792b4159be43989ff10e94b6649386bb25b159b611881ab229155aea0d956aa8bb00cca2e5251864e1f5c928566b806a37fc0b45669806e4772b33c4c327ad3f3e776826f1f9d51b622c946ca7af14dc95f51a584fe1164a37539f908a59728e6c31b010e483a9dfc0912cc54886ac28801290e1fdc06294e2a2c348cc5ef8bf2acbb5974a7787a522c248848448925018a521c4945221acba53bc2999220a9bb106420b8220a443232444d85ef2cba4584493900d29de1e942f895cb255a43d4910964f089a537421b93bf024208c485d8e0302e24734118904b103e24949cf8f0f234a3c340e38e3727ae58c44008928a73f207c492904b273e58c44008928a39b1fdc4008928a73f08c485d920f27ae38dc0e382e9273e59429dfc7a529ba08c422690bb277e4bec4928f0f0242380c0b8823103560b0cb2f8fc32b2a1fac129824708ce412c90793d703223c62a6ec7a5125a52fca8189250462597e0d584792b294886464889b0be24ab4910965f0e964ab446495cb113617bcb2e9161124e4034a7787a521ea537411885f10fba473419881ab0441473615f87a5086e08c42f890bb125222ac0908e03276205c493d83951c724f7c7e087ad23995376a6e8f5ca44324b4a5f823108f23feaa6ec8011251597eb2e94ef0f4a1fdc4008928a2c35974a7787a522c2249440f964912514586b2e94ef0f4a4584ac280c51eba20044945161a55a0934464889b0be23f12b25d1731a6d54869e59520acc7598c183565dacba1e8ca6f885321ea4ab446495cb2c9659744948e651cce4584b2f94dd115642ec93d86db2ca224b2a6ece651cc21e8ca6e874b10024882b32d0b927ad598e4d583089f8b08c47e2565583560dac2198e1d21b64dca910c23102424ec2b2fc9250f46214c77b88c92cbe488437b89270e721ccc12687f52146412cac28091235259549a8823104515986a129172a7af3f049eb830d010e3bb2b2fc8530dee593ab2ec8530f46488442992ad2c9624947328e6722c2031423c9007124e3af4b27836b2c3d596e1269659833e5112b2bc117072d5956856804b1f35594e2db862b0c29593649684fb2c993e4e097921aa46748cc7c95141a46645027cad2331f2948fe919923e9e8348cc7a04f45a4663d1289ed233227945be919916eaca311040908395136e0e5ab27c9032b5540a613f9028ac9b24b447890caac97207c42990f50f461bdcb2555038a5a540ab25c4c510a623243b291f30e6624a2b24c52d10021fda928d2511dd9591e13991e8ac8b2114b21c8c1114938ae186830b20963d0c8ed4e2d9c5a38ac0b852b59256207c95a5641806a066ca5c55f39002427caf987ecac7f06ac1199594ac7b10bc784542188ee5082b1dcf9f083d58e649386bb0b861404a0554f7924a0244a7b54ef919253bab1bc2c70f2624b270cc3111c320c1a95bc231256d58d67f28ef5299558ce40384b30ab158c615f82c71eb958be492804f266158b60908231269a01cc0e4562b9cce398c26295b6aaa720f4aa9562983620b6c046921cac4f047c1d9839ca6df2f8c8b68f6326dd589622885c1124d588e492804f1ee55886111907f28f9) (ReplayFast.packedGroup 6 0x49d4494871d08f24294461836b2fae3bc485d97db1fb549d6be488ab24e95f76bee85f11d5a39fc44897d91f3e101c08a911d074e0e64bd5953cafbb1c747ed97cf2ee949d638e953d10b23a4493a57db9d5a1c74bd5909cafb3230c38e97d708f21134af9843324015f5e8a2977511495f565fb8f94a4a30cb4928569382425a4abe9cf2f21e6228aa25c44d1dd23e7ca254e199c3239467058e50afa32e3cb8557cf913e284c44d57cd832642c2be5cad916c2426c790934722555f261b596e4af8f021c1968308af8b0454a26506f886e41babe1d171170d5f06aaa8220acfb0b6cb3e57a989e65ea2bdfcca72e1d5ef612b8f56af7719fc8fb57b9ab0a57c2bdbc1a508a2417abdac7fb295a3d72bd9c1af03623ba2bd8ce171c465292bd7c7fb24155eb601b91b4af5714cca5e57a98c6e4fda909c0af24255e9e6708ce32e660cac19194b6a60b201c982576d8e2a5db2bd2d7711aa95e8e84d8bb4af434624994d329113d5e7e8a288a521760e5abcec19f24455e6e84d9118af330afcbcbcfc121f55e5685d889eaf273384671937f24a15e462dd888d2109468e28091a2af1f461c827577b88a25dea928c7db24a15e3666a978b994e5c3c662540da81a5c3ab93c8ed2e4d412682488e0af1312e430a57879d0a554271cd7231dfe530abbbc7ed24162494ac390b4add72e145c394711df65c92b6fcbb52dbd429685287fd118606ac494871d2dd6537ca0d97790fda482cbbb904b0a6624942f885e904620484219909d29e2565445295bd21763d0cb7281711c060e5420584131c72518abc2ceff22554fe6a588d8b27f15b7e5df94eb17925b7abc1ccd52a6943ee188830d04ea43eabc0cbf324655dfe84d8bb51791518e1888e1928c54856048960aa7f3352c6ad914327f15c060848936a0bf212c422905ea14b11e4852565d8e4e5972902c1891c0a4812bbec19f087607c491151e984f247a272bc4451cae0c42bbcc8312289429646190a50bda5ddc38e8928a14b4294bbc82310356088406480cb05aa5df411881ab04420324065976b11865c042f485ef124a06ac396957109e24854bb4577d924e1144bbd50a5aee6230c852889aaef7551c9b25701846206ac11080c901960cecbb982d52ed2551cb8090bb11495de646185f12eee1c744945229a4524502852c71d125155469bb9550a63b495ca58931d21495dde44d889f217e20c4bbad0bb2dc94c5e4839316aee7212c42296c8ae6f08c40d59736aee30f0c1e28eeca75703149d553059f724c12bb7c4b123015db641888c122895dae118965eaed3551c91c5711a95a3d428bcccc719aa45e4b888ce6aecf151440f9758aecb2114bb1c5e329015d8647895ecaebf0244a54575d902e1c9c3fa575b815e08cc8cf57598ff61c743fb51a191ea23cc49c4f4598e63d12870c92512564384262882523415d5e97589d71f5d525e4228901292d4d8633b9360aeab4994af257538db65232aa5c90b2a9656aaba8c6350c6e3baaba7d4a912495d3638e88a6ae97397cb7e57458de65d1290ad00d24295d2677f90eeae8f1bb49c654818e2a5202951c64b25455d16445886eab9b1924ae657438d661a4aae2c2d52b89401e0629006ae8314e4296900712495cb65b9972cae7f207c3f9573d9d121572882d1052605554e2f485bd2aa55cee8a6841aae731becb7355cd8a125732b9bc25122c95cb67c5972ca5cb13ec97250e1a1c224aab9ac0cb26995cce9bf8eed19c20c9c671573191561c54453572f835e4472b96d09b27da3c82a06cc8b18fe324ca06572b904e3c2a9ddd3b72775524e6708ce326fe524c86053b99cd639bc9dc572989e24852b93c6e5219547ce36f86f723e55c96315862d1ddd577608a95dca34739c473790ef234627449db572397aa5b345eb5721a1de50f425c971f93b6468a9dcd0f910ee421437885bb1ddd438687093b8a23b04548eb52e785964b9a982d30509624472b8ecefb1ddd5c260909708aa071c9ca8153b99256131441290cd27714a6e35395398d4224e2754ced51d523bbab8dd52b0abe12d40b556f7adee0f3cb36971b2a72561caf88928ae3706ac16a96f7079e59b4a9c971b108a0f341e383d107a60f3c4619700adff5bfc777570182425b94b809365137e4a6c43a88770b8a3d0c8eb91e92aa95c6e0d5971aade700c4b79571b85aa0f341e383cf2e020e8c9b2513da27a5792b8cc1172875599e38e85ef2ccd5c5e442888912715bf6b7e8eeaae2b14dc2568558ae27141481e54f98a6653e295fc4c1257d54e60d59538a69f08b49a75711a0f232fa933c6610cbe21b2937cd431a8e49ba8bfc5c5210954e61e783cd247148b6916904ead2f1e1440d9574adef14e4b7b5709888623b41cb56f7adee1e3cb8456c5ad8a5a5a790d6c51e4254e2852d0a522fd5796af292669edb3c84b628f6ca49357949245067abca419a788cf211e2144f679096c52279497e79096c524bd489679096c524493e2e7908f8aa4533c84b629228a8b73c84b62945a9eef3c84b628f769eff3c847bf4f7d9e423df284dd6c521354446b628f21222148deb629236a46b5b1491a8ba91779408e8529022a09f4294827570fabca32e2b86d6c5174d5c2eb628ba4ae0f579465d5709adee5c24b7b8121078e0f341e788452e0d5c26af88928ae0f10cc1cb88ed05aa)))) (q (q (q (ReplayFast.packedGroup 6 0x45ac6459264a30f355c8c354d986d610cca6c545b97564894b5196e128b53b1e40386e51156462444f884b1d8e1c84be995cd09e2249ca6c8f83086e432ab3ac7fb2cea275c8f655cd8a625732c44cb612d46516c9ae97c3af862e12924c07503a55fee85288c308f25fec49457c582965f127c0d4f31f855f065c29725170d5cbe11884792e5e5f029d0c2df274157266f18ddf2b91468e8d18924ac5b37846ec962ca967377c6f094b2ab7b1c6473395bca5471a7c95157ab9cba5eaa95fc7170a524afaad0c1ab2b4149fe733864d24fd515e1b781a728ad48fe91f8f809e833d047c05241a47e49027c2cf412481408e8118f849f1b408c7c65707ae0e4922c43d70719955c36b838cc89e473c8cb865255a4aa5c327cacbf91f295c2e5c8970ab10b243422e8926a6c34d84493577b834a5deaaabd55712554c169828928a4431c4c9104e2ba94a38aab6fcef11fca55f29eed57127b9620e2fa9882b043608449657c583425f12c13d82712595c9eb93892ca62f1af498b55038f1e540abb2c8c12ec947ce41a91f2ae835614ba05691836e5a42b59c1a52d65587e1b5961eac2f585c49555e188f65782966c545259944c66f68de922614c667328e6726313dd61b4814907ca4ecabd4c7912f51554e31a9552a5cb4b9449653d78e3e4f5a744ce891ee958a60559628a74f0db49d3535f8f2a4d7aabdc2c12af53d868568f609ecb3d0c7b25831b0625b7a8bcd1792849614684e9850b107130c3599320b1031feca0c587f9e5e5a0444f506b924a03cc835587d8d02221c783587b836201bc0e452f7896e4bdac3bc06f21cd552e485954aaeef5ddc29c9876ae2f5c5c6aa549f924e142ca4f587988661072c3bd7771252230c2f6918b109620c4c3b9777125217b48c588451092212cbeb90a52d0257344938433035611449015877913e42ecb7250e380e6438a8a0d7a51ab54ade0a392b6a8b7516c8a05875877e0ef477657a5af4a354ac39c727113560ee493890b0d6660eac38c6b3246718cc349561997be4982c18d8312c315c864928e6d2e413db67b69232b0df06dc1269164b0db1fecc35c81b0fe13cee8ee8a05236d5ddebbb90a51252201c79d81472ed6428449258698866619eaa3841caeef3cec494871d100e08c4bbb56598462596298dc8172635619629985371dd5618e73d8eeab0c310c4a85551d902e5472c2fc2310356089ac2ec81b2eb1616e70b81c6aa974ddcaa55859833e5a52b8fc92521de5c7c87858579e523f0cc2ac5092ae5614e2188f992ab5613e75c886ea6cf10cc9b35693846206dc23c84332d26613c0db84790192032caa3842303b21074113814b1f616146b4097531dd55cae361972aaa9b201c457954cb09f4be411081d90296053c7d89804b09b551cb72584b8fa647b2c24d09b2455611e12681b725f15536353954ca9f31fec38e87f4a1431c7440d90a09e7724a485288c31e7611e4bb994f89e7724a485288c32ff553e6a7c98411e7553e6492871d10365922c20c47930813cee0628479124e242c2e195ab0f923cec493871d2ea653e4a784f3b846206acbb59693044a17c48a98f3b268219fcaa857fb8e3a5f5ca0d97fb0a663ca484e9752b08b52c469b8d4b1a8e356c6ab9843a286461ac20c1b72d2960fe48586f9108e56aac1ec9271216142c35d983b8b86502ac1cc86b10d2502a9adc73526b560de0b8894b02dd5c3e654970eb06b53cc8ce5833829e3e82ba1c5ed2e8560c6c068bde9c3338641885453915e1a9ca2953a59256207c9d2582f9f724762c16c443219558ae35d962ab0572c140828b02a09f1c7441c9144a30f42047b39023230e3e148278f96aad755acb2e58299e6e5972c13c6e10fae59d2bd5ce632f5560961cf89770731608e42596a6b04313e43ed91eab03f110c21890caad8f0514b63581d96065c060839700b03742748c45819a5424cdc777581793b23ccac0ac90d1206604e16a9678b023454c30d580f9dfa3c7abded7bd124960367b18bc0b01722ac41888a2a4c7498c8a051219aa6355483b83c507864482c04d4d11f8602dc8a65807817a0304aa081172b915d7ebaf89249c5353cc110529185aa5b0494881bd1c5160160db84792cf152a60488257295144b68969172b0070f0c1cf58018e4e5f3abffd3431a95445e9978815222d5ff6aa396c2a4c75e6c93157fb8ffa226c3f6941b0a664272b62c39b13720e52be5cad916c25f2c84d8eff2d8950c64958f290dee50c2bfcc88327795cf6b9e8558afef3d0cb3157f5888a107abf9c88d291d5fc6be38eecafdf43648a857ed81724542b0fc4792c3d5fae64997beafd32494bf3c24d1f895f969a6822aafc75b7c84c8bdeaf43230c41c85ed23114296852892911861c7409084330bda5e8293ac44324055f5e3fd871d0fd9429685297d724ea5f8cb0f90a52fc217c449488c30e3a57cc44d562b8b7a58aabf1c8c3125249d42f8884b23115f861b596c8afbf3384671911d86460cac49b5275afae08c493a81ab044149d6beb92752d9224a4bdc961f21493ab680697291e51471e01895d9238d5f6e0d5838106fe5f0293ac36b21494fd614d93f4ad7b42ecb5e57d99e524622beec24704515f5e852892906d61c743fd88c308f206ac3f697d72fba230c494871d214a0dacbeb87fb08f21fb477897d90586) (ReplayFast.packedGroup 6 0x558e34d844100f208fcab15929847e04840b559279206621449380911c8d6496b1b82bf24155ae69648e312d714286400879b2141648e7e094a2a4c30c3482591f0adc324a47b6c71521760f94b2257e388ee4ba2a0ec233033e507284dcf87226a2decbe88f9121365f8c5d592251eda5b8493053f387ca4fcac90d32f0ef63cfac87c545246564661b89919052e0a7449482990e6214e4a0a94e10f260f6cc87591f9c9246e2c8ec8070966155abb1cf372ec562063899880b23742acb24548b8242522ac28c7930f1e43527d1cfa330a164661b8847722b1584e3c29612b22f3eec8e150f38b6643ca8d6cf430ea646b2919c6b524654a962a292a4a3d30b4c8f454958f1e5252c8ad0672495644e12e9184b22323c47d752efa5de24a2c87d7b330f154fe49488072a7e24a2a97d0c52a5e3bb2ad8c69f2b61643612b8926af07331cbc1515792521c7c8ab55c982260494ae4590ba056355aa6bc54b29ad4cee99d8928b21307f40fc8eecb20f0ee48e25905924a013c12b98f8b20704a40c1521d836248727d6c50b1f5a1bcc48587cab20355c43fb552f80ea54ba75dceb51d7647da86ac1a508a2107a725ce451c964352a74cbb329d25e02b1dc4512c7563fe7dd948cab1711dc057958ab1fb047c85e8e3b073963ee7228e4b237163e6492835f2ebd6116668917924f245cc7b49844b1ef24a425988b12d0246d2c7ac3530679562e0ad82512b1563ce38a9703915620c4b8158f1909a4d52b66cbdf1f29583633e960d2d9963be797981ab0eb2c14581810530e963b6425889aafeb10b4bfa5875aa4661d4c0e58eb90ee27a44394eada8b23ab2c74c78d0f223cbc85f58e7896216442ad58958a6a625294fd29f124d47e628591f8b1cb06b497c58e391ba226ac70c8dd23114df66f3937cb1630a84c58537d9bca37a49be58dd99565c1a92fc36b089a107aa2dd45b24be6372c6fd16b18e963767b196a2b1b71b94b7258d987ca632611898c8aeeb5f3c44d889f10965dd2994d32911353d967688f64aabf557c8da5015908a4052c6bc8572369635611f823509f65c52c69c9270b863a14c65d169319647f28f4c29523d16346057939cb19f070405e92f8b19b24ac644916b2ea9405649389030b864054a148e8531973a7c97958c9824205c2c63d35d318b50bcbe158c39e3e3bec869543b87ca0484a1d52afa55e33aabedc47904625f6a709d1531c264be2c60c43303561072c5fc6b30bda62ea785c81912121af478558bd914a227c2f78f36a7d708ec9f552f390ea3b449798eeea6734ce4a8357cb924a2bbcbe54f9787ca048422083a0ac9b201cb265023a0463e5a747c71d113d4c0e4959303097a3a3ac5dc69b22dd62e62a2985cb16f021c84758b1853e62c2b9fc7fd2e7d5bdeb7b837107ca5b92c13d82730423bbac5ac44311e25bc2c59c9270d6618cc807537bae665e9c9bd549b85aa526ac58d14d2fd962ae1c2838331556076c0e8b04a11724ac412908ab01b4984c068f6cb15f131486658ad89864ccac55d5552cd9526e1ab949aae4339acb9050978a8a425ac54c17902e1629e16192e8b14b092cb2c58a3a2f23da2c50c6970ab95b4e49589250d6e207cb6955438162550ac4fd589192d603ec0790d2a1cf06f4873563d848258f2807c9270b6e19d480754b59f3e52d2c4ec92b1f724c9c25e934aaff70544ad056f7adee5fea8a5c6b30bd612fc8a5538993ba415ac25c4f7309552564769494a1c3170c742861b21c23bbabe5cbbf124e2eac5b98b6115b23e1c7c897caabbb0534aee5027886e0b0c813589b924e6214c4d95beaf975f2c88c9388b1373d0c8b48f0f061d3a3e7478618a9371144a4d589982a259b44b5985eae7f14b4b9f58979e1e4052763c44311da542aa71d5852a82538c3f9582d835640c295ed2bd1dd6130c359914aa1e718cc988865c9fcf1adc4938fe70b863a1448185012aa14676118919c9ef7170c76856f592025bd27c6cf8d1ef559f6228967ca55f5dac66c519daa824672818c2c32061403e82b89dd25e953aea759780a1c3189c3148938b12b201c2569498a4eb42b430c5889937610729c4d6a3271250bcc448b05160644ac0828eff2e454e867be8f909d5b325cbb5ccab2e19451616f82e12aaa38a2c47c2d5311d507e0a3941eb1234f2c97e5893ad2e2bbabd0c43700f60732bfdd777214a5fec49497a11186624c4039891107245148c487210e363ca42789727059617c4118976b086e5f6c49293931d5a249ac48c8c33126201c37281ab0462624411881ab1186624c40386e511564e842f885ef0bd25f6c97392752a7a13c48658443083a108c16f9894a74306ac4619893100e1b948c497cf109620f439893a125ce5a0477984f129e6432cb9784430752108ac48c92b0e2a5f3c1b591450be24b9c41e976b30be0884492989122a6032cac38825124e438480792af1cf63ec4879841d09e260b2bd0d7a11186624c2f68ec6b12b0ea4b9752758356201c3989681274213c4b9790cb075249d2c49d7d70e3a14cc29b90f32289624611881ab0be2617c11091530496561c2f490e0b11f113420d588d828e617ab9bc1472e6d5fee1e797fab11731cc89f4f8385863c64186549590665252b09c8172c255f8e5d58bb324565f8abe9ccdb19d55c3e5c28197170d44fe89f97bf2e1e)) (q (ReplayFast.packedGroup 6 0x549e3259526b3834534213558d8f461e947f291552b1966fe42288c311453fd67fa892a9e1308dc78459bd862e0c2ab24c81f0e265922bafc24d2ebd66ee40b99b98f0a53e2cdbd1530d66088acdac927310a170ca0559b3837e5ba297fd2ff1f7166c6493890b31a55aa62e299a8a8cf519cb5459af85425bcacd6d14d20a965ee85c997aafcb08c4bf2560b8eda3ef2c93d8851206649cca1960ab3573ba48c796e8a1bf09ac86f59a99192184aafbc92b06be09fcafb534992561db49a4555f92521fecaaf50299e8640a283ed4f322a1511ea23907cadeb2304b7a59a7908a6696460889aa80b21144609404a583454c12892c0a7a30afc9e859a3a83a261c9095889b1121082cd0c36b32f73bb486d997aa3eb033c06891f4b33f12d48ee599d86e211dcb645625b10a1134b129084a12357a4b8b5615b10a1134b0a4f7984623de2c6dd27b31b564ce4298f3709824cca846c92d211a64cc84855438596550a7e4c4c511963f2272ace4d1caa0e52ccdc81f2b1d66661f290b8a30b11bc1aa9184b32f08ec9c5599588a243eacc9c11d030a60da9dad3b51dd166467a1884d2b79663e1b88477204d4ece0a493b2b00b09fcc02598da1324d74493598b886606ac91151a9924a14b440d903ea5a33bac25f92d0a61f42b4262930f23514ec623b90c8a13708fc34d82209e473c8c5c292551f122d844c48b86a56342ac958580db01a426a8cec19f23394cee99d93b0a2234cec9d85231834a48c27bbcf772221645e72f9916a4df3ddc93758d58ff66352c7fce6531fd45164d99144b0bb1e14c2e517b834645ea948c63f28914cce72e9332a08b0dc442588c320d1659ecb3892cb24f2404c9359298d3e64a2ab2d56512514dbe0a8936eb1031e14c4055c99bb65722c56c5eb315958f61a5963cb097612c496564dac9a24b2c55c9bd315562fe31998beaea71e1cba954978f12525a82cd059083553eea7d8926a1cf0b44873546d80ee51b2995c2db038202d499553f78f4a4fda9c4c927271247f2c95d153325546b682591acac1b19fcb0658f18f2a63c2c3bc1a330ed4f1e14e93c6a8a723aca2955cd8f165732adece612b79389e6f48de528e13e4e6f78deb28e1601622c8308b143164cc5052cf91764b3ab8dc55d047e5c6abb3cf712ecd5a563fc91629e4b4a1cc1b573191825cc2c79c8c131e559d6b3a892ca2f7023c8bd539b873a4e6c0b85049a2c64122cc4d6b312520ce419a833b33123c94b4a98051f260cd442298049f273e4c850965c9f2724ac14a829b29e6570297dd5f925f613bc2b38e8ca6a30a5414d9351052a4d4ca798f929bf320e4cac580588a26012721ce431bf2389ab4ac3391e4a24940cf96949e4b0ce419a8f25208a17b4b6b5989867237646f099890bda5b5c94859899bc2376419c833b252237846ec96d70be25702792c84b2d4d622ec458928a36722dc47391b2aa57163ca9551af8e3a24a28ebc45d23ae240409397969fb324ac7ec8953235d46ce35491b29d3724942c78e9b1e49661e93d9024a9032324a4059859c0a05cacc1c44104d6610acc0c37122b1618e8c791589d573aacc31597f86860cfcae7597d86860cfc98a597b84de6092751c7371f721cd475155dfaee2577c77655db82421104aed96d0b2e707bccb956059ce239b44619604a737380c9cd5979a62253eacbbc369262a3fcacbac4691e114fce1b4847b05324fcacb9c079038d4cce3908f2f266565c625986a90ab562e63c298b8b2df1514cb6c81f1e2965ae460950930e565a611d812127d626040b44f3f9e7e227acb3c0790636474aa5dc0712975439e03890e6b2cb24941af91aab2c70b54c025961924e4cbc319929ea6af178c9ab595f8f3a5472caed07919d543b60cf823121d9378e6f18ddd1f3e1144183528b833e055c08c928ab2b7412c1ab87eeac17582c7765959915643d2c17c92b0e2660baad2c233086e06acad25957b10a241420d53f78c9e4fda9e1c80127853d9e7a186fb0615642e7a1946ea907230c4229482a4e3232cb0a526fa2225e02bc7d78f24de49c4c858f66b2ab3c3403d8fee9feb205c7fa4f059e0a3c62a3fc5c128fd654e11f869f00e64aec70154098b8a5022ca8c31704ea4f6aca7c351126d466e3c7919aa8ff1e6ca3f53c99fca4f22ca6c3e52cad4d8e9b18924b16f249407898b6b29701c477454b3811a52caca4c239039d54be11d90c52a5e046c85e58438242437a937cd431a72351c9378d5d3085563e389958eb28f1144a37504792521b9449488ab208d65167ed8f3f942a2272b8cc3e52e316486c9087791e7d4dbe2f888c311455a1eab89686a16708d4859543f976650fc5e7936ea8d31c74a344f81846a3e02899c5c50b8644caca1cdeb1bca021c7e0830cb28313ec3fe855cb27f24ac40b87270df647c2c35c52d30d54ac677593cb256151b618d808701e247faa83c9250d7614b426295069e9b3d34a365831a17622c40b851119f0e44d45bd97d1176a4444c18909ab27b09f4a36593b896622e43005543868a550ac9cc43306d61072c9bc92506b20314b1759359e1a01c48f556b7a9265adac99ce9b1d4247aaab2c76d2ac96036912980cae2f5c5c6a9593180de522ac97c36921b64d62c66cc73319964b649591b9134a3f62955c92d0f224aaa8e4c073239164ae78785772351) (ReplayFast.packedGroup 6 0x573648595cd2df950ce39392acb0871fbc50787ecb3b32004cec56ed91865bb27cbc1211c05581e08f9606ab073f94910579986a65e627b6c727334d67a6cf48928ab63178cad859e9b3d20dc442596a6b3d367a449458078bda230c44d56d392561314b6959e9b3d20cecc034fd3900e3f4a98cc84d0dee4c62c03d9e90e62521c4009807125667a439898ad1eda24b4220821d300e24acac1821333d261847fe892511821e8c3d296371fca3eecc778ef52a8239047cb84272c4a2204c21570384d65502b5dc92500865aea7b6d9e90e6208741099583282a48e2c03c5ed33d21cc410e82132b06601ccf48731043a084cac18f6d2e0624b4c3094332e0624b4cf48f6d052e084c10190d931c2084c10e9703125a618431f99e91eda560c16197190d3250e2b8cc29721b25c6406894caa8672004a44909f214650cc31f869b2d9d50ce109821d30c267a414b94331bee0864ac1820333c6200477a961d02323f941e58f0d27ae15a4b8d59e39dd2383cb685807b00e1cc4a44986133c65b5ac03c92d282a48e2c70c07b2c395c0ecf48731043a084cac1941524713db610e82131eda084c10e96d730c13db649697b9247150cecf487312b0620043f754cb816a24b46fb82190426080c14b94cb07ca66acb8c8e2d019e00d4a1959c79162671a9c5c4311f6967a6cf4892d08824e2ab54c71d290d4e2e9c5892533d224b410e82190426080cb54892b0e4e0b0c20e949f124e2304494976524421e8c3d28f6d2e063cbcc7083dd2dca09acaa098071dea045cc5492bcad534e2c49280c5043a084cac1892910021c74a439511083a428c84f99e311ba53c29c5d9e9125a0874109938b0862542a9c5c21904264e2c495892920a64afcb5486890d22192c80b89271dee6614aaa56a98bda21149c5892b12525aa482999e9125a1c5410c821328125554cd3973133055026a0496e90b8a1adccd452bf8bea4afab54d38b125624a4c9990530192032c38a99e9125a086410996a9271624ac494993320a6086410998f30d1a17cc7978ef72aaa5b1c08b96e92532249c90b85c5280e45a48fe889724cd63ce9c5892b125264cc82999e9125a08641099583040663ccaaa96c7124e10c49139526ad531adc2f692ad098a63ccb5499aaa4cf1bdc93358f392561c5477b98f33306669a913c7150d365b449118121244e23044535409add25b1c94c9408a71724a49488203042667a449696d11e1a04849c5844124463cb410c88010e3a489c4229460a93f10c41618451084d3cb679699e9125a0864109820325225b442208121244624a4913c079088242ec45888ab273609bc913597bada2110409080791c0665ea94cd6c725313cb62c7859133d224b410c82131e5a17b4a1b9555293e46bcc428219042667a449694372aaa5ba42e28117057e0d4c05c82030d6e4a44b68844133863c3403c9223335238bccdf99e9125a0afc1a98219040651349e689271f824a8c7ee59bf908a230ccdf8fe70c360f948eb9171125205d4ca984b51fa146be10c82131e5a67a449694372aaa5ba42e2811706a617b42c78591040646bc35b92913352110491198a1289a249c951864b1fba58348fe51af843a45648d78f3ea93f5ba448085c5293e5b1c09786b73143230c4229550a93f249c325949ea86f09ac8f45165925a0afc9634f2d843a560c494946910021c742b585692146427c9998eeb1e5e3cb48ac8f3ea89b086410993a7289a55527fec7131ff967a610c8213041a560c10199e9124a459449497d72b0608741098219041a080ccf4892522ca24a4af8879330f139e60c292c8b3d30874cf48e790192032ccf759e9b3d21a6c493821d0426560c91c95270bea17cca1b9760b3d3084c10184330242072478689270d6a39e410e99e92b061ff48d78337314210749b2878f0c96621422687f710422044bb993df11d2238c49c85c311763a7c97988752e7a3b7c34388a69dc3249c33e8ee0ae935d2477659f1ae3624a273cc21d042648e4bdc8928a4671ff434d949924665ea473c85f32d0d67be16a977aac8f09a4b235985add24a2c2e299a9898a66a2a30c2192b065184b8d868707ca22727eed5d91fba382ccc259ed9c3a4e6acf4c0b9043a084ccf459eb8e4e65bacf4d583125257c4beb879330f15b8e08996e2b13313eca30598f8e5e3c6aa26c119289967967878091124a1adc2a29338b3c724a4cf188c333ca1e8c3d28f29124a1e3c49688dd11b6237c23b88c307e6663c49398d30d666262cf2c7a30f4a3ca43c7892d11ba568c23b871d114e42ec218998f223e249c0a899e507ba113414e99c09fe710c4bb898031fe6047477659e5ab46236c46e89250f36678ccf288df0f461e9479484771186634c3599898b3cf3d0c13f964eb3cb11448d2946f1e8656aac01c26f3005678e23b892902921e3c496892511ba52141289159223e0a74bf298d902f6601acf0c92d08624f8acefceed250e00d4a5c59dd93ee4602cedd3cb33b342ac3f759d785863f041894fb5889a3ed2ceac47731315ed67b897b4a0b7113482d4e9fa3fa3a7c8b459d3b10a2404b3c59d184624a22ce7d2df0d4a13ec4ef991cb39b211cba959c78e3a671ace5c5030fa61f2ab7fc92b25424cdc84a96feb3931a64a849742b38f178c79f59c5908e1cb445259c3a5164a62a00c1ab2801))) (q (q (ReplayFast.packedGroup 6 0x4b1c70d8eecb4a7249c5e0909917925b32d28c78f29f1409643088632049693e2199850ada724942a296d29efb3df4be8970b2bce4e82d00da2f16f65c2cd018b61274148de91b9a009e8348acc06923d345a3d02caed95d1259649e4809926a54f398c9534f11b45e3c42b86ccad2e19621e6569886ae0f32b4b8352439956621aac4d58924856936ac48c98a8b351649215a4ba8b232627cacbe11f295e065f097809e473c8c5db5a499e462ee291acf232469495692a8bb6b01b49545dc522ba4aa48d2790cf212455446679091189f1f3c845da4f879f0e3e3a89acf8722693df67be8f8ea8cf519c4965a419cde6902906d6992419677e0a399deb39318ccce456af9cce5ababa6c8552e994b46ae892d09eef3ddcc0658b1934e62c2a71d55529c55236423948caa370f94a8d52c38a5a4b0ad08c2993421691e3c797609f3b249c0488f9cac6f1e6cb1b59ddb3ba24a2cdfd9bf1249611615f98449fa73f4c494538b85864e2aabac2d52ae9691629c9468b3670de4cd9575faebe2492cdac451336948c61b59230b22f1934c8b521b828a486a871c0bf21c563fe73098feae531e5cb9459af818666bace6c71b33994cce7309332ab93055cae458ad8e2e62b2b69d6d3124950663899418b487178c4588f3eb4834e442d98600b47f3f94b245a3d8e3a20047f2920aa9530d5ca5451d9925623248ec5a01a47a68029d2c23527493d06bea8f40b40368047a05a3b8bb668e64589a378e3a2272d1ac35f344168ce2f698f2b463249c5e09099247568be7be9134a22b3cdc88a53b386f64ecacd4c92717824264cd45a2d924e2efc7b199a8ac23142c4859610a5971a643198539259568ae32386491e5968a64229580af4f5e9c0c781912fbd689e727939a9f93179c35b8fc89ff708c47fd526591825de290dc12d24355796af2945b24c96336c668928b44b200429c9842a1c70b34871548d8e4a5232bd9c3e525760f726f0cde11bb25eccc984f3b9e7624a2838ce3b21795e3e6998d37271e450c840978f204552aea55892ca31b543487b918ca9570c5ca5552bd91964af2cd5d2bb335561161a29844b40b37bcd0257bd924a013cbde5251925a3bf46f38eef24a241c2d11c2751c9a0c22d10c927124a0244126921528f13e963c78fa4a5f74bec77552e99f324ba2ccdc545333563fe733900331fd648e49682c33245687e16a8fb4b3c718cc34a99e2b13b24ac389989ca9a711dca695a1dab0a14e410f5a1b85aa553a938c5c324e140564619014b43313ccb845339924a14fc2829338b42f10cc92f57298c9e5ca2887c831221d46c642e885f236168563988299255224a2bf2c2512fc94aa64958fb91f7a232c25e92a8b2eb10fc11e834332e9684e1bd84773425526629c9498a24724a425a9122b42706aca6d5a1188f651ca9e0d3c10abd62662c986a13131683e45d88a9114d6826cf49a08b41b19f40f98926a9b70b0ca6d5a0b9252201cab65a0988f24adad03d24318e65162d02cde904ea675acfac3e50242072478699f0adef10cc86a56438e4e590ab84c92d2e125bdab12c0f3008a03ba7a5c92b06a63d2a9d5c14727554a9e87c92a72c4947e648291f8ae1349ec8655103925a440c8f2927b2e113f560a38fd4a3a311ec8e852c38d764b0a852c3171c9a42944965637ac6e1e3ccfa9698a74b054483f5169a29a11dc90f520d861e4834787988522d14b0e262881f258539f673e93a49d9b24ac3938eccb4072dcc8c899c2b40350fcbea4e29846238a2cffc421137a107acfec731331252facfdc801213d67e6825881f2e9d667e93d999e9c67046c71981ce9d7b632c75e9072ae5b5cb488c59f7b10a634acfac31712593b7e2288edeb3e7249c04498a9237d3b7e1619796a5e717b446188a6aee70b9417181c8a14f413485358a18e6242ec1e590f4ae9b17a4ba659538bda57528ebc79b2b464692922c41d10960dc4cd254bb85863ba48a694baa487490c9229515192d550e9a99542aad3200429c90a3213e55a2ae6c7150df66734ae64fe790226582b57c92b103e1bdcb5791f0ab6b232cada53cd86be024413c8de29f233e1c7c8576faede24a2a26c92b0e2a4c9acdfc04f06b25d3a8bac2d52bd54e661c6838f306d5dbe7dc976f27316776cee91749c5f55943b684b133b93b3649593a511923b348ec55018f0a5402722ce451c9a0c42ce1cb7b2fa166f672299bca35f212c46188a6a8c324b478c94a2a42b48544934f2daae24274c03552790960deca4e5845b3124ae2965c6b325953da63c982d5241566866f68def1bd210c4cd0595d99a233046628cdb32ba494ca128f6929624964c2254af9e1a52ba913c2991252499e42296a6a80f24043c488e0a12f1c4c84b521790e22854437556d925212ccab6529991921c9c44f56c7889a0dac90c5225a83e2dcc91258f391926002cd4cbcd17c547fe07e832f23fd38e6c158e38ae63561cb548a0f28d1502638e9842b30b1c74cac57eb925632248b597eab153385c711830cac3b20c44618874b3c71aac3494df78ffa46ee27d85629c5b38cc71691baad9f3c543fe872f1ee21fc2abad637058655d2a65c71d2ef155d6aba892ca9b71134a6d54398f225ca2b05c4bb2c1538ce7198e3702e154b6a968926ae331a7c2f1916eb1c3140c33856fd902e414282cc44f20b1) (ReplayFast.packedGroup 6 0x5a9c79f9505108e427485d93dd097e00dc30f818d29713c961c583871e4949e693c924319b156a6668924f2496336483c8cbf34fd54564618f7aa487490ca8a9886a37762fc4935839960a168c58151b7911a0f14445912b2bcb630caf25273977e249ca0697bf24e6516c73791b6a67b4cf4c1c5a27886608ec0909373344e5b92bfbd7f724c26ad422881b732c624ac3939499237614e439394bd0bea56a28ddc92d0bda46ea816c5ed20593d2645790aea22f445c49557f7b17e249a89ecc89125624a48b5913c9e673224495989f1e654a46044831b2949592eae499e0a4c34984b2599e925225ef27b3cf6712553a8e4958f9b10ee21b475a8ea2a72711e49c9526192561c9c42298069ecf3d9c9304fbd9f7a3e6c82597f6a76b4d4c9da53318bda61c2b25d8bf124d4abec6192aea52f4a5c9645425a84a592a741cbd7341a2f526f6cdef1bda3c7a734ce691cd6434a8b9ce711ce6434a6f3cde51bce3c7a799d76b31be69fac95dab332563cca8bcd17922e546dea91980e9d033a1c74091b6a63b55746c5931ca6374c6c4955aafac525da2d2bc54b34ad47ae279878b23d56826a569880a1e739ac73990f2ad5b3f943f6539386d64e4ad5ac5390c2224a4d5a96ad34121304d569766b41318444949ab53412249c3199aaf100e3a0c8568925018a0d5c998929f1e924c42b56da092d5a24ac493863312526ad43089aaf0e3a6604aa689270c6650e4d5698bb1cf64274b6792cf1fcd5ab649596ad3412249c3198929356a201c7418611326e3c3c94f8f4926215ab6d0489270c6624a4d5a8611355d3d267a49aad317639ec84e97479ee25d1ad57c71d355d52a6a548924b41324a4d049ab50c225ab423c880733d65b6cd5b8925209667a46fb94f6ad5b092ccf481471ef15b3e7b89758b4131844d5a892b3412641494196ceb41318444949a0935695b3ed5696ceb4136254d049ab78e3a5a1ab7fc92712065bfac24d849353d6ad6d5a892d356e18fc0d686332d5a249ad5bdab5125218cc49384510c7e06b4496903710965a9a7f3c8211fcd6ad6308860f31753f9e2b98fe6b4cb2decd325ab3924e242c99b5ab18d223cfac27d32f27113ac6758984e9eb31bec46088771d6a3d62d57d8bb1cf65a1e29c9aad297946ee39388c11eda42fcb5556cf8a725b3c3fe85690ae646ec7a48e752d0d6ab631d85f33175660614c84753301606e460981aa7270b2c2189392b5575efcc435181900a1da48c05aa98a725062c88c92d0f1264426ffcf1f2f7d49cebdf940d24e637fad53c71d34496a96c9594fab547627ca085a7f98fa69faa46c787291937fe895945aa86f0ddca1b4e07aa663bb2c31c29930c550d6226836b084954ce49280872a6646aad3fda4d34fd51eea3d94349bef39d46fb5499918254126fbc7fd0a721a6c6fb94989d073a0c74091baadf71e944818fe51f765bea772d2cf114a21b443988af1dc955be3a4874f0fdd595e1bc96569c03249404380fd06a246aa81ac1a520694cc678793309bf767a45f5509790023f9484b570dae1a37ec7008925012255baa0cc79b28315c36b868e071bfe2494048956eb543212c2f883d911355c360b9816907ca23242f88fdfa1763f7c4945a73a1760f9487a4f8b96e668047c59a72a42368045b98aed15b2509c7c59210a4c7249c5e0909924c537de07c8df6b3f367e495455e9abd241dc2d09716a8235044b8654e9a13253a2d4fd09922c13ebe3c28fae9c43249449380851c413f3eb138fce9e2701ec7895911b22224b2c9fc8c1327d6a76d0097a334e6548ca385a9b8be62272d4cc44508564802d4bda2d175650fad4ad9e92a616a4e63e9a4aa3771a6c8dd5a9188625bc2d2fd0ad34bd6a3e18489b1061d6a367758f2f238538867109536a7630b0c9d85a6b88f269aac78c59d09ea155aa0cc8012831508e74f9422b51724a40d5892b351611dcc78938b12596a2e49586f7109a232c8108927125263c4d3a892cb5130f94b72502192064082ce0c43133816a1e3c9878f0835570e45f95c2b50b4464bcd95232f85641e0c89906b50708a44c38224ae4f201cb93551787ca380a908c92515da4844d39517999a245e2869d0d312513c7e78f9516ae0f6374a8a9706b50324b4ae7997f065e474ad01cf8734062d829dfc27f08b20d7c9df5a0196e66802d3fd76b2e1a5456a8a8c929f2f08c47cb5a7d924a02446fe51bd88ee46f2a5fc92500963d5a8ded6b3237a14e4d3a892d297e1c744945a7b82a208c411551c9811e0b148e45277a4ee47a2c96c27532595d1e85597471dd569e649490ab1fa63baad3bc45132c54fa60b093e8b4eb06dca695a73af464fb47c75a71a0960d4c3fa5a6f88ee0dc41ee5a6da0262492af3cf37255946f60d29676ae6b5114b9a90429ca74a1c0b2826f1ca60e528c1c9270122460c4c691bcae1712d44944f879f0e5f44b8595e71f2169ae0628251043d386ec2491612f02426470d5a69b45e44d45768ad904763f52d33c92515da509c7c55a65a7025f42d31c8110ff21fdac52c147314957de49591992bed6986943831f064a573ad2fc04f0c256976226906eb4b767a411551bf849207d404291beb4b33e7cd0b4f55809e3d52d2bc8170f3a1faac4ec92b102e6272d2ada0d2395386e5df979aa58f24a42598801230150d649682bf286a)) (q (ReplayFast.packedGroup 6 0x358c8a159a58e4e6692cddc9272b0a4f2cabc85c128154a0e23c97ecb0cf10c4c3354d782b6057479f54a98a5a51a2af4d3cb232964668aa84c1256162e684e95cab203420c9898924a80f22c438e9944abf323c442295f9280d3e662188f993111418e83197d0aa776374b83916b2a754e0e89d95352ffe4e0abe8cd332fa1420e841910d320262e44945a419a666902841d08332026464c8095e9221a14e47a85919b23224aaaf4d0832bd24434cc0993f215a52a2af4d0832bd244341b8892532021e14493863329ae4a0c0a483e5332666ec49583f9009e24a4ce699b92fae52b4af7904b2b0a54248e1812331f63ea4a9858fbb1f6481cc8f96c4b377535c8869901337624a2941d10d12161e14c8c92831f8e24ac98d993f2e22205c37d975d1d0e5234423938d33961ea43d590f31ddd535e886892712166404a6b8633124a420c3c280b107ca6604495993f102e1bec46090ad33965d2c23a93b3066664acd0a574b92526734ba59a08a10764048869083317224a2841d10d3202420cc82892b327e1c9ca4c90ad29523d44d2b854d1e59420e492910d3202420c02798ef1252249c48594d70c661e1438e99cd33725f5c797904b101a2064ac29509295a3cfcd0785c1115e4cbcd52984eb1df420c494910d124e242cc8094d70c66249438e99cd1e5e3cfc45788a931de203440c87e3265e0944cf199bf2342457c49c8f0f1e0e47ec4328867113563be38e9901221a249ca6b99cd1e5e3cfc45488af121624943c297590a9a63bc45f825132021fec49283590162013c4938633221a66fc7a38f0f01f253ec33999212c124cba841d10d320224ac393949912526826ce69a08a5071cbc39694d72a91640688699011036151449494692506420ac80d083320a6402841d10d307a6404841998112521c74d12910ca10724b4c808431210642fc494871d028e664c85d85ed1e7d420e8418de904de648a841c925009e44347d4983b1e1e67a48415903a50e640c77650bfa17e4b3449491db2596092c492804f06be0244ba752cba596249a8edd0bf221a6aa449550bfa17e476c9528477125a0b0cb4152a5a54a249a8edc92d0586249412890bf08ee476ad20da41271e450c91690812045476e886892523b6013c85f892d20f624941af83052e9d476e49682c3217e476c496843106e211dcb7851db925a0b0c85f8477125242fc496907b221a10c48ed826b05fe528a8edd0bf125a41ec49299ad0092476aa72d22d272a53928edc92b0e4e249c319910d102e1bec18183052e9e454cd5988c123b5465e9169022b15333149fcd24f19aa4feca5a93f8a17f671c4944f1199aa39a4bc55381a7023c42c5dd24b2ed64fec99693f9a4ae55749fc57d19a6e5f4298ed24b265a4fec98e53839ab64e0c7c65261a9ca48b2b1bd4b127f15fde6ad90232707450c916531fa0464c7c91657d19a6669049c79143245a3e34840d0812f2b496ca58902b1a85496669b9a40b1bf3224495924731be5162831cce720c54d0e9a19258ad5f4d0c6a654b1a9624962d20d4b11a9952d666d8ceca49f3364927523b99b233b2915d22b247548d691a923aa47b48ac91e513b9b1644ea917cd8b245d48b66c5922c9db31fac76c87ec9ca7059c7294fbda6963ef27b3d4a51ecd6a3684e9a8ca54f397c9534dd99bb252d2739ce7334813edea888fb6a30b115c8c2560bac1624aa8c0d181125138be7178928a1e71a6487951eba3d624b2d4cc2c335313f7e1f28fdea903176ca404f139e2624b2b93d7271259399673296ae9e1311ac784563d88ca58f2908d21112494fa614e93e8b20f0fa4c8351bfa37e249a8e4c1a323913c867c78f20b2eb0f9ccba59b3829666cac8bce63322d3e3e7c38f8eb487690c96481690be25e52c95c927121664aac9cc1ab32713c961378f24abd357a438e8928abd357a441898069e233c44be852ff84de43128f8d06724995fae4948c732fd54c9e9a49326b27f64fc49555e9abd266048869ab5125224ac37d87151182205c8f85ab3924e242cd5992feabd34434d538928b09f249c319984eaedf2004bb74dff9bfe3312c80c92b221a6ad4c9f521b837e486a7d9cfb332014246848859b2bd16a461659a90ab234464b0c558f903e563c4968ffd2b224e0a784c3e3087a0d2c784510da21a46f4bfb594f877a39241db994f2c6d50e693d8398a21b249c29c869b26613d560468f54aad31accab45aad8e3a24a28c2c259230968c691a9a309ffb49f41a28ffc9d5b31cc494892b191245ac75653e3925a10c49f293e2afd731f4bf5591386c6644ab1ec3e72c7951267e09a8ea3070b0c83d590db21a460a8ddcf5512495fdebfb99e9237662fc49397bd0d6e5124d56863d2ae2443479651bba3765fdccf497bd287224b4930845111861adc2f698bb355a18f490c9571217d48ce11a892d058610c4a559384b2c720443fc87eea4f3334493c53dd83124f72a1cc929287249848dd845132c6051c0db97f72466151438e87fb2fae39ec78a8f690f221e34c5496791e5e11b423382051e7e42ec94a919726fa43ecd3094b9006e230ca8292d0a32f62548cb856b2d0d62a604498a923814f76d3090faa46750e48dd926124665ea4494871d27b948ce2a2845132c648ca73dd04b06a63c52a1cd7f7237667a4bde53dd828e1ad42f688c30b86) (ReplayFast.packedGroup 6 0x6a149ca97812fd66572a53c231088206ac0908e1d0b861c54464918b29fe43d42f88f971c66595477695df2e72395484298eb310a529a79cc1ab08823fecb16814f0296551c79c5939835664e4b3c955b33ed39e6298909cb40744d4d014fc79e525b5aa3ec67b28f9420e23d8f74b233214c42a99191e6d4c9e4958825264d3ef625e8fbcab1b177cac64dffaaba4cb491d937f1bfe3352a00d4010e3a24a2a00d401210608d40a38fc704963f0c05b80b52a8d3f1e841940106f20ddc86c90b303023f1a98fd7a51e3e495cbdf913b24f24c7a7e3d0831f8e500473c892706e2051c11a99012f5224a43fd884b1ed20704941920b0f1a53c27b4d2c90066551aa10c383070a5082a00d4010e3a24a2a00d40108f239e4c8089290ff63da4905878f337639e4a00847912521fec23b99011e06561488b8e7b24163f1c0a3823526fa119c2368401088a4b6c01b80d1019a411c84a90bb3326676c0c3818b2b9e05941cb927b285a590cb3459dba176632296dce79280211e449487fb08ee64047e3920b25b642eccb452db8f221e344948f29328966ee21992009e0739e4c80940108f224a43fd920b0f1e3da47818fc7028e39e4c80940108f224a43fd920b08ee445c233846d088a425485d99bb069e573cc6459bba106500423c8e7908ee24a43fd99bb006e411cc80846d1f8e051c96d8467088a42ccced920b212a445c85d8033125208d40a3812131b6689cc64933b265605dc0bf817d268a66ccb5a91b89e0710cc9005643a68a473a84ac7910f1a3ca4ca259bba1063f1c0a390b3046a060496459db888a6214c80847908ee092c49395c322a639e43fd920b0f221e34233846d1f8e08d40a3881f2dba676ccdd8635109217042b29337212a590c96791fd115e4cbc78191e12b9e1e9cb3492c8a22f420ca00847908ee39e4c80892b1182207c78a853f0a86561484e90b32c86454c1258927348e570c49492cf0ff65a2445791171ed218d42e091fd310a10cc90054019252420cc808e792d921e3ca0096009cf339e438e89289cf339e449457ef87060e14bf757f79e1e3d9ab57d4b11a6e44ecb5797f69cf339e483780b7016a551a837d08320de39e4202846708da4f9c7e3814725b624b41618235028e4e64a308f25070e563a837ce7920de02d405b9546a0df420c0a38ffaa7cf24ac4608fc71cf24f9c83780b5016e551a9f3c84b125a0b0c11a814708ee1014a7f937d2956664cc918eed2b1f0e2c995945d2a8d41be84181471ff539e673c906f081a1024841847908ce11b449682c31f8e08d40a3990126fa52acac793e72732396c18c946104d6504cac290d9299a572408b923333c25ec40688fd7071a4a22a09d0831cf211b42338fc7028e08d423b847920de102449682c32956563c9cc93e71cb6518493d8319108a4b3c20699012166504c8a9824b124e570c481960b0a7e150ca52892728fe456aa52d4a51e1e66ecad987a30ce64f7cb4a920aac17092c493927b06320b0c7e382353202658ca6694a51e1e56cc33d932f1fae22bc3ff838d071e5eb4944558fa1063f1c11a8147320224ac40f88c12b1e582cac290b32826454c12596feab1f051cb70958f3326677a837ce79132e24b48379083125a6a6473c8fc708024f9c8418beb240e3f1c5b0931315da3df4c068451345a5f547a08e7908f233cc23b8d632692350c4969079198208d40a399011256637c40f88c120ce582ca658d3326fa4484756924d27f6495c89d9023245a450c6ad96b12aba4cb4c1e8cd0a7cf24b41618235028e4df49cc93e725b6061c8fa92c904d60344b2590d8a7cf24b416194ab028e08d49be846708da51849f38f1904d64a5ccf0902f00665724ca55399a6fa24b416183ef07d2062ccc9939925926784c9191c5006e49f493d91071e7539e67e38e7931f602dc49682c3046a051c21899c104d647d2c7dd0831f8e63ec0a3841129a239e4201892d058608d40a3937d23ea09ac86c95c9336667840bb80d1259147d69be892d058647d2c7dd8a7125939e684181471ff547d68fa8e7932454d267e3934907f609fcc7d844d125a08d40a3937d0862486c7fe90d904d6648ac7dd08331f611e4859824b27c563ee84190b3049624b49a48235241206fc0e098fb27c7249c9a4827f07f624b422682c31f8e08d40a3990126fa5b1c4818ffd1f824f8c9f087a333764f6ca344ffd82520ecc1d55349925a0b0c7e38235028e640449593492b0a3ff49be96c72dc2664ccf05349925624b4c8090832166454c12589271182207c9a496c70c725bfa9ccd37d2732648aa10d0d9229d4eee40f852d27753f1e7e3871d12513f1e8418fc7036e50841259711320224a445894d729a211e4ab85343ad62356c8a1924d2a6a4fec69b93431a8e461aab8d5710bbe501a945d54725153f1eb888927348e66747e35571a80e1794b444fc7ae22249cc8097a91f8e55c4aa488471186572aaa4d711124e6404bd48fc72ae24554aa48f3f0d76170c46193d9097e17e430f51a79036469a7d6c81b0f0a3eb2baec6b11e0144b6bf5912cae235c44494871d208958961af80912c495c46494948312525c4423b85db280d5c46c53892cab871afc41095c2a6374f9ccf052b18ad24ac2c8fc467085e1082c36c78530d9481ed17931315d954c62b9857b20ad63ee9a99472abdf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48a27bbcbab15b2680c5d98bc91eee39bc738998d2b213dde5d59a0317662f245b98f912f866a147bb5591a25656427bbcf771c725862c16d6cd1f2a4d74be1979aa4c7249c84c8bc117562b6493196a3287b4d1c88c9a851ce244aac62cbab16e65864c628f769e435e6ccc696a2a5c73a5c9718831330a24a2971d2e31d2e24b449584771e42232ccea8925098a3994a1e9035124d50f6492881f0a5a131446585c325861aeca1e98a7305a5854953884b310a1bc49dc910a9e43684c496517ba2f638a2c24d8c7353e61249f68f20a09f3f94b5452e392523a5c49592e31192413a971c92d088224a44958121046258b41f2815125c6545ccee819f2f3a07ac843969b20a609bc492824d2b2a6a0c2358471018248848c7994f07416776493892912561c4c11883e502420544971816b2e16200474b99dd0ece636446499d5124a131435d9653277540468959118b1af216cc6b52e3925624a43898801046224b474b88b909665a74971901123024b1c42d95db1252200438992e310be12cc81288b91da6567cb4e927f2ede4e442db91cb341a662aaedc9272bb63c3474d847b20365fa47a9922123662494ac395a31fca1564a35995b1dea1a8c40e874d0e965504c9e90a69d37067c0a882311256232483f915d2b2a561c8a989251d36156426285f72569421e23d815107ca1104b1682310242067cbce965920fe0754b4d80cb04de463ccd583a105920a7c724928e9d372494262852d103e3a6a93fd27f210d3a5e74b8ecd319a06b4496892b125262b4af382c3315a06b422096bf06e267fcc428713291240d4d2e89270b8654944658ec8abcf23242f6871531da5aacd1589269d2f24b4c6681ad1d9a500ccce892b12521c544008fe3058640744928e972bce212c1bc8377294e5504c9c8926abcf24b4c6681ad1d9a6674494892b1fc6599c38a88c9024211041188e1d213a606cbcf9a730be2579a74bce971d323d72af3c26f2735500e23c97fd1e713b36c668ecd0c96249c3288653125624a4c5694032bce14e440096b32d595146a2895dc9d9b63344948ecd28324bfc493864f12565914495892d0e2a2324c5e90bb0df621147e396e70f3e4c64b284ecd88ee24b4766952b2b053b36c6681ad229308c48a455e191964082c66d8cd33d25784c66892d088234cc660892b17562b64d018bb3226a4954a1f8b7317d648dcbea98df20ce66746b18ecd12de0b0c67989291d5a1c9c7f19731203a2d8466889252c5a3e4483c924f01824cb49fd95932aba69042288d37318e44b2766c92d319a57840d59587088224ac16198792cf20de41bb98852a8258b4cc5892529e6131440f8ecd30be454c0ec8ee121e15ff606480cb2ff950664949587125a24ac3899419273e5d34ac155e1b19a561c49589292bc26334496952b2b05578638a9419273d6a7ed4f98c6ab0711041f2812133060544118962d1f2e05ac6f9918f2ce24d341cb917d1c3a5282a95c9292e9a24aa74dc9251d3654aaba6d69d119222c4ba69582a5770b0c9224ff98b86232c26286bb1ff165ee3cd951ca10f421c77558cdb19a6674c668477319a24b4cc1997b125224ac74298ad257624a4496997b319a660caf052bba0a61c4c4008539124a5ab48e48ef525764672af0c92b1d0a62b4af089251f92425aaeed97507ca44c4aee99830242110487192bb1dd266bcc9790c5010a01e4cb9823923fe65dabf4d01b130e5fa2742c441033e58b47145561a58660babb1d8ad11925d8c29892d6b2f76334496997b024208c41f281510a72249cab08e0331b21acc49588c90b86240ca148e9f0bda170c35986931d0a3d3cb06956322e165ee49698cd125624a438a88c9124e11040a883e5024208c4cbd88450b86240c9d78ed110ea380cb3683d526b20e5c40097712f2249ecab2971cb2f70f9449589292ca249eccbd88b1224965ee220836926b20f94898962d0462660c0908151125605accbd939b269a3bec03c945f1bea37c40e381ff1c2e388cbd9901b040e41d2bd9c36912561c5449399b72f660e8c1d28fdf12561c54464892726f2205c9c485b728993f7eb3195ad06156336494892d1256633497f993905865edcb5359398e2a23242209693024258b480e8925049a3f142f8993929e54bfe0cf892b12521c54464892d0882419409090ed046258b4bce8e1d25fe17b4c768fdf265209ac13796f4a5ff24ac49492ff12595bd6a79939aa5ff2114832823102421c5446484412dae5b8497f85f11f8a380c12681d903ae4314aef89251caa5bd482984c5057e3d9a8b7c8dd2be54bfe090918929fe17c4b288e0325fd69161188121033e110483f8e290be264e61359328ac8b599cc1458cd924e24ac4948715119224b422085c3319a41944228903024208c4b6b964529fe17c47cb81ab2caa387471995df10e9631e5df8bc9124e4584c638e1ab19b2eac56c9a0317662efc5e48927125624a438a8d63198245ac6448c73226a495491e943f2482491c833892d088234cc5b981ab319a249c2e18715119211042f686b30586184cc9c8479043663b444f9a45217620048b7874f02420e5cccf9928b19b2facbea8ead1e7211e47f182c319e640745b088012cce249457797cb0242488c1188f91319a3874a53884b20be4274c42995f0a6633447ae9a5d249e3a546a194fb0cfe) (ReplayFast.packedGroup 6 0x6acba1955b1fd93b0621982c32066249c76081ab2805694e83f9a5312521c7482296c89fdb5604d1558118bf6604497c5a53997e41fc9ae8cd117562b64d018bb3226a4954a1f8b7316c23e44d298fed0b862dcc56c8f910242230c83f843326ba322c6688d631a663a5c5d59a03176644d492a943f247a0d4c16a9033177e2f24c16923f340e6a8c833924f1d822facb6481ab0462662cd0d884b06f20ddcc0a93671c3a5b2caaa8f7b1e863fec71492f90be24dbc706915321766a3c9a0955126ee3954a61867f218244aca3891f7265a5e6c28092532d462bbca068f45198a628c934926b20c53fb6494871d290d694e65f8d430866322c6b18ad9226a2eac92a923d124e694c22881a5206648fcd038fed2d820b64833884b06f233cca5a8929281a5a9c5f596a124c5521e46181ab2472212cc769aa1300e56042f48ffb2dbf561ca5e4ec188660b5481988c30bda1acc0d592392ab66054c768ec131a5498e57692629da32c1458195230b3a603ab3ed67d331541fe83f85db2dae24a283fd07f12521c741188121108a5b5cd3990f50be2380cb2a507fa0fe08c409088451186170c48188751da21104494871d2dae69cc2f88e0303564b0670e8e332bbd3b46461884520fe170c48188751da23a5ccf392c10462048449687fd0f1e55fc0d589290e3a5b5cd3985e90be2089caca822102d663248a989252b0e5b7ca43970b2e52646ccf7959b2e4a18542b984b91d763bbab3ed67d03b653ccc2f59efacfa67ba83fd2c1124e067c74b8231024221144619a2920fe1104b1690ed2b3224a4b6b871d34e617a42f89a451fca089c701948703b25e6283fd2c1124e08c449689292dae1c742f485f120fe5ee419b96df01925deab9fc44108b25e740ee9662a58317b4b6b89289fbb17b445488bd1d1d53962f696d712513d967b2964e9e432eac89090771c4e3c82a5acd33125a32fcd518cc5249e33549fd94b52aba5f44b58953524b63384671937f22761f6ca728f8cb18f2eacd018bb316e62d847c898c6a6a308c4090845906a611049d390ed2c5a5e649a894f31fb9503ea079706b06b067cc1a535d91921c9c9ae843330725b240d592c1098a5cfc26296c9109606ac21988c9318a69dcd0d89272d96541c2e186bb0dee50bab9fd73f124e4b0c2e186bb2b6a3fe430a85f1024208c47fd93671c3a383c8b895471be64b22960d35d30725b241bc8377109610cc74b89252a8206acc238e29124e0b6c96084210eaa5b2ab9fd03320da5444b9f892ca9c724941269033297e3e7ac1cc43329da60e2c62ce9708660b54819892730720314b6481ab1096686cb658755258306ac7fd92c125f160e639385ed035649129aec8452cb950f65d58aef177e2dcc56c8b611f224fb44929a0317662f244939619287a4d74c1c98c4a58317c49604e9792563a5ca71847908ee1c9cbd59237298a63cc2f485ef1e523dc48f954c5a98a24aca7184791d2e11dc39397ab03565ce4d0b8793283653ba91bc7852a3953be393909d29de4d54494573999a253142198d3312565ce4a7184791d2e1ff423b87271ffe2bbc49297ab1ac633cc233846d15b244d45d5925534062fac91b943f2faa637c0d58c8917662dcc6a1969d16c208c491181211f2257f4c4f953b1e665f2c70e8bbf18fe324cc45988724f2493c929955d2d62690492d8d372276408c91691431ab6354c6aa9113272a5e9471d888d30ea66347139493227a5e0a799cbab34062ecc5f58b7316c23e44afe81ab0866488c118892512562324228960703d63ccc2288121046210cc67097a72e665f7cb8683e905f66324d5092009e673ccc65f82c32d56449cac99aa101825f9a799cd3319a2322489a8bab24aa680ca1f97d5313e48dcc6f892b2a763ccc92793fb265a5574d208d372a6a3354bf58cc4ad3b1c9c464969d31713dde3c287fd2d2e1fc44929585308d538ea718f7712565314b9c96c90e4e08c446581ab354256527bbc5c31256232c4929507098a1aec732942f8a0a56daa71c92b2e725314b64837906ee10cc0d58e97124e40cc3c982db0ffa1c9ca718e28a87b2eac5b08b7315b23e44a1e9a0317662f24b0c942f1eed4fb6bcd93ed28795cb65d58ad934062ecc5e4913524aa50fcb668f951c725cb2c1ac231306957864928aed284e5cb2b9cc5ed12563a5ca629739333a578429c94330ffa1c9c7ae97ab0f1a212495e55e185aa11e421981ab0e4e4912b9cd4c5124e24acb9c8451034a10cca7699feae7350cca76884b2ded57f65778e1b30922c1458195230b3a5f0aa62c845298a57f42f6892b2e725314afe8e971256466cb0f95e0ae7356d449255e18c961acc2f695e12e7240547a1845122e95316a6295fd0bda24ac42299a4a98b57f474b892b124e5acc8cd544f90a62264a2794c5202d57f64958e972bfa4b8c23c997aabfb24ac9718e972a0657f4492597b8e4e1ff43c7997b2ad557f67b681ab0be257f2971c47712564b8ca818e96a5c708c40a889250356565271cd8391c713a5e4958e9725c6418446485ed30014186830892d25c63a5c23b81ab086e24ac49498ad05865f8ccff9889109662144659035124e200438986b30b8649c471786f72a4a632aa1ecad9287a5e6a80bd01725ad60b6b66942f305939c6b0c935d318941869718e97125641844945229b31a)) (q (ReplayFast.packedGroup 6 0x2eac4968cc120f2419c639924b18fa69fc9fd932d2aba6904b588d3724b654d489d8cd520463314916913f2286356c6a991132f4a4e54c3a8e2724516946461871d100260fcc2185370a66596e84e97d89be3176ca0350aba1564b64b6b85e90bde37c423c9a3c9be34b6485596d70bd237c449685ef04622114b5385f1124a596c493964f1e862114b5396d70bde17c42f485db0462596c49381ab024210ccb2f8417081a1054d2896d52aee412c7cb8e3328c60e72855c47725b155deabb8fbb1dd642acba94df19d2e11046f888452dae5a9c2ed85ef0be217a48279a3d258243b4bce965903b25b548508f972f314b06b6b85db046204842f485f11186211422089272112170c481968110ea69cc0d592c0a09f37c4b6b85db04622114b5385e90be217bc46189252cb6249c2e1890310ea08c4090884508825b540d592c19f2e4b02b2dd65b209e5f9a6f8c44125b23a5c23d898710020f6c1e7871d2906230c1ea83c92b060484b1682312e8a0e5c0b594432952482c1379635273637c4cb991ad215145de72f8e5d0a6e45daba2c231024211041cb826f273667b403c945f040e071c70b9536a5b34b64cce9745290624a2ba2da8925b140868108eeaad1f06acb5f5965924a01140829964b3db0484cf65a8986e26a24b478e4f07ca048421981ab02a208c4cf650218df24082bc4c62d2f114b6696c97e112525d1496c95fd20fe40cc79c90332e8a4b64c334f39924a510c35d88c3307e06aca018f392b0e200440d986b276e1e747db8f292a95619e0d584331e7258b411880c12b2a619c16794f2a06757f483f890b0b865d1496c892d2066249435d850b2d2e14b48d497211f5a662cb499a0d23ed40ce83f974525b257f4cc581ab046256540a7814b2bfe242c2e188c3086648e47cf9769109640ccc6796e722a61f24bdd954a9f5b3eb48775745a5b241fc4949745354e06ac973884b2d4d5d1683f89292bfa24b440386b30bda10cc46185c312165d1496c97e0ae8b06ac38e85391d1e1e14c7695011e1608c485d88af26e620349b398db2e8a3c34c2590e10fa247b2afec92725b20694219906d124e57f449292d9034a41fc49696c12d2d57f696c8927034a10ccafe906d125957f683f8e9725b2249c0d284332bfa5a5c819923905b20de4aa094e2abfb4b6449381a52d814b6696c836b035657f4a6d892cabfb24a438e880120fe1e6c96c836b2bfa06acb088905282e587c96c5417af726944af99aa721ea42ec090823126ce4be4be498db2caa3c348a982ef282e612c77c92eb2206235c3dd8eb2a46367347e35411aed650446f68de72e4645827f5c103126d53f68a99a5ea5b35844afe907f307e230c96c907f2bfa5844c1f9a29201a06ac2198845120a230c2e18875024208c4cc596d51c3a0724a7e97f31e1a0e747f5837906ee3ca4aa0923133614b6649292d921124034abacf292b3948c68a986b30449584683f9611246255d4b08923105b25f12abac925103655d2be2d23106d6067c11897c5233a4d9c70894f2ac2341fcafe8905108a230cd148f7b2c2257f483f8845345260fc806890523215846492881b0a5a1aecb0891a7276e5bbc77751918b86230ccc581f3232217b435998e12a955846c1f900d2c21578656c95e0abfb249c83f95fd06d6069491882d92d4257f449381a5086641fc4949a1f354d5a86be296a1124a428449455fd924e41fcafe819f08661e6cbbd8901108a55f4228819f11866164048824d1eee44ccd4f557d924a4284494577b925a527c161962d12520ddcbbd871d2afa3a128c8d859308e5cc44945a9f8f8a21b2b6ad0bb2da957f642296a7125141fe5d58ad934062ecc5b9907f2bfa6a7c2ed892911621c74461889eabfb10cc46195fd2322176c84c85c32e862fac0d596c91c36212c1bc837734ce228caa09810a1332eac56c9a031766249c5e09099034a2f2491c916110962facb538928ae8714e435997432b8a5c643979a2aabfb2eac56c9a0317662dcc5b081ab1f2248e4425837906ee57f4b538928abfb2fac11898c72bfa5a94a138aed3091699e56c9a66b53f6a7c83f935d1d2e2eac56c9a0317662dcc5b08f912c32694c496892929ca09fcb9f93bf26a269b2a72d8c729ca2faab0cc27f124e2f0484c8459179258648b0979b27da2fac6fd8b851c4e3e4c57685390462067c1af93bf23ae3e74048824d233e54b449690c5300a43940a799fd1ca242947a68f2b12516a7ed4f948312516a7e461884520fe3a5c5d58ad934062ecc5b98b6102423e44d29892d08826a7ca7285c3120608c45f58875318e386cbce819f21da65cc5c28e2703b6577c0b18226b53f11045d58927178242645e49619353e5e6c9f68beb1bf6389c7c98aed046258b40cf8e1f06be524479a9834b4a72b64422907f1d2e2eacd018bb30f1e55fcd2994e533ce2facc63998b2cfa07746f15a53908a249c5e09099179245845f596a7125141fe83f88c334a6176cb64884b114622c44945a5397562b64d018bb320fe10ccbf09a53125a0b0c8198bbf1792249c83c8cc11a864d746458cd11ac634cc74b913524aa50fc91e8b7316c23b047c8892918e633ccc16924118fa681cd518c9320ce493c996931d27f655746a98d552fa20f14446978daa6a630cbc65a53a0fe694c76089290e3a521aba1c5390d3e) (ReplayFast.packedGroup 6 0x67a495b8231028e249cabc9528ae2f4a2c49492312f7a5c5c992585d8a5a6172992c81b295145564229155264a58cc39096810bfa40348e157bda516428449452b7b3d24adab8bc14703563fec06480cb2ed13f4e494871b1fa5530684894c12e2d4a2e91889252e6e06ac495923125165ef45df8bab15de427c87b975516c23df45d98bc9191631ccb66968515b244d492a943f24c248fcd038121124a0d7c219918d29226374a078ded1bce45cc78f97231dfa5642a48d231213e10cc492892b29220d7c090928b231a3dfcbde90f72eaa2d846458c732d9a5a144948cd104a26a541188147244608ac71e846708da3faca1e85390e3a5714a448d6319e610cc6a18d332fea5464c5d97ab0f1a3cbcca290bb26e65b9472799ec9eff427c87b9a892eab24a4cce99c6b293048421999491926350c69997bf24f25574b589a4124b634dc89d917920465d5491691431ab6444cbd2981d1df23dfaca4cf1f2a3207dcca44f7f9efe3c82b1ad7a531754a2ecf490f7a92224944959231046242d487b93cd251543de5df909f035608c49b38f0d2462249485a95871256013c219812129220d7c12890f733aa358cb1a8cf3028e2fac6688d43191634cc56c9135175649844948c730e3a5aa47c2940716c25b348089a072d0a31f4a078c932b524fecc7b97ab0f1a3e54c188f2932893e560c48185263d501e4009407096617dc2ac563588f258d2c5dc92d198241e4c5d56cd97562bbc7be8bb3177e2f244938ad9226a4954a1f89252d9a3e5471c91189fd7354c6aa91132f4a0f040808feaa0232eac5778f7d17662f244928ad920224584bc08eff2e4660ac88c528b81824a2ac7bc92d198241e48a05635924a09440d58f552ed254360608159208552464959491213e10cc9189937035611e4a8651ab84623f52a86c30506021082a48d491354e24a2945c0bd25165502808cf7d17662b645e491612f023a0c8085491924a48c449482312e6242d284fc92512560d7c918909f12562494cf494912c5d546e400871d2a36428ccfd8f2ea1ef43dca8691aaa13f48c41188925216a24a440089251256561c06280bd0182211438e95f12146427cb54892d29e21104494880102420f948c796352b060e5c72f927b31ed5d1640090a30e3a67ec9924f55924a094405e8f54a46348c449455e1924a0934b5591272a8e399e06094bea4c3495491e58e79a8634ccd51932d2aba5ac492d8433228244ec77d902331ce4982a1ec84b137a5a9a96cc5392fad639e9ca90771c3a08fcc7350ab847e1a7c0b85231a46242ac96c943d1cc710cc0d584790e3a14b4a87925e9d2f11049d38e96a87b4b64a1e923108f2510cd1e8e631cce3f1a918d231035642acaf0814f0296696274bd62d29e55786af0943d25b248c423c871d035608c409090ab2d8e685c49695112f56506c84e90f534e63e5cb2a5231a5b211e4a1e95e124624b648558e972e8a1c743c795f334e643d4bdc8801124a0d7c13f8231024210cc0d5846d08ce105c206841533164d9cbe4965526e60c4478691031f2e01141d6911d041638f47a357459d2e2494a1e923106be42ac13f92d9125a5f2638e82310356105c206936706220ba4be4916f2da948c696c8479287a578485597310e3a1e6ccfd95f32daa48c496c8e97125a1104b16965104d653cc20a9744abc337c4a1ec47725b142ae96c8e971a8642ac21981ab08f211dc400871d118637c4118943d2886404ca54920b0a5a3ffca87881b2cb624b4af096072dee5edc76f9aa12daa3e5aaf0cad9226a2eac92a9a03287e48f4639924119162dcc5b08f911766249c5df95e1179260b4d0355e197562b6489a9255340650fc5b98b611f222ecc5df8bc9124e60b496c8479103633442969427035608c49b38f0d024210cc70e998b08ee358c6798d33125a330483c906718e6492c9fd95e117562b6489a9255340650fc5b98b611f222ecc5df8bc9124e60b4b4286bb0b8604844618d330afa15b499086150abe17c42f6970b17d605ccc638e37033631f4649931eabc32bb4af08e71228150f696c847708f237c4118871d08ce11b474b8925287a0934bf393cd06be02447c1892d2dbe14dcac095c52f6d50f65778925215606ac96c847708f237c411893671e1a04842198e1d11861c744008d6319e6119c2368d4315b244d45d59255340650fc91e8b73124e2efca1e972d247e5624d288cd124525eacbb9884b108e42747948537095a4f5c7ed93290abe42b485d937322fa393c9cd8eed042e082cc545773924e2bbc4928bbf2e5a4b64855847708f237c4a1e8ad9226a2eac92a9a03287e48f491f9589035608c474b9a5106be2dcc6a1846d08ce33cc6b18cd124521c74bd59773197e419c09084331c3a230c699918b2d4e5b54bec85f117d63e5c94e97cb2f4a322ca06565b91861c74bd5878d2cb545066999aa318fa4cb4649955d34825ac469b925b2a6a44ec66a9023198a48b4bdf91431bce4502b6fc71d2f5642748c596a70be217a4b6f8fc29f07114421982310356581ccc581eb2c5a53cc76f8f8307d23e5abf3c71d10026a9cb9898432fce14dc29985f12aef42748c558a9820a3dcaa06d40d354662a2bb9d3670242230c38e84332ee60bbc17693290bde3ca484e95bd26d6102cbcf522995de24940d58121086608c470e8b611a66))) (q (q (ReplayFast.packedGroup 6 0x1a342ae973d253e0414b0656cd9912491c83398bb2d0a5b3486a80912326551a8eed8db23b942d680481ab04624d9c7868433024238749188147124a0944577892910025ef43898cf31a8645ac6398d3315b244d45d5926117d6675485a985f1f0a358cac39731017a0304233846d118251aca8f940719a2551c5b096f72fea2efcb66901128b231f4d2697072b524fecca48c890ea2444493d979f2dca21249d4970b095a3d2ca5e81892c695faebf59424a013249449497bd246240248cd878f03564882804c1ab2011488691091aaa01324a440097bd125a4024b7096d1108a5972b68c2312da23c3422081211c3a488c49488012f7a24949188251028e58b438995830242110486f8f0d1252200425999552356561c06095410ab2463cca685ff330d560e7cb98c9252a560c776818b1faa69ec137853920a211c42358397072a656ccf8918f1cb25c049e9905caf7b5ef491889291eaa4e9c21981ab2fc2587c92f879325b25aa473191ab12494e9e9d3961f2f794e9e4948f55274e3d543c7892924625804bdc8925046242d29d3c78f25b13d56bde8f552d8e24b27aad7bd125a24ac7aa93a73342110491894572aaa3a5cb1693b49eab24a4918892b3342011cbde83fb1eaa09fc80991b9057a381470590db258f24a438e88b1258d3d56492892b12521c741af99fb334248c4bde94571002011c1fd827f1eaa46e4afb8e0920ba561c8518fc6a1b704847a5c231028e05cacd0c92d2f7a5b1ccd097bd2462515c496892b274e1104b168ee912560fec026829b1e956686cd08929125a1104bde852d1002436c6f580790e3a51a4c929597024208c4c2d50db92565ef491899a11252428413f88010a5a515c496844107f6436c38e9469202664940908231028e58b4c9790dd12521c7440095592e8a49ecc8150dda1ba3ba402693fd237237d4ce8817307d606149438e19056a5b6286ec26b21b9640e4259824b34348c4bde892b124a013c49683fb04a206ac2208121334208c40a38e1d32055436a2b82512a1a4ba2bded7bd08f2543ccf6892925166674c73c52d2fae510cb2d550faf7a11e4945852d33da24a438e950f31ce24ac496845129526544bdb81a5206a10cc918967f21e9639ebde8479035648c494597bd33da24b44949325202614b438e950f177e33cc66898e712565d5487594a9124e1ad42968801246208c40a3998b251a4d9c85d8f0d3562651497686871fa23a34b85856725924a7c0c4960ca1d70f6c4cb823121d5639e090892d20f24a2c296892910023304cf68c731a86322c6998ad9226a2eac930925517d608c4cce81ab1f0a4d9c6b18f0d25da501c5b08f87176650fc5e497d5340e5a14833924b27f6639c8b08e83331a434c83b98bab3db5ef4494928b33da11e4a6059ed925267b493394d508f65ef28b2c92d057e1104cb391651dd9535694599ed0a5624b4bde89291256535440088452082404ca54871d2a366494946c8010a5604842209231042a08c40a399d13192488c70e96d12e164a349438f0d04ea65447e897492d32621434186851dc167b691897bd125267b423d98a525164b0449659ed925a48c40a389292516200429690a30e3a67eccf6824b1f8a4d344229484a69b560c7e359eda51624a4400871d241652a449692312f7a24ac49392c112521c7440081470462048422083f907aa0f241ed90df072e49ec137955902d667b4b85934d236a3bc4026888f235a5bea9fbc4b30a5a200485184412da267d478693f71fee17dc2fe991725626762bdec1ab2f795636458958d34715ef649497bd31b259dc91c884b2d4d6366bde892931b2499aba4ce1d1c66380cba499f0b1b348c494597bd125224acc6c998129816366918892b125a63641a982991ca648c495192b7124d394e11890eab1b348c44948801125a404c820844102920f94090892b33d208c4c6c99d134f638740be8e53325a4a1a875c44102920f94090892b1c3a43aca8b928902e23bb472982751fb1410638e852b214652a4820856b0ad24accad857bd925248c411892092f7a507cb3b923926ce0ddc1bc8e0f2aaa3ba4b548ef12cb5507e9458929246208c490495872f7a4d9c09084331c3a530406580c92a8e051c495941f124e618cb9488450e3a3f4c7af80811ede43d485d99d11f2e44a27e9c231024210cc9b382ef11865e7ab94d729125212cc4588fd322aa3c349b357bd991631cc5f58ad9226a2eac92a92312516509c0a382312b2a2bb49c0943f2faa5a149308f85340e507c5df8bb31792249c90481212f7a33444948d43125a330422090792c5a419ca088df3046224b449592312516507c493920912524b0411896d11e1a1104b1695872462051c494880133ea560c2598ff70bee17f4c8b8ec50196618a762c929116212cca548ec527ee4ac26f9d67724725ff4bb48d63109637cc98e96d533a1530629695f0a63b34cc67994a91002570c98e8811298147261618451250a55548e49446ae8b14b4ba254c18a5a354c6aa94c1111622348779970af7b4a2c494985d12564a2c49497bd264a5c5c49693572d860de416581210a5610cc91899e9256e662c11881472c5a200449393672af261a49a9850b1e1a01348e393a325da3fdcb068685253d4d5e91889292e2e24acbde928b264a660449696c310964d5c390871b0a56) (ReplayFast.packedGroup 6 0x22ac41c936f204e249c7fd833b066e1c744008df9086e109cc428ffb2b0e08c4b2f8925216a67d42c790f9118663aca678f430b8a4a3cb9751afa35e5f848d793f71ac624a438e880119e642d44558ad9226a2eac9308c7317d63e1411892551a86430c418936f2b2a3fec4928aed2b0e509c9c0916d2faa5164c53892d197e54fcc3692f120ce2d84668968d309231f4d3f9a4d2e923a0cd4296a3311649e46628cd527065e4cb6483891f2d5d261188929216a22ac418936f2b2a24947fd9587235e10ccba496c8b14f42d4c53887f235e40c416192c5310a249c2dd961cb14f08c449490b5115620c49b79595124a3fecac38437235e5d24c535381924a509c5768ad917664e04908574992521c7440090b502424d9c1c48f0d2e9267c4ab690eea35f4fdc494871d1bf242d29fbd6772cda561c8ae915333aa24940a889290e3a200485a88ab046257c490590a333f624b446f88db27ee409c79491aea7ef4fdc770998aa7ef57c44968927086e2004090936707ca4fdc7869748a5db24a485a8ef925da4bbc8398f0d24f6519ad42ce6f350a4d1c9128bbeb0932d847c78bab3091549ec429526a70755749268f1724ae4e0abfcd0ef110e5fe487759099bce6424a8c50b5a16a5bf4bde89291cc65f82bded6fd12525ef4a81999b24625ef449496fd2a0665d47f1964920a64afc85d92b6a57f4afc49452b7828e4adab24d7bd1252540ccba87152c92212c9565649a46224a4bde96fd20a642d4a818147046224b4cba8fe302421104b2490bb26e64a5470183b122ca0d0c793564992525ef4b7e950332ea4afe95f87152c92425cc999a9ab2eb540c91889292f7a5bf482990b5024224b4220836907ea05241f2997526b26664898944f2e0a3c9c8c29977069a65f2793c121125a3c9c22089270d6a192c118939b02e201e40e38e1703fe388c8fc82bf35020d5490751f9a3f2249aa27c6b7289e5202a81d7bd2dfa540c85a923128ae24a4bde96fd20a624b4220962d314a406c15f957b1252406cc8c557bac920ce4198957b32ce3ba4a508ef1217668fc2f49114b14b48c449497bd2dfa414cc52892d216a420cb70991912515b8640090530e2a249c0a3823102421104a2b89032dc25944ce894a104d6667c77d8e1d00f255547dc81ad038e4a4c77059198e2a200440f852d0fee5924c8c958ca107051ca2b9083053e4a02b7ed0b52dfa0dac21993ad2f7a1134a7681ab083d5bf6bde93ad2dfa24948cd973724615bf691897bd216a24949d696fd35525014832892d057e0d5c8e689290e2a528485d902ca943051c11892951f2e5284b285405adfa4eb4bde89290e2a5224cfd87a328096aa69d6892935525ef2832d06512515bf6cce8477246242d4b7e8925275a5ef48cd81491eea0a7c15097e4adfb42d41b4892d2dfa0b0cbf156fd925a110485a923106d24eb449289292f7a04840a483e533324d64b7e945132ea249c1ab99132ec665f61d6892d08825c14cbe8f1932ee51ec8b29205239d5bf61f2913102920484b7e90510e26200429c904b321a58c48e6864b250e42acab4591387ea11bc2299912aec7192c3599762a75b249485a923128ae4eb4918892523a211e49d551d1a3a25ef4cbd900aa75b06ac8d580c134b1474623b9231124a24a480591d12f724eb2805c92d216a5b1c4968441216a48c4a2b892512525ef4805950d125a1104918892504a242d4a2b89292f7a0da40ad847108d61c4c89383db079255ecb1395411dd25bcc02494c71f823f3c7b98e151c0201e407d95ad23aa4c5493d93732245402e80588c1108a53fc0908147046258b4b288f97252a09bc1358eed2a823ba403c945f038e385caa2550d925a249485a92312a1a24b4918892504a242d4a2b97bd028e5b8482197032ca154361b5950ca16b24a4bde9231216a43b4b47997f3072482495f871529325d9a904c479035608c490480c901965da2c1cd0b508f25ef4cbf983932fe42d449681ab280565febde90ed2a065ef449490ed2d1e1c54cbf92bf2932425acbfc1ab216a11e4496923132fe527c1bb91c8b2ff24b40d590b508f248c4876997f08825a3c42289292f7a249c481988d0462051cb1691530442561c06591a32a8e59740d588450e2a23047ad8f59264e1714a1b972ead1f667487697bd2a065a3a940c2a125025702b47d99d2f7a5a3c49497653511660e668932cad1f24b485a968f246243b4cbf815b12525ef480d892d216a2114c5299830462249cb9a890322a606ac220962d0462660c09091491c3a561c06591a32ce266acbf9917eac931e94b24597fa16a5cdc91850ed924a42d4b9b9230aefb0fa41cb839d1c9e0ee477652b7925a4adcbbe90ed1f2e6324239997f22c95f9606297e4a16b24a4bde871310023ffc49488012f7a1c4c0d5823126ce3c3485a853929123fbcd44949911824024bd5878d1ee263a4c3f93331cea42ecab791dca01348c40908231028e402421981ab1c3a42d4cf4892926ce3c347f7892504a23de4233846d2f7a14e4a35904b287e2494bd28feb2bb24172a1fcc7315b244d45d5926124aa2d847c3943f24826a246b18713344a3344a8f9489331633cc6a1916b1a6624b4660962d2d9a230429c99e90356249412884331252200438987510eae57848dd962322224ccc4938f0f24f63afca9293290d0e)) (q (ReplayFast.packedGroup 6 0x44d45b08f87301a48f47c2892d2d8e350c1618451252234cc494871d100233cc83c8cd11982509c80994a91ffe654464594711f8a2bb47c7916d2faa5164833924b27f645049378b730462632487493dcb47724947e2c24d2a823f1294fd17b12524d0c38e880119e66224668945517d6358c660892d235e31cc56c9135124e2efc7b1922b1f0a4a7ccfd863922de68ecb6a965d16c23e1cc069a9723165604cf394f12faa230c2e189030bd2428c3d193d528b268f4ac39a7120ce24945779897124e0b0c226836b2cc659947879978b12f350cc4b8b731f2258bcbd194eb34fe5e3ab17cb8726e21814c6558978c1a625cb1759799df265e28b7c71d22dd4a7ea2a8beb18e646bc4938f6315b244d45df922b1f0a45ec699934319e662246688d63198224b449496c71a864a7c4928aef34966224a2a8beb19a24d0c8bd892d2d8e350c94f892506be2bbc63991af124e3d8c56c9135177e48ac7c284311a6633cc83c82c31ac63304494884b2ab66a64233846d1be22d847c3980d352e5f54a2c906724964fecc1594eb18fa69fcd26932d2aba5ac492d913b2e36408c89f922d16e6450c02782511e8e24a49a1958728d251548bd892d31125b1c21882c32ab60804b5482171a6633cc83c8cd119822fac63991af124e3d8c56c9135177e48ac7c28df116c23e1cc069a972faa5164833924b27f6350c461871d1002358c63e9a7f265a5574d2096b11a6e496cb30913b204648b48a18d5b1aa635541e2888d31865efc64981211916599c3a893ff2222183493d93289e8f356c7a38e151fd5692ea428b611f0e6034d4b97d528b2419cd258ad9125a5b1c494948516c23e1cb6a918b124e170c4618d4308621c7467982c31ac65aa406080bd2b26551cc428f7b10ea3b24c0194f12dd63a5489f99b50c1a2dcad25da4b23562492d25cb731f2244fc9a3971b349631f4a758f8f2f0a6a72b8dce271f264dc49a398c3224262eac15caef124a3e3ca91982b303a0484bbe529f98e646bc4938f6315b244d45df922b1f0a34cc494871d100233cc49690791ac63304a139443295214b47ff920b2b861aec40893c319164ffc8c596d521ea4b3ca4285f1115e2d849978f87301a6a5cbea945920ce492c9fd8de529d63e3c57681210ada4a7c32a971aa7ff212c84e90371d2a66d28bdc929106266129a1c92d0586515423c943726861144942955522f54d0ea2a8479125a4d0c218988905864e2caad8929118646242f88353235e249c70985c3302a3dec436887528163d0c78793ff351e0c6c93695b9081e3be47f9871d34e549b623c892d2ffa3fea9a1c9290e3a65664189958af1f34cc496907924964fec996955d2d62496c6398c7d177e249c660892915b2322c6499273198a598466a978f268649b46a98d55236e49a294fc57f0af24a7a89fcd33125a41e46608c7315b244d4c06923d1f0a6a5cbea945920ce492c9fd8bbf124e24a47c897a329d631f4d3f9a4d265a5574d208d372cc244fca2d8b051606548c768859d272a62ea6f2cd3334fe45049968de52aba4484b1b5889b11224a4400871d308614cc29b9a6b1e6e4c94492835f2e6224b482c843128aa46bcbf3824d308e105420690f52daa38844949a6b31121c74bf38801308614cc29b8f3720b25b54b989325124a5154c23840d082a09341af892d086242dcceb4e21b4a22404b6b88c31f8e38842f898ff0df208a493d873b10ee21b411f98251fe616e4a47804531e23d1acebc92504fe0244d3e99d6afcf6224494871d34d61e6ca6f8819101a2004c2185330a6e3cdc8d79453124e18e448290f511524cbc3e394fab4d769acc448929264a5f9c4925a6b924e6224494892d2d8e6942c44c92d20b210c4a2a91af125211e4c44945334d64e4c48088452dae230c2f885e90bde401c801892520725cac7949681317a3bdcc7f86f927aa69cc93d873b0e661ce4a4e886d2cae3ad4bfc860b0c0655548f1909b1fed69aea2a9a6b3112249c8d7863908f224b416584311c265f647da90149fef3bbc27a8ff6afb3515423c892734d6384cc448905235e18e449682cb13de17bcbec9855307e3deca1493232621615649684311f695f6649394f51e6d69aea2a814734d6249449490a1311311e449689292d86212c8c59a77125a0b2ca2a847908626224b3c98852d86212cbfe91af1252249c2f889ef307a170cc1f821f2fb2615449250599252416441c9984a0b3416449488312315416649488ab28aa24b48d785ef20b25bb4ca950598bde24a445591af124e1c74a7a953cb2a7200438e995330855bb62f489ef0be20b2c23c9841124a5bb423c90590e3a3c72b76c8312ef25bb438d9681221213bc28390ef33a65812877c92521de3a3481f823f0d421a9c4138813288a41348a9966f0c165c7aa2ac92d235e24a493385ed0d365a9c4258849108e5aaca2a9871124d46be49490b5235e20c423b9984b2a714cca9e56afa49a54d49fd96aeae4f24b43c79726a35f46bc4949953216964ee31085b50bae64ea8d7d1af125242d4455883126dd46be8d78ffb01960324bb490b5107246bc49488ab04624344b2f9a1329b668dc2f897daacbf46bc49490b50e3a597cc558f1cacbf46bc85a8929046222ac41c936f2cbe24947fd95870e3a0cdc400843725da37e2868c92921a23c349b34df9a16a) (ReplayFast.packedGroup 6 0x2492abfd8892bda1e3ccac892908a255fca608929235e6224cac95ed08a223c43c7880709f6610449299cf33120f940a893b105325c22cc4d5ed08f246bcc44892932b21e3cabf9841124a211416a84510a5a662438e975934c64b3c410954d286e4a14aaa98f521360b9c9b5935eaa9b11e4403878f30822494422954d2c9a1b6c84d9899209219147e354c1abe25304bdc8533124a611c048841708ee0c1ccc88fc6ae135c24d37509ba8865b5c2f885e921364beaaf6d959311224a4af6985d0f0a5a5c23b871d2f56506cb5b5697ad2e2494b989846b0bb57b4cac892931126104c2e8924abdb656422889293112201c8d7871d2bda5d0423b990b1186639c492824d279a02441af8dfd2b0e085c10095412b8a5b8cb6f8e47095a17bc9e08f1b32ca42b47034dfd92526564492835f01224f3412696ab0e3a5d0423b98892f5611448d784fb1bfa52fcb7b9511080e0b6c7cf941b29e63bd4b748e25213a5b8c775979f2b7a424cd118f432fe1642ebd584511096104cc7394f1124a642cade574188a259e416d82d92b8a53ccba055edb4ee6566c4499590f1e46bc47895ed124d6566cac84772ced656649391af317e24a438e99593112201c8d78c7315b244d45f5952308f233ccbd59a0325be3c543f6984316c21e347c3980d352e5f5479498d516e63e447c589293112680c403952308f21c743f68793342d3e2e6a188c32cb6639cc7684ad2cce4bdc57793c119163e2cb4294eb18fa324cc8e8d3315b244d47c3980d352e5f545df89271ec648ac6398f8528b2322cb42940f2b524fec2e18cd1125255346b18de5197e41e481b932d310a5574b58925b2276408c91691431ab641dc84886771d3a3b9c8fb4de59a662b6489a8f87301a6a5cbea8c732b524fec6458c7d19265a1466889291bca4fe46708ce30fae49cac6ad8891252201ca9184790e3a680c3f6878d2f563ca45df8ad9226a46bc4938f63245631cc5f58f8525be2d847c3980d352e5f54a2c98430f263c548258cf308da119c6b19959028e6354c448929100e548c23c871d34061fb43c99a16b1ab350c461965b31ce3cfcc7698d5095a599ccc7892521764f0464590ad0c22094494a95332d0a3c7cc6e97bf29d610ccbfa982aaf7f3c7cb428d3318fa56a464993fb2f7e4c7c92193f92d7632fc78799b5206d680ec4489290e3a548c23c97ab0a6e5adc8d7988912521c74a9184792f5614dc2968aef124a33cc2368467177e2b6489a89271ec648ac6398beb1f0a358ccac8d33100e13ec1af9a030a5a2494ac391aab4072dccd01980d352e5f54a2c92c716c23e447c594eb18fa6934b8395a927f64274b2d95772daa53c42f886db253a4f54ade981f19163d0c64991791a6631cc89a922b1f0a516463e9a4d2e0e3344494836b20561134b6390b7197e424cd3f97c71e3e5efc93c8cc52aba3354b5797a7319145e66a19273248649e49fc955d197e6904b5882c31a6e496c8bc913b204648b48a18d5b1aa6355488983c50786223472b981d2bc9647692197bf22e649cab5bd9cd1e5255daaf2d6eb2bc949ce56c92732f7e37b4b7553f999a234cc93c8cc52aba33549fc9a411aa6355444683c52d6d4b1e494871d100e13ec35284b3258e64744589a0b0bb63a2c76d8edd34f23f6c73990f526223abc2d688c71dde19742cc91a0aa4724a438e89273112201c8d784fb2a465fe43c294f530ba610ca808925101a206406292f90b86230c48599cd2ae63ca43dd95771e7e63b4b8a88a92d861a848f257f992526224a91871d100e5fe4a9189290e3a5714b3c844d310a62248d78927100e13ec70999b50b86230c78793c3124a64dc0628f7b2b02212c91c4f7b9ef63bcc3c8863723fa5cf484d865b354249dca794f7b9186170c494871d100e4274abb94f110ea3dec2f886db253a426c74499411d3a479c77785131d7244dc7b08614aff35eac3f6878d11863ca4c769238a3cb46848f2573d89f65cf4219955b31954f0e46189270b861c74aa693c328865ea4ae19639213a4b3ca7888751ef61e34bfc8eef34c665044439538aa4714b449285330a6e24a4aff9576af47052c8a24f8b95b2680c7c597a3160a2c0ca91859d2f856566cce89290e3a6562c44c92d3112534c494871d311205449a18929253e67ecc448927235e18e423b880122de68a42969a1d124a454c1288ebd125a622423b938a9d7b593c80a89030b86230c44a8ebd1e5168a6494929f268668a4b36916f124e46bc31c988908ee200449690a30fde1fb4c21951111b643242e1938b2d961d4c4618f650e023dac7658e893196454cc2f4e89925212c474493c0b45324a494f91af124e554ca2ad5d50bde4f2294fd88908ee24b41619054acdb249cc5f91aea687622449694d3311246bc9a1966d124945ee49386771d3e44bc709566d924e11d406298bf2cd94d0e9a19889125a46bc49386bb125214b49e189270b8618e4165847521924fccc4288451186632a9a1d8892d7e24b2c44c92d31120b0c494934310021c748bd929f08a24a44a2a99fb22de5b544619a292dae3f1c2f885e921461e8cd1e95872e8269c44928415234a0934a37809134fa3d0c8998ff320755156c44929f08a224b48bd843112524d0c38e82c328aa358c83696ab323e11b46f8884b06f20ddc46196d5354268ec5f58c7315b2)))) (q (q (q (ReplayFast.packedGroup 6 0x4ef494d95a70c0e5d72c8ac925124e500435d85c3335a2dcc5769a2f34026a5cbea96851a6641e47b18bbf246a3e14a2c8cd1198264549fd82c3086252ac5b093a1046a4a84cb392a1124e39a48b9980f21a64c44c0c831b207a54c4c4297f6b2cf6a8c0d591612efe4d1c9b8947100f60484cb38f8d03a60d2c1a4846d03fa43fabf1c4772fc606acbf759ad846a0b0c784911f08ee0dc40a883e5335a460cd4c80b700664fa422599b5259238c4cf0857306923efa9f7c4310586249c2e188c30e3a4fbc2ed88b1200a411444f909d243259ccc428f30a8db249ca36947d28ed62be492881f315d641ec839464b02f24ac38989270c72054411a98170b86232c49280af269e6344cdb915d2c42094cab98e9f0cf2648478792a91c563c14d485aaf8356487a7d7c7fb1f5d3cc649386bb1e6153f6c5b94fd28ed615e2f89856ab2b08d40d59595029e6abac72d83d124a249c48585c30a0646c4ab998e49f1b34cc86990771f195676bd4959d213949d61b884312d8e460c161911f2ce6621493a9808aac3447ccd659c396e66804ce1956115dd457633a82332c4158e6b1c97869f7b3c3c7de596d815e5614cb68924af5f1e3cbd75817924e240c49588cb302e58e4c175a5b84620544d2d915cb523203c31c90af265e1abca145275a2a64f0ad17da2f34916a8e83c8cd1270e6a8c93a57a3af465372abac8c32ae9580e0d596029e2f557478b59a7b1da669cd484f179e2e5ffaaf7c24d1ccd49d6c84978b24e95e5692b955d2d6244ec927922d20455e5e49381b705861144bcb4f57909621140db96aaa4eb557466a8f172a6a5ffebff9274acbb2114b2e52759a6649628ddc925012246ec93a8f56a4b34964bca913b2bde408a9bac4c32ea14c5e40e9316a057228c44f872f21395c4e49386372e2557be916924f2bde40ac6a193749f4f0dac7d352f9a2a61adc97c4f8daed63e32917d3fb2aba48babffd7ff24b644ec811922d2186493a917d6b1296248bc92791969f1b495c996913b2aba3e34b58924f245968bed009a2f34c957be6ae95eea45f356c917524f9ab657ba89dcd632275419e833924eb1bb6374925524db1ba4932bcbd797124d50864de9420aa4b5494d464e138d66384ac9dc69f32755b561f296d4abff17b4aff4dd99bbe3762c7ed8fd21693c2e4638f0aafbb08b4bee54099002502282dc47720b543fe5c28b872e1e43faab0d3472ac224aa8f7c50123dd399e7338924a0433c3cab953c9aaa64f22c84ccd120f24cb278cd153048e3c6490651af835646ba6f6cded32113eee7dd9020ac3f249c31c89032a2a6062bcbc35f242a5e5a8f7c4f50b1e47ba9e1c8c331a557b6cda9812a35f46bc49495ed12564f0cb0f871320a61a6c31f919b291224b446e92ad2ad269d44935053abda24ac494961f20a62494cea961f2bda24ac4948713278620047f4916f2cb94e5e31f89270d664e5ab0fd3c3235e587c49492672d661a6c29c9331124d587eb0f84512cf657b4494892b2c3e610449293c321162114b2e561f88f24f0c8d789270c72587c7099396ac3f4f0c49389032bda24ac4658929235e18e4b0f91b13139587e49495ed2c3e46bc9e18927120611e431c85c322f63d6c1b8892b07ca1c5446582d51c264cfc7dc94232cee432442290853196626c77c831b1fe559de496878f2ec146c649385030cee53ea7add5ed1256249c9e188c92c3e170c4228f5b2cb9508e49389030b8618e449488332846421425887152361605e49386391206605c9cb53c3925257b449591af278659dc29c87132a3e62b422888c90bda5b04c7696f6ad8311dcb3c58ad8a721a6c9988926acef11e4b3b98ad278657b449591af125253b4b3c96c1089a249c9999ab5310639e2999c92b11821bec49386332cf2621438a869b26664d2cae69ab3125a10c4922955b0d163a8c45258ad88f246bc9e189292bda24acc5694ed2cf25b04c42844d124e39e4b5f89291256249c2e186330d663a7c99b8715221a24b4494892b315a39e446593050d66170c2f688932f0d39e634d96a71cf24cc29e1d99d2bda24ac49493c324ca48dca8e995f102e24b4b4f879912561f0c3e096c7118264fc84e981b1d5621b2932d5ed125624a438a93c3203a2bbc4928cf31ac646bc9328beb15b23344b2d846d08ce4aec83c96c71a8623047f18b612cce44d4b55837706f26a847e2513599823224494892b22d631cc89a8f87301a48f47c292471a666a5cbea968531ba492c9fd98bb1d5a354c889932d30ea55747c79a4129d65faab33d6670e2a5eac94e52bba78657b449589290e2a24b4bd59667253b55dc84e929d1e51596eaf6892b12521c549e1901d124a596c218986125760ddc1bc85f12a823feab2dd3c32bda24ac4948715125a5eacb33965b2aee42749aa8f28a78711e4af6892b12521c5446093c32d865ff4d508ffaa78757b4494892b08f20b5438a93c3086657fc92253c3925246bcd3b892d08f2604c2269885124a14b49e15265a4ca24a438a92e5203a675449252e592520dc423b96bf125a4b943c99878a4cb24a438a9264abdb57b4c449959125217b4c4ad1bd2dad62264949889235e57b4c4a99592afe656423c96c0aaff4b643c687911e5e46f4abb55edb11246bc49495ed0f1e55fc8509177339a57e2850d57f2bda656449498412142) (ReplayFast.packedGroup 6 0x4f3cce688c3124e170c48598571e7e63b485d892d0f0a66e43de98db2ce956164948477333a561473e892d0f0a6674bb08926a55724a438e892d0ff64aaccc288ab31ae39dca9e4e7d9cfa24a4b63871d34495b1e73e96c70f3624a4c1e96d70e3a21142f490f51e16559c492960f24161ce4c7f4f0bb07a24a4b638f0b1cf960f6c1e81b729a556169d296912b0a5334492583db07a39f2785c9271e16241431c871d0f36514c8b794090aaa537c2a890f511c220344549163265e1abc78093890c12180c8c459c9b3925212b63c9292d8e6a9c73e56c7925239f4b6390450e3a048411a925d1eae6a64b455567846a02bc12690e71f863e042f88ef723162124c3250458e3a06dc218930b208a521423b9567108e2124a8882cf05a257a4a208925049a5342b63c929124e39f4c1e96c734a160f6c1e8925015e11dcd5755e9903657a2a21c8c329956196c3294089cfb39f4494944334ea46f49335a75836e69d4c1196aa9cfb39f4a218925015e0934733892b1bba668cb2e4ddda4ba5a2c6ee8f809ccf39f4a218925049a02bc92e8e6706be41acb45835f277e02440db845105865e5cb3199271e863d5cad54e7da88624a4d3a871d1eae462c87a85e91cfa0b0ca219a7512523d5c8c585e90e3a5604b44930b21ea42ec2f88451252268f41618431295608d422881b724ba564c81b9679323e377405b803328ba11b47c092c91c620e2c1218eed0332518273ec92b1cfa476437b873527965b72a21c92928022dcc4938bbf1ec61c74a21892b1192416c7f18b611f12670cd249a971cca4c5c31b863322d656d440f9430a62f24a4a21892b20b65004b2e89270e3a399498b8b7311923f8c5b08f8933866924d4b8f63177e4a848b585ed0d66620c7ee8e8f30e65424c76981b115e4864c4299b5225e3a5476c932ea2d72dcc494892b1fc62d8457793a12cba5b1c6a18431058645ac6448c73246a4904923823520f233446798beb2faa5a14c6e9667198252acd5181ab2b2a4584236977f170a2e1c7138f932e1e51c409094e703fa067498d52a19256249c35d92a12b69416ea21892b12521c7449394010b86416cb1081ad0c720b0c23b9054ac4358842f686b326424054856843106e20b0c90c9567310a66d410492f51d3e3c3ccfc56219252510c49594010e3a399482d88c9333a21140a88235124e240c05785c3125611dc7e1921f336e5884ab984113196446c7de52a19256232438e92a1103e50c4b89982e9ccb24ac49389251cca56d440f86372861416e49385c3288624ac494871d20b63c242f686b32d8e2114481939728524bccafd8e9f255219e43398f489e1324a4b63892712060b0c784944312564c5c226847728a6605a732c92b1192249c49286bb25421314732933927e1416e0d686390586416aa21c927317e24a438e8927288602bc1af95d52ac218e4cf389272ac25754a21835f015e24a413f85c3348e240c1618431046a52ac8e696d7089a17c4b3190211f85679e46185c3108a240ccf3964f34e621d416182352ba602bc88f93c722d1574eb6b85f11f86454cab9920d3196574c18d8ef9081e3fca8e6c35f108a0b0c8e69483046a10c438e9a7306d2447c0a893c72736045ca5d5a99b4e65172ab0d5d528860d7c494871d118655849859a9910966a841bc837734e652ec01993eab53324a438e8235015e6a648a98fc30be2052c0a78f3f297642ec13596e4b53348642259885353250045b993ef15de24a438e96c726162d849d08c73124e3d8c5df923517d63e14d179a01352e5f54a2c85c31186350c21882c31a6602bc83c8cd119e666d4787946d035a18dca59841d08ce56dc77b884729e656fcd39951510ea5f747a186f730065464add9a8f19165bac1dd96852efe6094c6e916105d63304d5155b7918610c4adb8f29215a3cfc84798b7217603cca328ff32efa21bc08e8f43289151b65b98aef2742249c7b18bbf246a3e14d179a01352e5f54a2c85c320f23344679933728da3a7c86997c3272a5dfc8b09a9331ba4fec92b913b204648b492796b12aba6424d3f9aab19824e1cb338c8aa7df249ca0096c70b86230c16180af12521c7435d93ef046a3b24ca1921935420de41bb8fc329760384019830d25920c74a5491ef22e215f430a4ec98d76170c4619885336a14142b885750af256dc7649194aac30b0c23b93c72ac15756494944306be02bc49382c31186170caea94cb0be211dc90f963d278e4e740d681bf038250848a78253233209e49708f18a88724a44939443203e554ca21901f12521c74161844d1e3a684ca214f1d9e3a10dc9005553aaa6515280fc92512520dac22682c3124e5b1c31c827f0d761c742e19483108a407c8449a731e1e4f8485c966306320c547e0835d1df256e4a5b8fc70f464f52a5bc035046a054478494b72591510e49389290e3a230ca2195d52ef20b0c2f885ef27925f8aa21c9272802170c46189250d7624a438e94432906691c31c8845202a587cd3982c30be217a42f78ef92f123f94c1b93e5023a6782a21c925124e570c2e188c31a862fac35d89290e3a31cc67993ef2886500449482350e3a249c3fd97a924161e34aba8f292aee427423b815124e9510e400852d288652a480e920b32c6322ccd699150c6e27c4ba8909d2aee67147648ec3259e22bc47e86631dca)) (q (ReplayFast.packedGroup 6 0xd5cc71936d10a6235442a9015295a4e2c88299e3125a203c40e90af265e53ec787944b241e37643ec9934acf3542cb3c986108866214496988332d644bc9a094990ff63dc4c3886591d51655e9d294010bda6734495872711925b4ccab98b32d22669acabd401274a17b4ce6892b0e4e2324b69823532ae61bcc5f8926b2af24ac40b93a5280217b439388c92da6052c0a7821135424b54cab99cd308a3e849bc8928b2af249ccab93092362513449459a78e4e17b44648929334e24b4cb59880a74b67349d285f12b414e96ce682d503564e9287ecefd21fa3adc8568f0f26c54e96a0093a5124e24acce699d51c266304425892711920dacc0998852d964c84c6986f726e96756ce680b933aa08d449485f1274a249ccdb85e90bde24ac4648fe5201e5974ce680b933aa08d4bd1983306ae17c42ed98b125724f44753892d07ca6a2cd3788f134323ca2cead9d51eda24aacead9d53067673449593a5124e5004c1993010bde58ac99c5301b066500449593a5124a131449386bb0c722324393936d26024ad299cc9250d764ce4c1457a388325e8ac19d7fb33994e9649588c9046a673405c93a50e4e60ccce680b9125606dc3939401308e249497c92dd274a24ac46495c73542226ca4f88d5315d403e31c900f3139441649687fb0f1e23c44958715119244143fb96171e6e3a447498ed526b640048148ea51ddd585e49687fb0f1e585caab8f431d4962be492892d12561e3c40f892b098a232439398af256958ae49588c9124a58ac97e589d8c7262729bcc92b0e2a4de449687fb32213a9649688f10c7219dcc108ea5278a53eac4ec9052362627297ec92b124a4bf4c4884c50fd23fd2c57c925098a62bc3ef9146b1236244492562988ee58fcb149440b1f3114404898f92266697a984c92b11924c244f29302ac4b02bcb12581fa4f6607a86cc451036e59e416c90d92fa558961269624b2db1c9ccb65833836e4b74110942b31da60caaf7c925124e11440db95ef1f3e68d2be9c1b708a241f416d96789f5f3ebc49651f199e647c4be993fb2f293e9e22684431f4e50d416c914cb39b6734cf48e7d125a1e3c96c8928b3d367a4d4381b728026734cce85ed12521c7473e892d0ff64c2cc0395091e7e211c424884b2fae610c78a90bb1ee208d4a8887911f4a412cca3821b041e1144d1a99f31c5a480435b92d1097e110c01b873b1f564b24b20917122026652cf4da87036e6734cf48929333a39f449694011256114438e996f124a584c95687fb2a125ed4a8f995b34416a1ece698bf124d5ed638e92ad3106526442397b4b39b673473e892d12526a1cac2878f2f725804492824d046a3f0c2f896d6ab0b24a4d4399cd1cfa24b4ac295110f1a1e4479497b7231568d649280af3469651e22881b72cf2119c2368f29118655dcc7695752402249421480af049a02441af994731f254dca3c82a3054a641ad1ada35124956164949a870e3a6734ac28451036e39f449687fb29f24f3c905904b124a53dc1268091279a2494048824d2ebe4f3c22881b7119208d4c238fc30296053cd50963b1f3e110c8b39479061a3d0c1539821260e49429e6c92b279a08d47c08fc31de60b6c6ec85f128f2034c461902b023a42ecbe69a210b8646ead43d9cd1cfa24b44948477350e5ee49d25a8786e206dc2288477350e1fecb3c82d905b65104a68824d124a1c7490554fda9fa2492ce6c9271cfa24b4ce6878f2ec16736ce6892930ae510c6995857a8022dcc73e8beb2b0a6734c2b92ab2a2224b43c8878d1e525b245b089290e3a31cc4938f63177e48d47c28cd1197e33cc0d584330242685c6a188c329e23cfcabb959d20be556cc76932926e62494577844b08ce393c057835f340268bc9d09a972faa5164b338c8b2d0a39bc7c99a7f22c25dfca3898b727ad69fe6688cbf125a69fc9c3923b20ce355478b83c5292562de85698b6a47732fcd3f923b20ce48bab64c9290e3a4c2a955d40116e624a473e892d0ff6673438e920b15de33cc65f9585124e615cbeb92ab1a6631cc5f58f63177e48d47c29a2f34026a5cbea94592d92322cb42930b16c24e84aff846708da265c49293cf19a210cc7379411124e170c49687fb0e3a482c5779a012fae2efcbbf8b8726e214cc27d941b2aee42742f48f290c0a5d1c36d90932f824c448658ea10cae415aa08d16128224e1c833932d27f655746999259118624a438e97d719a231cc67993872a6a24a438e97d719e65e2c6f38e69224214cca0d90b7213a5b52a9accd52a6a3384671937f0fb6578c85b90bb1e7e67142998f289f275a1465f923b22c25dfc5c28f932f4e4aba91dccbf34fe4e1c996ccbf125a4cb491d8f11218139be5f58e6b1cde3bf49a390772efe4584a08938720ce4fec6ff9629024210cc11a9259296244ec811922d249e5ac46a1925f05b23e04a79824726f654d466a978b1e3e37b492450b79a66334492c94b12276408c916924f2d62350c1b590b72927524cbc656c99cfa67344949667125957fe73e99cd125224b43fd871d2416249446181ab2bfe63b4b6458579cfa673449689292cce24aace6c9271cfa24b4cce878f2ec156164948e7d125a1e143fd95850e3a230cce693cf2416249411a9857049a3f0c2f8889b10926192c2bc9291cfa24b43fd87852b0a1c749058925046a) (ReplayFast.packedGroup 6 0x52568d798770356409c4938477292a06ac7da9996a92b24b4a4a921f2f7224a2813d027124a09340d5847734b5409e1b89877125211dc813986f12593ed6a3991ae9c93392438e89289c9361dc0d584771c9224948d7892908663ed416c94152c513926c3b986f1251395672a83111c8a39241ca4f3f9e7e3c4ec7693729c9b393478957afaf5e24a2aafc0372abd61de49491af30ee0b5405c941ca5bb24a48d79473086661dc05c81ab08f24b74ad082332856053cc9891452a8e5b5c20e5159a8e664c4a795877a35e02e4c3b892508f24564495881f1f965694c3b892522b224ac25d8e6d1cd646bc878852b2ff545668ac82992b4a46bc05c847905aa6844c7a98c1125a1ff449480d911561b94c3c943aa2b30dc414c847922b1569616a95a5318346bca39837108f26304d44948312515696ad291af28e606ac119815120e2035c9b355a588f261dc49291af017256947e5d1530d6e3f2aad2d1af28e606ac11995a52f423bbc87c8f0d26cd3bbead297a1235e5fec777993b125143e649687fd05aa43e40d584792a7e433c76a8ecf088623b4a938ec6aa7f1f94a9f57a1925a5e8421982d5125a13dcc3b89250b1e06ac2968929207e5c9c969954eaf431f84a9f55a5a35e51cc0d5823330ee2494ad297a102466844495881f098a4e448d79a111256232cc3b8925098a207c3788ff112514e469c8852d21994e4687c93911dde16e4d2a5877b0ee46bac3cd879035611e4740915334f53a063118e811f5561e62f885d72b4161dec3b97fb30ee562c16a847903560dc4c3c9365089a5d6c493864b018a57d421985ed278561de21982d50356031423c955b25ba462c494541d886611e40d5955b25ba462abadc2d5035611e4bad941d30ee24a4b599267029e61a2a93d5272a9d61be3c79600a8ef51cc8d753eba1764faa79ec92b124a0d7c79e94771dd941c61f293ea9bc310cc6f04e359c6a41c2d09da1312595b1601a819b2591607e1ce981f2d89505629c9414a8e7673423c99cd05aa51cc496986f280243642f693a5046a673405c88c312521c743fd98b306a66254493863326424d042e19a47339242b430d95c30fce1e44cf194fd28e624b4ae1878d0f22500486c85ed118661bcce693a51252625449385c30c366724d2383530172452cace95772a4a5b5414c815106e251d41ee81232df20fdcc1b81972bad53f649294fd27ea5d3c1a993f304fe113499e96a6ae9f5d3cb9d9885336a44bc74f91e7262245c428886e123be44e49b4862eae7726e405c841b2e764c3410482112c8e47a4c7a8f7307220354b5c55c3a8e624b4a0099cd274a43642f68929316662544939a4730de4d043198353118602e4ae1892527ea4d84ce693a528024364c379473125a24a42f698b3312a570c49293f5124e691c9a0863306a6230c05c827f089a3e9c18890fd304d4d86ba7844326c259e499b5361925a249cd2385c306a61fecc139361241a3bbc7a182790dc24534b3a95ed302a3b5c90b574f924a17b44939321215a170c1a993c3038208248a695472e9e09e421282fd24194f0e49398152ab64f0aae1c5ed124e4c8438e88c32b861514c87959d34c65d6434e95fb0ae66582c4ad89534ed62cea39892d12521fecc37940121b217b43c298b328e624b486c99cd292e69dac59c927316660ec9a085032ead51ce86c85ed274a6734494871d118610c4a398299261a489cc76841cb0df43649d28235339a1acc35b8927124a61bc0a595ef21ce24b43c299cd274a436435b892527ea1acc493823530de052c4948fb10e3a17b43479691036e57bc87388c32a0a24b4d5098b50d723cfc45486ad115e457c8f58fa325ee674c3fd8fb330fa3eba873d0e72a8543660d599cd017208d4112915321b2249c16a96d3302a170ca058f0f24395b4ece690d9124e50049d2892905aa1c7405c92dd243e08d411291532da64e2cc4798150b86502c78788c30c364c84856892d348e1fecbf6814f28560d4c83e93532a8e09e48f498f52a166a3c93d83910726110c88097872b3a53f4847917101aa42c479f588f924e0b541a9827f06d61134183988f1e1e230c2e1936d28154e2e86c8927339a02e411a822522a65fb40a7942b28024b749d2938b286e52ec4619853302a170cb1c8924a1b3673405c942b243e4b7486c96d712515b4ea0099cd01724b74a1597ed029e08d411291532da6384c496892712520b543c287fb31ca5004ce680b925ba50acbf6814f046a08948a996d31c2624b4493836b348e623ac72c8c3348e6394ce993410b86186cbc395ed2ab61efc3e484431d624232709c9271c264e2c31c9014ada7673405c942b243e24a4b6990d89c27249c7098f992d86212c46198e52a955b4e05c81b725ba5b5a9d2d9cd05aa673405c892b0e4e50049d285ed11925b4c1ab995725aa3bf4b0d9479124e18cc359967925e94b56a0093a50bda6734495872711925b4c11a92d530de62fc4935679b10a43f2a3cc09108a20934a3c52d5a74a24ac39394010bda23240a8814b029e0844d5092d52cf24e94a00892b02a250ccce680b90e4e2324d508211029e052ccab85ed2da60d5cc22809108a257aca4d8fa1261e3d0cc7188d51f3624a4c108fb8acf3249c35989292cf250049d285ed12562324ce680b90e4e227c4578fdd124e1acca1999572da6))) (q (q (ReplayFast.packedGroup 5 0xe747278925235e08ec0d580af2c0663f49cd8eed1f5259ac7b9820b2471398673089290e3a665cabb85e92d11557eccb91af0bb617c40b9955f1251482eccb98770e3a1fec905878d0f223ca47788e5f2aed3bc6ccb98770e3a1fec9059473235e5a247788de12a8e693c7308926acab24a46f88929235e08ec09096551f2e06ac0a7814b34b1595649496550e3a6512b2acfb5086646bc2ed85f10bd217bc11d812103563dc40e44f97a1763e5ca3996549ee3665c7b889292fae1c748d797ab0aa6035c9f59a78aabf1c74aaf4fe18bda3f8280cc8c1203153a64938bc129d1665e7da91af125a06acccb4f2f9e5e37bc7269a3312520dc4d2796b32fad393649684371c9a3d4422899e532460b0ccde4e4d925a01ec21b82cb068a3932d19cf2f0bda1c9cd19902d217624a4a7cc433119263b4a7c8f129e5f3cbc38e89289e5f24a479796bd125a0694a70879308a210cccff54e1b0ee5f5a797d6bd125a3cbca7088c329b224a4ce397770866393c2f68f3ea9c35af449694e1118624a479797591c9617b4bba4f2f925637bc3c887930f1a1e14797845104ea39eca318e4511865f3aa70d6bd125a24ac0d2873129c2230c6ef98e9349d377e49596bd125a24a46ef9352a9b35364beb8928a6a75f5c19a833b26a6023c90e54e1a9c20f5c7d24ddf834a377c6ed955b29c2435c7d2555b8e620694219837930a25f5cc0383350672556a7d2c3db1f495af67da81a5332d5f3e44f97cf31da5af2789cf13113d3d4639388171ea25b6ca89892d24fa10dc03d8e4c9cc3398472e9574a70b08cc9c2596d817265b2b01d4732c055176119945ca4ab51cc5d592551e4669a45b95257a4ae44ec9279267204551cea3991aea4cf499c91651f1a4ce47c289dd267227569669339a58b3ff499ccff599da4ce6672a6cd26729b148e69339238a407499c9015519aa3246fc78f54f99c9e5b92859c24b2165499e7da9267235e24b40d59996b2d300d4cb4526792521c748d79267124a02bc7da823330ee06ac21994f9282a562c96e90bb115622c409085f122a2580c20a939aa9f324a438e843329f20dac1d893732b17562c42290f4a9f31e3cc3b892929f2412c38e95f1235e499c49280af046606aca0a92dd1cfe4b744228fb5086646bc09093670be252bc909963f29ba3f0c2f489ef2daa249c2068e5522a63eec2e18fcca5bb562c422918aa4cf499c3c792dd2c0224a2933c92924ce562eac5892523a624b4c3b9aad2f5d474e8d7947700f608cc0d593669c9b39348e9558ba35e562c8139495235e4b74ce69a89290624a2813d0271c92684a813c5ed204e249c359864b2029) (ReplayFast.packedGroup 4 0x212cccb98512fae24a2b53d6a712513ed60d58fb5125248e46f88121086646bc11d8e1d0e3a510c9b397ab2cce230cc3b948b1096211c7948f3f20564ca47c08e3521764e149cd8e6122b2082c10b8e3f1e79522e8d7843329163c34090823b1c3a3784ccb87fb0e3a462cb6a94f10be2380ca2e984d0f1a38cc77695471c9e607a91cc71d086646bc91c884b06f20ddcc0391592b5d510ea218928a6cf4d9cd21910f023646bc11d8929118610cc7da8e35217a61ec71b93732a8e390c99a5373a6e66094ccb87fb0e6246bc93d8e412f5a53cc9645825b04a557cc05510fa6ce690c39889292f56230c2ed910f20d2212c84e8433023e24a44589997235e3ed43fd91571c6a50e29b3d1af00ea08ec7da9366b487690c494987728e646bc11996030e625eac461843302424d9c7b887311dee390479493289ee345647c085e90bde3dc27c0cf3f1c9e4ca2b01c7311dda580cd2198772f56170c46191af08664e140908e61124a3e0477b8e411e524ca27c0d1af015e51cc6f08121086608cc46191591f02380cb6291533142186c2f7909cb48724a4bd588c30bb622c4815560392521cc477688c30d6617b42e191af2c06048401a9a430336062430d5603846646babd5d877332e24a438e97aaaccf665cc3b966712515b96b7284330242)) (q (ReplayFast.packedGroup 3 0x681465f96551186532c49456559a665954bd28d4318e65a14bb5924d23e24fecbc59257270e5ac4a74955d3306665cc499a009f8746bc7da89271186665c7e18fb5124e50cca7697b69f8751cc1199877049a02bc7e187270be2669494c98f331da212442390bb349e5484b728fe3125151de7da892728ee06948d79905125665b42f689292eda40647f08715217610cccb4596db20a24ac7da8927332e46bccb690b2b20b51dc7da8927332e46bcc8289290e3a1fec6f090b3016e4f3caa39a4eb2d365a4a7c952eb20b3ed449391af320a5a9c7da8927034a212c21995d108a2480aae8cfb5124e10cc42388492ba2) (ReplayFast.packedGroup 2 0x199d12523ed4492947724153ed67da8927049a06acd1885ed1f8624ac46191af08a20244b1290c71e5e151434798f8b4633f0c645892b1f6a51dc5b99a31124e46bc5f59473046606acc3b824d015e2eac7718cf324aa119c23699a92faa48fcd038451012253241af96252a5a4854a8c90c72e66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008000000000080002000000000080020008010000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008000000000080002000000000080020008010000820200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008000000000080002000000000080020008010000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 76, 87, 101, 115, 157, 175, 219, 231, 235, 250] 0x400088008000000000080002000000000080020008010000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
