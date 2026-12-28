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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x266c49b8197030e18524cdc18b033a18524bfc75d13fa1d82427c84d109e148a4bdc76d0ece16c24bcc36b084d25a6406881912711f3e3e7896892e30b7c170852092db145c3da89698fa616c230ec61d13ce185a4b0c0f101e616a247cc8f911e2108a4acc4510835253e3c3878b0a45252620d894785b60b64290475f8ebe24aa28bc92d0f62145c3da494585a20b3c290472b8f0a1caa4a1cdc71bad1b3e3678c3692831b3c61a493f8d9e30ca49ec6cf186124ee3678c2e8ce319c45a849358ce22d3a499c671169924c63388b4a925f19c45a4468b8d162d0a490c68b1681247e3458b3e92331a2c59e48d38d162cea346c68d164923463468b22919f1a3459048998d1a2c7a44bc68d1639224e06f8b1490b31c1455f48518e0a2af2416c705157520ae3828ab88fd31b2c54e46d18da22a323dec6d115151b4e3698a7e8e0f1b4c53e46c794de1c1c3638a608f031c1c52e46ff92461bfa374c91f0dd101fe48e807e8eff1fb450387f08eaf2494048875586be038a39bc79b0e57205c3f5470f8c3a274c30d470d84fe0aa2085c10b0a411c2e2e584f30f2213aa37ec0e712491bd66248c4b05031bf4140892a8d9f30ac2e78c2c8d9b19cc33a86770cf216c43bf878112711b26492892b008a0ac403080e680ab2494071805501d1143642988550a4513f654a8a9700fb13f403e892c812b143404a89268d1b2c642e68b1a8d172cdc2e28b388d132c9c4bc8b288ce32d142ee8b468adf2c14581897115b1037657680dd15dd037e06f8aff15da2bbc33080df0e061c1457f856f155e2afc56880df0e0a1b2c57f856f16022b945738ad9159a2af43858aac8cc32b0c4b68ac48adf2bbc5768aa512c22a9a06fc70d01be1c14560870315661bd455186d1152615bc344868b0d1a1b2433886611baa374c51146618cc228c2338c671147d1b263668a488d1b1b2452b468b8d1a299a344c68914ed15be3678a8481bf1c1438186cb0da21b4c56a8ad715862b1455f8aaf15622a945538a9f151a29fc06f86c70d16297c5308a5b149e106452640df94de29a453580df0add1c3638287030d962ba45758ad90e122b4455f8ab10e172a7454a8959152d1c2656c8ac312d22b12383c7071496171c52647078d16293a2b7c56f12491c1655a85d7156d1c0e36586f515411b2e38187050d961b1c3458a7114e629ac52f8a6114b6293c1eb8a4c8e0b1b4c54047038da22a3a37ac6f50da61b3c54146f58da22a42369ca790ba229ea368ca870b962a22367c6890d9629d2344c68d0d122992346c6c90d1a2952364c6cd0d92291a366c6cd0d9e374c6e88a208d9f198451746cd8ce228f2365c6890d8e298a344c68d0d12294a346c6c90d1a2912364c6c90d9637446e78a1e8d97198451646c98ce228ea363c6890d162942344c68d0d12290a346c68d0d8e373c6e68a1c8d8f1984515468d8ce228e2345c68914821a2c3468dcb1b922862346c661144d1a2e3388a348d131a243458dcd1b96286a345c66114511a2651b8671924228ca330c91d1449197e00489c70015196e00489c5001518a600489c30015189e00489c10015183e00489b500151826004899b001517860028949000d17760028947000d175e0028945000d17460028943000d173e000894100051736000893f0005172e000893d0005171e000893b000516c6491891f126916a6490891d1265148e48f89231261148648e8921125d147e48c800a8a3b2344005451b9056002a28cc70f000d145e38680068a2b1c2c00344e98e12001a273c707000d1396382800689c71c0c00344e18da6000a26ec6cf0005136e366800289af1b2400144d58d8e000a269c5d1000d13462e78006899f173400344a38b96001a24fc5c7000d127629180068937148400344998a3e001a24bc51d000d125628d80068927146400344918a2e001a247c515000d123627480028917139c001448989ca000a243c4e300051216270800289071374003448189b6001a239c4d7000d118626a800688af134c003443b899e001a20cc49d00050f5e24d80028753001c24c800486ab001c24b8004869b001c24a800485af001c2498004855f001c24880048523001c2478004851f000c2468000851b000c24580008517000c24480008513000c2438000850f000c2428000850b000c241800085070024240800a84db1184004426585220012131c28f00090986146800484b30a2c00241dd851200120edc287000906ee142800482c70a0c002415d84ca00020a1c263000105061308000827f050c002413d8282001209dc13f000904e609e8004826f04ec002413582720012099c1370009043e09a8004821b04cc002410b821a0002053c10b0001029605380048147029400240a18146001204fc0a10009027604f80048137027400240998136001204bc0990009019e04b800480cb019c000406380c60012030c0610009017e02f800480bb0174002405b80b6001202cc0590009015e02b800480ab0154002405380a60012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1f403f4ab1924a095c02480e28c4b2e143128b8686eb0dd429040e981d22492556c8c314db228c502889a94d329a4536482d905a2bda21ac4351b352aae21a8d98953320b457c44fd89fa2a62554cb4f15512a9e493809104ae077a3a0c741125123166bb88c51af12a9608f813f039d1ba65ea867b17ad138e496827109aa138c37447d599c21f546714a9d896a1d1254dc73105321fb254bc62d033616c42f085a894d730441278c0e94172f8c5f28bd517ae2f244cc8bc08edf327c3b78ca08ccb199449349c5928e100418348e5818a11e411547d191d6239449c47cd8fa21f3449c497382a208c411348b5924e142c4e246c187f205241ee4255895e1cfa127c24f04aa249c3608924912708d41104851838206fc29047e98b86184a384c15104411c1646185be8e0724a423984810e79129e2e384a68d97249c2dd86750cd11a3645a89268d171e443c6852281db249437e895f01d919c618c8315126d153e64f82bd1941037e3f78a0b0fd503764b98a6b01b719c434586d1166a1a3442887e901be1b2c3818705162a2c0c58b8ac30e12036c5628b050a9e2a5a06dca9d156203745628ac3160a2c0c5528aa701b6159449240dd957e2ab455e8ad315ca037457d47e98fd22b34449856f15c12146449856f10a22b9457e80df162d29ae5aa8b5e92e72dc45b789730d131a245b049738da22cc4490893511a32d545ae46d191a225cc4168afd0da221445734973962620b457b8aed15de2c445828973160520b63688ae315c21c24369c6c715911b4636387e9159d1b1e4168a6b15361b443698a690d8d2a6e27e8a9a94d72d3c5554a69983e249453584c714d1307e534805114d5307660e8609183d30c662b85e118b130be632873118cd30b661689251a220d946874c2d9a1e0d846884c2b9ada2adc6b744359b2e10d46ca4aaf9b6e196c6dc48599b7e197c6e048518fd22b4c42c8b4f0e062aba3f4c851185613f43f44c2b969e2ab20efc1df124d2e2e1b489c696a3249c2e186b30cd92d3e5528093154d24765818b050b4616742d84039896a247401c4a23924e170c3598a22969b01cc0354b4b925212cc5a4c80114012d1e2eb85a8968b09e414b82668eef19dc33a897a8eeb1ddc49c477392561d643b184bb0ee216c43b989388ee31dc43ba4b439aa60eec6aa47758eea16c2456c8ad11412d0629484ab094d2cfe49285850a4f149c2948522967b1dbc49446178c2e2ce424185b08937249424a849b0b051ebe3d7892c9677067449b4b398c26127c30b4b37811216a20f4c1e9124d2c960338099039506ee18381bb06191616492858515d22c8e2c885b09643256c0e74b1f82922c7608d818502e12c6e0f6811b03a12c660d1806a96030f941b9839695ff0db41cc83b187620ecc2d44aeb816a02dc29047838efa1e0c2d849f9925a1ed44fc87b695d324942c284910b011ec63d8892c95af10c41b8842695ab077c0f2813315a307bc2d44ac19aa622046aa4abb8fae1f6c2d84ab99096226a4aac1cb12aa073a55bc8b312512ad608e8a2a95670944551c147136917ee2fd816f130605a2528c2c314a11326407881d1271014602884c91255292e2288a4a94431e945104aa18e32148a54fc8fb10ed2a4e3d18a92952b367422e8d9e89af24a426b8a938e321fb2548c52d0fed2a3e29987a50fd928de4608a36951b2124423852295172e2c5d04a8997aa07cc5eb4a87903e1fda542c5010cd52a0e36d87b68f731b842d840eb81d6249226ec7b91259135e49484d709ba1cfa276c4ed144d2676400899c93fb21c44fe88749503249412880ec94ff36043138d829327264c1104519892a146253ec371084929ee670831d19c529e66a98d55111622342d84a7781da249253ac5b114e71b843dc4a718586107a04ac2c30841024e0498095124929be65e8ccc94cf346c3078d1c94cb2324453487b9b4221ea531c433083d2986492825101cd297e1bd841a8cdf19bc4934a4986e210724cec5390e261fba47fca491b5521ee5248da890f32674496482990f621e449c436190520d8449548fb91fe23ec49c4a5d8e3a1cfa4c8c4251322106a4e7c9cf0b0d263e111898f043d295e34f852b0ab5273e4e7858894ab19d43374a3b9476249a529c52709d52946218841e949f10dc526c1a50841274e21b8420933b0bd44ce82f6876b354c1da8d548ec31d8c4e98760949706942134a0192521cfc500873c949336943148da6948f170c43648b58d7628ea411c8010a5a208c45a4a45900228ca521c47b148320043898a32946f22c438a8a36947f22c44d04a3d8ca619442914a3b9206170c33248b58e3a1fba3b5c9290ed622d43a04a398c9e19342914a37908a229251ac1b7043d27ce493866f13e6199a519c52d1463207c3f74a2f83560882516c55913be155a515c39b133a0e7228cc5190b611d6e495875b14021d62514c69f140d25b64b6892c944f1e94327853309d528963cd88170fe9288e493864b12061992510c7a30a45287e4588a1d9192268638a889e855b24ac15889a10559286e38e889e85630ac449544638c52118a50cc2510451282636d873e940f200429c8558938f0e5c1cf8139076216a24e2c927120a19924e1c233035608922dfc5bf0c2516b62e685ad0b5527060cf8228936b08a44cb8222934f0c6c18b85a89337)) (q (ReplayFast.packedGroup 6 0x30be464889a94ab249c2dd8a54985716c44bd86f10ec520de41a88370a4530a634c8692984f140433b887d8cde27a433548438172210a0f4c87d10fe16c20f3c92703ce258c0f4437586e60dd2612c4511847240c4934c21925a306460a807710f1307e08e8170983b1ad44934c1b84d6099a60cc1850312269a095c12b1229305e0b4898102d530560c281890b51210e1258235028e08aa420c8411086148a401c8031251138627084db10d91b9e3738928982733ac6768a7b19aa32fc662477d8efa24a2608ccc319a52f6e6518cb694d729ac6474baf98f2323a589cc7919292c3e5878b1296cb2f6c5f74b1197b62fd2586ca7f17892c2e5d78bc4960f2ebc5e54a6994d22e82469c8d316f92bd65b28b7c95e3234c5bb4adb96ca2dda535caf115b620ac5358c4095e32c4463d4adb955e1dd45868c06955f2aa45838bf095532a5c5788bdc952f29fc56d8bc694ff29fc5578bb094ff29a45548ba294d3244c53f8b8c9227234c5348b7891a724bc4698b668dd7172c05a8071036a01aa27fc62b03262a5a276c5cb09fe13b2318c9130dd50ff6489863080770ff401d4ac78d8e2b1a27ec6c715e613f452cca5b161524be363892f1283296457a4435928210d258dc94116352c5e58b8b1a981f353c6b04c0d9aa2357a605cd4f1abd30266988d40980b34c469f4c0399fe24ca5feccdd19e12fee66f8cee97d333746774be7997a333a5e9cc9b195d2f4664e8cae977732746584b55923e3212367cbfb0d9d2d3e5fe86ce968b2f4c5f34b4197a22f9a59acbd317d12b7e5d48bba81bb03745cc4acb81ba2e5a563caf3125d1b1e56386c715952b1e5638ade90b336bc42c4b339b5a2162597cdaf1b652cb66d68db291a323445c04b2b91a22dfa06ec8d101ba2e0a3b8c77116d1234659588d1016724d449080b30da22cca595c77116d92c863b88b6a90b336c442c48ff9b4623fa21acd9308692c6e6c884349557363c5554b199b1a2aaa4a0cd6b12812c5e6b48940927f359c49f493d9aca24f2499cd0d126524c66858930962b342458a8c2d1a292c565338d20923f311c48f4919988a246244ccc4311312c4e61f882a962329ac37acb11162630f437a8c4c962730c462d4b11985e31a2367cc0d0d9d1ef660587bc8f0330243c04b0f980a1dd2535cb0d127724ec5878c0314d6304a587cc1d18412c365f68b0797b22bc65e18adb975a2abe5cf8aa9971229fe5ba8a6991a62d8a497cb0909f9234e52d8a69112f24bc4698b2b160e225a534cb5516ad296e5788a59958e2b6a1b2ca5b06c9250e52c836490b3250c42c8aaf1b79216642c8dc49287250c5348aaf1b7529a642c8dc2928325046bf8c2b1ae9250653f8d88927f24fc6be8c2b1ae524fe53f8d86927b24f46bd8c2b1ae124f653f8d84926724cc6168d189267299c6924931926230b468b493194ce348a48fc91f12621bd462a49319862318a48fcc2f18e1246648c891f0dea314a48fcc3118c124666178c6e9133226448c86f518a124666188c5e913330bc636482b9056226437a8c4e913330c462e482b985e31aa367c6cf105629ac60d482b983a30a23dec9410f7a29ac60c47bd983a309a3c0c93f0f0229ac60b4781983a30923bac93d0eea29ac60a4775983a308a3b8c7710ee724cc0598b2f123d1dc65aa8b5a89fb13f4383c9311232226459644fd96aa2d621b2c82b155213f43de87070f0229a21b0c36106ca24923aec673125619dc33c86750ee61bc42d884bb0eba1dc43ba4ad595aa249a4a4c4511291022e2e5808b16312bf61188121039d2bee0a8889295f3172c037806a95ef173c5a241118b9a0dbc08b811095cf172c055808b00d52b960f6811b16422c6a53ec43114f92b8e161843114a2265c2124ae18b8e2d0255ac3b315692b762e68157025a04424acc5cb14a50b7616e895893470c344d1830e95a702f42e5808d058a06a45a6470b8a9618f4385495f8622257c1854039807224a24f1c7ed13c61fd24c2c221130a089254cc1dd04ca0e6a4bac16d12ea05ba4f9c4231366107a488c425132e107a3b0c761125502a62eb80a88cdb19b449346698cd2249a335c66b124d199e333892685e30bc449647598b9e1b52314c6291221196e3ac892a88fb196c23e45258bae14924bfc7b712591ece3d9892c84cf173c133450f8126248c28747b58f6a24b2417c60f105d1d1e3a389288e8b1d14494494d92fe24aa3b1c7631255246e3ae892a922b173408842f385e624b217ac2f512590be617c892c86cf183c1b345d38bba174a467c5cb00d500be2e3802e87ff189c1ff45ab8b9a16aa0f1c1e3124d07960f2892683c3078449341e783ce249a155c2ab12551cf639e89288e7f1cfc494482d8cb624523a1c74312510ace159892a85530aa4495465f8cbe246a072c0e51249038e07189248b0f161c49244eb8b9613aa2c4c5891249160e2c1892488ff197c23f46d3924e19d44f940b3919e02cc586856f16062c145878597124a2bbc5798add0da62b0c0638ac48cc32b0c2a48ac481672a644168aef15da19844168aed153202cc3698adf158e20ac55484fd0f7a1c1c534878114b2253452d466195b22b7433086d281672b0c0598ac4959f067c566c24d04552b263fe85390efd2afe14b829d0a412af634d84fb0ab9295e2598a5694071fac50187f080ff) (ReplayFast.packedGroup 6 0x20c601493d918a24f258ac08316292c864a18b20961f30e4587489998722262554c94306ca2aa45fa4919987224625aacc3916a92cae4a18b2a8ee3250c3b848d386ca250c46948d192862342535c365128630e45354b0d92860d945864a9792860d9454b4af186ca250c5784aaf92860d945574d2d86ca250c5548bee94d3250c1b28a689227250c1b28912925f250c1b2892e89fb250c1b284fc94ff250c1b28a7f1795340606e8ade962f231458b4435918a10d258dc8c5163524fe462893e98132c9c6044c05964e3012498c083126124ce0418d01126520265938d2c88ab2c9c69743f18a6214d4291435b901220b2138c6e704e224b212dc45507e20d6c12d846f08fd374e09789149ba309f418349f58d3627d202dc16b00b605c26e7c22712de08a26e6c5291879057e0af81610a41372e5448be29b93249416b84b90b09371e11a815102d527d635b86928f671ecc4fa87b486430c8412c85a89b8b24b415f8dc3934e21e2194cbd503fe2f5a190c321065224da526c451149937060a588929b7f249c48185c30cd936f65828597160507864968cc114f63542098c92708b204c40f04dbb83d220cc4fe4db982b636de12582269b6b093405782249b671ff429b87ec9b63205c3fb4daf8ff61fb22c1c4410b0506e631c863f124e06e412582289b5b324c6d5cc7318f936a66548c73175d369e47f8b1910f6369a694c66713e21992693c6b50c922b1a682c7110e2e148a681c0b9046611e44c24c7186c2207c1544acb9156229206ec94315960374594c18d16e5037659580dc964f349c4258d2892872c9c0918b2886cb24a41b284b5128530e66388c391259020e68280831a05369e6da885898af315c4964da58a7e14142754da3815e053c6bd4da182a20fcc1ee4d9b8a8612fc2574d998c4a2d826cbc12102d5365649684f90fb61eba020c041006200ba6c9c349069624da60fc185183d3646401834513c531be0578c6e98c724ac3b68c629b1f34fc61f85a89b1b024c285830a9b13240c42288e09b0f0d8440d83109b0b150c25f84a68937126c43a4d8380920134492881f125536061a2833c817702ec05c87ec9aff09fc1a983109afb14fc2a185228b5b148c54685c10b59317662e89269af7012c019802e88b7241422d83109af316442588c5913ab27542ad4c5f924e140462f4d7792521dec45487469aeb24942d884bb0b09161e492858f0a02161a01fc031007e00ba667c35312560d844bd8ccf185535ce1fa83dc9a3322ac68c4d7192521d143a384b5156e05aa4acc50512b135be45888a69adb056c6b5c251131d22ce49488b30e8109ee135827a901724ac46484c50cb514563a085150e7d13a625a814f005d09ee13d82668107202c494406d810601b224dc4e910d9125e24b849a9ad308d40a882229acf04f42d446e3925225ec2d886e30e8d35964938903198527364e68746856f0adc2d44ca38496328a6b0c6210b61357e6ad8d5d076a350c6a346d98db21d622c1c07b1a1d125e24b848f0b05118e5ea867d17ad10e621c84629aa3331466a8ce6950b249c4bd877715092b1e282866489fb2b1c2b784fc9a9f31f46494d41828e349269fc92d00ee0c6c43c418d970a06345c34d3199c20cb46714d258b523054691c03518853236646892a9a4324ac3b68c649a3b16e443a84d10c35346e69b8d469a332adc67844578fd2170c22b4d17970a18b45c34d1597562eca267c9270b6e186c267866e91b3236444d46d38da6249a688c9270b6e19b4267861a9a1f04840e44d0d8866109a685c0eb03762582684c49d0cdd33fe5ea867f17ad2aee6708abb19c533e639987b0893b125424787b48933127424c87b499e304841ce4cef91622272369c5b70da5337e14d82950a41337612382228353069c0d4852093f724ac48d89fb0ebd335e25d891a98772e143158b86987330e41388c3a98e330e43738c3a875f0ebc6384cd38b86230c3f4845788ae186a667c92b06c20d5c4a684bb124933360498306995f19cc65749cd939a1d1224dc49b0f69330e4938675188d32f60148c42996f16ac2914cb1924a09440714caf8cf224e2652ccd919d501b603688ce8c2f0b5c14884610c2d328e0ad821e993b093451a46ef925625ec2d886ef0ec53196632892a9937230c3f44c959a7632466a58d5a991b1bec642c8c10ec531e658b893f11fe2c64596887b166531de463865e98e30eb449b4c6f846a2aca636c6770b61149633b852498d709344924c6985360a544284c679162230c44f4c6598c227ec631c92b097a23243af4c61925612f4464891a98bf19dc3354c5d8cee140c3354983843e260c11244a98952129a62dc9270b6e19d43364a7589a6128c336496d925a25b43e784f914e9316625885910abd315e3e785b10dc225fa62ac1ab18a710dc20e46c187ca1b02628c92d0dca23dc3d84c4f925212cc45c873e87db0fb41ee4245900e12cc27d86a50ab108be11782451369313634f8692954f249c22c8131154d309e61389269897106c4bec451124d078e0f1897d03c9312629184a6988f16ec3364843836e210a622c8a91149310e0b6897702e530fe496826f062e0be251ec4af1479264622889908b1b14042c7858c987b12b42534c37829a148261ac35701620cf2619c24b045530c632d891b09ca185a257c4af094d))) (q (q (ReplayFast.packedGroup 6 0x3af215bcc9f1942153c15b4ecd8bc216c2765c63f1ba93a76493824d03ca04cc0ef48418f9a20ba0f6c1ed039d16f625f8e9c8b5f0a1c14585af0b7a210272bc0851cad3b2638e87fb13c53b1e45488bd114d1e0e64f878319413b1612786b31385319630b8c649d8714dc28645ab8b8216aa760c71d1b5d302655b8cf71139300631c8d888e571c9c395459f81220d5c18345998b32167c53c4669924e23f433c866897ff300411f8bfe91a330244688cb593162dea468c8d11725262e5c28b8713162dca659ccb519663afe163879312593af66a98af71aa932de29a8c3c9083210465b40a18d76028275dc231018a0544567437d83420df46e94eb9931a071a60ec05700a605ca1a3c24f0456263c0cf8c1c86830cf41a38341126d314e38e8831118622ac4534c4b928a314a2a0c155189514f629e85410a4539660c58187126d0286062892480cf3964050806701513ade4288e6512293ad605c82351327264c1114e0f8d16383a759c9070cbd3ac611881a904413abe486844d10d93ab636d868b0eb13aae2628e9c9867067c6194ea9849e092c3354ce98d6a26be29586928fab339c67487d519a23042263cea106c226bc7114051898e01444924ea78b86230c4364ea5987a24a2751c07b03913a86163878f12593a7e11980b904411b7649486dd189d3a7635d87e89d3703146b64e9986c2206c4d389a2968b08844b58226966b10cc7204999968a2cd45ea8bd7179a2f044cc8bbe9d2f399421889109a7b0b1c15f8a0299fb1fec3c787f6990f08cc602c1ab04552b760db8db49267046456e44559266115244cc93318091e063c0889896572cac5c94c0991a22e5222ac4551811247e22a8d3c9233246461c891f190d320e48c8c8299032464640493199fa24c2738c0c91ce13a56063852f1249152606385491249151e0638547124930ae615892a9d271cbc7174e91918621146b74449957e14841ba84489c5b14ac4fa427b852a0b2413d4dc985aa38b26bdc2af1b91312e0568d7a908711e442146418c7e19043198c4a9d1f0db413e8c1a9beb2a744944dcd8e4237322d6c28f0b592b8625f8ae095ef0f146fa437386e60b041358af68f671ecc4964d279a4e249a746cb2115e93a2e12786b513693a263fe852d0fe1398e31b8e629d0f093c1268d299a52249a742c72f0e5a148a741c92501d625ac0724e81951e143273fc477083939f625887449cf704840e34e798d66192c6264cfb99f624c273bc84b108a107273ac929116212cc39f4e73898630c2738c0cb0a41373625f8dcc9cdf126c2d84e6d88f21082735c8f5105939a63798cd30b61399e2d685229ccb0ddc1bc85209cc339844924e6389e6387a730c0491501397e1ac833c8b5b0a2c14386350b59397605e80c10a4139263728c4e9807300c6024e2598ea31f267bc71d12510ae615c8e49126d2c564898a6912a32a2c59440e9924a03a44a88a7680cf019c04c81cc9537339c404c80919ee2c522cbce25153503fe07f85971249396e492804f14c1078e0f189268143028405281cc9cb3027405181cc9caf008400c8927049a2b524e4c55d1392157a6b0c6231ac1395634f8e510d25394e35a86929ca3192432385229c9f2c1458180ff1b7a2492721ce450fda1ff472141cb813a072a726ce450efe1fec7214e4b8e4e388a724cc9f167a328215ccca1193e0ae4723c92b0ede24a24d4cc9f1352328215dc2b9057624da59ecb3d057624aa722c7931c870b0c4964aa18e3e2a820e5c0a30395390620e89b10845246e495881f098a246a71fc54d0a962a3271ec849113538ee40f87fd0fed38e638a8e37956e229271ac66b13ca19a24bec50112f938ce492824d01d138c60a5814f0a4138be461889a9c5b0b0c49687931591098e13185a8813f072404f81ce9c57249c5df86e91c532f245ef4e27888201ec0e94c95927e115464a4ded9ab624fa4f0c81f124914ee29d8dec8e6f1cdc4f08a249c4b1fec4944e238fea27843f54ad183da2b42710c437084d387e3ce850909d52e2e220826f17152f962a28e1894172f945058bbf17913876161845115ad386e1138967043d38663cd881b1405273e4e78924889309e41608c1a83e3249c12681f1089202440f24e17818200ba6d7c78f1b5d12ae26184ab094d38562318cff0b61384e40084b30ab538463c78e0f8ffa1fb2706c0bd1c1505b611a816c832b06540cc89369c1702344674df5878616a44458df49a77115469d4e098a9a152c2914e07925a09bc4ab496581c62594072499f861a267c1854957925a0be44ab82f29c0b09bc2d44e038d6a19924f3c87713ce21c2700c091061937fe34d84fb0ab137f631f88f111c137ee325890311c137e62e883270b512a0e49687fb150537de0498091144537d62e885b09be71be43ac4df1847607226f7c5391bdb20043f64deb918637a638e8d6e9bcf148c42786f90e321d626f2c24f0cd928a62598a289bc7017c02c816e812f1bf404b80e29bc3377c02a81bb0b51377e49280f1010e03a21efc3df07d9360615f80b906a636026eecb85170e064c0cd85a89bb70d7c6ecc091060d2c8e2c78b22826b05ac09a816c9baf1c4c07bc8010fdd03d607a80f7126d375635b8c28949310c45244d2f814602740e341c5829e05aa0e1c1c503860e5a63cc5dd0b6123164628c789807) (ReplayFast.packedGroup 6 0x16a26b5c0c51ad53e7e25887409f3b20c44608aca9e6b399459a4ce79c121caa3eaccc719aa1f5479a8ce69f37151440f88f49f3321146b74f9791e230027cac09112c93e4e40b87270fe92b3e0578233159d23d63fd871d0fed23ce47a88f312713e4662b89d712d937f642289011bf9342633b8d089f1f2ebc5ed4f8d8db637ca734c90b1cd23a9a7c5c6350c6e148a7c4c96512493e1e38e88a69ed70a1c7b54f858bc22c8a6b7c7151add33a63258ce89f071acc3494f8185aa390a7bfc5390a5a32744924f7596e63dd230bc61718c13df6428841a9ef71bec7af4f7984a223927bacaf11ee9314627d8c50864f34c42d48ce1064e338a7bbc8ab0e2a229a7baca8b1b32282a6d4cc8b18fe324c6d44d758b0e35d26fccce119c634c46fc8aba99670abc1a68cb29edf13c44ac4f6d8dca1ec2315c62b0c5a16c21bec11506f93d965ea81fb17ad32ce0f4887713fa1bc42dd85b08933175c2d843d38e4e38ea1e8c517093216c21e6c9c90abe12d40b543c799660f3c78983c71eca3a547ba43c783560b5465983cf1e263d947bb8845079a0f1c1e883d3079e230c4df4c259eda16c24dfc1211eba3dbc68689bf184a21d443b85c5050224541338e709eef06ac7bb403d806200f27bbc2d5079a0f1c1e78f6f07463432535ca6b17b53c3e08b8dc691131c747874885910a222449c4f6b9ed6148a7b9c537095a156261ec4c1187933761168cdc9e6b29ec65f4b19963221ea696c78510363a22659c5391eca1e3c7b94b1597363cd2505cb9b018e2c52462ca0b11892f6e6598bda9553031c5cd8aa897cf32cc5f34a6f996629ba469c0c711a529ae0638b9b14d52c360638b9b16192a5e0638b9b152d2bc60638af0955f031c5cd8aae9a03031c5cd8d2c94d3031c5cd8a689227031c48944fd818e13f2545cb9b151529fe5cd80c714fd2ef65cd8d0081bb2e6c06e8ba997522ef247fca0b11fd21ee505887a997332cc65c4ba797362e9a5d2cb9b174932ee6598cba9ee73d947ba8f6502420f1c1e683cf108a3dca7bacec112513dce219839711da0b546fd8a4b124d3dc611c818702e1299645588390e2a2992628c80718a13dbe090843307413db649586f1185627443af4f6b951a3da62e0886c9ecf10a422284249ecb0f341e78f4a807b00f40174995884a265420e4f638cea31b27b0c11712293d7e4858ea69ebb048421983969eb7049c48a4f598a721a4a6d3ca0b1636369a7abca89177d3d565f08bab16153d4e40f8f518e4e1fba223c44708a639627a7c84515592c4658887809b7304646dc4c298d6a18cc6144d9f8e3a22726cecae918612a560908db8935332244d48c8a9417282c6ce890d1b3d282e54a89268e072f3c505448192521c0c2408a050e8907ee0ff81fb0b513d36226890d1d4d3d2e0d58b34973b045c0954b9b973606b45ce4dcb924e2f045e68dca9e9310c4165841c99430b542288f1e993f11d41658a488efb327c3be8ca09e3f3c7c20d4f47820a03927a2c05f0b513d0e6738f009e8309e42904f3f88a23c8279ecd3b1a951ca639187290a453cee1b88e1388a22942450c8b1114130de3518e1282ab055461b4f3795ca3cda5b2cb65161d1bae04782c50dd53ce629b88010e3e1fba255c5370e5212aa79bcad10b5201e40e84963861e258c1884f35818e37747278b149e4b09340628982958b09340a88235015e11dc1154ac386e210cc678492f956e22c457e81210462051c7924661925e031e5618ac50cc2031c4924f33976a2f24769409588a20252798c45105863a5a797c7fb1e5b1a2c4f14f2b9902325a794c43106e229244ca8424992b33ec64a4cf187ca33c2793c71b0e42148a792c05b15a13c8e22882c3086e107c4de8a4e9e430dc423a82d51a193c7e4dc84209e3b0dc459a492f925e13f478dcdbd15dd3c6649687fb09b93c5e0d68e7e9b371c7c6cd4f1588820f940908ee106ea0e7274fc4791d3d3c4e11881ab0e113a066d98e80838b00cc0e24c79864e1f5c63c4f11806e1d12787c4c31e19271e2d4826f138d376622c8dd89e1b14dc61e4f0b84fe11646ed4f09908a30ba783c31b010e268a782c549100214ec3fb80c513c13c0e3c08bdf17e53c064048d3693570c1c4d583089dff08c44e04efd83560dac219809f0762346277dc1e110113be60cf8dce9def045c1cb4ef58b6e18ac30a478197fe1e02587cbff161d1ef65ff87bc969f2ffc5a746cf97fe1b3a535cbff14d526de2208121072a26dc1cb4ef392063a9a3b0c27f0ec138ee2968e3a9de314b440087f698f331e42d4427384e6099a777c8450ec72304452410f861a0c2c1b082810ec50436087810d02e130c6495881f18613bb601a819b02d93b0e4008a8f1d861fb2775c1ab04662d124b3c47712cd3ba64a3841e9dcf249c35d85c30a0234a2719c925012238ca04dc31101360c1a619c23118653b9651085cd08913b8e40384b30ab10b1e15f82c70efd32c6492804f19613b860908231035201cc0e44edf83620b6c0468af89dbb047c1d9839c9a2b2f8c50586e91a293b6e22885c1124d3b6611189931bc93b5e219844d05aa06ac2134db988820722651cab710ae212c1cb49679b72259c6514e738e5239ca76ac4c50d6e2ce2769ca8917bd3b4639484c30cb528464368a1110dd3b3e3fd87130fe9153e6a98d55111a)) (q (ReplayFast.packedGroup 6 0x2c564768dfa86fb2efc4938bab16e62d8456c866115b62c520a6c14d06f9292e21b82c314951866493890d0c323aba58acb1516163a7a30cc2810cca024c187448389061862700c4511c0125ae0a88f1312d640ba831c44311da39024f0c5491cba27843f950618356274a599c52309861acc3f4465d8c663d8c32e4a238d6e249c51185c308ae240c2808c90959b08c45664b2d965a2cca82fc2e119b12b3672e8acc93a70b0c4e9505d8cde277462d4e2b9c562fca82dc807095a37fa82cc0510c3126ee4dd841c9d3f2d9423183291d3e415e5828b03123a04142f08f64a0ab13f456d5053992e0b866558ba485bf0b7c1708e711ff93f7616a8fdc9b6f051c6db50519a5a2bba808c43700f607327eec44d08353de60a38f789e3331cc5894ee1858619c41864dfb906637ea767c8171d9d3b4e5d58bb3160e3b4a75bccdb19d532a65c28197170d2c4e5898ca719521dbc6458bae9a032eac54b8b651eae34024ebc7fb1e32275c4bf4e9f96c22d946808ce999fe332e7ee8b84999301d40e94cbb9c6226d261ec01700263ada5a7c015001a3b8238cc719051e3ab24bbc69f19d124ce14289768a531c5c2948c3c8b5f06ac74f436f851e19342d741a786de069c4994919969e2462367c6cf12312d565a78b54965f1b3c5aa48ff91fe2cba596c8ff16592f9e65d8be697f332ec6654ba599763322595cb2b174d23464688ba68f7b2fe43de4b9197222e92486c90d08ba249a684cd09124d3fbe0d28e6e9ce739cc4954f058e263c12087c99f021d13e627c892c9f9740444964f6d9eda24b2483c6bd120d0f4e3c783d29f3323047cc4f7f8a923dfa562c1b715893cfe0d28f3e9eab0dac7f74ed19da224aa75dc47b1d753b2e2a28eca9717008400e8b8a9e1b0da40a483e51ae53b7e3c88fca98a331444964e8f8e3e3c32240c47309010db60558ede84f70db413d42c185823a3a37fc2810dfd3cce7998f548fab1f540f05027951a409a827c4c30d66326a826c7fb1b61412e793889e8d031a044438628896f06c403781c8895312dc254504980de2b9a68ec90b1a3922164428d549c07249c2858e02a08f10cc20e408b80e6022a822cfc71ab530ce0a38c329a03340458743bf877e0ef42d44fc79f8e354a821c72711354106493890b0d6621aa81fc6b3207b18cc349500597be2c42799d0051e652aa65548780a07706dc12688e4940b1d14502873ca07310cc81bce65083940d61188ef8991b205c64650338a6614dc291503188623902725c8171c9540be11881ab044d40b640d88f49cd302640e34d1d9a3a39a2815c431128a39da814c4d110dd343e2198d0ea04f3c9c7c685229cd7201c4578e6aa04b2a2c5835023849a06dc4c14e6b8d4e39aa810c7fb0e3a1fd2548c71d10362a4267cc47919f1352e69d8d371a96351c6ad8d57203f24fc80a4cf9836e3c9265cc9271216142c35d886b8b8634a2434c86b10d234a24a5c73519f105be0b8894b02dd32a66548cb8a03b053c4a45005a00a2f7a131c26306210d6e45786a706b5202e495881f1015406e4bd891aa0332c140828b02a02f1c7441c8acaa02b10d449e88ff15562cbc43d8858a0273a047d450118dc21f5c78c497785163f321cfc39f12ee0e6227cc4f90fb61eca5cec145173904265818107820e0422807ca8d14d940366138cc30b6127664ec86caa0172434481900985aa3c7a803c5dd056d3f6e7ed8924a00b1ba45e05003915620c44514b479aa6355453c83c507862d1a800ce1b136a02dc4284fff817a030472e81171d6d3e567ca89249ffb38c41104ffb836e11e478f49658122095c4b24d519aa220227fcc3c3073d284e3938a12902b247c6a5475d995e20543ae4fe39cca3d221cdc39b13720e5258acad916c23f8c54585e116293fde14089aa9feb111420f4ff39fbe16a27f8c0b911253fbe23c8ed69fdb324c6534feb924a3fa61268efe9fcf06a41154ed39eaa3b4a7f2c7fb0e3a1fb2195c36b1e950c8e6708ce300630c8c1958936805f00c460e802e9b470a6c6d14bf797ee1ef2196c32d18f137462268521128e3742131c09b00c6098a5c7cb8f1749284e44f8a131135064e0c985fa9fc72b645b08a8b14163f8661d891c9fbf021c196830894e310dc5384fdd89fe2e1a7e5c4f31f95329e6538cb89fb7095c3ab4fd98a923b027ebc1a508a2298a7eac7fb1c121dfa7e9c1af036214827e8c099014a267a7e7c0370e7d3f362998e0e9f9718dc6d24fc999c2338c193832b064606527cec7151f393f1e7d08d549f8b2a2c5da4ca39946227a7e1cacb114a2adc1cb4fc1833e2bf27dfca8b16153ef64d38b369f772adc44f4fb98b7622344fe4e6f88a239ba63cc7db18f13ede66a8fb5994e32e46624da99b5232e27b6c8ed1ed93ece22b8c909c2b3d942f08e149f632e145c38ddd0bae18aa7aacbb51ea9369e69d8d8b1b4d3d565df8e2b17923d527d7ccd515352cde188830d04ea2cda5f9cbf30f013eb65458bb517913eae0488e9c9b4f352c6ad893f1b4d0426084893694c7212c4228a629f531c9c6174975831201744ba426784f2099a7d3c83115953e964618fa519ed39be7328d0c955f2abc5874c919a3a39ba462cc0b1a7632444624fa59136227c55c883118ef2adc7ae4907920e31da7d1c84b108a3d2a7bcc23103563de27d0c3c3078a) (ReplayFast.packedGroup 6 0x38b27cdc3711096230c45042f585ea24b26cbc69f1b2d37c66f88928824b1e14826400f801e04927bbc63320ed3c663c38f8c9bfb1e246fe4dd99c6a249a0dec2d1037901de03b8dd880db0b6c0e080b500d936963d28da493bb249c4ee866c8aef093c2bb42a986c20aa20fdc67f03f523ae0d190488a830a742a0435b91d60d6a38cc2890e31359e00e80191bb93116011801f1bb91a5e2c9869693af22ec62243cd8aba08fc1e649c98d163e6a4c8c7f90fa1254e60a816e91cf23047bb48b791823fd2416c9d7125905761ce8d6702e1042e79f8929105900b60ae802d021520b619c83350d5226447a746a990962ab22c4cf191251117645b88e70b110ace2c789c8824f117448a8901024e3ef2158c92b0562254c15945898d5220b2247c9250b1e123c2c450eb84e22802874c05d02e5439e220826b217543961b886c0a1c70dd4360433f86860cfc1d750df84de0e7a75cc12108823ae454a41ef83de437a6b3c05b1acd43861b483af145511a6234847c9b430da423d82991b41437e03c81c6996f1c8465b455b89661aa42ad50738f0a41ca86ec545103e037a86dc8c11c7e410a4c0c23b024231844c081688ef71dec44f42f580f20c6c17a4e0d80e238320dec07103794366492835f01c9435e16a8ffaa1ab249c657863310f9434e3ce8e4a99d729ec6754ae5833e08c45724017802e00444a38451060d04ae0cf8157023204aa868c36106ae1fba867c8ab1139406e495871320353a8e119843703563a8a866c90d120a106a6d2c64f1b4935e64008d78a1970a0437d830a9bd3230c4228de8a193232c50850c794fe2fca862c07d00f628a2313c6270ce1379e2e08de680e708fc34f807302aa016a693c5c51a4d430e18b82751b0d43061a8893695931e3c5644de78f36379a838c3e51ded342e685892481e324940789070a17f01c429050bd8472073a033c23b15a2019c08d8954a17704845804cfd8e2633f2796c4511bb5297649486e5125222ac52e4f0f94361dee50a889c8ef30f9478746cd8ef61de43664d159d0a3cb2551c23515452f3e5d98dcb179e345285cc71d01ed32ee11a8cba83bf17142e181dea16f007c00c8087134e0c3285ac92b102e1c9c37d865a895f148c6be84ae9bb30c6c04380f101512aa655b88b102e129fe3308b2116f62e3c5da8a7f1e662aa213ec27d1bb1180625988b90c01397e1a28e5ea16710cc1b5841ca16324941ac80c5196142be03e80710f653d0e6fc8f429cfb123c24a87b29be31db473e4885910a354a037c06f1be142b61b483b119e142166399084934b24ac15589a50561233e03988ce8aef024c2bb80e29cf71a6c2208079047e39ea6cbc23f1b2d42ae75f82bf13c53d1662181351e892a46400879b152142a64d38956a14f0c341b0865aa14b24a4851c715156e0f94777503d88ee3152554c66116422dec5c78adb15163b4c5d58a97952e2aa4588cf57162136861f28da08ef732bc3bd86cc9c931514614459786e240f414b829d12520a6439885391b5e165c3c983db1c9142860ed82aa9adf14346b7504d8e2641326f8c1211be1409e3c9878f1dd1253e4a79026a07b0dc423b86c09d9f1e14767465d909e16aa2d9c5b30cb90aa61408753055130a635a903c85a71514614426785a6099a58ac78f162911fe5378be884bb097423f4faf91e225b2724cfd3208d331e49488071c9224a2033cad100ce16a24d7c69f135d095e12b8926987b331c7d7425592521c7c12a41258226049461e4e638a96398a4e6c9cd125107e60fe81f90b51427e1dc83fe95f3249402782572135060e0948182836306c457c509d9d0a1fda033c07500cd3ba60d28451083d38a65d98e2917e5321e2288ee883bb11dc0578c8682c7058c0ee82aaa137249484cc35f1f29352e66887d5182620244988d4aa12f24a425988b11e4e1cfa19ec3530679321e0ad8251190d3fd638a8ecd915620c44534bdf97be1ef20fdc67d1d9a07ea1dfcb05160604141df442d885a3fd21dfce4f077e0422829cc8120a5416e25885910ab514d629a905a90fb21f44935095835a260a849c8dd113529b646e8a6c9a4b006c00c801d1a4942466558be69a030dac226841e961b3404586908e98eb1dbc63a508f8dd22d92846c6e51eb9422e1f2908184624202651cca311351bfe24d86fea10721148414f73847e08d427d8f72a113249c2e1845714eb199453a866c84cf0a541335087815e35a2842c92b19121dbc7c75083924e240c2e18a3b1b7e115c53ac49314e942060908170a0ff33fc83ec329199541ee15b85d70f05371e1f281211b8d417e82f8cea8143093c0508982a0f310cc0d5841ca0ef1acc83a4c618476365a53ac875093629d42d8437d924a2bbc1be48ff87ca048422083a090b323fc42c44839256318425e8482a0eb1a6c7ac50738a8a40b2838c08701d53f2e7e584f90b6141be22188f11329417649386b30c664172691c3271f92348a700c2d51c0104260848b04a0db1314574506b898632da700c3571c012a1e2a28a8682f305e40b8506985863152833c24b20691a5e34b855c9b3b24ac49286b7103e367272fc0b11cbd401e6418c9695cf401c3c141bd837a2b9a82ec9270b6e19d482e4e0b928e382a832c92b12f61bbc25e89fa9d3f05442d74dfb878e3e923f4c6b3097e1fa24eec9dd0cdd)))) (q (q (q (ReplayFast.packedGroup 6 0x110410e802b1256151c10980732062147449288c10f4a3afc510884f201e173472e814311fe109c76d88812175033e1358e5c808724940218f46805701cc398821d0426151c0bd80730e620874109854703860ab4496903100560ab4496807303860a5c109820315d60fcc109821d055a24b4818863f00e6070c2a382c31baa0a5c575877901a2033a015cdef005618fc4fa402b842608748188073052e03dc01582190a8e080c10688010b9a36e408c8a21079601f47478569079908362908065152905ee10687311bde40c40bd8f4e841b24b410643f380f636e2156c0730e6208741098547041b36bc59a41c3843a084c0e18213043a3d3c81841c3925a3f6459a40f780e61cc42a380f6819f02d4496802b0432084c101829708920f9487e8779021a033c01a8dc282f322c488c4133886225e2039c20d125a110403941278e3a14ea039c073124a0834496821d0432084c101812712561c9c161841d02ea249c46089291f323c143d187a521463b3453683dd1eba09ac72e8fff0b9a045c0bc8b32824f01cc49280c5043a084c494871d0a76391420e817b11ba38ba039c20d125a08741099031108a01cc495892902662904106892d0e2a086410981271ce243dc47390e6824f049c7b085c50d6e43ea099c073125624a42608a410192032c38a820d125a086410982ad00e624ac49484c11482083449682190426151c10181c31ce22e7449384310266394a156c6b7185e13140e1910521f9070e4958715116e439c87b41338e2a1a6c54a8afd024204cc46088a6824f3d845ce81271a4d01ce4948ff50406084c106892d152a01f4090858308822bf4039821910021c740998845225505d621882c308a2109a039c073041a24b410c821304063fd454a844102422bf4494813380f2110455b88b11156057413781c2825f2a54220812100f2016c86f4127973a308a039c58f0b220834496821904261c144728e71025e28c448682190426083449688e51ce23d842e28117057e0d4c05c82030d6e3fd454a8441222601f403c8afd21f604cc039820d125a0afc1a9821904060fcc6bf8927134e25dc1564073908a230c8878a230c360f9409384ff125205d403984b5140d28c610c82130e0a083449688e51ce23d842e2811706a6163c2c8820319221adc7fa90fb08822bf451883f3124e25dc32582ad03f619b2648c21d0d8223a667b877a825f3d8448085c511d22e7409786b71463230c4228c9091d3249c3258e0291cb09ac13348e3925a0afc61f4705843a151c49490b910021c742b5856915262a3c65b85230e0a1b043bd43f38432084c13d83f31ce114763898a30841b0864109820d0a8e080c28e892511ca24a47f28547043a084c10c820d0406147449288e512523b044b54697830a310a28ec21d0a3a44bc06480cb04e5147628e869b124e08741098547166a394a28ec213040610cc09081c900fa249c897821d1eb6151c3fe8cf7066e1a5c20e8d0d0f1e192c486844d0fee20844088fa31b1223a447189390b8622ec43a851d114d311e493867d188d3e167c285a8a2630f34494512f843a084c59a912d9fb224a2614c69b185109ce16a8fee84d309a413950fb898a43ea895c2190a8e0f34874c3e511390ab660e82ad00c643a2894c09f02b93d6e05c821d04263d6a83bc72721b93d6e2a389291d823f944b5c793208d044e0898f5a91bf1cbc25343f38232374a0bdc92902f6230c89489250f1e24b446e88db11be11dc46183f320ee249c4b551298f1e24b446e8ea108ee1c744538ab7086241dc1b9892702a244a41ee844d053a4442515c4311f423fe4515811d0b5144a675088db11ba24943cd817b2252237c23b88c312d74224359896aa25311447858ddb05023a9a7fcc26f1ff105ee23b892902921e3c496892511ba37ac12886c106e60a747f3908b02f63ffa893c92d0862363a892c5a9182a00d40b649f793ee1d02891cd7d15421fba189c2c3134e0c4a4bcc44d12f1448623b896a9fab1a2c7ea4a5f889a297a249c66d0926199288fc90d12023c7a88ec231182d446e4238f18a2331c743bd51178a061f4c3e54c259256309c6618a851849445634c8e3f1f05444e0958c229a0706ac6814e538c96394a888c851084d443e42288c3114508de11b847ca21b207c3898ef09f2b09347ca510b902e44263c290208447093c359822290d7249c486886aa20f06fc7b04c5d98ba25ea882c5c521f5440e150803ca203214452450df956a437a7f3c2311fcd43fe3b6894ca1fb14841ba8f60960309ac58050fb9192184a66bc92b0eda335a3b0c2810ec143e67188892a1ef211487ac8c1113526ee4dd8420a1e70dac86fc5a90762437a178c0cf01a20bc2846c37108ee3d2a76dc90d089a3b6c4fe4e7d8b322212508c90d089a2842602c23118091ee6138908c898314342608cb689bb24b426e8e7d0f71397e1658e5e8b7f131446585bea1e30f9455a50ef8476160a876c451166d431e08e818502dd00fe01f8520a0ef0dc423b8a4a9ae705246b9504d951233fc4935049886606ac57e4c498a4612fc6244c6b80a2131463580e2965711dc56b4acd96562e14468877113132d844c48b86895f2a842574a7f833e2b324e6c9cd1ae129a65348a7e8cbb0a1c32e4f7394d2431a4d9c7fb1ee50b7e4d982dea05b1e148164ff58c7e) (ReplayFast.packedGroup 6 0x3d72523c903148d44462189110a2571e4c3c7841a9d6722fc7595125a10a446e7df8e4f1995427e0c8909ea23308a44c382249edb201c7b64e4787ca016a3eaccd10fa91e0e3c18928856f0adc7234be7a12226a45f351158cc2444e3128b60995b2dcc656510f85c22e944d4c9a9192507b611881ec931b11dc4c65107924a012c3ab498d9e7e263429c9105125a384467b48cf82a208c411542c5811e0b1446749a584ea26920b0c45121ad01060b08040a20b06dc70e51039f8a366474650ff88ee0dc41ee4aa78a1a30ba4c6c1a51e39099660a816504de09941ca4131924e0244553898d026112d625a89288cc319845c78b9113162f32500d0251e0643245448a00a1fb35cc5908aed15b208ec50c50fb831a2e3a833c8110ff21fda192c14720cd0c7e60a831f064a396287ac04f0c2543ce2268a70849300ac11541f5849207d404281e4a1bf251c6154755809e1d527adc8170f3a1faa6e2c92b102e3d6a61fc1f30ba528065df8fbe90c724a425988010e81027649682bf1b8a30fc04e85a890c321844318a00a19f10cc8134073924a151403944fd89fa2e3c5c8898b20a932b66b98b7b172218945b09054977b2ef46ea4caba14642a4367c999065e1b3a47fc8ff125920de145883691a735cc4694ba5995a2e925fcccad17f12f9e6568be6990732ac5fc4bbb99062eea64ccc83193132066408bba97c3320464c47bd97c21ef2864cbe117e52b365668bb6a1772b345dc40dd959a0372468c8d1176d42a64688bb8a147234406e4a0b94162c1a842ca0b16153a365058bb48cc319847464b218cc22c8227ec4fd1d1937d64b18df4a107051c8924f878c664452394c28f0e51312642a8f86952f14f46244a6994d22a5a4f0ce7113c11c9642387249f2f0f94604458d8a5a1632619c29918653e563c78f969a4f1e6c69349f793ee24a2543ca871249042e15f810a81ef03dc49448ad858604ca435c539217119761bc91068c9b3e54492414588a221aa088c64d0cb902fe0a28110811702fc04547978f2e22b2061c0c3220541ae38d911a801f055c00747178e2e41aa039c073124936c63898db0a0cb22c43bd496586ae25926eac9991ba9383611a8e0c8d9f2fdc3674dd59baa1b3a6cfc8b11b3d3ffe1af8f6e9f93249c5e08a89168135ce27e8b2086f70dec6b9432f924e2efc374832e9f071a6431986498a723e0a323c6470c92283a0c7cfc9031e06441914ffd84c205722dfc6b70b7d04b61188a2e822304b40884feda10a24a27f3c8010a72080a045c2cd01151c963928df29fb70f940aa83dc9fa700540068fd300dd281650289289f5704fc4aa4e07925a0c5c7034b3391962cca7cfc15521f9042e1a2810a9cbf008c72f4a73924a013c7ed432d925a177400d85b1065a29ca7bac27504b20c227b7c927124a02441268a131bc10b763c782dc98ab251462a4695925a0b0c85444498c661a542244f5b92561c4c8324e1d88ee38727a3c5490a72087a76dc5c321913b364619082985710cc68048ad8c9e3dba42ec83111591d0e42e885f0e8511a63988299068624a221fc2511fcd0d0e495897b129a232c25e8c2a847b10fc11e834308d13aae1bd84771d5537fe29c8dfe969324a425a8b489d5706ac14b4c3388f636024eac9d50abd22ee45d88a9114d19f60158c3283e719f40f98926852f0b0c14b4c3388f230ca74dcbbb18e6320272fc01d04ea0c4a72bc3e50242072403e91309ca710cc77447638e4e1d8a6fdc92d1c4237ea077c0f3008a03ba386c92b06a61c326b5c1471ad520de0f488371db5388613887b09433051c50c4e1588f63a6a2c6c6bb0b19349e75f878f1a4e258a706c1511325380e428847715f537d6187895f01262434332458d898a207c2c644e592561c9c272462596e618945114dd5979e2fda6e1c2311ff936e621089bd083d36761b0881f1f112a761388a9c8433046c10c81ce9aff3dd45854d4b921a4222693c3171259325e2288c9699d7249c04484c103c9325e1618fbc9923230c4534a9f90522a7a61ac41d10960dc487a4bd1858614844288e0c97772eec5e889a9192d308e66f8e5e8e5324ac40f86f70e52196a5f1c8cb1d55005e1af809104f2005a5e6c66115b51b8e3718928973b24ac38a86ee950f013c1ac8f8894db0b542cf4a31871a0e3c0b746e392f63e7c37149f793ee37d23b6cdf10eda12c44fb44e59256202c46484e51235288e5bd8b8e942b24b4338895694273eac4934a0f9d0a2a347174a0990960dec4f3410b821630d24fac79305aa278a498c0210046007421890f291ff33446608cc519b633ac44c81e1126234ec6068d4a91cf0a6445bc9291e9d22063898a8690e321c450a886e8ef311341b58ae28e0b2324509432f979a2f8a054c0fd065e02a2355d0191c29164674a8127141e42e22c1c71d0405158e38e90ce8a8f24ac644876f1fd9130604c80a506191126355869287e71ff40f3c4fb0ac5043610c810d03cd0f2e06f87fd0e5e1a2c3f842ad8e3a3e9a14bc44d1c41087625d90fe843304dc09d81708427395c493420d902e2672101c7ef141e1fb20f6c12100b5070e08f81ec82f7288478241198e4e43da015c92900560dc4354402b805624a2039c92b098a3672015c073067600aa07bc807141100ae03987310a762004015892b00e61cc483582ad125a)) (q (ReplayFast.packedGroup 6 0x3e0c49342ff85a602247d7892a85a737fc17f82d308ee24b41618f2885a70b4c49342ff925a0b0c49282511bfe11dc17f430399b6357c49f851b1a7a216217fc089124a0bfc0278dff125a29f4492835f060a3e2217fc92d058637fc17f892d08620dc423b899485ff24b41618dff08ee24a46ff892d14fa0224218830304d60bfc4ab43039bfe24b453e8925220201244958727124e18cc04488170df60c0c1828f89049e2af46424d8f8a36216266ccbfd19aa300c66c8d8e9bff05e44944ded99aa0a447da48d3831a234a6d3cbe905c2300c6528d8f981633ec6d348c597d2329460188c49b1737b428d4d3f99da369a64ac859192a146a69ec4351a77303c67683b51a85349e69b8cda98eb32244958bd318ea3202676cd3b1819336e69d8d4c99b3336c6764bfd99b22ff268accd919d92c6e8518b4081bb03745a04b19a146266258bcd8b162d27ee6c58b1a8a37362c58c42658fd6146c3f6416782ce09924a6c9fb129930864cf8c2099fb2a348994837850e20da3b6c00d1c15087610e892a8e831d0449446998eda24a21d4c69907511e2e3c5892c88570b0c21547299eda24b214ec28d0e5108de235823680830a740204a0b87d2427a0fac1f5124d0b160d182c48cbb3174505423d87ce08f2145c14b0cb90446145811098bb19847464169a0ca05a47dd4577924e242c2bb4c29835642ca4a9c26f12a52b8667b8ae1106238ba469c8d3171d304e5378bfa86c724a46398362966f42d44954ae194e6438c0f34abd924e242c8148c5c94e702244b4ce8312511fe649386331a291b8e40086e28eab3c8c66241e7925602240f390b4817f06fc05f459b92d242722ccce7d0b36166221ec2cb21e90f8e8429004877b207c67e892d068a34f469f423787c610f41a5823681132f5c4c68088876f0ef40ed83b72182349a385c271073118f604687548a3b03747e4434590060d1428e463b98e624a44958c890ede414a2a3c92d086236446c7436398fa151a12ec36304b913064d3830884af0b0c53e413184ae04c21e5c755124902261e5802b01123ddc4938a730d6e38b431d863d1d0a2b84507408997ae0f2c0158a73011224b479d845111861adc83a863b0c7a2b8c7428ab8863f08d449682c30862381c6a0420590221fe43f741e399a2304a0b6c1891ff902264948dff1e762f5c22890d7028e06dc1e58c290a8a1c743fd8fe51fee037c4fa87910f1a022478f846d08ce08143bd8ab7183e078c6928b37063e05b401b88c31c7a2a5a0f1c535157a15ac3854089811213040f14ffd863e2cda614cdff0a8a30a27fbc36106a6037a6ffc3cb17ae00ac539495387160e1c4a94c13982626a466c4c8399a22ff45f48cd914f632fc3c349a9990626a45fc45a3960a168c5814ccd977e249c6d48ca71bfe2c3439ec34d0e7921a666688689d4b10cc11d81211a323ff47ae43cb97ae3cec0f38451036e435c495872711020f2c29c87271c1e3a921e5c92d07953fd645784c88ebb1d744954a6b991224ac494876f14d51b2e644892b200e1b2a7adc0890636267a7a8c00f224d3cee79d8bd700563fd45394c21984224aa79dc92b1e031c9c4228e2e9843432c853494d929a1d7c1b08ff6807f337c01f4bd79eee249a5ead07b20bd20266108c4283c30784780402397ae07cc5ea40218046008415b429185220abc3c1401b8032006c15b46cb85c231d43c34577a05215dc36547d58faa202239ece4f15cd10ee230843b0e79231667d8d8b11893236646892a8f670db479a454b8a963d6a3c5c4f30f161eca2d9ce0902490ea615783a90b65259651087ec83cf14e40f389270c6643a21f9c9651249079e49481e71e76184433e8479100e41dc7a890fb124a0d8401583f31c6519f6125802b028e30120f3c6111e7624ac33e8af91086079a33ec611125219f479d41e78c76079a33ec5350cfa43ee38e870a984b249c4818c24a04b409489c4f3ba1d224b487d863f035a18cc79d8926a1f743a44948633124e114431f81ad125a294435450e98c2241d2872cb7b21f540a6493890b1985345665789dc893f127c814470b8a7218ec70743cb8e4e230408c8ab91c25079e29c83cb0ffa15a42b981e70e160f5c68a463b8c7641d2871c29908ea4392402c8c1201d1da66538bf88e8320143b487409f5f14e402f4f69925a1e247d74f23856e329a6ffcca71b521df46ff4e838e3a3f9a714c5771bb126868038ba48f0f31f44d047258f0e1c926ffc91d161923961bb88e49bc703fc2d44db18532438a6d6c44d06d6109207fc925010e03fc07249a19932443a04ecde301390fce1eb83f29103230471e43f38ffa14e434d83f31bfd1d263d289031442213c7b443518e921d3c3f740fd924a021c07e835101c901660d28f2280af2004510888080a7015c02980591b59017e3cd8db080af268402f80571b5b24940488e8287b3212c1ec889a934305a41f288c9156e26844944d9d956e43a2578cb73195a2bc488143f381f20fca2d0cd9d068516662cc8a790b4222125d2cdad17492a265448e28a2732a24781496d8f0a25b24e3cedd138d3ebe7d7892ca16b230485a442b888a10ac4885137865e2eac5e7513598fa2f820f3c69b03cd43d621889949363014487a4309861226c418751338a4616aa595c2c3165536c64008db09b77124c6dd512f87ca) (ReplayFast.packedGroup 6 0x51c09087b91d4a42044e6806d02ee05fc0be82bb05163d04155456585760d9a2a1c01d0af6051c55182350302310a1acc445121a079c23c84770496249c2a6824f022e1fec4f187910f1a119c236857b046a051c40f8f5322460d6431a88490b8215946618a850ec6275c33688af195e183c4178e590f4e3c446214461803a0ef423c8477022e079c49588c1103e037c29f85430a922a345518763049e092c4938f950a9a24a44eb87fb1e5e22bc3ae89f50c6a1704336890d087310cc48843bd925200740f38117071b3d2c3c78d031d91045e67b811712510e1e0498c20822f045c05a801d071a045c202846708da0ef42bd8129828e08bc49682c3046a051c1f78a1512a60e1c094438d822e0e321dec92b118215ec08b831f071b187c05ac0b5016e399218fc84b125a0b0c11a814708ee101471c8d251c0e431c34a85a902530e2c03681c51cc9045e3148129081a102400e847908ce11b449682c30af608d40a381e71a4a381c1de82f107de0a0c18c8a1504d61184007c54915d638640078117063e449c7e880d108720e3460b4461803a18a423684670af6051c11a847708f204a4204892d0586381c1de83ef05e20a0c50a8271063221144eb840d03ce2a8c0dc824f0496249c2a6890308c216ce29f85430b66249c6f388b48b67267c04983591d521e8c3398d891322278a230c24b124e09c418c82c30af608d40f3838f840a38644cf80931d5219ec6578439115e1ffc1c6838f1f9e305a1dec01d0af608d40a381e7043b24ac40f88c1077a08742a48aa30372093c1258c24877b051c85283bd218e420a094c629132e24b4538801d125a10ac314857b08020bc400e8beb08c215ec5b08c6f15da13f48548451065e2fdc655862908f233cc23b8d630252350c4968a7b198208d40a381e707ff24ac63a881f118229bc10e82ad1a6634945a3863b17f6300c6058b1710b2146c49f8d5b1e7a33ec6528cb919a10bc649682c3046a051c69283ef07fe08bc0c382f1188609ac0688f5115d50ffe49682c31c0e051c11a8d2508ce11b450a8d930ce209ac404912710f200cc00790be87df349449682c307de0fa40c590c70b66310c893869507fe00dc4018271167a2812314c57b0c3e18a4334c0b7125a0b0c11a81470862444413582f08c5300742bd8577028e104470d861f0807100c49682c3046a051c69282f104d62bac007828b224e05dc0688c4285e3349449682c305e1187e00e8547828e04b2178c2f10d2e1a52094c57b0c3e0fec13f8547017f11344968235028e349421880bf02522bac13586948a8f007431484791546092c2a34629803a2a8c125892d0c3e08d44c281bf03820e6c2a3c9270c3e09fc1fd892d089a0b0c2bd8235028e079c1d5cd250ef2240c09489a70a8e36343d183591b0e42e2094c12907660eaa30fc92d058615ec11a814703ce24ac30f83458a920d146928779214a431c893461f925624b40f3801d0bf32a8c127824b124e230440f8cd70ef218e461245b39a4a28c434a45ad903e14b46ba457b803a15ec0db89671bfd04ae732812a8af715ec4938f95211a15ec49381e71dbe16b474285b3108e38ba2d9c57b124e079c76f85ad1d0a399c3bd86bb0b86230c6c284bf0bf2187a2cbc3631aa115ee2bd89290e3a3e6a077c35f012203ba2bdc9291bd224a42bb847702f115de834892c8a9b1afc4108eb28a97364c89344af8ad212ba234c467085e1082230cd7307e731bc57643a98ae615ec337439b99be36021bdcd63127d0d6649385491afa3a2c2e08d28866714b485c43039afa280a169ca8d1135079e00e816398de2492058c431128a26ea044d09117ce1dbc712401d8162022400e835881f334cc18140b181f200740b1801d0162022429c872a82c7165c49540b181f202c404490e3166e01441f940b181f22b840448371124a00743c289270c6602c40f3814907ca431c169892b07f2013c494906b22123f9470483610a9238fc2d5812302c6258472d416382c62a64850839a85a702c4044801d221624a20f3c08912161e142cb81e70b5a24ac6468b3719ce205c37d8f9308c21c9442386d9222e1ea43d583a90b6102c60448927121600747318633124a03e43c280b107ca438c4958b37102e1bec4608051222e0b4c23a837b066615dc23442d3925241ac7b582d281f3007404480f906b341cc49440f98112007407c8af912562cdc393888100a20fcc395854b0a9a283a07cc925011200742d9804f01f224a4493890b0c661e1438e906b22123f941b0880d1032152471f8e090ef622ec2e088af195e38a43fc40f98b6624a404489271216007431989250e3a1dec45788a901f2203440c87e3195e09442248a8711e61f3449c80930c5219a44328867113503e638e801d0112249c731877b115222bc48589250f0a23d42a6900f117e094400e87fb124a0d64058804f124e18cc0448a870dfa024c07c8dd90ce61b344208cae8b67022400e892b0e4e220449482d3a0d616ca0f3c72f0e5a398c733401d8112079c40d8545125242e4421801c83cf007457c81e6803b022465c81e7003a438c539401d925a079c218801d05a624a438e8147218e0bfe55b877a803b0bfc00e826f0d290bfe492804f01122584820809300562a020c1cc15030616a2169c2d31d9624a417f895704962494027909892af))) (q (q (ReplayFast.packedGroup 6 0x6ac21b892b12521c5c161903d1b7226ec425890d1196016449388010e261acc2e18edb0d321bdc7288a7489db2b642768fbe8a632f7c19485308af7401467f84bc8acb02a44958a651251158e8268aae87c72eac56c817717662f242b1834d06aa41341f14563975605dc5d98bc916e62f3466591250ac50f8e48e83e28ac729a42a1c6ab200914c65ef87bd19fe332c7df44ed9876421489284e586aa247225ecbab16e6401483e8a6889333efc8268b6482ff02a40bf845d9062158c494417f82fe02a41dbc92d125611dc1d088cb22422494262829d076e016449343b7924a207c29684c51196170c2c686bb1af641a48308a11106e212c48686f119662cfa1d0ceab12590dbe11782b3204a366432e417f925202a4495817f06b3232480b417f925a1104494892b024208c45a783e502a205fc723835903ab067c7e081eb03aa3cdc520826f124a09345a2911908d611c40608f0506ea0edc1d04359924e24a4495871304620f94090815102fe05ac25a880101520b264fb8767211623248908925098a1aec77a85ac83b72474842417f925624a43898801046224b405488b9096612ac627876b0e82218c42d81db125220043898c4f10be12cc43088b90a2a1b74255817f04fb1b8c6b085b70ba607cc82441db924e3ae403e81db03ff11ec52183590e6e3c1422e89251d2a3a8451085591bae43442e686a3103a1d343a58e5d04fa2a7a0edc19f02a208c449588c912e62d14127892503fe131461841d588f605441f28441169e08c4090819f1f8240d44c981d51e6e032c13783751f3e0e84164829f03b6306a0ffc925098a14b440f81fe82ff0dbc0a640a9893205fc05481ad125a24ac4948717097a0b0c38b81ad0882327c1b88db9121a1c4c6f7805921e6249c2e18e511196138225ec8c90e2a2ae47098647124d126649680a9035a05fc12d892b12522004245817f211a24a4495848d91122012245c48b091a1dfa12dc479074a061a0bfc0a902fe192c49386510ca624ac49487171a0a2a9c29c88011e7e2592045c25b011505fe4948f4f08ee24b40bf80a9091f06b422bc2310e110e8e4658a46815302a401583a3015224b42208d33198224ac5d58ad902ee2ecc59088d1179e2dcc5f58bbd17ee31d4537908d1ac6115c4b782c319e624a431d8727143e16445228b6119a224945a78bcd08c329ec5fe80c1194a300c74b8cfb01f2114469b822f0b2d115e49680a907460ef60d58e95088224ac16190471e3e0de41bb890d1cba2d3c82489251c62131440f84e5205e093c0ec8c470b090e9606480cb1fc50e8e4958929074602a4496817f82fe08e21d1c7151e110ace89c822e847311041f2812121ce05441188b4f03da05ac01383751e2a06a41cb8aa5013e38120bfc92902fe24aa0ffc925091e0aca0bfc4ab119222c4624817a82ab0b0c61a414d89da148a054c17f211a05fc23b817f125a439c0ff892912560d3c38b80c3125224b40ff817f21ce02a2061ca410e26200429c892512ca0b142e6815514fd02a6495834f0e2e3aec49285bf00ad022e11e83e51716053487381210882022c0aa8521018642b4568808500f207bc11c80a921c10d6652189871fd50d3e220819f169e370a190c58d20350c2e38b88c91ade14c462641ff82fe24b40ff812104620f940a88539124e39e402d908b0d6624ac46485c3120636fc24985c30d661a4c22b870f03f639ec27f41ff925a05fc49589290e2a2324493844102a20f940908231014a21142e189031d2204be24d887500b63c4c1ea8cf1072e20047d08fb904e237c424c40a587ca24ac49489b704e202944588b4a814b11041b48cf107ca2e2c5a7823121ce04840a8892b02d604bc0ae81a90bae01e46978029004a071c0ff8099014a0c2c521820714ed0c2e1b4892b0e2a249c1118fdb07460e94185892b0e2a23244938d21102e27742db8b9c861726ac263830a82ff24a4496817f05860aee7eb8aac85172374761417f925205fc7a7422f977e2f244938f0320fe28020bfcbab15b205dc5d98bbf1792249c49589290e2a358c660876f191231cc59088d116322f3c5aa8bd314de24b42208d3316e606ac11789270b861c5446484410d660b0c309817f08f2086c55c889f10d62adc4008f590e9e04841cb8a9d1b2d08be5f58bf70c76061c23c8a1f058633cc5228b6110022224577837d02422bf41188bcd1fda027c556884b14c62a3448690d30a6633443bf90f317fa12246a18dd90cfe44940f3c54f21920d8c47f4187835611040968b4f029e052c7328c4a82ff06ac6148f1f1cee352a0bbcb212229059633d8de4822f12f44a640d199f6329468a8d310eaa335200ec01d19ed03367e382b71816329c58b81e31929007600e837100db212c717401d99ee0ef423c811703ce24a43fd89f513c61e3c21c8117077a24a43fd8477003a15242308ff70af6051c11a8d2508ce11b4200844500da00dc06880cd14ba3c3c55b90c702ee061c0c58e5902ca0e5c13883210aca3c420bbcab7210101b61de84770af601b455b898080db24a4787401d822e079c1de847912521fec4f1878f13ea10e42bd8147077a24a423b846108ce11b42228f0f156e00741a78e592101007600e83bd022e11dc49487fb0a8600dc52e846d0af6051c1178467088a2a8c1ac8f0f08c22adc0198929046a) (ReplayFast.packedGroup 6 0x3a6c7958c7d06de324c6418c030c7a2aa4787463d8312061406644fd88f218f21e0c92d198229ec6d3410397562bbc27e8bb3177e2f244938ad9164223445e7892517be1ef40bf90848203354c6aa8b431f8e0f04080810283b72eac57784fd17662f244928ad903b63c0c86485e11eca4064842412b818204aa31ec92504a206ac31e8f350e0b03040ac898e884324ac38281cb0866014c180d0b1035611e4180430584622862180c30506021082382c70512d104ae05e812b1cb9076e27e8bb315b22f2478190c90046076a382c92500a61bfe49482310b222aca0e5c92512560d7c02986ff125624940158df71961039659281cb01c91bfe0298231124a2acc4948801124a24ac74a80c5017a0304422871d1d822a3c093892d1c5e1104494880102420f941ba8ee504720e5c1438271212d18f64928251017a18f2029c05312511b8e06091068d97234458c461f9a8634cc4d08ca519f63cf460784330d7e2c5c2eb88590c3e362a349c84b137a2ab232ec5391fc9187e2a78a79013e08fc82d45d3847e1a7c0b8457b886606ac23c871d0a5a390c68040a9888209ec2bd40538d2606ac02980a90b7f053c0a590de8af72d3c71840a9815219742df869308f21c740d582310242014c3bc8c2b125a39144998db3151a22746ce810583da3bf2054c1790cb9014e2df80531a861a4c21981ab08f211dc400871d118605e411880a91b9a208c199852d1466390c40d86ab125a04140e18e531fae325c1ec8c0903d9041656c8b21175623440bb8bcf163231cc5aa8c8b16e62d845e68bb3124e2efc0828563979214c474d410597562b6459088d102ee2f3c5b98b61179a2ecc5df8bc9124e14c42df8479103633446de81ab04620484219809f08ee358c6798d33125a330453d8a6f18e62fa46018105124e1aec2be8c9a820b2bb42e9857b0d7d02a62df847708f205e438e846708da014c49280a90d2a005c1af80910d3224b435585371d263e047eb40a995de249434981ab0b7e11dc23c81790462343c03e81210866027c461871d1002358c679846708da350c56c8b21175623440bb8bcf16322dcc4938bbf0152187c48c8bbb0d2a33442b189330d96212c5468537095a3a3c50d8ca30abe014455b8d19154a09840ae85a9042e082c08246cb8b7e11dc55646bf9a66268463e8ca5192633ec07c8f3d1a6e303c54d8b1719aa2164662851b194e24fc00d90448d571c74351c9330d2d1a662288433046206ac0e1904903d62d3c7188c971dc20fa40f64697951a2ab2082c10501d9158e5778925035604842198231013e2d846998bab125a330453d8a6f18e62fa463e87871806329467d80f91e7a34dc6078a9b162e335442c8cc50a362c4c49f8d5b1aa62d0c7e3854f077e359c2b1469591861c7440082030a6e14cc80746939e9e197623b85bf8b7e423432e867b9bd224a232ec6350b7d194e4928045020a4362328c121225118d61b8912f158609841f28121086606ac0a88231225118a61708ba50042006c7b28f028207040c49b460f849e26c22e9cad90c1d16fe45b81ab166a212c2cbcaad125112f654d907b1f6d12665828b031c9e167457343e3915222f450d43a38dfe3bca1becbab168e29e46b3849886df36ac5f342d3886637242e940a997562bbc5df8b7315b22d845e68629124a05dc5d98bc9124e40141f18cff0b4612f2029c92b015218d423c847705f61c141d1892b0c6a11e405484770e4e24cc0d5805318561e4c6d982d285f71e1472542d38e4e2a34617405399a20e8c2198d33125616fc31a847901521ff423b872714662bbc49289331ac633cc233846d15b22c845d588d102ee2fac5de8bcf17ee31d40d58c8917662dcc6a182d316c208c457e8121179a0dbc803808900a60df404f8bbf18fe324c2c48bf903c62ff444c8cfb1e7a03e46078d37162e216428d893f1ab6354c6aa8b430a9e3f1c09f888d077e41346b38df914d630f2029cbab02ee2ecc5f58b7316c22f341b781ab08662bf411889251256232422881c303d6165c2288121046210cc670818f064e0c8c02983e905f642041ec89108b2f165c65f82c31c262b4c74b83d90c8f03047f445979a6633446448b21175623440bb8bcf17ee401c5de84ab98ea24ac04486cb17fa300c6528cfb01f234dc2cb42d38e4e232425582d28c6b18d4323892b074616fc7a587270462232c0d583d91689191e2e1892b1196249426286bb0c2518d649585bf07463d2c1bc8377086606ac05484ed924e29343c982db0ffa1c9c4f08dc287c72eac5b08b7315b22f34276817717662f24802832907c518a67df8d9909d9187e5d58ad902ee2ecc5e48b2111a22f3c5ef87bd02fe35fa307c92515da36f46bf45bf925602a41d185bf211a183c29c8fa90ffa1c9c3bf89330f1a2124599460f85aa11e421985d383561c9c61a45bf8746249c49585bf08a206942198dc91b7116fe7d48dc91096394a1b7caef14020dbc2d6cb051606393c2ce8cca874721142df892b0b8216fc2d680a912562b247aa83a28b832f8c49243a38c961acc1d18f7b1d9a0a042288a6c8b7f16fc08cc92b023116fe2d680a91256249c79f8ac88b5b24ac2d681188b6f1c9c3fe878f202516b623b892b0aca0f4c05445658462054449281ab168905fe2d186aa815324ac05487050aca24b40bf80a908ee)) (q (ReplayFast.packedGroup 6 0x76c6408c7d19322f9c6418c030e1208ae6448751139a09c47e18f5d109222cc25a84ad0456383c0c4863c83c30d8c0f04107924a24a40178053020e062e564878f0356062a083c1ab020d062e7828304820f00bc49690a51e0208c454a807d0882048404f8afd12522004017892500a6018e1288147169e1c4c031812108822c0403e8929100212cc86283051d2a030472e855906ea41c42ff90ea80c707b48408c1f047216a40c58a19119e09bc29c899d08e211ac1cb839521a244c41ba826d020e360c530402f805e014c494806304c60ad621981ab06563d5468087930cba049c2bd8275860a2492131c2631eaa00ba131c92900c60614031878f1252014c0e5cec91fb224941188ab2830b1e3c32e4063805e018c054c7791259018e017892d1256018c13d81850882014c01fc1a71ce202a45a7803e80c724a4029892b030a011c01783fb0396017613f882305560af402e806304c624a438e88b110c5098e090822b8462051c0b94185925a00bc3bc8185005e014c026c1a7125a24ac13d8441169e148449583fb009a0a6c3864185845624a44968441005e14b44008185003f007c03c871d217242ac74c8121046239a20c2c92b005e014c1158929152209fc400852d034e24b422083fb07621c7485c8823215604841188147169e42b401489290e3a200473a8d9f04e209d2014c2ff0a42013463882ab005244740b983eb030a305413182b5088d0bfe1358afe84eb212c1cf422b80a600bc0c1c92b124a013c49683fb04a206ac2208121126208c40a3809f030505f60d382510e0a3152017c02f08f205f413a89290456423410acdcd0d5505f60178479045614b413a89290e3a390c0be892b125a114419990c31fae069402c843300a624bc44e417d805e11e4029822b005e09d449689290e6e208c296871d1c862efc6798cd10ab624ac387817d0666085417f417d87b6265c0be455b824224b453d822b0a5a24a44008cc104ea31cc6a18c8b1a662b645908bab0d9623445f58231211a06ac5978d0f1ac601f462c817916c21984257cbb3179e2f245fb8e9b1e5629bc5f48c030c3e3c0c011904d0f0629e41e04275805e24a4115827507f311e4274427592523d3c13a847b005d0ac649682bf08820bd447185a884eb08ac158892d005e24a44958be510022114257882306661c747cb90ab042b200429581210882014c10a8231028e44748408afd013e2a5425a8c19182a01f413a90c3140e059c4b1890d0d061a1462342b1805e24a4158847b1e9d0ac64968053028e24a4158824b1dfe37a411c8f4e856308ac49488010e3a278c199892d00a600bc49589271e9e24a438e8801028e08c4090844107f20f541e483db16020e5c138826f1cea05ac32884b503521cfc2e3804d111e0aa43a4402f835624a40178f1d166a1aa2017c929005e3d3a0b3c09f0432016c7c29130805f014c115802f125224ac0b390e309d1059e029892b125a059c1a9829902fa014c4bb867d124d05f611882b082cf014c4948801125a208c257844102920f94090892b005608c4845911d119e027c0be8167134a3052158c44102920f94090892b013e2c7c7238c1702e216a40b38275056112be38e852b15260ccc52b856b0ad228f44d7402f9252014c1188985005e12bc78e8b351a1e0ddc1bc80651ce214842e386aa895f08ac49480530462261474a802f1a1e0484219809f09d2032c0648e65028e24ac6db89271b6212bc422871d09ae01fc040803b113a00e655b911d03da00e226bc231024210cc68782ef11863f0a257c797125212cc45886930b56044603e8d0e805f322c6398beb15b22c845d588d100a608ac6de814704622d1457688d3179e2fdc79586cb165e3a6c6db8bbf17662f244938985024200bc66889291a8624b4660844114f62d3c53786290ab608c4496892b00a608ac6db8927130a24a47a78231152a01f42208b4f1d2a014c0a389291002395c11c84b3145a17f408884af019636c2257c929116212cc19984d71b4a12ba2adcf1d166a0e9479a8d631096009c2108c09223913a62968ec0884334cc67983331002153446288110a5a354c6aa842111162234591855a805f08ac494874d125608ac494872b0e6e1d5449687211e920de416581210a5610cc029802b0cfa41241188147169e20044938d0f1d1640e466f850b00fa013401784e918b228b40fd868510f91c8602989290eaa24ac395822b0e6e438c4968f49109633bc390871b0a5600ac33e8231028e249c7458e548eab08ac49480530e561d3e38b87368e9b14b4816473790360cca2d5c84519de3b8c3908f270bfa28e42d5472b84561c9654889288e2f051c0d5812d0192032c79a469392521c6c07b44218b3230dc442422b8356014c0e5892508421c5c387892904a208c40a3822b0d261c742198f0f156e34647ae82610ca11c5e0e586350e1f24a484681788e13048421981f71926350c6998ca703c633ec79e80f9181e34dc58b87d510b23e3c28d893f1ab62d0c7e381090ba21c220fbc2b7057207dc85e470992260df231ecfc7078110860158421124a24ac0298231156618f4095c017025518f65df81cb035608c402989251256013c219812108420d7c12880e52242358c27e8cf3028e2fac6a18c8b1a662b645908bab0d9624a4639871d165e05e45b0810303b6) (ReplayFast.packedGroup 6 0x10c65f8093028a29421d1c0fd12521c741a38479126614dc34b43699352329c3be836795b233341b1cca700423ec21a8ccd11a66078c6628cfb19aa336407c8d531aaa22341e28f42868f24a438e88c315722cd20bbcad902ee2bc4169cfc50b59040e846845c81fb24b407e8e1d12521c7407e815105a603f4493802f0c7211dc081852d1e8e249412782511d9a24b407e829f88ee22b2081c92905a6040c17f829f0262249c017863901fa0cfe23b8801125a2a4c3f787ed0406391446d8ad70b8622b47a6875311860e8c380863109c60c2c53a824f205d0c2e49484b10902275217fc92918a50b4e07e82b188ee24b41618a48853f249c7bb802e820703f44968e1d01fa00bc081829f12490a86493867709262d44050429f924e11d40628f771e25040e08180fd125a00bc0bec9270d7624a42968d79124e170c31c82cb08ea2b5c6d0890d108a230c53a410381fa040664f892c81fb24a47a7810302021144496845d086224a40be871d058603f46b180951c2611a4236817910960de41bb88c318120f641368beb18e62b645908b610cc242a458c8b2f125a1de46a182c308a23d6c69989290e3a20046798a7b19a233046de8823066628cc8618c8b1bba08345768c5d0e062fdc6408a6f17d2300c35f8f7302db2dcc1189081163a05b2136c925041b093472e8efe820324a40be8101155a04c638e828a8203165c08180fd17d633440be845d125a1de46a1820d124a0d7c5778c73005e249c3748ad916422efc58d8b2f086234cc6798a7b0586358c6608929109639dc215846708da05e45b08661215244dc5fb8c8114de2fa4601825d1c5631f43c38c99194a33ec79e8c0f162e098c42c81310a362dcc49f804f04a2025c494817d1d2a42e407e845d125a040c3bc8431058639dc10082171a6633cc53d8cd119822fac639802f124e1ba456c8b21177e2c6c597817916c21984854913717ee32045378be91806350c461871d1002358c63e8787194a33ec07c8f3d1a6e303c77d8b1710b2146c49f8d5b1aa635541e2888d20f6329c6498121191609b204bcd5b0dfa025c08042639ace311468b8c3b20f62d1c1e0425d95de249462e823d9c9e4064084812103b50836017892712521c74400892d1b9a278c35d8aad03f3212c5468a51091205120bec479125a10c416181499cee165a098cd33125a29ec6608c7315b22c848548b19165e44dc5fb8c8114de2fa46018bbf124e24a45e68fc51c5631f43c38c99194a33ec07c8d371df62c4c5868107960a2c0c72784990b3a153c1e040199a661e1c35f8ca5003233ec5a38d3e8207040c4948694820724a47a78479125a24a47a486a881fb24b401789291e9e1a6c556884b1092211c70983f1207e249a07dc92d0f1e1ca2017c92918a600ba04ec6210b6a1802045c90d1411014e00d81f9057100be081802f06c60126494857b065500f64008a410e2a249c0a38231024211040d38903214a26dc88e805304d62a742eb809f00f239c44bd81ad038e0d1c623402f820601241b58433007a00bc2268dc90356107a029c1470462307c0f68e05136d01261a8908d08ee014c0818049124a00f40178ac902923c3414f82a1020d01260818369125a0124161903c809324b4220810300a60da401e8925125200bc090814907ca43c467880fd011608f4493835701f601241d6892d08823dc419f867121c20274158897506cd03f61f28b8b02920484106899d100214e41b08131058e3c1c3258c150ba6192207dc3f508de114c12e40498c961acc185403d924a040c02981a7019e014c492803d08f235aa01ec049005e16dc01e40cf83560c1406090de809311dc0298925125200f470a8fd91ad900f649681030ef224b4220810300a6069c4928929005e05f4067892d0882014c49282510206069c494802f06d2056c238846b0e262b4c1ed83c905823b7472e8521007a012470b89a7138e03b404b80fd00f203ec26382f3075e09c468c8b4882fb28dc46088451c7204840a38231169e26dc0f68c1f04de09ac2d48e5d0a4201e469781c701323982067c92d124a040c029817d125a014c49282510206069c0178147214a263c06789b682fb0dac0be4103925200bc029810304c60bfc1b182d3077214a438a888113910ee623c871685a7040c23c802f06c60b4c1b18103076324b41bac1ab04b50d8e17f8351908a00bc7d442ffa11a00bc4948f990c690af66688ca484c724940818f7900a5076e1f48397073a09841dc85a8820f031421f4103925200bc3898801146624a4400802f0e2606ac1188d0f00fa076c29c8def145218d444088c1020624cc3458ab9209632dc1eb8ab706a2098a081c053024208c40a38107086606ac04f81db005624a4687807d145224941288c0508ce11b401785391bae0d8408189251f8e040460e8a60820731cc56c8b2117561b2c4688b610cc22f3c5aa86351ac61c4c7f38cd11c9a33cc6a1876f1a6624b46608b4f02062304219892910021c4c136c751139a09c4651410399122f4c53783c11e56040c774809115623992131c7b90e89076e08381ab046210cc090809f00a6051c492825115de24a4400802f0e2633cc6a1876f18e634cc56c8b2117561b2c5f59121156640bc5978d631d2a164405e80c108ce11b44608dd71c9a05e46688e6516c2394c2168bbf0206))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11b40fe843e808308d4161823706e611dc1b8815107ca440412b842b016e00cc020844b028a310c09a91270ae60d244cd416588620b0c49385c311861c746cd88b1114e3e6c44f8a8d15c63c5c486860080ef249c03b81651bbd16ae492881f20d9055650580f4821f24ac38989270c72054411a81550b86232c49280af19ba421c11185b71db2094c74384930cf21b340498343021e189c2d5461183562bea307c7fb12d9180649386bb158d17fe078860f1bbd17f611a81ab168a053c3d945d799722494493890b0b86140c1eb8e872129131e699878314f2131a2decedf0b7a2a322ccc37108621de412b82c306e63c5c48685992001174e1b991008b9b2dcc656832194460c8457745b78cea08cc76c45b59dce3eca08bc093022d055649389031256232c0aa8ee7203509261188151049225ca2d5c80f0c72132465786af1b7d16661278112896312c485d455b94f633446a789a10ab5160e46185bc89c733ec271443d957243dc21e44e388aa138a2b5c24d07d5156e0298fb50ab515a64258845036e384a2adccfb19aa115454d84e389c634cc1bd43cb924a02441e590590ead0dee6938d3b09320dec42c44c389863e2a29ac81d120d14a6451889f0e5e2a321bdc51b094e0dec1da8d431a3514961b588f88a3f093c35b8982898f0b8426344ad980633ec25644e3902a303c24c88590a362b0425344ad9e7a33b425684a71b1d131e6058ca5093233ec5968f3d094e146a258ccad1ae643921bdcd5d06f512b66ad89fa894f356c1bd44999ac62c5a246ca6f17f912068488be888e342445fd446f9ca233f2235c6b30141027634f809c88bb004c3b644539002160a223c47714bd10fe5c28b8719522cea190cc3b064224aa1d7c501075d0fae371892480a7334453d8ca4805f06ac01740218042014a1d7c4f50b1e1492089c8c32111010e0a29008805f00bc49480431256044c1f58713075e1a6c31f8ac91bde24b446e8c2f0c92441449343af808624ac49483eb1482249489083ae883f18fc49386b31ac90fae089802f07d624a47a78f3f17ad0fae1f584511e420eba1f5c479022600bc493863907d60fd60508d6487d7044c4938903008624ac4658929005e18e41f583f187ae37121f5c92900863d540178113124e240c23c86390b860a841d7836786e224ac1f2871511960b540508ccf12f60d9c1f58ad7108a27f453a86190ba20c6c51543eb925a3e521ebc9270a0619dc6ec43af808624ac0898f0086cf249c48185c30c7224a44198dbb13fa12c438a874282ab249c31c890313b23592089c929008624ac0178155022614e43898e4d17ae114446483671572394a1b3c4771e3d05568468043125624a4089815521a6205c79c892b10090556021892b12521c540898a4515de24946798d63005e03f45f58ad919a20554236846706ce29ec3bc8d431182287c5b083a3075e384c1bb837907b208321d7ccc1191224a4495876f18e62c8433090a916322cbc5e98d33226e2fdc795909117d2300c1e0863b1aa62d0c65283bf19f631740f0c0f91c5607821d1c8890e2a1a8a0aac043125624a438a8367086205521b3c11300860d1e49589290e2a24b4499848c8227010c494892b08f20b5438a8433186903f607e89290e2a044c52291211249044e494837108ee327c4968c5112d503f64948f9c8087044c07e8043125205de4c68f4e81fb24a407e802f022614d402181770cba1e444c68696822703f4089804312520d9c494802f01fa010c089845111e21e3c40384fb07460f940a88b2b05320d1a1d1c113116d0d9e2748fd9124a408c23b8f4e868f37ec87f4113808603f44948113068e1e141b3847706d31c744998db30d2d0d9e69689250b22408a1a3c113008624a407e821599f21d3449241138086114449480fd100e00bc38e817704ba11dc03688c3042a2494126801701220d7c1a38e95042e39747c081130d5606ec25689d5094e194c0288de2868f24a4021892506be024400b824d1c261c7412e847701fa24cc228802f014f13ec02a91071ca6391420382db128e36cc71885cd1ec2029c54681130a463f0c38c8a831eea0a047f9425d88a23c7c16d82d91f0238c47bf417782c2010e07e80430f1e00bc081c8f11802249a021c04301ff11dc78e4043924e00bc7bb89290e3a040c07e8807005e31cc56c8b2117d60d1c23c8cf30746091406f820316c21984854913717ee010c5b98bcd01fe350c46186ab042a2ae4256888909522bbc4ea8c8b02ee3cac7158c7d19260da46998ad916421984854913717ee2efc49386e9163631cc5978c8119163cac1b78c831806170c66889291cd6358c12e8cbf14f62944652890d19f63cf46078b1710b2146c49f8d5b14f2166433b84910a3e199a12ecd3315b22c8433090a9226e2fdc6398c831806322c63e8c931e563344494801906a2338467187d706cd010e07e8929100e0d1c23c871d07461fb45df8ad9164200bc49386e9163631cc5f58b2f048a2d8433090a9226e2fdc64082030f26037c1b08cf308da119c6b18103028e010c07fc0fd1252201c1a384790e3a0e8c3f687931855010e6a188c30d5608543bd8ab9136612b444488df124a2adc4ea8c8b00a218441288c1f01fe3cac15b9091008638ac219842d04b9010e15b8f2b1a6631f46418c931806329c06689a906a2) (ReplayFast.packedGroup 6 0x1c7407a892d0ff6319c7178e3f0ef6211c424884b1fca080c06f8ab70d1608d4722879105ba0d840aa821b041e11440c98ceb021a244435b8a97097e110c01b873b0c3a310c77684ff1b2a43b2015c195036e034c0158929211a03d4496801d1256114438e90dd124a3b3c61787fb1c7e037472690d11edd06560698bd681bb1c74617904f1102211c7ea40d392520b447a7892905a203740698e450575064e49280af0325055622881b71e3e119c23688c30d2e2ae42c18911124a10a4057824d01220d7c796909b01d2378415182a502a9064e7ff892481a724a4168871d01ba065422881b701ea24b43fd90210176278c1b089251c66093404880d3124a0244126864d017611440db88c9046a408c4da814b029e0f646438947088627146f0830d05020a9c27c8c630659034e49580171976172c16d845d1bc2034c4618529023a2adc0c98f6f0b860f2a168c0dd01ea24b4494847705a23f6470642d186e206dc228847722561fec78f82d905b6057c70d824d124a1c744f140f18bfe249206ec92701ea24b47ca82d1125203740fe8d3281bb00745b980f517d6065416882ff068e3914496879106922d84494871d18e6249c3748bbf01ba2cbc6688cbf19e606ac21981211856350c4618e2f0ef61a5c2de8a631cee2ae46518d19124a2bbc225846704c202bc1af8cad0962415489b8bf719020e8c6458f2b00420d0c18e8f031f5a37740788e8e863b334465f892d0f0e353c18e848d1aaa138c1e2830281e30144078431d997e1e1c18e848d09590d26494871d18cd0d1e49480f505a224b41b443439e5632fc18e8f031f5a2e14622818f17a90c7665f87871a9e034665f892d194a34546f68aba80432fac157834d0bba30ec53c8fad1e0618a46a7848d180603441b68121086608d41bd8ced0932216428d84a71e7a350c68082d9197638c41238d23153633547da82b700423322181cdf909790bfe07a834705a3249c07a81db925a42347ca4195925203d449681db0e3a230c835889b109206520edc92908ee423417f80f5125a1e14846810281eb03d44948e8303b624a47a782d122090bfe7068ac50a92386449242d184ca03d2111cf871bd5076e49481db1d0603d20edc92901ea0bfc111871d024208d4375856903b63cc2111c71d036e10c46338f9b1bd611dc73f88471092391416782d10446057c492824d1c350bfe49480f50d2a099665c8925015e11dc308422390360c0a0fec8c305590656819845281eb03d449491050ad22ab207ac929003a2dcc4938bbf0dd203d449588c9032a287c5b087710b9a42ec89b82ff044618cc0fe8be2844724a407a892b032a007478089270e3a0bfc29a8b731192287c5b087710b9a42ec89b86e9177e088c0fe86b3209e0f8c50d90431c7e2ae440288af15c624340a28b510912099465741fd96e624a44958a1f16c22bbc82a8f010ef2350c21882c30ede322463980dd16aa2f4c11a8a7b19a233cc5f58bf71e5612041d1819d9982381c2ad81ab0bfa3c0c2368fad170a2e1c6b38c45195237740908e2703fa06742a542239256249c5f1419581ea24ac494871d124e00742e1819504460c560d68639058611dc524422384461acc64d8ecd00a210c41b882c315c639fc48681450412316c24980930b41088e49480f51256007438e82ff032a045e464908d108a054411a8927120602bc2e1892b08ee26d457d82231db23a1c2088a750eee045a17fc92b124e17020cac9270b8603d449589290e3a065417f86b30ef22114481841f1b7e32447638493068619e43398ff485ff24a43bc892712060b0c11b80f5021f24ac29a844d08ee0d6c0874195835a18e4161844681eb249c7bb8929032a03d47a780af06e6150470141db9b3a071207ac2ff032a0d7c494871d1186095c63380f510960f641bc83771b3a05965e8803318c103d6494871d046a02bc07a824f136a052c0a7877b17a22adc1358f5c81eb2b8c225890d085600740b289290e3a1de46338b6118e6249c5f585c31a8610c41618d33015e05140498315035a107423388c30862184c028877b01d603c455b80f301ea28ac0ed886f023a0a04260431596e62bbc82a89270dd22efc06e8b2f096232b489b8bf71902170c53d8cd119e6330c03b84930f06332c2a78fad1e0644d42408c031816126442c851b094e3cf467d80530f0e1da46608d4f0746322a0b2c927003a170c46182c3015e24a438e86bb02ca08d418a90b715c60f64070c37906ee26d45e880e100660c34621831d06660ebc27f857d0c290c5635d85c3118605142ba861284af0b0c23b85410ba50656494825718a62494494836b089a0b0c49387790c7209fc38e8de9108a1a346ce80931b1a2ad44d58319062a269c1ae8f4f006a08d40a88237032a310a12bc92918a6249c00e89250d76095c17ac6391d99095e49289270b86230c6a18beb0d7624a438e8c7319e6059412b801d125208d44938edf0b061a5c546847702a2166212bcdcd06662914645804104ae18dc34b4257924a249c00e86bb0b8601045b98aed096232b489b8bf71e5634cc53d86e9177e03745978c8119a2330423f8c03058610c47038b6120aa074e11a8c2703a6309c49382910efa2b9c3c18f63201a0c6c52a83a9121a0e1a0e9c55b03563c0c7d68c3b1a2e377403d812105ea131c0e9834b0692)) (q (ReplayFast.packedGroup 6 0x3c449284c5103e1bc43ad8928821b04342968ae8821b07a46b085b10b7230fa078c0f1005d042e0d584790216093c467410b8c4610ec30e40f182163a7c08581dd05aa11e40d58371208e343422680f1124e192c0628ec50866044a085c43305aa06ac23c814881eb10cc23c81ab1cee2ab2078c2d5035611e456788eb12523cfc7a7814f2071022e0458e6c81db1e3c76440df803a00ba06ec92b124a0d7c3648ddf0b5103561f28c60816310cc7e9407382723eaa021c0350336310a01bc5391b5d0076015847900560b5406f892d01ba00740588073046a00ac05c88c312521c743fd80f506a6042c49386331936334c2e18f950446014430d80370fce1e44224804301be24b401b878d0f22007405888c301ba00ac03989290216249c2e1861b04463e541a980b90fd216f434b846f1f2e0a640a8837107be0f740918f6707ee05bc0cb8340808724940788da300860d4c6d0827f089a21a45564043824a010c486814516a2124c2878f6309fe14443708d7707fa34443174043937202e420d8f7d18d20824108826904ce0cf4076839101aa3d1201bc0df125a00740158073016224a407a810b124e3e5406e8cd30c660d4c46180b9021a24946d18043005601cc00e80b101ba037c496892901ea042c08689251b46249c7ca8cd30c660d4c46180b904fe113401b831102323f2a021c1250886065449689271f2a170c1a987fb1f9634246fa85b1050209e43708851105a010c805851910e104964928927193601442e183530226070410488511cca3e2413c842505fa37d2089c927201639dc089410d924e326c38e88c30a9a151472485bd20ce23d434e8ec70ae64352085c17702c103d606f892d12521fec06e801d01621e1407a80df125a02c40158dfd02c103d6493905d2082334c2818f9081bf01cc01589290e3a230c2188d81053231a44738ab9083903760588073046a00ac35986b7124e249481d814b01ea037c4968785005601cc05886b7124a368c3598927046a40ec0a5892912e21c743478ac5036e03d406f88c31c7a24b41ec906f0d721dec45486ad115e1f343c5894f0952447c3fd859b0d02037206fc1bd184502c60d5802b017208d4112824f01be249c16a80b12016170c6948093036102c601580df124e0074039892905aa1c7405c8afb046a089412780b10216043480585c31a52024c461861b193601444968f950ff63fc40a78dc106a643e466f8e6504f2099c19e8e41061209c41c88393088636547d985bd01e203ac27f80d50bf61dea086c92705aa0d4c13f836b089a0c1c7ee80931186170c46c8d288217037c493802b017208d4112824f1fe2053c6e0801d00e622b44728bd1118640ac80585c30b6a2492058c01d005602e46e08ff1029e08d4112824f01be02c4496892712520b543c287fb0216007401580b91b823fc40a78235044a093c06f80b1125a249c1b58f951fb9042e4618f950bae447c66985c30c363ecc0218e770f7e1f24221849f09b902c649380b1115a0bd206fc02b0172370457d89291e9e037a058c92708d602c47a4884b1186175c68e407380560b5401580b912561c9c00e810d119201cc1ab81250216177476a8155124e18cc3598195841e316a085c01d021a00ac4958727119201cc11a810b0329083e486811882ab0244228824d1bc1042e086892b0e4e007446481510296053c10883d90c820554086801d125605447d4802b01721c9c46483d90422053c0a5812500e60d5c085809108a2167c700894918d60a0484988d50ebe24a427c897a82ab249c359892902aa0074086892b119200ac05c8727113e22bc1f189270d663ea4092807306ae424c46c885311aa21547668e09115a083c224892d101e20742648caf1bb2024c6e889a308ba1f6485741559c823c7c8188443121a24b482790db16a2334c44087fb0d1640fc32c83d0824b043400e802b12561c9c464807302aa4174562812482ab0074086802b12561c9c4648073046a05540cad03b17ad05564958817021a007439388c900e6052c0a7821107b219040aa802b0216252410d892882ab249c866815507ae2e7449441258e4e2324494843d125a436c092410d80560b540d5810c8233177459c84cf00a2024c685410d803a0434493892b0056046423590791096249c464836b201224347a68c9b21121bdc2614119823244840ca801d1256043449284c5124e1aec31c88c90e4e236462f8c30832b3a7c015410d9256232411a802b01723834393810d005602e449581b70e4e007481189250a3e383449588c91d6a0f6444d817511aa0652107c92d0ff61e3c478892b0e2a232430b87f70546143424284870a2e252c3698761041e16c2151c92d0ff61e3c7688e730502083a0cac925125a24ac3c7881f125613144648727032a30c210dc92b0e2a348449687fb1ed1083e49688f10c7219dc27c849d08b637620cac925098a16ac3ef849682bf11dc775836d02bd064e22880912136077c4d841559256232463289e5090503be05780ee81bf11440db8f1f05b22bac06f40ef849a03ba086c1b70442370455c901c81eb24944938451036e15ac4a3819281bf06dc22890f905b63c7a06ec60f1259034e6798c131d6e12b201bc44d088614946d682d910a100ae069802b01ea24b43c7865d125100ae0158195036e0074069908d1252) (ReplayFast.packedGroup 6 0x85e46684cc84231b1c10841558d8e2bcc0aa8a5882f31b1c0bc894081b7036c5cc421381b62e5a108caf302f102ce0598b8082bf02cc5bf40db8166036c5c140fb82be2da2059c21101f602ca108c15f16d9083e0af8b6a84131bd40fec93b03eb2fb40f8cbd903bb2f0c0decbad03632e7c0cbcb89032b2dd40c9c06916c505e6584815480d3296c44b806916ad05a60b48c2d1a2505a65338d1e82bf1dcc0348b5a82ab1c1c0348b5882a7173c39186f70da9037606e892a8293172c51340eb84662702069c0d301d5050e30486c48283174426f413985ee24b2092c58b1249048e2c08924823f172c1668b4c8237200454987ed0e3e148a08cc5df0bca148a089c23504422142086c5ef0bd2148a085c8ab107e03c206dc10b01b601a45af410b96e22dbc34486d11662248449a80fb80d22d7207ac92d0f5e28343db40f193de2292077c83b107a148a076c92d0dca1fec3c788ed0f61039e1d9811d0739037e49380d90b86240c427886c81bb1bec465875a81b3249c35d85050c9e28ea06ac24b1469034e492895d01cd02c64d68422811721bc50b887280eb1e8403a406f908a01ba03dc713144901d63cf852280e727ac30a40719246132a037c90100db1bec436406b80e201aa034cb5302a5002e48b800a80cf243c00540078b92001a001c5a70005010e2d28002806f13640034035894a000a017c4a10005002622f8008800b0a4c002402d84be0022000c0690001007607d8929003a249401b8148803b00b4493824d035600740af892b118600bc228809101de2b5408585450d1e064a00ec15f191624ac016803716e61474493802f17d6037c11981ab00de09340578bab15ba33cc089846708da372c5fb89191d36114404881f106be03bc1098a1301da2b541938e5f197e00d4699810d1f8e350c6398f2b05c211c40698c031f6a00746a78f3d024a33ec15e812320a232b201bc02d124e037c0d2802f008624ac4948f9d0272287438a8ab7086600da021c0df005a249c091802f008624a438e87fb016201ec05b80bb1cca433a01bc03701aa019a021c02d124e00bc57c8597005a249c0d2884b0866010c22880f0808700b44938433108e212429e884b0246409c7f28928805b06ac06f892900da05e40908433005e08ec04f871d006a00b40ca815f11862ab4425808b0a52328c0218073156e04640ae815501b2082c10b814101b901b638e80f500d900d60fe8928805b01d401a811f023600bc11d8929118610cc06f807312aa12dc09d81431cca00b465e41439a3205a409187fb0e6200bc13881431f9e38c46214169873e400a08fc075006a1cc4494819511862174450884b151a10cc08f89291162048c01780df0ff60954039870a80eb00bc03a823b01be343a01ac929006a1cc446184330242010e0458261194500d639885a9006a05a40ca85c3118600bc21981190242055449280430286328a021c02f015e037c05884330466230c06c8cbb0086093c30d41699252065446188b10a5100d649487310b52230c35985c3005e065c090803502d2066c0c4861a832f08cc017419580de048c0bbc9290e3a24ca0afc12300de0e8c49441558b0624a434b4149824601bc38e87fb13c61e440a482870d2d0526091806f0e3a1fec4f180df005e3cbc2e380b11cca433c2c18926821b24a40bc8929005e08ec09088e9029206ac0a7814b0219052655b81ed01be3bf209cc8c1147d04964938bc11511048e06f802f005724b401540d58866232455c80d50115042e67b8929024a048c49681a502721e4c2288433021504e60378fe4824b230c4948fa508660984045412381be0694877411984663502089c0df1756234456690fd16e500766058113094e216400e851a81a700740694113803a1262086c01d21bd042e00e8db881f7007484640f5803a2cd2078c01d13e503b615c81f5056d03561308f5c80f7092c5514037806a260200ec9291e9e00744928037125a03c201bc02f01f500ae03d82330356343a00ec02f03ba00dc07a802f003a00ac06a403781da00dc1d040ed81da249c359864b1d9903d6017806f035603b4493847701ea03ee0d580df21dd03d64968b1515f644b2076c0ed124a09340d58477049103b61b8806f125211dc52580ed125900de67b806f035611dc0788925005e24a4219897905b200dc0af40f180de03b4494408b8ef62ae468c406f9252022c16a80f4803b24a4017801d0866022c05c81ab08f216bc1198dc1029e01bc16f8e651e9e107206cc01d013b01bc718408b805e02e4078892508f20364495881f013a022c078892501b224ac25d82d7055e00bc2c2852b1d3d03660868299011600bc05c847905aa30cc19e80fb125a1ff449480d911561b940858dc6821b0dc414c84790d81022e16a808b01f700bc00e837108f241e406ac6350cf5022e045802f003a06ac119815101aa035c687408b88f203c4492802f0172022c04ec24f0d6e270a045c02f003a06ac119810d01f602740458110813b043407d802f1d3e16c404e8928811724b43fe82d503d206ac23c811313f2145c273844311da022c83141138fca331a07dc92d022610cc16a892d09ee03c4492858f035614b449489cf01f625f473641138fc2331a086c02f003a06ac11980f1124a3a8c8088123186624ac40f84c5021a00bc619892b1196))) (q (q (ReplayFast.packedGroup 6 0x230c21d85e90bde24940d5872d1d0a13c42178f34887b249c737443b846206ac11080c901960cec7d182d51e6a39944df8e3683bb0774587442f94722562214c6ed0db110960628c9c87ef2dcc1fb441f903e1fca1fec4730ab90fde0fa83f68353032c0d441af835e0f721fbca8b1b32031a1f6c8270cbd0f8e36f86f70eb104961aa834d164604944e8858687c32c8c6bd84b907bf276c09243dd822a2452163c121058d0f6635383d78d4224e20f8c1f117b50f462828a548447350c6a38222879717144fe42c7888623b41cb420997360b1a063cb9b018e08220dec0c7173606f2034c0c700d107c60638b9b03e107f60638b9b03f906c60638b9b036107d606381f483bb031c5cd81dc85ff031c5cd82fe832b031c5cd81948327031c0c94155818e05520cbcb9b018e065a0accb9b02b1036e5cd80db17510ece37d8876875f16e443f819087431ff429c87ec865b24a438e80f085e715744e5856085bb269c1794225849a397411242cd849a39744c142c7818e37747278208839f10cc0e74277818e24945768dbd032505e60bc80c68367023c183417982f2055478d419190e627fc43a4087908a012a033c0911355012e025810d0f4a06cc03380d9124a031429d892880cf012c0868533119217bc02581b3124e28e408687a50be20dc42f680f100ce3bcc22683a1086e06440908231156e016c0b8832d04620d8440f8925058e024c275807d038e04ec0438276858f207c4928361059a09de1638276859b08c455b89a3010e04ec0e382e9059a26da0c8c7a5074208c42268ab705ba0a8c49280930242016c0b8823103560b0c18689b5168a1fac129824708ce0d844d18087032219c21d0c7a5125a384471d8925066308c4186c1ab08f22d12033c5f10bda0ebc1d0874b0bda23241b885ef009606cc4938a39021a1e94078830d046217c43ee8067066228ba033c2bf0f4a10dc11885f1156e24a4455812100b635c40b88271072a04f46c489a70f5a019a1d7c92d1c2208c423c8a2e8743012c08687a5065b1fdc13b41b3809604343d281b3124a207c77889288367012c08687a503661524062830d8efe09de4008928836717b4071c24d0be23bfa025c3af0f46388c42980f10bda23241b883a1075e24a42f8804b01c622ac55b82710db626dc49640e3851a0a243d1832d0e9620040714153956a021a071c231024235c2025c9250f46214c2e788c90766054c37b89270e721ccc12687f515260d842a4809101c6012c0d982310451021e4d38277061a021c2d443b390a61bdc77943af90a61e8c0a988530bda0e8449285f1018a11e464e892709aa3bcc1b58ed68753093477c404b80a2012c3af43a3925a13ec1d141f197fe07c21d1c92d11e21ec21d0c81f10a603c43d186f7098a214c46487650eb21ccc4944393885e11f2111cd571ab22b046998222872335f470c41e583d21bcc43b40a3814607921c3c5f104622d121b2c6430c8a148a059c365196a02cc5c940ab84de0e52035c0ab00d50dce04982810f920d7c1834371914a27b216fc9030c7223bc16f430f858619c4187436d87c20fb21b4c927120618e46618c6d0cd90be649286b10b2604920e8c4f70b1e157a09cc1cf12b60742033c92d0272256c17c400b8016019a0afc15f17250d960598b9486bb0d4c1b0835f1d1224921abc0cb0a7506d638881b485771c6c15d42678bda099a12fc78d04bd01ae006806a8693083c57a434789e205262848148868722c428a4211836e0842077c0ef01e108260c9819512a1020e10480828247249440f812280db230403643418a6613bc31b8e1e865b14343968758815b07a443a40ab815602b429042bd8502257a0e6c6f90579034e02280d2826f072409b81cc864f00142d4431d8a5e157218bc433042105a61388d050eb1020e593808302d1083e4a1820e837b250c1b281bd17e9057e4a1815e81f7250c07d406986ca250c03440b3928602ca0f8c365128630e40f841fd92860d940fe41b192860d940d841f586ca250c0fa41dd92860d940ee42ff86ca250c0de8bee832b250c1b281948327250c1b2819282f3250c1b2817882ab250c1b28154832f250c1b281971795056606d8ade81d70934075415782ae056429042fd8e4e24aa0dac6f703690bde49584c51196196a17ac6e705de01f43d8421386a60afc18340db9286084c594815f01b509de13b831712bd0b8636b86ed0eb10a9649385c3054a043216fc83911c10b7628282a285a3164c2ca8938859b22ac4944211889e109a0aac2110ade055215ec28106210aee42981b4800f19ac0038664836b1b6c3ac41b3836606d429042a7898a2492152c5090cc9037626280dc854713bc2754293925222ac134c6e5006f1cfc01b874684cf17c4449406780ce24e2130c451149d092649684f311ee24b4372824884bf1b6c0a9425586f210c42134249925a1fec3d8423b9a6a3522111cd351a8905a66958d0702d108266728cf483e307c464741fd832e2f120cac195174101a60348b7c83eb01a45bb41f183ea07c441581fd188107d61048c7a83e307743ba81f5180d07760de81f117e106f60d881dd17b906c60cb81bd178d065e0cb81b11761065e0ca8197174506560c981951719064e034819316f101ae2e58013128a01aa034c17900d22d9a10dc7a109de172c322850714a5) (ReplayFast.packedGroup 6 0x7d424340a388e22dcc5768ad91b7a07d424b4085924a249c04280a2894311c47e284871c9e3772051c0a301d1127e2ce84f50aad12761a4911a892f24945768dbd090d11660bc911280cf09fc22c835f00cd11c65b9847080ab2494048805488532a84214852281ef24a455080f70a45121e7e28d99041d12161b083530fe906a66e781a9131d05e60bc8b8f1722262c1d7447d8f1e40820aac155171e2e444c5843e88e310bc5bd8b910c4a2d8421f415982b23752235c34b08ba1b3a0abc90102ad01a6217806882bf057c5dc40db82be036a059c0b3176d11760598bb8869702cc06d40c7818e2c1a1a4c0c71615083e0638bb482f305e41a441bd82f2083a0aac155069104de09b892c832b06540de428985aa0d2a0cbc36b032d068e14481a2889f2884886443d8e3a200451089e2886b24ac464891a885f055410742a397b607f45d742239a6634dc6af893f086a088c42c428f8546148a0d1c28f00ea068a20dc2d512f10c7616a8e6c854f249429f8505054d0b1e2c986a10639000e4968e21000503d649680f50f6a09c416342fd85fa202a1fbc801151d0ece53a84d5006d0b961fb8b0a85c70b9417181c8875f05e456d43a392021e244704343925212cc1a141b19b6e2dcc0d843a18e3a10ba1cac831118621d21a5cebf05863a24496408f889e023a19ac8c3075d0cc61a9843c81e7213437b80f2863b13ec18e4317850209fc7794245848a1a9427d89df08e10b76423872d114906ee3d187a5023104de09b82dc82af243448181bb216e11aa06ac15701a9096646083b281d711f44c380ea800b0964002839485370a044268718852b2494296881b139d0a3611f869b0441057e0af8b85016603ec4c44197834a0c5a0cac195032d08ee0ca823a83470a3422e40438346010a0ddc901037509061a5824084130824496411f874624b2058c9bd0661023e058841a8087023c08f40158fa20e82006cf3f12520ce419a833b001a17b400a8043052a0cd44228042852b0a54548804a852b24ac14a829b1c623ac2151c365054613bc2b382f285af20e4217404388a23fea00ac3390bda249421c400d8bda0ce419d8015001a17c4758402f808600ba055cfa1015616a20f2c35505ae230c0f244839ec638d2235ce9d0b5110be45580f085bf0a046ed423b832e2fca111c42f044608ec235893c811b288416f4013811a004a111cd431a72351c1118d5d203d11ce27d87fd0ab9110e29684428247249435d852d098a048a0cbc179041e2dec5c78bb5032e3ccc2394249925a1e4412441bb920624344938091037511f6119819f1b6911ce0bc820f16f62e3c56d8a8b1da62eac0dec1b1037a2c42238c8070966155a237caa11de109a6134892888d70ed46ab44638a161f3c379890b0f95117e25184d30ccd11764278df285b721dc4f4887283fb0b6c0fe908e883f215c39f437f88f208c41bf43e19032242435e865e878f22942f7850c854f0a9c09141a1924a2bbc0d043a3900e0e8a1c9c7fd083d0cc61c2838306610376495882501b90cc67388f12855f0abc1f0424184820e4a001c3c70005082627b833083432efc4938bab16e62d8456c817915b6082458581a0883f14b420f445b812628ea224c5c309350ece48083b2836711440d941a196ca118c19481a120ad10fe0aa8ada87c7051c81742ff9aae405216dcbab03622d947ab82fe83432d845b282ff19d1052e0a581a0835f2e143158b86824b08c423c81af05b501ae09289248027004c00a806a82bf057c5d340b381662e9a15dc5c714420d5a0d0c1a1087d05a641a83e281e70a34147816880e31e5415d405180a201c2069c92501e6034a001c0030bd90bfe17f8b0e87c3249416b83e0837b06f43c044478ff6110e40d87f0805f00bc2914439833e3c921efc92516460f7c2c24423821a26d40e7c5091d0d053e11881b708f210cc0e7814f036e11e406480cb1cca108c0ec841d044e052c4b843ed8d860fb20a7c983044207640a5814f12e23fea198c7d312fd000e4948003066224a4001843886630cc4492871d10363bc2198c3310be110e638e8fe51b6614cc0868a8d1f19101e48586f9108e3a9a1fece8100950f76286804a874f110c21887b084132b645b084471516178410442f79256043437b82f68733220c168438187fa156209ec88d15ed04565758892800717b42f88003046228bc00181151e9624a47ec8ed702790dfe0d5838106fe0b6a08ac36b027900d61238228800704f4494836b0e3a1fec461847903561fb4224800312521c7423c813d11860dac22485c708b5000e2f88003006a224421c8947080e04541ee83a707323f34077445b80061c747e68a8c8873230c38e844908f21134761843888932b2c63b88a4839f04840e7444795b22d8454580c71fc111161b58f5c887f04546e942db9ce208820d9c2db036503ae05780ea887b0afc7de443b99c2338c6988c78824b1404092442f955621ea1d0c8fb11c105c625c8614827b10bc3fe88c3035624a438e83a11c4636cc7d387ed13c60d8429989250be217a4118812108662a340868b45114a3ab455b82811eba05c402d83950816104c09e809a864f178448e409b8622026c193442f88f210ba025c727009500262228009062110be2f685f1046206ac11080c901960b5421e82310356088406480cb0662)) (q (ReplayFast.packedGroup 6 0x1ff43c780c307f9075e0d5838683ab11dc495856507a6001600285ec82c72b640b18fbe832b401467f805e830341340ee417b97562b640948bb3179205ec1a68355209a06020bdcbab02522ecc5e48b73075e332c24e817a830324741f3417b832a150a0b1cc3b06921274272405f97562dcc802907d03290016002805f029b20c41d0892880bf017c00283b68087010c6e140c7845e0acc8128d99018d04be510812680bf24a4002892b06b224b42208929125604841188b4f07ca054402f8e4703aa249c494892b0e2608c41f2812102a2017c0b584b51002001416440f3923a0d22052c85b083d017e49589290e262004118892d000a22e425985d9189e1dac3a0886310b6029449488010e26313c42f84b310c222e428a86dd0bb2017c13e40a5924e3ae403e81ff02a208c44c98e95010f15642fb405f8baa0532002c5ed125a021c0d6800504b6423449589290e2a20042ed82c3148a2494245805f10960de41bb81631cba075c493405f925a021c0d68005211a24a449585db0bde1c544648121088208c404f8a8d1f86121c2f8826f02b900162f680871252029402f8005124e193c49581e7125624b438a88c9078e2adc37d8845021a3d7c3cf80f3136d029623b892d02f6123c043c5ed0302029449684411a6633044958bab15b204a45d981bd01662f3c5b98beb02b22fdc63a8a6f211a358c043896f058633cc494863b0e4e176c2c88a4516c233444928b4f075e1182043c92d014a06041de405f92523a54496892b0e26017c043812f047106060528e95125624a40c080a5125a05ee0bd823883031c5402f808682f724a4495812f8bb217a40bd40738b86232c26286bb00e5030e3cd8e4a814b0604846818108ee060449690e7014a24a4495834f0bd6030c494892d014a0604873892b069e17ac75d89250bce015a052c5ed125a060449589290e2a2324493844102a20f940908231014a21142e189030bb604ba0c0c9291256060400285ed03af1c540a78a45124a038a002c19f125a11040908ae504623f0404f85ed125624a449688450bb608c409087151192110485282bd0be23bfc02d824d03b2075c56880ab124a001412c8a41098a0afc61042bd824238e42f889b700b612da125c231132617c20f3c5ef07b90606493892b12521c54464892d0882170c0c085db108a240c09082311dde38e42f881ed03563bf404f8219015621d20c0cbab15b204a45d98bbf1792249c49589290e2a358c660876f191231cc0de80b308ca2f3c5aa8bd314de24b42208d3316e606ac2f68beb17ee18ec0c384790bb60b0c6798a4516c220042f7892515de06840908afd04620ebc7f6809f02c6212c5318a8d121a434c2998cd10efe43cc5fe84891a86376433f849d03cd058e11884410356048404f85c30e2a232471c80f10be207b410c8efd0b5202ac7bd800513fa0b6c48682bc825306f422c40b592562094258400f99ee04a42f68235028e003c12589b50169003e2f6812906f20ddc5758aa3030217b42ed8129001e249c0a3823502c63b7c49487fb05e20704264831993c606e2178cc4300663992141c383070a12fa094ccf7001e04a423c89290ff6058c4f1821d8f2206e63c6810c825324a42f68163071a003e67b800f125104561c18385022902fe6768d37162e12ec263400f801e02d42f680bf001e1014233846d0372176c09440bf801e02fa0dcc92b1182176c007831f017f0d1405a400f873602fc20684090bda11e4233846d125a0b0c2ed8235028e058c6928e07043a0bc41f7828306322854135800f0bda0e6c23684670bb6051c11a847708f202fc204892d0586381c10e83ef05e20a0c50a8271063221144eb840d02c62a8c0dc824f0496249c2a689030b66092c493827106320b0c2ed823502c60e3a10ec5ed0bb608d40a38163043902fe1cd8997125a29c42f6892d08560e6c2ed840105e217b45f583f30bb62d846378aed02aa1174228832f17ee11ac1cd847919e611dc6b180bf1a8624b453d8cc1046a051c0b183fe8737176c1a286690bda176c2bb81470822386c20183458bda151a05fc5db068a0fec13f80bf0bda0e6c23c8aa304960eaa1cdc5ed1546092c4968345046a26140df81c107360eae493834504fe0fec496844d0586176c11a814702c60eaa1a2c92d0586176c11a814702c624ac1a2892b125a058c2f685f8897f2bac08942ff9e7a356c49f8bfb1536300c69b84bf1a8e0bfa231c81b0f0a118a265c6b10285111e3c2844687e710bc1f944c988f23fc21d1c431206d0dc6546837082c717b40b1436591e221141b283a289872c5c54d88150985130669984c0831b331466c4069831a01a2260cd370981130e6ad84c31659131e6ad8859098724fc28d44c19a66336c6af893f0a362cb469e44bf923e303225dc91f1a990d2e1a58b4081b7036c5a0446586962662120c4650481028e0518924818f031c107c179041d01a60348b8e896f09bc56844b199ae1bba1f3c349200909061f38240895b230c22444a9911a0f14445891d054741ec15144a5977e249c6d48ca7094a07f439e41f1991224ac494876f03e1084623c836b042110a6345842880db1bec4608877094601b2108c2cb08620842252cca71b521df448e81fc8017275c452886d10e622bc005449786f23bda243cab707ca03c20facb7308e2) (ReplayFast.packedGroup 6 0x303c54d8b1719aa2164662851b162624fc6ad8d5316863f1c2a783bf1ace060206fc71d1002101c101809b8a660432012c0010bd217bc012847908790096000811b0bd2009449685ef046221142f685f1124a037c4938ef3050221142f685ef0be217a42ed823101be249c0d5812108660c3420b840d082a11f405580e906c207b410c809b0739046e23b800081d30d1c427852315423c62012c0050882009442285ed0bb617bc2f885e901d210f402d8ae51f8240d40ec80ab152207b4198405b8bb608c409085e90be2230c4228441124e03642e189031e4e21d4243805a81d300942ed8231108a17b42f485f10bde230c49280df124e170c48188750462048442284410156016a06fc3a9025e3fa2012c4410002001423d898710020f6c1e7871d0bb6230c1ea83c9047204845a7823100f20e5c0b585ef0666278c1378ee502ba00940f782a901bd026614382850a6e046a03cc231024211041cb826f02ba194403c8d2f040e071c04c80e88003176c31a800080cb06ac64f40078c5a05c2000c001065624a42f68001000e019409c814b027217b4000813e8297249420381ab04b62004221879d021904fe0d58433030e2d3c11880c1168a0e8c1678e308273001c032890b0b8617b4000892d03ae249435d850b1a5a14b414a82af027241240a781f30ccd04e62318b22800f249c00081a5086602544938007124a00040d28065125a328469640078002249c0d28433000e0254496400780ca00140008927034a10cc0038d2d149a2cd416c83791cba0562003c001124e0694650400182720dac0d58001052e24b2000c9290e3a2004032879b02720dac09f81ab000224140038f550271001e7ec847d1d863a0c0788ab7024208c46878983088a1ee477e807d049e0bbc17a82090ba2315c07a88d70f76001a0a4d06b021904e6032813f080e06ac21981210462072403e8149021900060328139032e052c09c819705b200020a5c92510360a22000c19706d6067c118814b14fe343c0008e3082c72b640ee413f924e019409f836b034a065c16c8163027e249c0d2843300ca24a420d8e8282c7052c1668162827f249c09cc0650bda067c219879b027e2404422816308a2067c46184390122093413e81df0271058e4928724827f24b40ba82c3169e24a41bb8fef0e3a0d5c1a741398f8a21b2055cab70659019603280ab0bb62eac56c812917662dcc5b081ab075e2cd41bc83770bda2fac118807303aa08946de8aed018d01962ed8bab15b204a45d980ab08660cac09c892d058629345df8bc9124e29ec6608d4300ca322c6688d631a6600140de80b3179e11945b98b61027e0ebc4948c7319e614c45aa8c7d1d3626846498a6f17fa32944628c0319f6354c6aa84c1078a223425e413f8bda0dd209cc139015617b47a5837906ee39c4061413992521c742f885ed0bde17a409681239d2a383a055c5db015624a438e82310242211424380f10be20412055c1230462048442288c30b86240c43a8139088224a438e84870be2016e02d81ab013e086405541399186211409185c3120621d424d8005062e17b41188121125a1ff43c7835d035624a438e84870bd217c41138b45044205ac840824f124a3a5415d853b096a1e5c237813903a218ac30a85730972117c2d84139836609ca091c5ed124e067c0028231024221142f7812315ca04e4494871d090e17a42f8824b1442089c02d853b03b20cc2091c5ed124e08c449689290e3a17a42f889931fb20cdc15d80c91fdd01ce5d5812917662dcc5b083af045d01964648727011210cc2f68f4b035605ec26280651e96212c0d58433027e058418e89271e9a048c37b825880cb058c493858d0b861aec03986150be20484118812d1a1e027c03284ff1cca009c621417b811217b47a5837906ee24940b4ce5d0185058e52680951c8a0e4c4964159924a09345269107128d04fe2f680c5018704b42f84089908a012a02fcbab15de2efc5b98ad916c20ebc0ff892502522ecc5e48927200a058c67f85a300bd0016495800502f611e4393893305f602242f485ef021a1a2c0b44089818624ac0bd8479000a1c9c49981ab011230ac3c98db3151a04340da89288113334406184331a6624ac2f6817b08f200143fe84770e4e28cc57789251266358c679846708da2b640de8bab016604a45f58159179e2fdc63a81ab19122ecc5b98d4305662d841188afd02420ebc0ea9007011207ac0d0809f177e31fc649858917f2078c5fe889919f63cf407c8c0f1a6e2c5c42c851b127e356c6a98d551686153c7e3813f111a0efc8268d671bf207c461e41eb975604a45d98beb16e62d841d781d5035610cc57e892508a207ac15e818f06460fa484085f0857b0af465f82c315a63a5c2f88646857b34cc6688c89037a2eac0598129179e2fdc803815909550ace39388c90bb20dc213ec7850ffa34b43f889250a92408a0bdc17b04fa075e2f681d684fb24ac46589250246131414e82598a0a04320bdc92b0bda030c7a5837906ee10cc0d5800509d9058e5d58b6116e62b641d7816302522ecc5e49005065205ea0ffcfbf1b32058a0f3cbab15b204a45d98bc9037a02cc5e78bdf0f7a05fc17241dd924a2bb46de82e483ab2bbc50080c70b59030e2f6892b000a07740ea847901850776495800507a6075c49240c38e4e)))) (q (q (q (ReplayFast.packedGroup 6 0x48404f8001028e24941288aef1252200400f871319e6350c3b78c731a662b640de8bab000a2fac8908ab3205e2cbc6b18e950b2202f4060846708da23046eb8e4d010e33447328b611ca610b45df80f5019a320463e8c9917ce320c6018079045500964928929003e00040c581ab1252200400f892d00f642940448231152a01f42208121013e2bf44948801003e24940008062803f009c0008929003e0ad40128f55004d0096494801f030a007c3c789290002072a00fc0270152009c496892b004a09ec00f8441000200fa012c929000224ac00f8047004e0fec02e8925125624a438e835f07ee007c00080271002011c1fd827f055601845308e951526043200fc92d004e1de400f80270002013200fc02d125224b422080270a5a200400f892b004e00040168929152209fc400852d034e24b422083fb0e3a42e441190ab024208c40a38b4f005224a4012402d8002060c013c02708f200b44948073007314b47f2814a805b009c23c80730a5a00b4494871d1c8600e4495892d08a20ccc8618fd7034a01642198001125e03c201cc02708f206ac03989290e6e2efc6798cd10072178c19989270d6a14b440080010462051c8248d0f00fa1a4462c8687140e0bcc25a8567188621f40c481fa807304844968a7b00e614b44948801198200b46398d43191634cc56c81bd175600140598beb046242340d58b2f1a1e358c03e8c59010e2d840bc84ae805b009c494807307f217b40008929005a0c94039805b125900b649480730059009e0d585ed125200041188985004e00e459a837706f239c4093814a807301cc4948001046226140138d0f024210cc04f84e9019603247328147125636dc4938db101ca211438e84d700fe020401d80f1007103963cb8929096622c43498118804f322c6398beb15b206f45d580b3000201cc6de814704622d145768069179e2fdc7958005165e3a6c6db8bbf17662f2449389850242039466889291a8624b4660844114f62d3c5378629004e08c4496800100e636dc494805a804f3c7459a83a51e6a358c4258027084202ac88e40d58586114412a8e71058a0352012c52d004903962f68073125200043a780730e4901e6090843303ee324c6a18d33194e078c67d8f3d01f2303c69b8b170faa21647c7851b127e356c5a18fc7021217440c9837c80e717b403c8925125600041188ab302562efc03981ab0462343c03e8001124a2acc74a892b009e10cc090807906be094407291211ac613f46798beb19a2350c6458d3315b206f45d58005125231cc38e8127165e021c5b080f5019a3a6c795836f1906300c079813e810f2004259808681eb2eac577815517662efc5e4892715b206f40598bcf124a2f7c3de817f069103365d58aef02aa2ecc5e4892515b2033478190c90bc23d9480c834881e724b46608a7b0d7d01e6495807900e610cc000830080f301e44b440cd82aa2ecc56c8bc91e06432401180f280f3249400086fe80e717b402fc0010462249455989291002249474a80c50e3a00c65498a8f021900964008a930e3a0fdc08c4001800224a2002c0b308c900060028025000215ec000800508f200b62f7843d0bd1001600281ab004a16fc2ed811b0002001423c871d035608c409080250ef230ac4968e45126636cc54680f1090e0412002c00108f2046c2ed805f0002009400280790e3a1e3c761848701e23f64400892506be09fc1188121086606ac2368467082e103420a90491a1e01cc77e8d19062201f407a81ed008a0eb4018820b005a1bf203cc005124a046c02f835f004a09fc000892d00e71c7411881ab082e1034687831105d2111414580aa80bf000423c811b0bb600942c8871d0f360fdc76180ab02920004002892d08822d3c4db826b1c62105403c4025800200146a18025086606ac23c847710021c742ed823100be208c19989e30a5a28cc721881b029624b403981c31fae325c2f880ab03d901ce56c81bd175602cc0948bcf08ca31cc5aa8c8b16e62d841d78bb3124e2efc2b18bab15b206f40598129179e2dcc5b083af17662efc5e489270a62000423c881b19a214b46de81ab0462343c03e81210866027c82484771ac633cc699892d198229ec5378c7317d2300c0918bab15b206f40598129179e2dcc5b083af17662efc5e489270a623cac35d85c30242230c699857d0ada18542af85f10bda12d45f5817300e604ec0cd8c7d19260332091caed02c6065435f405f800211e42ed823108ce11b4002892500be0934071801706be024434c892d01d3048c2f7405f95de2494012800108ee11e42ed871d1ac633cc233846d1a862b640de8bab016604a45e7846516e6249c5df805f03ce24645dd80df19a203a4499812f108e0432097c92715de24945df81e70002009423b84790bb6017c56c81bd175602cc0948bcf08ca24645dd81ab0462001406f835f16e6350c236846719e6358c66880e90e3a24cc0978cbf14de0484219809f1a6617b4055810d0be22fac0f6825f03423f1c645813882971c7409fc9330371048e38e85ed0be217a409189b481c73a0c2c880e2827336a44d0818c825f343c09088c30e3a10cc17182ef05da17bc0868a8d0e3207342058fc281d32bbc49281ab024210cc118809f16c234cc5d5892d198229ec5378c7317d231f43c38c03194a33ec07c8f3d1a6e) (ReplayFast.packedGroup 6 0x2bbc01b80050bda2fac6688031029a24b43bc8d43003224941af8aef18e6000449386e915b206f45df834b165e10c46998cf314f60b0c6b18cc11252212c73b842b08ce11b42ed8b6102f2117489b8bf7190229bc5f48c03005238ac63e87871932329467d8f3d181e2c5c1318859004a146c5b9893f009e094404b8929006224b409380010bde07e430640378bb62d840bc845d226e2fdc6408a6f006e2b6449687791252176c5b081790156249c2e188c31a8610c467982c31ac6049c06080bd1d2e3994486844910ea13847fc810d1f62122401281450c1a2dca01bc27516e60ebc0128c3b04c62f8463e8e2b041e0c9c250402995de2494107823c803331cc00089270dd22b640de8bbf06962cbc69989290e3a2004679892d14f6358c6608dbd0bde0ccc2968a3313c6153435d88111af2322c0fc80ab01e2275c2ed85f1115e2d84657817908ba44dc5fb8c8114de2fa460180191c56083c57681210ada00a432a83cc806324b416185ed08f22394018845104aa39c402140318bda11e4496814d0862001416188ad1cee24a446185f106a6000449380a10b86402c224886d10ea34a4140809304260c2418d803106d2103c2e88a2b0e3a121a018c479125a0e94096402d9a6624b453d8be91806329467d8f3d181e31cc63e8bbf124e33044948ad91916324c2528cc51df6335411182ff0106354c6aa84a9182100a62bf857910f90096699892d14f633046398ad9037a11742328b2f226e2fdc6408a6f17d2300c5df892712520ebc7e28e2b18fa1e1c64c8ca519f603e469b8efb162607f40834005804a24a4400871d040614cc29b80290a1a1cdc492835f0b2224b400284310bda0004016824d2046105420680f1015600dc4948029004a1c740168801040614cc29b850d000a02ac2c88737124a17b4811840d082a09341af892d0862039c018403781be2404461810d010a17c40d186f9045209c439d887710da08fc1cf8a2b0b722bdc022849f0df900c6492827f01220154189402d804a24a438e80290f36388c40c880d1002080c29985370a1a00041ad89270c72241407888a9195e1f1c6ec402980520094494873701c62492014c927004a24a449680278ef2037a012c92d000a10c42f68001125211e4012835b004e08444808845118617c42f485ef084a01d4492821b07da043479383c70b9e068c37c82e1090e09c439d87330e72279c43684970946007c30586031ce2050414685b109ea28b2013c5ed08f2249c0508025120a000431c892d0596009c20382a4804f24b4099402582c224b416585ed08f210c44dd8f1f121a0e9400089270be232e42e18407043e04340e78924800b24a400288390741001649488ab0bda24b400085ef004e001401240278bde24a44558001124e1c741a080ee804b200438e8025040500162f489ef0be20b2c23c8cf9124a001423c808f0e3a042a002c8311f4e0cd438d8f270a4e13bc2838005223e0792002c92516460bcc4e7823f0d421a9c41388131b9e20a412781910c160f7a000c9290002001441884770741009629980ee80472fec54d8c03017d00162f685f1000a04b406580c91e6a00040028231004a008c14b85f106fd008e002892900021c7401180b10215008e0028001125208c445585f1061a24940968e950e3a0cdc4008437005a008a012c92901da0442011c001107217c45258927025a0cec19b871d10020b5c21b8427121a04b474a8231061a24940008e570b1e07a446182db015a0a042e28c1b0249001601b832b006e00c46b189290e3a2004679800115b206f45d5800518e62fac59782310166350c56085f1168a04b44928aed1d2a36f401e870317ee320401f892d197e331c223829314de2d846688277004e31f43c38c990076008c0148b650b12078c6628cd5004a10ec7a5838903d900ee11885f1168a24940968e95006e10cc01d8f4a807f000401f887f006e274c1618261121a249c2dd8394807f08c42f88b45124a04b474a8437006e00ec834403d924a36f45768ad9176601a4051403b92521c7440080010242343c1c4807d02ce44c41a18b22806f00c4494871d05ae0002018cf1d1e263a54494871d100200c2016c9290002174462c8269006e01f4138813680530d3424e8c3b03622efa013cb61041e2eac063402599f62fec22a8c0b0985007e591888707322c8a000c025004e01242f6801f004e0f4c0128001034e24a400f8027148224b42208b4f00520ce416085210b8e113c2f44029800224a400f802714820c944968025007a24a438a8801103e14b43fb81ba804f17b449280250002069c067805e804b24a400f8001004a00a4013802d077217d42f989c8805b17b401380250761009e00f802907a6007c4948029004e17d42f98056804f06ac0128479125a0004013817506ee0352013c92d0356009423c80010052009c220802d108a24a400f892712060f8c1188147169e093c1108e95019601ac732804b0356211438a88c100de01b405a85c511ca0492016d08d0052007c1e9802d0bc618d2016c92d004a01940008029004e056c494801f148624b40128845064a439c11889270352240c12781ab08822d3c11890e70242115c04f8e95019601ac78a8f9f027a0f2a014c925004f00947bc8000804b24a400f8713100228cc2f68025035608c4687807d0866)) (q (ReplayFast.packedGroup 6 0x132a01ec925124e003c35d85c300822dcc576803108e244dc5fb8f2b1a6629ec3748bbf01b62cbc6408cd1198211fc60182c30862381c5b0843f03a500ee23b903d0356045201cc5f1084500de5b98471064100c6018815e8007249c0db82c308a2000a01ac9270c6e0f42018c471085e4392001c003124d00be4de8282805b0f940554025918e0f82011c22d0069007e0498e86802f17a40464015849e091c3388df4800306ac0004005924e18e448184ad2019000e1af8a131f7900062f68003125624a40008a41124a44840008003125624a4389800510022894098804a800317b400084511e42000c494892b000233e4492800501ba0222000c479000a0004493863907ea00144938903000624ac4658929000218e41f8892900063d540008005124e240c23c86390b860a841b380031256249c00288c91eaa170c422806f009500162f6908d000624ac4948005002a0bec72590d3102e24b479c879912561f0c3e0877911822cdc546802f10d90056001892b12521c540028a4515de24946798d63000203f45f58ad919a2005c2368467002a29ec3bc8d430bb62d8400c801f1c260ddc1bc85f10419007e6608c89125224ac3b78c73037a05e422e8465165e2f4c699913717ee3cac8488be918060f0431d8d53168632941df8cfb041e078200cc5ef0e2a24cc546825f0219005e001892b12521c540028a45124a0054818837706f205a200ac00500060036495800992521c5449689330bde052c54681b50219001623c8005074a030a002c479070e24a40008161125a11e4804844d121a2494296801e800717b400280011252005c3c780090006026483583648013001400b878f001224a4228835d0046000e4948001000a002400b845111e21e3c40384fb19f22494122800d07ca054459582990005003600b84790002001449480090f1e0d7467c8925108a0b54228852d001a1c7447a906713ae208400a88e504aa39c419e801905ce0734038401588f2201c3c78cf9124a2114735811f0db6006416380150c8a0432011cec109d23f6429989252046024420b830705360432001c00321fd00662f785f10bd20a341474017800a24a400b80190e3a24cc0a44019802e002449480050429005e0048929000a1c7400c825d0046230c01c8925049a005c10080e8802f24a4004892506be024400b824d1c261c7412e8477000a24cc2288001014d008e49984511096104c01c810d124a0b7c38c401982c2002600280090f1e0004081400981fe17b4494871d000a201c0168479126600dc00289290e3a00b423c89330292000400289290e3a00b423c89330a6e14b4577892519e611b42338bbf15b206f449386e9069631cc5f58b2f1ac60064699880709f60d7c004852d124a3a54182400996e604a422e913717ee32042ed8b61075e00947158c7d19322f9c6418c03151a052c055810d0be21b6c12f82e10e320e9c6458281192600246998c73037a0d2c5978c8118fa32645f38cd112520dac1da844d0ef2039c65f8a830f0e3f7c15b8ca703c6331467d8cd50046063c84040099a8600c44d481e306a233ec65f80f91e7a0b0c69b8c0f0faa2c5c42c851b127e356c6a98d5516860f141e1888d001204247d882a280632b642528362805b24a44938005000200b41a08148805b24a4002802d0e3a201c01d802d12521c747c08f1f089a24340028001124e201c05081450b86230c049801f124a42c406285ef007a18dc018828d0be100f646185c31252201c546810d10ea11242f886db04be0a3418584730922143c2d8851309a2085c0288614807724cc01bc7ed037100c627d8381086639dc53a401f9186249c2e1871d1cd635e42f78edf0a9a3b9c54689d7021a21d4224878d003e16c48338473110e0f5a016c52d124a0e1a012cad9025207d41694019a11a0532002c92d000a3874494871d000a054400c8929004a0fdc0028927000218e423b8801026200b47a3824f006224b4002829e80633bcc48185c3118622541d9810c805b24a40128019005a17b40988927000218e4002833e805b00940008927005317a42f7808c804b00141584019800a24b470e80050032249423a80c50bda3c4a00cc019000a24b4000817c80330404002c92d000a0b0c494803110021c740a6801908a23d6c01283f7026202ac46185ef021a17c42f48a930f4610f474a8f7f090a249420a8f0b049a376c04880550502077c515808a804b001400c8451125a05342188031058617b46b180951c2611a423685db10960de41bb80ab0be209b45f58c7315b206f45b0817908ba1194597892d0ef2350c16184511eb634cc494871d100233cc53d8cd1198236f441183331466430c6458ddd041a2bb4107870317ee32045378be918061afc11d816c8033053449480310e3a2004679800519a217b45f58d63198224b40008c7315b206f44938bbf0dd20d2c597801907ee18e409885db0156012c5b0817908ba44dc2f78317021a2fdc46185c3120617a454987a305c2320421e8e95090a29bc4928aef0052249c161844d06d626ac0a98093004900a66a1802916e60ebc01b8fc51c561e1c0164037970e345c3028a748053183422d8cb0804b174424140198bda2fac6398001124e1ba456c81bd177e0d2c597814d1a6600c4679800519a2358c660892d12521de46a18019124a) (ReplayFast.packedGroup 5 0x11a400880b7006607142368cbb188604d41c582430b52066450a400792560bf421a86f70e6a35f47a940059252003c5b98927177e1ba438e80051256232400585db16c203ec01b815f226e001c00b86370c66006440f82f6802f24a4002892b0016003c493800716e623242ed8b6101f600dc0af91370dd22efc00b85ed00332dcc494892b0bb62d84577843f01121de46a1843105861dbc6448c7301b62d545e9823514f633446798beb17ee3cac24080190339005e49386bb002d002e49383150bda24a4002892b0e3a001c0058116802f24ac464871d184e207c17b80352035002e2f689290ef2249c48182c3046e001408740079256232449389250d76131414e82a7021900162f689290e3a249c00280af06be001c0058639002e249c005800506be02bc13f85c3120608d422685f11356007c4da40179186170c4228903062e3bcc2438875058608d42f889b5049e3a1c6fa8a7506e60c6c2e8840f1455005624381c48017001c002835f12521c7412b85db0016212c2f8837906ee121c0b2400b846a02bc005824f002726d42f8400b95c6112c486842b001e2dcc0058aef12521c743bc85db16c210fc63989270dd22efc06d8beb165e00c4238913717ee32042e188c31a8610c41618d33015e29ec6688cf3028a024c00a81ad0c6e004c20e8467021a173c4238e311d5e121c256887500460a0437b8ff905720c3c1848c8b1f620eec7958fad073e120478182eb1982156a00acb7315de10fc49386e9177e036c597803108e244dc5fb8c810b8629ec6688cf3198601dc24987831996153c7d68f03226a12046018c0b0932216428d84a71e7a33ec02987870ed233046a780191915002e493800f0ef2170c46182c3015e24a435d85db046a002c85b8ae30be20382005c6bb0b86230c48681450a0a15c42bc810d09c2280a003c929000a0d7c05789270586230c2e182ad0be211dc57d82410a8235a40d681bf038200bc0898253157e09e41b68014800b249c00280070052001400389290e3a0b0c226800b1d560012005c10b086e2442003c92512520dac22682c3124e1de431c827f0d761c742e188450d1a03642438d8d156a269c2e88369021a1e8c1704005924e24a438e88c3000a3e9c16185f10bde005c01d4005924e003c2e188c3124a1aec494871d0016176c7ca8845000a121c16185f10bd217bc2e88007144205bc6c8811d224d002e49289270a9a170c4618d4317d61aec494871d18e633cc2ed800b12521c7449387fb1dbe0c62005c8010a5a17bc1998a4513c608146458041007a18dc4f88f8b151a0b7427084db13ae22bc47e866300160b441ec82f90c0e))) (q (q (ReplayFast.packedGroup 4 0x33ec699837b118624a47f28cd118e633cc6a7801712521c747f28cf31f6a006c1488b470a6636cc00a8a8d0059005e66a8a9b19c2338c69887db1d7a005455b82dd013500566998cd106f633b424c88590a36129c79e8d4306d6039c181400980060022008c003125224b43fd871d13c624940eb400d80060032005c9270006076a003c929000624b43c287fb0e3a02ec4f18925046a001c4948003125a1fec3c2871d13c6249411a80bb20d6249c2e1890b00710016494871d125a1fec12483a11156029420c80ee8007000c4948e83000600143cd8929002a1c7442285e901e2004400589250722278c39c81a28023005449480050022000a00ad10504ca000a008c927004a241431c871d0f360d6c09884530aaa388c2a880f111c2203445487d1195e1abc0a189dd0c05001649480050bb61c7409082350dd615a400a8f30801708d40578007849a004a002c929124e009c001c5ed000e001449280af049a000c495800b01d60222005c6eb1e62004465d4003800e0014492824d015e1bac1f5835f01a63cc41af8067012206dc22882c3000626ac0ab82810ad23a9a003c0051252441438e856901e217a400382c3000a441449485690bd21c742f78f2f0bb603c455b85f108a23d6c21e82c30862381c11a8451036e1bac74b8a511e3e) (ReplayFast.packedGroup 3 0x2003c0010172001a004c0030139001e23c81ab04cd001655b8c60800717b400185f10b5d000e2f68003125a0874494871d000a000c49687fb0176278c492824d046a004a002c927000624b47ca8003000a24b410e4005801e2dcc4948003125a1fec005871d13c62bbc6798cbf000e249c0068fe5000a34cc6398beb0dd22efc06d8b2f006211c489b8bf7190200246458f2b0bb62d8421f801108ce11b44cb8925017633442198021002a249c2e1892d0ff61c744f18aef08e23f945df8fad170e345c29984fb1b662a342f4810d0c0a10a436d8a83035e3d8c3d884950cae19ba00acf030c52353c24680d11806)) (q (ReplayFast.packedGroup 1 0x10cc68780050b9e0432002c0090bd217bc002400b800e002c0bb400580161a2c4948fe50e3a0004499855301ae001407b400b8006000401540038006) (ReplayFast.packedGroup 0 0x60d585db000e000c00082330016))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 14, ReplayFast.get4 done.1 0] = [0x400088008000000000084002000000000080020008010000820200000000000, 0x400088008000000000088002000000000080020008010000820200000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x400088008000000000084002000000000080020008010000820200000000000, 0x400088008000000000088002000000000080020008010000820200000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 14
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008000000000084002000000000080020008010000820200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400088008000000000084002000000000080020008010000820200000000000 (by simp)
  refine peel_all [45, 53, 59, 76, 87, 101, 115, 157, 170, 175, 219, 231, 235, 250] 0x400088008000000000084002000000000080020008010000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)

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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008000000000088002000000000080020008010000820200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400088008000000000088002000000000080020008010000820200000000000 (by simp)
  refine peel_all [45, 53, 59, 76, 87, 101, 115, 157, 171, 175, 219, 231, 235, 250] 0x400088008000000000088002000000000080020008010000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
