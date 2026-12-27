import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3a472865)) (.fork (leaf 0x1e61cc31853) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc3d802fe)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfb5ef3dc)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2444788b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe05b924c)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3945a8a5)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x11161b434)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23a473869)) (.fork (leaf 0x102a03) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd2d9e33a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x154878))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106e06262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13e2644b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12a8a4)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb355f2bc)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9611421803) (leaf 0xcb58f240)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1308b0)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a224446889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe65c5250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de39c678c7)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x116e2626c)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15224444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12581a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b45588b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ce12266)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023fc60881)) (.fork (leaf 0x1722844c889) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3de0258)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbc5712e0)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x125e44274)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21d432855) (leaf 0x13e84c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc758730c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfedf625e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe35bf37c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17a2ec5a8b3)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11462126a)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043e841) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd65a5348)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbe15c27847)) (.fork (leaf 0x1722a452889) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x109e0c416)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e27c4b817) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12b8a6)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x11b806)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12263d272)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcf597242)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d452825) (leaf 0x152874))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x103e00260)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16626c49883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x129822)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728e3)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11a62d26e)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13623c45883) (leaf 0x145683286))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622b45582d) (leaf 0x2bf))) (.fork (.fork (leaf 0x101163) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf7de825a)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x129e4c276)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21d439855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfcdf225c)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe25bd24e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1622bc568ab)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xda19422825) (leaf 0x1358ba)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2022043f87d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622a453889) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x108e0a264)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e27c4b893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee5d5254)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb5563234)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x139842)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec3983b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xcd593242)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x102dfe260)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3545a875)) (.fork (leaf 0x340580a012223846010) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe75c7250)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1be36c678cb)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x11862926c)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de39c5786f)) (.fork (leaf 0x1922a444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762b45582b) (leaf 0x2b7))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10de14266)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x5)) (.fork (leaf 0x1b627c4d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11d80a)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13b8c6)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 8 3 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21dc39837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x120890)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x15222414809)) (.fork (leaf 0x1662ac51883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xffdf825e)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16224447889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe45c1380)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ba354668c5)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11562326a)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3345686d)) (.fork (leaf 0x14624c41803) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd85a9248)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22e454889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10ae0e41a)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22644b889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf1ddc256)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb956b236)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13a8c4)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1f61ec3983b) (leaf 0x140850))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd159b244)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153876))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105603262)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2644a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea5cd252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb155b2b4)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11c63126e)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63dc79873)) (.fork (leaf 0x19a2444688b) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xdedb624c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c4f89b)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x110619430)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5d03a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12e82c)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x12be50278)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239462865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc4d82302)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xe0dba24c)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1de39c578a7)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xd219422825) (leaf 0x111e1c436)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c54869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x103145) (leaf 0x123896)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x132834)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb615429813) (leaf 0xed5d3254)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xb4561234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11f637270)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x121812)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1025fd260)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a228448889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe6dc6250)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11762744c)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de39c678af)) (.fork (leaf 0x15226444809) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdb5af24a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023e440879)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b3))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613266)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023e478881)) (.fork (leaf 0x1b22e44c889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbd5732e4)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x126e46274)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc8589310)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12222408809)) (.fork (leaf 0x1822844f821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x12223c46889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe3dc037e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x114e2226a)) (leaf 0x3b03e0700d91ac3204c058))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1da3945686d)) (.fork (leaf 0x14622c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124898)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722c454889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10a60d418)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422644b889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf0dda256)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xb8569236)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12363f272)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x122894)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x131832)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe95cb252)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11b62f26e)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15626c45883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x17e2dc4f897)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xd219431825) (leaf 0x10fe18268)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x5a034)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf8dea25a)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc157b2f4)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13c848)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4c821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe2dbe37a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x17e2ec578ab)) (leaf 0x1de2bc558a7)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x113e2026a)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2022043e879) (leaf 0x141852))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd5da4246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x10960b414)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xeedd63aa)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb6565234)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12163b272)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xce595242)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1035ff260)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13625449883) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe7dc8250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13783e)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023c4768d1)) (.fork (leaf 0x13623445883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x10e615266)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12d8aa)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbf57723a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128e4a276)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1dc39857) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xca58d240)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1005f93f0)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224446889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1288a0)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13683c)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23bc738af)) (.fork (leaf 0x18628c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd95ab248)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x20238440861)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1338b6)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023fc78881)) (.fork (leaf 0x1722644a889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12c828)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xba56d236)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x125643274)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23a473869)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd1d9c336)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x105e04406)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023e4748d9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xae15429813) (leaf 0xeb5cf252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb255d2b8)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1388c0)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63cc71873)) (.fork (leaf 0x19a2b44888d) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdf5b736c)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x110e1a432)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x72064)) (.fork (leaf 0x1be27c4b81f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfadee25c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc357f23c)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x12ce52278)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 13 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d2394628a5)) (.fork (leaf 0x1e61cc31833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfbdf025c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2444788b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xe05b9370)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x17e2dc578a7)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x111e1c268)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c64869)) (.fork (leaf 0x104a07) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x123816)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x107607262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x149862))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xecdd2254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x11a804)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11ee36270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcbd9031e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x101dfc260)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe65c5388)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee39c6b8c7)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11762726c)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19224444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12589a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c440871)) (.fork (leaf 0x15e2b45582b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ce12422)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023f478881)) (.fork (leaf 0x1b22844c889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf45e1258)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbcd722e2)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x126645274)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1d432855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc7d8830e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x18620c21803)) (.fork (leaf 0x14227c48821) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfedf63ea)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe3dc024e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x114621440)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3946686d)) (.fork (leaf 0x12622c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd212422809) (leaf 0x124818)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22a452889) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10a60d264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x13225c4a889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf05d9256)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x122e3e272)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca13422843) (leaf 0x122814)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x15a29416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x103e003fe)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a626c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1298a2)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc728e3)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x11ae2e26e)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x15623c45883) (leaf 0x145683504))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdd5b324a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3545a895)) (.fork (leaf 0x1da2b4558a5) (leaf 0x63e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf85e925a)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12a64d276)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc658523e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xfcdf23e2)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe2dbe24e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x17a2ec568ab)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x11361f26a)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x2022043f841) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722a453889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10960b264)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee5d53a8)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb5d64234)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1398c2)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xcdd94242)) (leaf 0x1171b9))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x102dfe3fa)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x12e25449883) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe75c738c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x118e2a26c)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x11e23445883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdc5b124a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10de14426)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x85)) (.fork (leaf 0x17627c4d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12d82a)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11d88a)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x128649276)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21dc2b837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc9d8c240)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xffdf83ee)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x128820)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da394668c5)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x115623444)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x18624c41803) (leaf 0x142854))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd8daa248)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xb215c2a853)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15787e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x133836)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc7e881)) (.fork (leaf 0x1422644a889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf25dd256)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x124e42274)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c72869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd1d9c244)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x105e04262)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xeadce252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb1d5c2b6)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x138840)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19a2b44688b) (leaf 0x146685508))) (.fork (.fork (leaf 0xba13425845) (leaf 0xdf5b724c)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x110e1a268)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x6a054)) (.fork (leaf 0x17e27c4b81f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc2d7e23c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x12c651278)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x640a813024043084)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfc5f13e0)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12781e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x13583a)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10c145) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xee1cc1b833)) (.fork (leaf 0x15229c52889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1328b4)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe615429843) (leaf 0xeddd4254)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb4d62234)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11fe38270)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x121892)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x151872))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1025fd3f8)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1a22c448889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc638a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ba36c668cb)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x117e2826c)) (leaf 0x1f637c6d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de39c6786f)) (.fork (leaf 0x19226444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdbdb024a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023f44087d)) (.fork (leaf 0x1762b45588b) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023c460881)) (.fork (leaf 0x17627c4d893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf55e3258)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbdd742e6)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13b846)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc39857) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x120810)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1322240c809)) (.fork (leaf 0x15629451883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14224447889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe45c124e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x114e22442)) (leaf 0x1181d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x18622c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd7da8248)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d22c454889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x10ae0e264)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1722644b889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf15db256)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb8d6a236)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13a844)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 28 6 (by decide))⟩,(bitC h 43 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xd0d9a244)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1318b2)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2644a893) (leaf 0x148860))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe9dcc252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb0d5a2b2)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11be3026e)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12689c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17e2ec4f89b)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0xea19431825) (leaf 0x110619268)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x5b036)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf95eb25a)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x13c8c8)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d439855) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc758723e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe35bf24e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x113e2043e)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2022043e861) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xea1942a845)) (.fork (leaf 0x1622a452889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x109e0c264)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14a864))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12b826)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb6d66234)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x121e3c272)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca12422843) (leaf 0xced96242)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2b452825) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1035ff3fc)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a625c49883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe7dc838e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63cc6d8d3)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1378be)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15623445883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdcdb224a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762bc5582b) (leaf 0x2bd))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x10e615428)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x87)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c868))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf75e725a)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbfd782ee)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x12964b276)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee39c718c7)) (.fork (leaf 0xee1cc2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcad8e240)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x130830)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16224446889) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe5dc4250)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1368bc)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23bc678af)) (.fork (leaf 0x13224444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd9dac248)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc568ab) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10c611266)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023fc70881)) (.fork (leaf 0x1b22644a889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12c8a8)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbbd702de)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x125643484)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd259d338)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x106605262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12a824)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb2d5e2ba)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11de34270)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63cc59873)) (.fork (leaf 0x19a2b44680d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb824c)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da394568a5)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x73066)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc357f2fc)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x12d653278)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bcc5ea4f399de62f4a79bcef317a13cd67798bce9e673bcc5e64ee99dd22ba2798cee915cd3cbe7748ae49e5b3ba45714f2b9dd22b8276bced715b53ca676b8ad89e4f3b5c56b4f259dae2b52791ced715a53b267648abc9e433b2455d4f1f9d922ae278ecec9156d3c6e7648ab49e333b5452e4f179daa296a78aced514b13c4e76a8a569e233b8451d4edb9db628aa787cedb14513b7676e8a1c9da33b7450d4ee5941a3b9476889fe9e1b3b944fd4f0b91d20412784c7b913521ef2783c8ff11621acc4124f058ea21f5c3db4f0389de23343274f01859e3a8a77fc5390b493bf62d585270b013bee287851112153be647e869d106e20326dacdb51d453bde75684bb0e8e12d277acbe70d6a2fa2779cbc91d622f2a778cabf0a5e2b02777c60f0c22184c30a8ea90e6a1ce44854eed91ee08442a186029dd7018402e4ecd85720c0c12482fa9d8f134403988f69d932ac47578ab29daf2b3c5688ed38a8a23fa767cabf12662b02765caeb15da3b66099856311e53ba656e8eb715bd3b7e0628a869dcf3b9c54b8a871dbe3b9c7718ed5152e3ba45268a5d14de3b9c54c8a7715013b7e530892d14c53ba65438a4312462912773cee71dd23b5452f8ee314a23b7c5208edb14623b647658ecf1da63b5c7648ec71ae235bc4e04ec79d8e273a764cec913b93b5e76b89e69da73b4c4fa4ecf9d9e2812765cecb14293b6676c8a229dd33b547718ee11db63b745398a7514c629745268a4f148a28f45158a1d1dd23b4476689fd13fe27e44f68e1113d53ba650684f914113b9e53b8a849dcb3b944f48eab13d53b9676689ec9dab294c75a8a549dc73b8476f8a3e9dc33b847718ed51da23b345078a11141227f44ff89f913da383c4f54ee39dba287a770cedb14593b7e76f8edd1db2288276fcedb145d3b7650b8eb314313b6e5128ead144d3b667658ed514253b2e7678ecb14053b3e7698ecf13e53b4e76b8ed313c93b5e76b8ed91ade35b44df4ed99d8e273276bcec913b53b567658ed114013b2e7678ecb13e13b3e7698ecf13c53b4e7698ed51ada35ac4de4ed59d8e272a769cec913b13b467658ecd13dd3b2e7678ecb13c13b3e7678ed11ad635a44dd4ed19d8e2722767cec913ad3b3676589df1d9a3b3c6b38d65136d3b3e76389c49d9b3b244e94ecb9d963b346b48d6713713b3676389c69d972754764c8ed13a13b1e47489c29d8b00244b4800a9d8700244b3800a9d8300244b2800a9d7f00244b1800a9d7b00244ae800a9d7700244a6800a9d73001448d80069d6f001448c80069d6b001448b80069d67001448a80069d63000448980029d5f000448880029d5b000448780029d57000448680029d5323bc47589069d4f23b447489049d4b23ac47789029d4723a447689009d43002c47380089d3f002c47280089d3b002c47180089d37002c47080089d33002c46f80089d2f002c46e80089d2b002c46d80089d27235c0054e9191a6002a747c8bd00153a3645d800a9d1721b40054e898fda002a743c7eb00153a163f4800a9d071f9c0054e818d86001a73fc6c1000d39f635f80069cf71af40034e798d76001a73bc6b9000d39d635b80069ce71a340014e718d16000a737c689000539b6343800a9cd71a140054e698d06002a733c6810015399633f800a9cc715640034e618aae001a72fc555000d39762a980069cb715440034e598a9e001a72bc54d000d39562a580069ca715240034e518a8e001a727c5190005393628b80029c9713940034e4989c6001a723c4e1000d391626f80069c8713740034e4189b6001a71fc4d9000d38f626b80069c7713540034e3989a6001a71bc4b3000538d625880029c6712bc0014e31895a000a717c4ab000538b625380069c5712940034e298946001a713c4a1000d389624f80069c4712740034e218936001a70fc499000d387624b80069c3712540034e1988ea000a70bc4730005385623880029c2711bc0014e1188da000a707c46b0005383600384690009382e00384670009382600384650009381e00384630009381600384610009380e003845f00093806001845d000137fe001845b000137f60018459000137ee0018457000137e60018455000137de0018453000137d60048451001537ce004844f001537c6004844d001537be004844b001537b60048449001537ae1f580089bd30fa40044de786b200226f2c2570009378e12a80049bc3094c0024ddf84a200126eec24f0009376e11580009bb308a40004dd7844e00026eac2250001374e11180009ba308840004dcf843e00026e6c21d0011372e10d80089b9308640044dc7824200126e2c11f0009370e08e80049b83046c0024dbf823200126dec117000936ee08a80049b73044c0024db781ee00026dac0f5000136ce07980009b6303c40004daf81de00026d6c0ed000136ae07580009b5301fc0024da780fa00126d2c07b0009368e03c80049b4301dc0024d9f80ea00126cec05b0001366e02c80009b33015c0004d9780aa00026cac0510009364e02780049b2301340024d8f809600126c6c0490009362e0028023000d36260028021000d361e002801f000d3616002801d000d360e002801b000d36060028019000d35fe0008017000535f60008015000535ee0008013000535e60008011000535de000800f000535d6000800d0005) (ReplayFast.packedGroup 6 0x7c40f08ee5832a064c7514edf91e60f1c0c0814c9dab150c2ce4ee391fa0d741e583909dc33aac23b4ee791ea17ec4c085f69e2f23d444c85250be53c6647b853b0c2218127e0cfc111ed3b263a387431d493b5e182830112113ba661c82af18753b3e3dd89ab0f6d42c68588ecf1dd23b5c7908acd1d923c6478b8ee71dc23b8c76a8aad15362abc5308a771dbe298454d8a33014623c276fca3b149e3b7c5318a9d09ee291276fca5d1496296c5388a811dbe2a4a78bcf1714d629dc53f4f1994ee3c645408a951dce2aba767d0a315ed42c65858b0921622be47678afaa1633c845648f291e623b768518af49e433c8476e8edb152a42c478c8a829dbb2aac76d8a8f150e2aa454e892f15353b6e8588a7714fd42ce78a8a66a1633c5478b8a6c9e2b3c5485890b31db63b748578ee4a1673b2c51c50b1a1362922857ca070926282275dcbbb1d762ef2856cbf51d722fda855cc030da63012854ccab0fca32b2853d0a711fa342c4298d08a14f34241e78d0a9f9b3f3469990531a613f367e688fc9e23354c7618d54a14b356c7628d5c9e333c5c5388f1921363b8c5264f179e2e42947658f10a14b426c5254ecb946623d451a8f8711e1428e57590a315d63b2c47c856915d9428e479813715d93bd677a88fea14306ac47b509f9f263a9436787b6a13b23dc2a186670c113ed67da8f931109426e5218ec7148942666198c45188e30e461d8c2d12b2309284bc8f70a86199c7ca50959d6a3a9a849c8990b962232848c24d04d608b2847c5390b45423634d8704a1171f3c3e6890aa113184c3088f5ea10f1cac48550858e161c5424390831d521c9448550838e4641e2840c8f50a5a23d444c865d0bf141fe2fc88f4a0fb14b42fc507b99de0e6c67850798e523aa283bced31d8e17fc0d5507591ee130c2808e470c0d41ce2d08e531c5a3aa2838c8fd101a2674407506f9c7e3924280506da0ca186c7d4506b8ece23ea834c5f111e9419e0c089089ca7167472985a0a0cb187c3118f5ea0c70ad41598ea6a0c301ac7534f0185963c0282fc1b311ed4176277905b8cd613fa82cc8f302620f540a650578afa23ca76cced90ad223e282ace511cb2167a829c8a711e94146329865711e223cc01a80baa09f23f41e6835f07214136045808f1d45412e1b583691d454126399873d1d51411e2818e3b09fd41163b488faa08710341ae8404a083202447e503f99de20ec678503d8f7e25ec3e0503b84e60eea81cc3bd12aa0eda81bc8f9041604947bc50358fa61f6c4854f499e920eda819c8cd0eb613cc3db503196e207045b9502f9b763a9a7c9c75b1f2540b63658ea4a057009c47850278eb2409a814cd39084634ea813c6cb0f713f366988d331f9a227447d50258a8623fa811c8f90cd2177432450218f1a1e247544fe58fbe3f9280fcb25167540763ee87c2a037130c303501991f2157c32650178ee223ea80ac869200d404e35988651f3d404647b8673099217847dc500f83c223e2806c3a11211402e41489a110594026291851a9fcb19e47f25007876a257c1dc50059c72390428250039a3a3afc68f5001928a07827ffc6c70f7d3ff663e830918fd3fee6778cf1108621147544ff99d521a6c3b84ff798ae31a27faccb71d7a32e27f6cd3d1fd93fce35088fc9fe3182c47b4fef856e23ea7e2cfc51a8d3fb67e28d449f9f3f3c47d4feb906a20cc4854fe98aba14fc7c24fe7907e242a7f2c8c711b13f8e45788ab12153ece339866b0cf63ecc47b4fe1905623fa7efce7d1d021bea7ebc2411fad3f76459853b10493f6e308860a9fb32324457867111b13f5e35288fc9fab23cc2be8e590af53f4e47f8827136a20aa7dccfb911ed3f462e7851a9f9f0b9c4a782e89f9b34c420a8d329f971c544b887129f931bf44d286fa9f8f1e2c4854fc59a823b046a14fc38a8620927e0c6731f713efe36c86e50e1d3ef62f285e31d493eee7b088849f7322cc2a186009f631d5c7d84fb78e3a213437f4fb58bc2177c7524fb391f2062c7cc4fb18eaa3a927d7c7dd0f753eb6428885911fa0d741db4fab8b3a26242cf4fa98e361c744854fa78d6a23fa7d2c8f30af626242bc4fa38726253c1ca4fa196e206dc5b94f9f8e1a26943854f9d8d42225c4044f9b83c623e27adcf5b11f53e660ef88f89f2f19ac3234f9591ee177445986009f271d647524f919d8210927c7c8f9041607a27c6c1e911f13e2e1b18f069f13098412d8ea29f0f019425f88fa9eaf099c7ab4f859d5e175c290851a9f07175c7c0c89b110d3dfe2a08ea49efb14fc2ce4f7b82023dda7bcc1e91292078a7bbc30706063a9a7bac30508360bda7b9c8c1112a215c46a4f719d8a231c43088af11b13dbe44988ab1ec53db647a871b0e3a17cc2fd88951126242c30d8f6b8c323d7a7b4c6590cb6242a7b3c70f13421c4a7b2c89b113e0b8a7b1c88d135e22227b0c7fd0ffe3a927afc71f0e323aa27aec47d0e3e1c027acc7811eb13d6e73d876d1eb31e0c7544f5784c63a8a7aac53f0ffe146a7a9c5a7130a16827a8c8ff06ba0db447e88a51e993d3e06880d31d4d3d3634f883710153d2e16982d11d453d261b187fb11f939ee47d87691cf61db27a3c40f0be53d1616282c11d453d0e03080b89e8323c41a0806501713cfe16482c71d453cf615082a71d4d3cee6b18d729de7)) (q (ReplayFast.packedGroup 6 0x47665a18b56a16342c45994f15a1622cc2790cf211e2a29a2790ca6514f93cee6a58f3a9e3f352479d4f299a96353a798cd491a9d475e8eb8b1a9dbb475c58c50b1a3ae42c458e4f2d9e5a2c0a8ebd1d71dba3cc47948f1f1e422b2a8ebcf2d160d47567968b049e77353479d4fc59a7e3f127e6cd2f1f99474e6968fcca1df34ac87751d19a5243ba801cd07200542a66829002a15f340c8574f0d9a023c32768cca91da13c3e6538f0e9feb32947fa90a919613fd67fa8cbca1ab309c77ad0ab18253c765f28f1c9e4b2f8c7924f2797c23c9a856cbdd1e5d42ae79990ab215a2f6c77a8beaa15b42b45fc50aba156301a779cbab1de53ce65d48f389e6f2e9c79b4ebb97463cd2799d1cf1e663aec5d090d517613aee75d8bbea39f2e2c8e6cb7523972d7c8e4cb49238f2ce48e2cb231e372c3c791d0a315f93cae550909aa147429c8518f2b1e462b0c54f8f1aa147428c57750a795123c465328a789e2727e478950a593ee3c4a79dcf3b214a3c446ac50a5a14a358279dcf3b214e3c446ab50a7a14a357a801d0031a36429c6885003a0063492857d0af1a32429c68750afa006348a786cf0d1a2e429c6864f0da0063482768ced1215232d2768cff519813c3e78790a919653c3e7fa8cbe9d973b2c8548cae9d973fd465d4f1d9e3a3b2c77a8bf29d9742b46004f1da156303a792cf251e3a3bd45f84f1da15a2ffa792d0ab18193c9e7938f251dea2fba792d0ad17f93c9e8558c0a9e5f3cbc7938ef517d93c9e8568bfa9e5f42ac6044ef39de63cbc86a8bb89e5f3aec5e34f399e723cbc86a8bb69e5f3aec5e24f379e6e3cbc86a8bb49e5f3aec5e14f359e6a3cbc86a8bb29e5f3aec5e04f2d9e5a3cbc78f8ac71e4d3cb68518af2a137426c7968f251e3a2b1284dd0a315e13c4e789909b1d963c3c7688f0d215d470e29888f4a3833b6c47851bf91fe0d8c3fa88fc9ef7344c8628d14a10f1fe429285d72269421630786130c2a184484286a91d52121c3879083210d376675985bd1df612142544dd79bae23f447d8dd11bb20bac7bd83909cdb19942818e6d0b3d36d646688cf11f20ee41df81451b6946f6757813b022203e28ddceb10d9e1abc34751b991f204c485b50e3866e438a8dbcead097212d2847c5ab211d431e47c866b218d42467589090a36b23e446690c6a183226486051b3813a061c102843b028607aa804ceaf201146c6756806f00b93f967568061057a0172762cec51fc93f667628fd89dfb3bf44794eed840a3bb27efc8990fee221a7aaceaf1ea943b673e8e8121da3f7a8d7c5b702ee2a7454d850d21b2037c47851ad89e6174477b51ab9b3e36a417b51a985fa248417b51a78f7225e43e051a591f2403c49d81e4a34723d42fd89730bf1378e47e8ddd1bc60e4a8d0c6791d8a21ac3f188d89f473e8c47e4fe98ffe3fa28cfceb50101467630488f6a337181447b51998bee23d28cbc5f511e946562fd88f4a327181c47b51918c0623da8c7c58311e5463617188faa3173ac43474ebf9d7e21ba8c4c80b11f9461e41388fea30b20bc47f5183905223fa760cec1117d460641288fea2ff20b447f517d9d8611128bdc0bd11e145e632488f8a2ef191447c51758ede23ea8b9c76b11f53dc63ed8f70a2e33ac4116516f8eda23ea8b6ceb3095145ae1c888fca2d33abc07c516785c223ea8b2c2e511f5458e17388faa2c30bac47d515f9d7a0d6a8aec2e911f5456e75b855aa2b33ab402e5157816e23c28aac0c111e1454e05c88f0a2a302ec478514f817e23c28a6ceab0049452e75c8258a2930e5c47e5147871e23f28a2c39511f9450e75f83eca283054c479513f829a23ca89eceb300a544ee0a488f2a273053c479513782a223ca89aceaf0a3544ce0d788f6a26306b447b512f836223da896c80d11f944ae40788fca25315fc47951278af223ca892c58111e5448e2bd88f2a243204447e511f9d86235288ecec511b1446e32588f8a23317cc47a5117900e23f288ac1e511f1444e0f388f89ef33de447c51119d5a12d2887c64d11f1443632388f8a217190c47c51099d8a111a876c9a70e0142ce47e885120a6410276dc03708fe23ca78fcf1f1db62a945538a9d153629dc47880d9150e2a2c53d90b314c213c45314edb9db62a1c87688f114ee29ec8598a610112298a883c20503d5441647c8645131a1922881c14b11e5440613582711d4543fe04d80991d4543f63db89a70f7943ee58f85b116413e767ce88fca1f30d8475150f79d8a10c422350f59d561b2424784769dff16ac77f50f39ea6394c2d78ea8a1e30ef44ab83baa15f42bc5054edb9db62a3a7e6cfcd1a6d43be7e68d34a1db3b6c5484ecb9d9628da84dd09b148d43ae09681351e0143a647b807104264282873c8fb0d421f443b450e591ea184c2fb50e391f60cf43508770a1c330e41548c3aa1bf2dc430b8b72a1bb31f43c28c7ea1b71b4c13687b8a1b316f40bf8ea921af3ae475350d5975e42e45d650d396fe2e045b88b7316ca252c5ae50d198721c8461d50cf9d8e01bc866c60111ed432e47880b9124e02da864c66b0c85431e2778642a18b219c47f508d9ebe423475450c3912a224c48550c191fa226c44f88fb047e0e4285fc3bd12a60ed285ec3e502520f0285dc47b0df942e633788f9041219dc47b50b791f207c480750b591f2) (ReplayFast.packedGroup 6 0x4a9a9b2c53922fe39842d2536399aa33929b0cf311e3d4cce76a854326654d7e58f85bd16414d765a38b4ea6b71ad417e535984163e6a721ce4b1c8645ba722d0171c8a41129abc69523154d563518e26a6a7061c0c48ea2a6a308047cd534f8e1e267c388534d890e1c3a9a5c47d10b24bd29a4c8f903e204947cd534791ea184499053458b663ea29a1cb1f0b6e2c829a0cbd71fae2f6299fcc9f245e328299ecbd70d462f6299dc6a110254ce65b8862116e54cde0f981ef12114cd628e9134a667387c2d253318fca121c7b35307a3ea48948fb8c9723f23c3c98353178c1e4c5a997cea9211a1a6c996c96b0e054cae3f284910e1d4ca62958839222d4ac647b861125614c9e29688f2a0fb07c447981f520fa23d2992c4bb1d4939ae7358e9112154c8e0178ea6a64323d40fa81f120fe149c479531f953a2a6c06f80e51d4d4c7689a8ea4a637397483f53199db223ca98bc61512154c5663a8c86a627017c8ac531184da4b4a987c13f1f314c360229252a617388c70d8500a613448c7129124a60f47f46659301260b3364981cce719ed4c0690290af1f8a47447988fed1e3d40de81b88f8a5ff38847158500a06f07c481b52fd8c263aa297dc20d12114be62ae85611d494bde5a78b64a5eb1bfc4cc8700a5e7124480952f18c26464a977c4bd0ee54bb630984c723254bae3f084cf092213fa974d0411cba4482973c8f91f3224dc88a52e5a2963a9a971c4791dc14b8647b85370c22467296fce631cae46727fcc6a11c4f1bf471387049eb723ec7ad8f59097a3fe296ec13125b70f3481c52d991f61a844529044a5af132c88852d587ba0f02969c13f07ca0ed2968c8f70a86133c45b90cca46f22a491b88faa59f23ec25e9280a59b1b8c3759120a5974464721907ea59323f4932927ca58f3d9c47f526fa4de23da962d29505e5439e47d88a521cd4b0e3299018a5831b9436f9120a57f02340488ea2a57b194c946864ea57743141dc5079a0f2188431292baa0f3187431286270c4241e448552bb8e563aa295cc8fd225649947118e29224d4ade752929b1dc14ad60c8818f24594ace47b919d232614dc2618f5ea56314ec8ce52af9d8e01b427f52ad8ca64aae2af864ea55323c401780e522a149862069260a54f23cc89f893122814a9647d823d06064582951c143028a3c02950c56f0262442a94fd10b131645e294ec8651da94a6e2b6856b1d494a662b783b6a52f04b475152959d8e01c427f529386a2021c19852918cc219c47f5528fa08e140c7159264a017402c47f50738e161c3c73a9072a51b159c2b28ea4a51711ec7705289824645a2943ceb71eed48f647d84bb114a4a0287fd0ff24794a1671e8e470a094a0e47e88a50d424622804c56520114a0647d86a124413f6e47b853b1fb549fe7548f5f0d521c5293ec8fd224244ac34e852b1d5139f68958e7d208149ee3e287c91fd549e63f887f31d4949de34b918aa4eb23ec25e91991c9645ba939c13f025223cc3298ed9221d49c61e5925ca4df130c309926d9fe2261c8c9525f8fe2497a935d237081a222a934c41f08462212933c1872379499641b88391d5146de26091b6a4c72264443505f8d2e46ea897c8f7225e249482f5261a46e221a92fc699237549761db893d077d43e61af90f8a4b723fc45988f6a4b323ec923924100c63f3a92bcec709960bda92ac23122e1494e0148091024e4532928c101226d493e8bb864f031619a447b524d8322063c751524b846a45c2924c6610ca245e2923c16902da3dda922c1f103f645e2921c11122d144ee89d8935220549060b4816d1d4d48fe04e923d86a20cc291dc6f10dee410291cc20303e204940f55237a0a6105447e52358fde3d241e588fca46700ac0a0914ca463139c888522f868a1f4447d522d84ea09dc751522b8fee1fe475252298b9623d2913c7f70d5a462a912cc8719123ff46388c5b18c1488e11a8237244323ec3e39044a43f23e42af865322353dce47c856d09ea442a761c7c91d86196c7b9521d91e2455448f9150a4370f2c12f83baa433334c6714ecb998e328c76552179902324290acc5f18e5484e62f8c6ea42330f4628520f982a30a2856cc15185d3aee75d90aca41b2ddc5c6520b96ee2e4a775d1c516c1471e5a58b60a39f2d2c5b34f1b9e362cea851d0a3162d3cce57f8b169e5f428c5884f3595fe2c4286acef521aa30fa77ad0ab1dea30aa855d0ab1e6a3cbc7998bdea15742ac60b4f35a39a3cd48e78ba4a39b472c8e68b8ea39747248e58b78a39347148e48b62a38b47148e38b4ca38b3c6c8e28b3c9e373c8c78d8b269e47428c7918b129e7f3ab46bd8f3f1dd5428e79590a316014826756808b00c2062402e50d98b6e05dc86c520791f215b433584eb0c853f462b587f31d5e14fc2928fd09f9b19f43154f11842e0422853c4430309426e22081069e433c84545909b214e2a8a795cf211e563c445465003a0063f32854d0a91f99474e80191d2a40b42a48e9520399da33f2900cceb19f947fe6768cfaa3fb33ac67d51fb999a337a8fccccd19b947de64d8ed0a3eb31ec64651f398f232328f8cc7b191547be63c8c8aa3db315c63551eb98b231a28f4cc351891479e61b8c48a3cb30dc62551e39e3a3082779cb991de547865cd8ef2a3bf2dbc5c151dd96da2e0a8edcb6f1709))) (q (q (ReplayFast.packedGroup 6 0x23f2a49c8fb06824582a44cdfb1bee522447c5485a90a23f2a48c8ff230a26148c1548f80e20be2a46c8fd112e1fbca424f879f0e23c2a40c8f307aa5202a30d46111f1522e3f282f2a913194c9469176a90f174c44d8890a90b46244bf9120a90717744598890a90300d4881547f91364462a3ecec700e2425aa3dceb31d5151e6358918aa8ef0f7c76b52c1a4f64b02a3ac899112151ce78287d70da2427aa38c7d7202551be3fb946aa8db2064409546b8d9649daa34c8f90ba6194c882546782f205f476b4f0790ca3c1a9e3c8fd1d4a48ac9e354659f26224292dc7cb0f8e463290fd21f11f146f66d591bd24b5518e85c919ca8c3199c7b9545f8fde22c4448521f8cce487aa2ec8f32272470e08191c311f9516e3ae8f8722c5516627a8f929cff1c147138e7f1d514b5e27492d6a7e34fc40c688f6a8af22cc4424da3a2a6368c8a8545591f210ec049939ea71b19949c652d587864b52a29c2b701260d349e45451963e2c840bb817f1d4d513e1aa807105e5513644c8f65289708fc47e5449a20636fc89f54478a0625d428354458922140aa21c0d501ae24226f2cde51d4d4ab633592aca88301bc7f2543fa1720814282543d887e10d444350ab825e440a9e5c8b31f753cae7908f2b27962a1a8eac4eb0ace123494550b391fa1a5c859530791f6459c4ad918ca7d71f7427787b69f2f13bc7cb538ba45649da9f9cfd727e6462a7bdcf7b27154cfe7bd933f27d6311c62a8c41260d4c067bd9300a1533dec85451f7a67e47da765d3eb267e3b2a786cf7b1e193fd699f8ff4a6834d048ea4ebba67a3aea852d341267a42948558c2e9e4f4cf479351cba68242948e58b929e4b4cf479251e3a67a478a76ed3411db93cb69a08f2ca14742949a090a2a3af4d048eb4ef5a6824cf48528ef49dd74d048528eeaa3934d0485291c8a1ab42949a0933d21aa3142797d0a526823cba8e6d341214a4732a1dd0a52682472c5c64f1ba682429478d4f23a68242947914f2ba68242947954f21a682429479051c5a68242948e28b66a3b33c548ec52059ef64812801cf7b2005474e7bd91d2a15f3dec85751fba7d647ea8fcd3eb23f13c3e99f8f0e9da34cfc64e8ed0a8734fac6645437a7d6332a7ebc6a31fae23eaa1ac4e90eb61eda6c8d1031b2244daa19c139027a3a8aa18c8fb047e0cd415b918ca193432447c542f9db204c4479542d91f63a94a0d8695208950ae0a181451d4550a61dd893f077d509e8698b45169d509631286211d51508e47f8ea924ca1aa47f05421a802457c484541f91e607c40989102a83b219c1da514fa29e24748bd53578d5e4d5a8b9d173133245baa0dc74b0e9a3a92a0cc8b3272f225c9cb541791f60adc7bb8fcea82b0f940a083b4a8271244432870a9f0f3e1c47a541191ee22cc2a1919ca81f23ec19b8fcea6ff23ec62e8ffd26fd50363f792652255502e47c813f2813080c88954078d3e3aa2a02c8f9040a021488a5403a14a4d0479190fb203d3e3647c81f102623e32a00c2a3054a24229ffc6d10fae1f0a9fec6cd27f71f1c3dc53f987aa04a41dd53f78b96174c47b818d27eb080c7c653e99f8a47447f693e8a32346444c790cca7e71b143648ea4a7e3173447a53ef8c26130c8cd50b1907623fa9f3c65311e94fb647e88970d32410278ad3411e2a4fb45868ef127ce42c29f6cedd21613bc69b58af8a7d7330c8df8cc4a6832afc9a08abf15824fac77888f4a7d7040c479534191fa470c56050a5a14a23c299ed33d268223ea99fd33f11e14fa66a88f3aa7cf3cb48eb53e589d2132488853e391f202141059348a7c313b4245928aa7bf23c404781f10052454a9eed0fb15f54f6e0fa9327223138ce09793c09c6f38dc71984fea05700ec815914ca7b30cfc1a18908a4a305a492853d7868e0cc29eac7cb066e469a81bc8f9010a40da9e9d36d254a3a9a9e8c7e50fb20bf29e7c4ed09163b829e6c6910d4e462a9e5ca9d01b22a6a9d2d3a522fd4f2619b8330a78f1a5c8204e319c62384475253c589d213b475253558f8e4d52976d2ed11ed4f0e02193c1805245329dfce1f1c5214029dec7cb066e1efa9ddce111c1e13fa9dcc5051c3a13fa93ec8fd1d5249f434e8e810e094bc647b84c325e14ede815803922994ed647e88f51c0a3824295927d1cc641fa9d9c8f50c2214ac83f53b18d6620c29d7c85327554eb647988510a5a3e929d5c3cf11f9396e88c8e5b23314ea6016914ca74f16ac29c859e9cab39542cf531380ce4c4a9d2ce7923014e8e20b93a1880e10129cfc8f903e204c47cd539d82624e6e1e683b6a733371c753532f9ebe4cba983cc5318ce31d49835395a72a23da9cbc7ef11114e5645992b0a65b4cb4382539385563a9a77ec8f30b56149c77e896b231d4e461e18908a61f23e4101930ea71f16ac754538d8b5a16829c5cce924064c0467c8ce119c94e26349918a9c83390471c8500a70f0564953538588223e429c1c8f50c2612f49bd5381882645f29bfcc6126fb31c4641537b91ea465c4be9198a03723dc7af908920354de67af8714a6ef13248664f2194ee3c829bac89911e93c4e0319240a64f07c499388f4a14b429476d8f12a6e730646165371963e1704590536f91e604949b3536d91f6018c1838fcea6d72c7c0b88b20a6d331f41888c7ea6cf23cc7539241005e) (ReplayFast.packedGroup 6 0x30b46208c5318c231c464194ef267a339c90191c7241a3aec90792112426485c66b8ce52431568e33985430c19486667c90af20063f149b08fed21de3c346798cf5207e334490c5393a78a52f2a3dccef19e22114a3d4ee9987230ec7749392ab434f1475286cd0f7d470e8e188f4ab3f23d425d85d92231452646685d3255936f647b8205226636f48504dc39b864522acec4cb09fd566e1ea81312071566610290a0ab2f37e46fe855d0a4614f4abc559587aa23caac9c8cd2905531646694c4ab231f5c7ff558f8bb23bdaac6c5d70bb23a92824cc39209230eaac5c5270c2216ac8ad55898a8244d2ac3c4ed2a995616aa78884ab0748dc206888cab0301c41a882f2aaff07c447988a529f1475e5cf9541173947ee8fd91d72afa2c528ebd1d7165955f658f8b2112862c32abdcc4f189a0afc3a488faa8f733bca3d8cf0aaf348ac98e557791fa14b43509575a22e55ce4d89040aae314342898ea8aadf43141da4e359c6a393c752556da18a45faab5c4cf27713d0e4788ea3257e3d0a6d4c06322ae36a48ae55698d9a4b8a9e1c1352785559e47e9189133644aaab2c5d511e9558e27384eb1d4955860b7816b121153ee77294fb22d1557e57d8f3311e62ca4595936b161a3cd2aaec8f9012607c4800c8f920023e6aaadc6750fb6556645a911caaaf396c754518b8d2a3b248c5555591ee22cc2e592b125fa4672aa9c4f11f261edaaa8c491280d43766418c8521ba31b49094fc78f0e3f1a892c8f30b5614a4892554f857e1d1447d54078ce63b52a46c8fd112e4994a06948d0a52501aaa6c7510fb21edaaa5c8f9201e24ac889531188764c428edc8a11d81477e8ef91db16e22dcc5b48b5d12962d6aaa4c8fd11324102aa3c2bf056e43f2aa2c7c70e8a1f0a78ec8f511324b2aa02c18b28093c9e4438995111d4a1e21f88cd201d4fd647c813f27e93be661c873b1875414e96488fd24ca414c4c088a5225a3be43528ea9250e4582a3bc3e328ed4a46948928ea86f23f47f5890b11424622962c41f25893b467689436a3f33b448fc4f379e6e3c9a76ecedd165947ee8eb8b2ea86f50dc8fd533da86e336a7facff519023252792cf25267a3c7461155439e4a307aa1ccf2518393fd67fa94389e1f32647875507813e541aaa0d54103f623c2aa0c8f30cba23d2a8dd22d2a35540e7029502a71737fc9c554bba2023a8c87c94baa81b503447e5365a6ca23fa93ad27511e94b5e39f84bb25ad521e3a29486a92748dca4954a5a46e52928dec5d31fbd36c66d891bca7c315849f05251a4a223caa9fc1f103ea4c9c89253efa7de23da9e1c08327854d5e3629356aa7b07c40fa932722454cae1a6932aa6630d34998553ba58623e2924d24911f1489e3aa9226a463174425d9230aa73225c3f78886a0bf1fc482f55378ba623d2919c267246549c613292709e9b3d3447e4f3f9aea3cfaa7bc04129ed51be3ac946ea96711eca59547b874a51eaa9ac35f057208d484854c1a98223e28b9d17311f538ce0478e32aa67062404f82cf23614a7e94f88f8aa63173c2908565226954be2e884c1096e48c292fc74324bd54b67eb88e904853cce9a08f32aa5742e43348f78aa5310fc44554cb8b92532a8c8d19111ed549e458888eaa4b226c44555238ba6221aa43c8cd290d548635088a50ee5547e2909118aa3b04c4479551b8da61f1c3df55198e8222c49cb551791623d8aa8ac7bf207a3e6c04a88f0aa273d5ca88c3cb076d543e64b8f0eaa07540c47e550d827a542e022914caa13123c839550781423a8aa82c89b1111540e932852b231154062929134a9ff4e9475454fd8a664cd2a7dc36506ce3a8a834c8f520d24462a7cc8f50cba14b483493daa99712eca6551f7a3ee47e2a7bc083024e4f02a7ad03f11fd53ce7918f1b203e4dac58654f1990653bea1c8c931fe9436e3e390daa71f16bc9c74d899b12361c98f88f0a9db30e43908c3a9d9730e44ac8c3aa42f485c76554e987aa53a2a75c2bb11f540b6366902ca9d315bc1dd54e78fba5396248870ea9c710e446888f8a9c31f7427f54dfa326260c8cd5237a46e23d2795c8f114ee13c45318f2aa9bb04ac0978ea2a29f453c4785069931e41a2a6dc87d1102469aa6cc8f716b6437ca6bcb6516f553564788a771e554c16a1b9304a9a700bc0b681549f4323f444c9120a06340c47d08908a9a314e4432859f131a168aa67c8fd0a524102a66c74f0ea63a92a65c753099a4442a64c1451aea099c01594b6a98f23e44668ea51f7a13cc88554c589de52f29c8c3c92721434e5c090d316b62d929fec7c70e8a4ff48138ea4a9870aec20f9042a983444c4948f98a97f49948bf54bd8ea21f6487e54bb849a0ae492553fb8e8a4feaa5cc231050152de751904d229952d67578f56a967158487a54b1812e529aa57cb8903ba2e1a7cbcf9711f140366778cf120f64032a56cb71284a2dcaa55c8f303e244faa54c17902fa24228e1d1c30a5e23caa53c06d22b151ee1d188ff1d4e210ca3d54a59136524aa51cc8719ee325c6738f0f294350dc66c511f8caa213c88f549f87ca486aa4ec4f509e63a92a4dc8fb047a4dd2a44c8f909ea5222a4ccfa72351525e17c895105ed40be89b8d91205d525636793eaa6eb23ec8b0891f22c937766ee82ad1d4d4d6e358935aa92723eca49823f26ea)) (q (ReplayFast.packedGroup 6 0x23d425e8e4326f54c969e693251cf55ab63c19172ad571a7c40955239136548ab20cb712c822dca6e4cf991b92403ab54d2751d515a9e72b9184ad4b3b4c7d55599ab3223da9c4c6a727115a8e166833925255a8629e9134a1e73bfc754848521e5463e47985ab0a4e463ab4fc8f5114a14b4834569da3de47dab4cc9872d313cbe5868f2ea7bb172c47a4f2f9e5e4f72b4dd6411d4d4d8680190ef26c14f7680f93dd2c795a667038e0b2d2141163509044ad2f3fac895569591fa3814704852b281953462db94d09cf339e485256938b6e16f4754569191fe49948c2900b0d5214ec754568f96e22deab46ce1d1c521682b45c53b20155a2675a8ea89cab226c47a4e5f9cbe3952b43c06b05e959c6b388ea8ad0b175c2ec942ca9e753cc47c5683ad0623e29d0c41927415a0e0f681fd22255a0607f941eacff0a4417a567d907a2104485567ba38644daadccf5f2b713f6e2648fda9cef39dc7f050a58e2225bc38a54f383da07fc88951eb91f207b40ff8f9aa6a323e40f69350a0533ff462d53619f8a3fb49b054d59e9642428e8d1d11fd95856b0a94d4aaf755ec81491ea9ef740a47bd5217a05255ec90b563dac7a5854a79533faaf640a499f5403ac7a5854a015301a0524c02908d57b2421475eb1e961523ae42928e5d6152c7a472a8f6d57b23d93fdeabd8ff6a14758548514eebac2a58f477551c9ac2a58f48e44f2fac2a3cba8e6d6152c7a4732a1dd6152c7a50ea78dd6152c7a3c6a791d6151e453c86b0a8f20a03f58f480f51c5ac7a58548e251d9ac7a476278ad63d1e2a2d0c5ac4fc5a0523f127f6d0291fd959e6abd8c52acef58f45a05675ac7a2cfab39d57b18a959c6354927f12de1c428c0c541230159be3f08f6b891a1c2a836d06d1ed63ea2afcc8ff0a7220e4afc52fd8c224bf26c7c0ff22d1435608691689deb58f4abd96151dea484476590d4a7d340a48e993e89b27364c6c7915eacdb00d48ab566ba386559ab34c2bb2b09599e7bb88faaccb0c2c7535663913223d2b30c5252a91597e24092e2acbb471c905d20b1e6d596e3ee903cacaf23cc01a9656acb32264a91565791e603fc1ed9102acab57043a2915caca748dc1c386a1224159466e0912eac9f222c4d99584ac9b1f74a22564b86a64422b24c4c92c65591e8239072ac8b1a84aff55258e8a5492765cecb184940a681488ff1a7222e469d5029a05223da869cb6b21a5590e94d866b0c9d4c6e206923724c226d44454e639cc64c6ab20c617037e23dab1fc0ff248558f659a93f1166d58ee1ea925cac7323dc5ae8b69284d58de6ca8ea6ac6b528467356338d9e1b44752562f868258ba771c8fd047e3b8a94bc135252d58c69068ebaa41301bc15e9208ac5f00c4140562da1f250ac1db562b90ca1aa4368848f0e21521647e8837290958a617d892505f9589e5b881bb16e558960df8b4516e62d3ca6b5623840a04c40f88085086a07aab10c205010a3e32b0fd3f1132e23e421f940aac3b23e421d940aac374ebc1dc561986ba10cc93850e9883e43a2b0bd4d52c2b29842788a62aacb2d445b295a6a7e34fc4ab288f8ac2712443f08716ac231f7438b559980e25662b07d43918614476336886322395836751960b80de0bcab04c5cf0ba23a92b03d04d2371581621a95fcac07470ca40560186ba10d496e55ff91f61f1c80b53e18d9a4f82afec1312bf70f541dc55f99fc2268c8bf52d191ee19cc96850ab91e600a485555f79db600d438155f591e2034cae255f39f4e1c42af8c8f90ba64412ad4cc45213230e461d95a918321c9ca5695ef9e6e2dec5c855eda2da3aa2af5c2b91d4557a6179895b05e9555e8e08702abbb577444250e5a1ca555aaf3c0ff22d536968c68da522c157962db859e9e6f475c79b4ebba3ae3aea79cd1d71e7147868eb91e09de7475c7794ef5a3ae3bd286ad1d721a9578e47d889b2089578615b82f305ee0d3c76b55dfa1b2167aaeec993111d576e47d8ea71eee08e48ae55d9a6a623daa12cf872222176447a55d7abae5094308912eabaf3aa4a128613225d57561249170a4070be417b87e51f4e1c526dcc493008a1f743874dbb9b7636e489b4f7b99c223fc99e8ce71ef6480c66a930119a240fc67b55d391f2080c7cc4e598a6644d472c85a89e2745848b182391e255746204840b2ac141ce3ee9072ab9f00bc0bf94aaab9b102c8be55cb91f210d4a0555c991ee19cc2a184c32321571ea0988feab8b23c4017921cab8714f484355c1857e1d2447d55bf91f215ac86355bd879a0eea6d0c2fd1b420bcaaddcf931d5e52eaadccf67091249faadbc89b0e822222adac26d260b0f9480351eb983230cc84c91e518aa47ac63291ef18ea47dc64391fd2a1e4c149804f818e8a3e02ad9c8cd0ea22212ad8c8f3006a507a9aecb7f21a6437c9ae54639f364004a3152f59ebe423423e92f4ab5f226447a55ada84a23d2961c3d502620edaa05c8f9281624a498755a5ab4a26c496155098da25422ad5cb1f0b862c8299cd33911e9394e248866b1ca556a661c872d1875569e5be8b45238d56562af95952531445e9d783cb222d4bae33992eaab4b1d843af9116a4331b44247870aa5871d843af9040a30f23fc8c089b1230d40f63e386c72079487e2e288f90cce487c4bd92c2a42f475c67088ff239e2dec5c88f371832) (ReplayFast.packedGroup 6 0x1f7caac5773a4f251ac7524e7791fe4994ab388ff24ca14fc73b5771a75e0f541e691212082397473f576f912e5d42b57c7f12d5d5d9e47f8f590eea1ddcbb34e778a3e39dc754548f883e523abb6c4f10fba1efabb5c5c525fa468abb2c6b30fae3f44bb25769a39e5cd2bb1d29b2ec63a92bb3c539230d5d9690c8ea4aec7123c3338ed4aec35124753536589ea13cca4e92790d3251e2999c66b11fe23dc84b8543266622cc2619364ab27225cac954239d56412a78fc54327493cc67988f1ea3db23fc2a191eca8bb517488c569991fe5a64a11568f91f21714333910eac935924a70570fae1e5a3ab46d68d1d515d7e54e957115355d762d985b512155ca60f881252e515d6e7908f34aeb330c4babcc452ced502647c812528115b5647a8b4521be5b52baad4e3086610d447c87c709de3c22ba9c2bb1dae0be2792cfd11e49439e8aa9151243a3e1c87357518fde564a8f6c8ff116e1acc8c34f25a4be52727bccc77190d569e58f817b1641589685690d12ded57fe3e395ff22eb25cc8ba570f96ba23dcb8796252b4d5be6b7c8b1ea9bb53747bc55ed963e5a4c5904f1391f60d047894da991e236a447d54fb9afe35eca7d4e898f1e3a1c3c88e892bd9462e3658e012315565e70085df2b2d53266bc8d77299147868f08f249de73bcc79251e3a3c2478a794cef323c53f167e28f289e633f147985673ace647b2ba7d67318cd59deb398c649dbb3b74b3b51fba3f659da79ccb971e7159d659596749f9323fc45c842311ed441e0429106ae071b1cb8156b5ad6a23e2b42c9932d09390e72188faacf74decb3d5203a92e480a927d3f1249d3cde79b88f8ae575cac47d5045a08a23eab58d6b111f140a681488faa1d343a447b56238316588ab29d3af2ca5573eae788f2ab4b569447e4ff387aa4ebc1e68ff31f9145262779148a80b501447c55039c12540aaadc86b2ab54fce6ff8e0127e54e2e6fd938a9b6346fc1b756e38e8e5b8aa7ec55d29f9487e90f88f8a3ab1b248ea4db39b6636c2804c5db0fe615048044f0ba3863c2a86ed0dd26fd38d670c8e34ae9b0e741cf8f4eae970cdc8735749a08e3d7aba3c7310e5e4c5a883c1f1220d3aee2428502a5c7120c9715721953a2a6cb90931eaaf750e48e3957aacfb59f4678543ba8763aeab5ed6bd19dd5d1641e8cf0ae872e1cb6257418cce5cfe2e2864e9e6f199c2e2910aaacb2dec9055735ae6a55928e5d1cb1e6d5cf638f84890e2d4c0e8f78c7523ee321ca878ce111fe23f4667903f26055cee80f91ceae73122c2ce53619906543ca7794a119aa339c6728cf719e642bc7869360ae6f23dc45b84cf0ce6150c8c8537da6fa3c3a89cd137123a44e2aafd55f2ce959e66219678a0a323c401a905122a207c488d56b7886e5ada883d4dd220d595e47981f10256595ab9ad72716f55cce71f8772ad5323d473d96851cb65aa2b98c28905015cbe79e8280ae5b3d7ca735625a03e3ae4b129450a35f407c8d78b20ade32a7454d96f1263d5cae34d87932bfd5ca610581eaac7f048cb1f5231899248c29c3c029270d387693792b11d513c664ba8f18a70f23cc09281c3270d38a67148e1d0b3d5c9e86f8b5ca35f2bec8d788f2a41b483475d509599de33c47fd83a507464252b92c28f29fd5c8e47996e7254e5c7c45288fcae433ae4ab8571fa54e45048e19040ae3b23e4a608f79011e3b92b8dc6631fd539e647f86a91cf2461283ccb7120f22dcab8ccb7116e65a6e0dd969aae2f23fc41b86a92309508e7068e071c16508ab87cb5d16f6569cb8794acae2b2dc45b994ad037e06ec86b57139b2e454a99ed33d19cd5ade1a6825d2d6d48367f6920cae231abca09570fa6be407ab86cfa72bd15c2e47c904d216d5c2647c8093216d5c1e01488f0ae0b30b4b7b5665953a03a454d4da1ac523684b3256df86a25b7ab81c7dd278a5512b80c30d061e242299fcc2521a24cfa73cce811cf146be80f963d235e2c7ab7fcb951e7142c667790b119e15bf65949674ac1b3c04b0656fb9eee0bf2b7cd0d91641582e169960aadc712ecb7156f7988259e2b7ac89b0bb2221ab79c03529555bc675b9570addf1f1ca4e8f08addb3bec93256dd96f65b72b75cf35203d5ba63e391a6adcf3b6c01a86fcadcb3b1c77b56e38b924f92b70c2a122955b7e03682f2adbb30b4b6dcb911e6e3062b5ed6bd19e15b6629d88390a5618448ad557ba41655eab6bd01f16a13fb680f91c6a0c33ddc8304ef9987230ec77c8737121543be8778fecadab471cb1856d3a9de30646418c2d18e25b46620967918c1411644b9044ad9f3f8c44856cd890a167ab65cb1f1642514475a9692ad9331b45b4935d172a3ce4a1c8b6516f6479c6188b91188a3cdcb398c1923da4cfe616933ead8f31c4a78506185fa0be41259060ad8b2e4479b56c39d4e3cf48a556c1a03e2d445b256bf849a0bca6dec0711b794c06ac68f80a9ff09348b851cda39a3aea9b2d36529fd4c0e8fe94a126064c02b5ec3a3074a3a9a814c6a1112e391286ecc6318e243748148c82a46701040419232ad77558c752906d891a3b82b3dd199232e5504b3d5065a0ca41b2a45cfa729155356a6a8ea2ad7312ec73d56b7859a0ce40498330aad3120cab456b5aac65ac2b59c4cb24615ac633590c913224432908d20f24215abe34a94789c87)))) (q (q (q (ReplayFast.packedGroup 6 0x3fc28d7ca87235d3f167e28f3aa80f3acc2de8182a91f1a5491056bb8dce5aeabaad75511e1546e466901cad474e54b51565384ea594abaac8f32eaa4bbc95988fd079a0d7492e81632a365d5495992ef11e623f41e6835d24ba1f1c36988cd2039546e09488f929824d240ca819309e21f74a8d52ef91e64bbc47c81310f8e4acc47e835d079a5d54a4783b70da6501c91888f0a80f23d447b88ff0a72383470286732aa9523e47992ef11f204c495988fd079a0d748629755291e0edc81c86d311e61f1ca03923111e1501e36988ff0f8e23d447b87dd0922504c33994070f7e521c3578e3524dd523e47992ef11f204c495988fd06ba0f34baa83b704ea09dcb2988f0a5df1b1c3e388cd20395d2633586c709de1f74a7384912e91594e47c8ee52e1140f67d382f69e4b132427f51cb805252aa979c7e125e55c9e35987e12825482e9059727239557fe2489046ab3b19ac2b5929b2ac6567282fcf5f2ce15ab625e96aca02f391473f9016a5671a84862975511e61f1c95983e511fe1b1c82f88f12bfe46fc1ae8f25246240f447a88a52a06594c86283e5075e40f435088ff114a46fc1ae950325de0b3420f87c7291e01c41a894f72e560be2b29c4ef0fba521c3e184bd2ca65484b04863d0c6e38fc8364f2586ba0ebc1b58369237e0f9436388ff0d42431447988f71e4a4afc47a88a52a064b642e2974a9e4b23dc47f88f302525dbc79255ff91e21b1c3e3975511e657fc91888cd203957fe47a88f125665d54aff83e511e623dc86286a111fe2294bb794d4a0db4eec83652ef8d8e1f1c3eb86b325de4de281ec7c70d8e48c43ee903cae971f7433496a3a4de521aa7bc2cd06d20dac95f86c706a253dc94996a32792412cba592cf00da3e1c7548f5f22b21c0c1fd8e1b2be65b7a96cc12928aa42d40af93c0ab4b4994ab3501d89de4072b29c8a50d8e1f1c35092cf097a4bbca4795211c9238fc72584ef0fba14148cc862d0f85521e7af927f2d67121c7b354d58d8e04a447c94552e12064c0ca90b927e248b493787dd076e4e74adc93af265157fe95988f711e223fc47981292eaa5dbc792c6c70f8e23cc47c81f10fba058ca8a5729810a5ca2a35c84b10664482959c7c7218a5d5447988f1256623fc47a88a528d6557479288f511fe23ccbaa88f1256651acaae8fd112aa57fc16194d509de23fc7e887c70fb25acc81688cd0f85535620f834d28a64f24048808d209653542e9812d031e40e420287ef119a521c16c9653240e525c40c8ec72b4957fe4aa83e107ba23d447f88f32eaa23c4959946b2aba3f4445287c70d424314aff923d25b24b3c8168e4f0f8e23fcaae8fd1247a40b445290c52d5e4d9494d8ea52ad23d6c3f795f89c9f107c166834d1c9e46fc1b4836b06ba0ec41d39503257e0cc419d84ef0cd6582c755802927824c94752977309264d6cb4981f72e01393e1668f871c9e424409a812d257e3a8c0c891b09e4b1b1c792962b2c8e23fc82f88a50f8e1a84bb287d7097646b4809877309125d9ab23d48f0cd6539c3ee84910e3e411c93f87c32c8e14ac72f86310c7a41fab15d05f1fa248f4967929b1d4a55a4729962aa91f0b0c19b9293075e107c161833706a24a4ca4792b521cd591e33587dd2c8d439e16c8404ab4b46b4bb957398cd65ce2aaec8f902625572a35c8f511fe4acc47887c72eaa23cc363905f24623f4446696eeac573d7cb158ea8ac170dac8df841f20963d2c037960b292e3e9cb95946b2ee63aa494d9568ad27440c89f91c32d264a0c40e859e9c9f22943e386a11c9e5694292902cab4b40e496d93af2b494d163f29544ae471f74a095733aa8630c2918c8f9026207c4800955d2ed94ace86288f711ea4acc47f8fd124623b5492f8ea4ab9b07e4ae652b3a56623d445288f711e21f1c35090c52eaa23cc47c9455026207c485c970927e223fc2a197332e4623dc47f854311f204c4b848195032648b4a2a87c70d8e4d12b91d7372e460b34b7188ff0a8606540c9922d012623cc0f88131114a1f1c35090c52c02514caff90e711fe150c36686cb0f661ea493c8ea51cee12147149446a1cf393c1d383fb209600a48a690e7227e124c14891ab2bbd5c8e36384910fba539c2cf94132b724b842db85b3115a22d440f9723109e3ea2959c8f711fe5dbc9594e4fa0724b6c9d783d5265239fa8f6d04b29a94ace47b88ff0a8623d447887c70d424314baa88f311f204c40f892b30d8e47b482f82bb0ce6554424887dd2dc65684727859f0f7e54543f9926f09e25a648dc96932e464ebcb7d948aa56723fc47a88a511e21f1c35090c52bfe48f496786c720be4acc47f905f0d8e23cc47c813111ee150c86296010ce612443ee95a10b3e1fcc73b85bd1c5a5dc474952b3a9ce1f748d395a11ebe23d447b9089092219cc29e85c725664ecc746859ea91742e49f888f711fe150c4598fb9272a0ff48c38ec7291656e2b99c8f7097a184cb995345a17206549f8808503e204c445288f70d424d14748904aa68b0edc961939d275e4ca47138705211a422425e9733ae663fc2b7dc2bb12aa23cc47c81f1026240e41b4836b209a5c2c85a83fb005245348159449052e0a44b7d4e918052453406390e69d2757dca5552ef8f064bba746ce8d1d263a449a24ed58cce15b42458ed4a63b4a6c98e55599196) (ReplayFast.packedGroup 6 0x51fc47a57b18e8a23ec11e8e8caf5b5eb447a57af8606092c9e857ad886a23e421994e30ba61b1c9f587592f3d3d3e47894491e9d5eae3388f70af5314b4aa44f4f9e9e4872bd3cf611d4a3e4c8dd4f13a48e3c4aa67d101299d58ae087962aa7f30f9412f93f8af4b23f41e695e7abce23f2bd1cfa70d5a57a2bd0d1c30a5a44dabcfc7dd286a5e62bcec7d30f755e6e1f295bca8bf2264a2f531d8ba63a9491585252639517e3a8945ea2f323e4328865f22f15e6647c929b218d5e5e29f931cae8f1b1caa24eefa596398c754518391ea2294acf922aa7030d0c9c0568191e60f34b4052f58d8e4bd2961c43525853a0673a8e812305577eaef872f1ddd466647a91992e8e43927c4cf8929fd5e561b49090af2723c4031833f01ba455aa6ec8f9209a4b9c0ca94dca86750cca855791969e58e45b5935ca9bb23e40f894dcacdb23c40f8966caf1f0c1c03480d1233d5e3611f82ecaf171244a705789886a54a2b9ad1c32a823b6c2bb9102a38b585c9a08b152dfa2d448e2973511e94fa685793e8af0f3b1c038905caf0b4994b7684870a055e0e09483df2f030f1c1dc577f87be0ee272ed04122423974846520ba392482abbecb5d287559f6b3e8ceeaef71f84262877ea27344e44795779a37e0d74444518590ea21c48c253e9a3a64fa48e888d11e6148f647d874724795dde19e88f0a4ef1abc93b5451a8a243ec47954578bba515abbac5dd110958de95394492c6d43fe15b90fe9d234fc42e990b6ab6722c4ad94e8daa9e0c0c9ba53b39eee4dd2749d3f12ba648a447b548b85f21f94385538187b24e02b7dc8b309861832b4cc8f51132465aabbd57711f9577e98b87311ddd3dee4288f7aa3574a348bb4e778f8e40b48d34dc39b8645aaac4cf612b1144d63ff9134ae7f19a4b9f50e78fde23fabb3d2af1fc948961659224aedf1d14bb751ad9fee47babb2c0e922bd591e3849648ac5704a49208166a99f4f0c751507191fa14a441c9070a5f707fc97d4e7f8d42225c7bd8e7f08f648aca675577914a55dab49d33703d54d6e428852d1f394c962e988cd1f0155de47e88512aed582e210964aabf3174cab4c89b2e554d9628190472dd945d628389770a01445e47e88510a461fe47ce4f5b909a242a85dc6cd217553ee07e810b29f54d569aa8f5aaae755cc88b55bd825256f27acd02d1cfd49ce2779272aa3f173ca8f4f5b9eb63d648ba52738b8a19a4939506d828241b2b57c3992285393e67f90aeadbf48dc820513d81c644f2af9d4cf202d5bb641988352dd957ee09495faa6f32d3ca6b96c4a17b0f5485e54d59e6643ecb7e52d99ec251e299ac53526695d16ba28ceea0db04ec7515609869a0cc28bbc5d30ca645da998c71f26615da65a28b4f2ed223d2a90c7fd26ad5cae44589b5110d45de8bb8977223536b65bd8f389e6f4a6c79b5759a8725d62b64c03506724542936d26d11ed3d262a090ceae971b1c47b85c52e954e969d287452ea94e9647b88f5218a4e942ee88ff11664f764669524a107420c98b54f791f207c4b84809327e2518a86ed1c3283d532e6c194caaca709dcb2954cb9b0236149b353a5a74a1d14baa55a9988a59ca9d2d3a507ca1d1447b88ff116623cc47c88f50b96226c9cb88892a5223f48df939d0da656a435987ff0ffa4f14a6590dcab5323e447b88ff11661d1447a85cb272e23f444d952919a233fc69395a911e623e447b88ff116623d42e58745272e23f41e6812502b65bcc47855a995f623cc9b596171e665bf41f28c6d02c6056cad488f0a1bb59bc7b056dbac62437c47a4eeb91ea3bac86f9630ab532e2447b88f911e604941e688f521be2d6c57d8f2d23f62d145a98b6916fe5bfc5a794d92d8a550c78a91dd23c2309461891e516ca3044ad49673273e4f8ca559455150e02946478a7715363c8cb6d56f3ade623ca7bdc6a10df95b6e47a8b451e125b6a8fac35d25b55b6e60896db23e94cfe1ae9512a2ff43348bf919ca44b09a4a7f51f5a1a231146128c2d2dee5d3c63a91f5244a47e46088ce111fe543c99f8f7b19de33c4a77884307464374b6594f727b95066042939ea74b1d149d253dd984a43449084eb5a372064c0ca92dea2ff38f48bf4ee99dd23ad48244e559cde1c2aa7bd01f2da94b7e7ab92c29e132d3ca6c54a79e02529a977c5dd11114e969d288ff2e6e23d29d2d3a525de3c2421e87c70d8e4072784d2ef274a233c3e384ef1e114e9697788f9087e10ec3e386c7234d45fe8bf93a525be3aa2977c8f111fe4bbc47b94f7119a17744598e55111553de97790c529ee23cc47b88ff11f204c404993dd283223f41e688b30a8607c4a31945521723ee471e88f511364e544458889237e3d2481c86d30f5656e2a7bc8f311f204c447b92ef11fe22cca7b88fd079a5b2460888f51136172c4448f490da636b2b64c8f325de4314a7b88fd079a334447b88ff0a86338458687c7191e23cc47c81f102622e2467f88f71166349c57d8f2d162a2d6c8fd8f1511ea2d1444d90df0b9654945a991dd1112230479491bf1e9240e43698c252c2e4344bb68f3528c659d430a860f0c22184c5a796c92b7233bc678883d206953de47b88ff27ba5062b6acb5b2daa23da6d6c7c704fe09f447983d511f207c4ad8976d237236b47ab8d9722a548c624894e09e7709949614ff18986)) (q (ReplayFast.packedGroup 6 0x4c5c47a55b991e655dc47a50cfa2b246c447b85410cd2433a839d07306d60da495f835d11fa23fc2018401237e5eb4adc88f323724d149178337208a3e1c8ac88cd2907225ca41806f11ed56e6abb88f4a0e70dac1b492bf06ba23f43508897080610048df97ad0e8a41cc19c922f06ba23f435095b9066e48bc1ae88fd0d42225c72290e306720dac1b492bf11fe100c8df97ad291a462476d922f0d423914a1594b71b963eb4af94dcb91e648bc35081f103d60584bb88edb0d42440ca5594492386372c82095671e9a1bd437c83b910724acc6f482db1c8a54b47548245214e501a8c4c8f906ba23f49178337208a0dac1b48ea31d5623fc8df88f3252e23d48c48fd126ae38c28c4c337245e0d7447e86a1112e39148df90e311e65dc447c904511fe23d47e884bb0ba63a948c48897271620644668890a3134624b9a88cd2be156e6381835d11fa48bc19b86a1112e39148df88ff11ea540c7af5073a68a23e48dc942b11e6403c7d6932720814d162779344a91b23f4428847d29194d16c038331119a4d1295bcea509164ada8e2c8990fde5efa821d7ad20853b7676e8b1f23f63cb457d8af912822c8272ece271cb9482e90588f4af2f37e4bcb4f1b9e364712a19cd79286556266fc95889d1b1d147464f899afe3e2296ccdff25b1529e6ba94a6ab271d14ac9576baed623d2bf8d7f12abd5f4ebe988fc9fbb3f7447f5807919a4fea89ac5e3226949de3f89276a8f31fc4a3c5177a2ee23e2b64d6c911e153ee6bb94faa17b097c85e55cd86865732aacc6712ab151aea3588fca6534ca447e56adad5a23eabb6c0932ed95916b2288faafff22344d68886a9bf537c47b510da21a23e27aac56b1ea95e3e031978ea70307e49c053e58eb64f92bcac2d12f294c36137930caa431d2ca9053c384e24f0a8c5cdfb23155356a6a955ead0723e40c59682ae4736146c09450af17362c6c39450a20f3b5c8b058059db6454a987c8f926a64c3aaa2cfa91ecd401644c88f4af0b1f743f78f712f0a559a942d285200a5a6282ec42108365582973c8f125ce19ac277826d0fba124482e92e7119a1b4c3ee84ef2a8a23ec13b8275300a4d4c19588f1241223d4883978aa0bb411cb26905d0da66014190831f064e0cb4b9181f12ffd5c8e47a914911e623343ee84ef2a8a23ec24892a92e46219447f5723ae5a3e7c75b8fa70ef658367bb9628a58b219447f52e7a5ce23fa7b6c8f50a4256347b652e7b00a09b413b827506420cac193832d0da64bcc973841f04da09dc13a980526a60c841958327065a1b4c962826d04ee09d419086d306d658347d39722a58b10149628131285623cc756806f2a660be416b88fb0e8a5484be088f4a58b4d4c7cc90b909221f74a098fa70d5e58349628eaf27894b9e24887dd28263e9c35792e72172601c9a9930f10ca12443ee94130d5e4b9c85c820520e6051c7e495b909d213b43d787b51c6a3eeaadcd0472b724e9c29c8e5f11e653dc47850738fba41cc7be93c5208d601eb0682f31d5e4f1494a52e7a6a63e64973942b11e63ab4be088f4b00b23fc47c88cd300a1ff4c0398030eb65e62c01d80311f22334c0287fd300e4414aa087ef11fa1ffc8df827704ea0c7c19388f528d223c447983cd2646601447c88cd0ffa1ffcb81532391f64db498d92a526464e64be396b4a64723c407f810126463d0a9ccd145273244dac02d80311f260149f985d311e94fce3ac952111f61b4c93b88fd0d5e4fcc47c88cd04ee0c9c882926127ce23cc1e688f12a6e5f94af3922cb00b23e446698050eb65e64c03c5d311e96016c0188f9119a60147de9105300e26347b888f5064e0c8446692692b02194432a88cd04da1b4c3ee87c31f961f1438e96ceb00f23e446698051f7a431aac0cfa70d665602c02c8f9119a37e42b696b511e95b3e86196ceb00713bc47c5537a4ee54849f988fd11f643e4a9b92612fc960067d490351ecd5ffe47a978ba29223caac0c2f32b023b1c335978a9f6b22cc7da57fd876a24e41df513ba27623cabfdc8fd0fde22649644ebf90ba3afabfcd72b11fd5fdeb9588feafeb48dc8c657f38fde549abf8d34129aa5f2457c8b15161a0f94afd4f2f9e5e5baabf7d22b2a915fb68df904b2b1a221abf5c35f2a2549f647a88fd24fa149478e555d91f210ecaae57e98a52503282dc48b09d6416a6f2c5d3113222329cccd9127313d3e47888f3006a3d3a6d2c38502020e049ba8da51bc95f9e85c9454afcb23ec19b806123195f8e27787dd1d9d4436886899122155f861839162a9630184a5856f391e60f54b7957df8fca0d3487e57dd9fc623fabedc89911115f6609d836b217d49761e5835d24b95f5e9938f1ca5df22cc97757d58cd22184aac57d38a5a226489557d191a223e2936c8f7262e171493657cf91f60ae4118915caf9b35fc6bc8f4b083e0bca9d5c85527555f2e9d783b6af935bf487d955eaf8f04c42b788f8ae5b1b1cb9657c586d20dac201970aadd72c344798af921f65baaa3cc69728f15f0e2e588f4a7cb17849f257c1a7c23fa475257bfa7e2062c7b1561390ca584abdecfa70d660bdabddc5cb11663d8a89ac56522695ee67c39162af6f1fbc47e4f558bc63d5273fc8fb0f8e23f444b88512c8a40a473f57b59f4e492a88ccf8727ce4462a3ac5d328e95ece1a5915ea8ff) (ReplayFast.packedGroup 6 0x23f2a93c8b12a4e264c4424d9d80c236741a0944c9cbb21943a887d71cba471447b93450da21acc4588df71bf23c14a398f050ea21f5c72e91c511ee23c49a28e4711f21b4435988b1118e230446793b1026204fc479848f0e2e4a74847871d1ccd4ec69d888fd11ee23e404286b31162404c9d888fd11ee23e404286b31162082c74993491f3623cc47a954108f659bc7ea93af0dca564470a870b1fba40e47af8f8b0b2e4bb2b37c48f0e2d404e24790130a861c5c94e966f1f1642e4708903925b653047cd93af27e255047ea88f4a8e751cc3e08e150f921f1438b871f0e32556c2a1971b1ee248a427d919b25fa23d2b8dc8f70a865c6c47b87d70ea2165c38e86b31162198c4858fc71ebe20fc7e9555b8fae1acc38b871d0ea21f043e488b1253a556c2a186630b463f1c7af8e611fa55c6e38c871f2aaa23d2733c6631ebe3f1e2638fc70efd3f5638e88f720ae3f547af84c725da1dfc7338fc6a76323dc47c808511621fbc9d8813f1d261accb8d87ef11ee23e404286b311621c7472884c70efe392c7e38eed23263e6c73297d69ca31c7c728571b891e1c5a9d8c6b3091e150c38b929d27621c6cb8d4e519ebe499429d88309e0b1d443eb8e5d238a4d1472388f911e21b4435988b11c32384c70b81471e0a564438b88c71182233c38e86df0dca561c9f88e510d661c2c47b966f11f1394647e8e5111ee23e404284c70efe392c7e38eed2326399ca0c8f9b1cca4c9c8934e518fde39447af566fa966150c4798f8b25b9561e47c80852372158447951c59c8e397447c86d1238a10fcac351c58ea223c4723934511f202148e282051f1a23cc23d88f510ca59bc47e86d10d661f5c75594c1222a3b640a19541091e404c8c787171ebe5ab4a20d441297559be47c8205010a1d443f78f8d11ea23cc44c847b10a259bca6091151db254f2b37c435087e549a8e2ce4711f2397447886d111623aac6fb8df927e24d4c0c591c511ea23f4b37843f28e6549470a88fb10ca1acc3eb95350e1559be72388f91162471447e88f5030e06249a282050da21acc3eb87511d560214a0c88f310ca59bc4328e47268a23e410294191d56062445891c511fa43e447a9353030e1d4436886b30fae55040e295132fce391c47c8eab26a61f5c13590f4afcf401cbe597e711e611ec7ea8e191c2e3c1abf3d7e71ebe5c9415c96acae4b3aac87c86d10fae123438594bb2e4a3f5c47d873f0f8e4d52bf3c48d0e2d59be8008ed9027e123c8098717211e3d7ca5d96ad91f6226cb5653459cba391c36886b30fae22c43a88dfb1bee37e4ac393c52b421234467934510ca123447c86b32cde1c5c36f86e51ebe5f9c35988b11fce394496e96a71f155f9ea5988f29cc753bc7fe8c82a38b471447a528b91f24d4ca054e5191fa20e44188e5122593f9e8df87ef25ba23f272ece4711f21b443eb87511cba231c46087b510ca3f9c9458fe71cba1ed47238e6311ee5f9c3eb8e471cba1ed47f386d1091e3b82bf3c48f29664a7447997e711e14a2e246928b2a3a3912731c8f9040a52cc479945511e13f7629d8fdd1fa621d47314fe790ca39743da8e4711f21f5c21d86d11c2e051c78388651c2e1d443eb86d11c8e397446388c10f6a23e40a38e4506a20274359870b04da1c5c38c871f087622c47548fe70efe131c47b88f12aba438a783c6b30e1622c4a59853911e63c1c8c391bf25b623f2871d4b311e53f9e3c188fb11e20adc9e44e458d661c2c13687170e321c7c38e871b11f210ec4588e451c123f9c80383b9275e5fec47a4e459d524d16bbd84c51c92141a7f3c70b07ca14e47368fe71fa55f6ebed88fc9dc323e421d8ee1251623c4479955d28aa4f8c47b90b9099e4eea72ec7510fae39743688dfb1bf24f143e14e5d8fae397413690f49cbb391c47c843b11e21f1c47d87d7091e514c80953ff8806221287ac48f2025391e27a8e4721ea23343a884f527fe1b4435987d70dce383c43287169c8f37ec6fb929a9d07174c47a52af8ace4a2aadcd101241223c2a53c0a701524632be1cf5724b9422e9d283bca24723cc9469122a82b09c4a0a4f7d892221947be4f95ac520bec47b8ec70cd23e52b77c8612ddd50de3ee97469e2f0994afd504591f223349f59483ab7e3e4a884c42f22115bbe3f18fd8a5033e9c3599628a6af3e4c9345109869e4422b33c8f3020205a489c5111896e13048884f2fac2e3cbaa01d4032c7a23ca6c0cd871b02553c3a29667292d581e7058e092ebd41ce1ae88ff20e60dac20183692f5a581c3a288ff237e4d5c940874506ba23f446688ff2dde3f4447a5607ac0e23e2839c8f32aee23d2940c35d11fa1a848df889711fe51ac1b5840306d21004bd692bf0e8a4a0483986d3245a3ab493b8ea5222e23cc8dc8fbd290621e446488c3219e23f4350889728d63e1c030904511ea3c5c3e68525286d41ce3a286c720e550de3289436a907225ca4188911e7e456445788ab1f0e23d478b90450ca2422a8d8c819102e3e7a940d2811d56412c3a2836b06d24afc47f840308020d748df97ad0d9241cc13291b111ee22ccbe194a6a5033aac825874506ba23f444b8f8700c24a028bace491c7e45d2a53c8fd0d42225ca3594a72b7212348d888f722b23b1c36488fd0d4246e433484eb23264abc284879d0fc63a0c7238e5d109e))) (q (q (ReplayFast.packedGroup 6 0x5a0e8a488f2aaf73ce4abd5651821e59429dac40d05764ed2978c3cb07ca0f029dac41f0809459e47d84110632459aa93cf612a4d3ece0ee939d11e6452447a4faf8d8e3eba8d5c169254d547ea8f88f4abab08bcaea53518cc23c0a86ac0fd21a9410686297fcab2b097caca568d9ca65a32970c66b09de48c290bcb21163e2dc45b996410c4a436298cd7fd26320ed28abc8fb280b10349e957e191f6018cbf050759d4e490401794aaab0f561c09881f12f5a1d1447d8877110221ec3ac875b0ea2553c94d97c5077a0edc81c90c50da641d420f97bf280a400420294c109e242e4a7387dd0922593494a870b208e38ac7d38e751d520bdc75b830706060b5c8ab8ea6a0eb5eb409887590eb64a6cac397c5076e594c6479039184a0ef48628cff171207c45a291d915f63cb48fd8b5323be23d43a288fb1ffa31743a88c6d110221ec44188f716b6437c5b48b7f2dfe478483a8085206e552cac88b0d032a064c96f8c1121a2585ca1c91e92abe3cd46188ff7169e31148f7967718ea321ca878ed1242e23dc71e854311fd485e78f90d1184a3ff463695ed203e485a83ac8f70fba1244339907525c25cb28abc02f22ad3c7e78f88feab0f2d148ec8afb1e5a47ec5a991df11ea21ec44187590eb60f1c9d783cd07aa23f4608958720821a749a88a871e42557c5a7979123c64a6c5c496ff287246ac36a86df1f665eb49a88877110221ec44197bf0fba4ed27d9c8f70ce64b8480d51abaf5a04c43ac875b25365f1447e869d26a22a1c6088ccf23561d1447d8ffd18ba1d446368877110221ecaa78c3b23ce3fdc8f78fb309e2023c04592f1083e5efcb4184052982102485c82071dae2424b2a80a329de1b1c3ee84911f964a5481e52f18eb21d6cbd68131253623f447a8877110221ec44189af11ee19cc97092f11f42064c8f690ae9f433e848f68eaf1f2640b470986ff0f9223fc2a1900b10065e127d0c8f70ce64bc4970972d0d8e46843ee964d0b1a217c7d08e85200646727d9c7590eb633fcbd6813125362e2479081f111ea1d1447d8ffd18ba1d44636887b110626bcaa79001201e3ecca6c92f1032a064c97096c52bda5d7c60c90b1213259dc63a8c8723f239345868f35203e5b54b12937f1e1e52848ff90af220258246709012a9df107c8f694ef083e0684a4b54ef869245a48af80fb055a4182801c7c9262d42beb96886511fd39362c98e4d2e59404e6478b4511ea23ec7fe8c5d11ee2d6c80990df18324264b3b8c75190e543ca508ce719ee42bc8018fc521de3c346798ce519aa53bc9bf962514ee47329dac131135e3e8427786330c724ed4b9f8e171c4249f47c94fa1a3725c2427887ba9c9b064c0ca91ed220201147195351a3561d143ac875b2a9e4a6c04281312f5a4d4447d5041ab0e0f1c09897ad23561d1447d87590eb6553c820808525364d42820c75b07aa5eb443b83cd275e22048208e4d205a3e4c70986fd0f3223d47d090ed0e02385c70c92e9026221ecb9f86391be94d468dc941926a20fd41079106ab0f0f541e693af11ea21dc440875b1fae3e8482092e91c9a3e4c8168e130dfa1c0487687992b0e1d6c1ea97ad10ee0f349d788811fae4104726902d1f26384c37e879911ea3e8487687011c2e386497483c7026246ac3a288fb10f61d6418282d5253637d40f880852832493c8bd55879c2e386475581312f5a21dc440887b0eb21d6c3a8954f253637d40429587216a0ff46e791a89beb5cfc85c867329825efc47b524f841e510ab9fd0470a0638ac75451ab91ea1d1447d91ab11e65eb4b9f4f139e2644fab9fc3d32b9946ae3a288fb08160d0c43b888110f61d643ad89af2a9e46ac0f9842922fa5cfc9278eaf1bea493c290875b0eb2220444196a09beb23dc20f97bf080a508e1d5836927574134800524fa7c23e4ab9fc9af0eb61d648d5874511f6102c1a1842922fa21dc44088832a9e4a3432984ef2e7e493c47b841f241210149d594231f254eae9d588fb08160d0c6fa8df31be237b42909119260e3f5c9c897a8ad434be4b504e4b8a5a448a874c8f7022243a2a25c8fb246e2264a2593069ca356cc47f4d979b2e43e2759d6411d6546ae8d588f89cc31b4c13293eaaa731d14a9c506b8fde23fa865d3c5205a1eea8abc8f122ae432c072964ca92b39bca4a4e41a0de3904835513b91e657dc38293af227553fe11994fea75304d413393a89c7b467471e90cc9f8f13bc3ee9046ab6b04fcada4f7b88f63dea8cdc7ef2cb155ce9d595729d67437ca5688f71d66589c7534fd990c63f62914c4850b5e3d4a75fc7390b763afab8dd10125a5556e05780ab260d59c693792b1203659c2708c8f72e9619a495852eda2020ed2898c08f005650ca6cfcd9f1b4e44c2b44d3712d1251427c5cee508093f763a89526ae9b5d34a214e1583163c2647a8b451e1145f60f9917ca82f23ec19b9416ab2342e43338f9aa3234ebc86283bca04b23dc7e4902523213f560c98d8eacdf48acb2c5349a75e40e2809c8f5168a5972a66d4cd28f1399e7b095b2acbb23dc5ad90df2cb94a7615d8886a9a7534c75353b190a25ea2723ceb9248143de1ab90f6a8e70f7c1f189089e0b1c7c7b353459d4643e46c7504f91fa08d482751c59f923d8aa26d23707e222329a6c71f26995fa6bf48ea8a7ff4fc49ff57a9af52) (ReplayFast.packedGroup 6 0x49347844fd9962a5bf2792d5631e4a3a92a6bc19d03322d745b894d6a25b44b447e54d9832a0644a6c9742acbb23d45a297692d8a59740c58b86a24333bc81f837311f9461e47d8ed726e936f66de88f6a2e3098c8b85319a18a4c6283bd2e725254aae33392aa9ba7226447f87ef2a615b866c58d852dc150260c594089fc307f41038908aaeb55d447e566389221f8c4358f9eaa371b1ca8d55c59dae3ddc0fb80e12b89427e8a88da32c6d406647c866b20313cae5b48b7e9e07211c424890aab5f199433c890aab1714dcac55705984a4344b824e3b963e2c842dc85bf121539e673c809311e139e673c85d311e939e673c914911e939e6b4188fd11e223fc3f78085119a39e40ee81db09e238ec87e8e6f2a9e1d6cad784f1119a3c0c87e875b1cf239bc6088e3b1e564d048fd8f152abe2d548ef8cff2d0623f484f88f111fe1fbc67080850116023c53b81dd03b6075c0e781c92096598c27888cd2d0623f447f8fe11eaa149447a5663acc63f5c6e99077209a461c40c8eaf224240b486586f5256d598e69384f1119a43f43a288fb1ffa31743ad954f1cde2bec47988fd0fde40fc5438c8f1f4e31b466796631ec63f244598823103223dc5ae96392ace40148f191c31fb24ebc1e983c7074e4cccb05903120b60c0cb7894032af5416ea4b8ec711ea416c98e4fd991f637046c891031eee029c8ae55afa69256bc46690fd1cde23fc7ec866b27763d5429288f4ab5f56bc7eb9091209a3abc81690cb0dde4adaad7c8fd2b5e4482781ce3b11e623c447f808b011e2334b4188fd03ba076c27881c91e065204b79803507aa097cacd8dbf209636bca9c904d11f6376c6e994b91b523cf271dc8cd09e238ec2b6856b1f2643f271dc8f1010a19ac27892312c9a38ec47f8865092239e4357968311fa1fbc46690fd1f5e1b1ca43875b29ca3964b5d500586920c04b145077811e022c8c3904b1119593eaa782bb2c9d421e82592d29fc31f2c3de90270eb6432ab44d5ab2d11461eb4195af11f9583615b960c9c1f23cc0b6803320b139e647f8e7911e2024c70791bf2d06075c0e7886511fa23347ec866b09e251bc8c3946f119a43f43ad929b1fb219ac45988f71fc2206c9dd908711e93f867f090770a7e40b28c3d491230e14fc9ddd0fd0eb6432c7c987c909164d92734c6d304be504a781c34111f61f2c3a287bca66723f487e869d10e644826e0cdc11b7644ba849c8b3212536060358d80abf70f9412f95faa0673cf414f55fd84be57f2707c08511e15b867bb82392dc139e673c88ff10ca12447cf4e7991fe39e40ed81dd20724ebc70786c72066233427887bb012623c2819d68311fa51bc46687ef03ae073c27887c50f92269c4788093010a43f4819929b0cd63f6499990771fd63aec823848b1f7a3e4c781853f1cd2169283bc66b29223f4c7e4853f20ee3a949dd92b69c1f5a0c47e87ef03ba076c278956f10c61b4c136826b20662334a3787bb0f9223c4042904d1d5e19ac95b8ea50dde383c82390051d764482abdcb452ed255ea75dd2652dda3aea73cce7909e236cc47d86c7119a3b3a6d9ce792d0613c46d986c711ea23f4479852d0ca62144466946f20661eec89186ef08f65fba6d9cdb31cf23db4b4188fd03ba076c27888cd28de43f496986c704d61eec3e588f1209a23fc75790052aa623d446688fd0fde23dc2ee88b3111a19a43ad8e07257a3874ac3965e9b6739e47b6968311fa51bc6d9889911e936ce47a81dd03b636cc9a481d703ba233447f968311fa1fbc2e9953109e243f43ad81db10f64b4c36390e92b721eec94d911d2e82490c3e287c90ca2470cb4b50e983ae077446681cf25a61b1cadc8eaf21d20444aa99797214136ce46688ff2d0623f43f785d32a623794bdd81d703ba233447f968311fa073c96986c72b723f446d9955321425664bcb53518ca24d42bcbcec720b539e69888f6ca4ab093492a55319f92107c44656498cd259227b6c8ff0d8e504aa8fc34722bd3c162438f04aa9b2334aa6559d8fb219acb93923109221b4436784cb2b3a3df4752509f91e2024ca6257ab807e05b40b34dc5806605b489f4dc19b82371489b571791fe1fbcb8b4e079c16381c96493af20715336752902d299944b68908981225940f62968584a7f72d1490554efa75e4b227d9d6272e41494647983db24a1435eb1390d72959494692888f2ad075a0c1af8361209a23c2928d251248e3ddc01992a6ad075a0c1968fb2ad073ecc36988cd27d65a0c2e988f4ad0723d40eb87590eb62334b4188ff1f661b4c0ed81cf09e20724a7787c50f3223c49fd8f87014e40f4bd587590eb6194c95e91d50cc2427c7b0951f1bf23db2a8fd51f0a4254c47b3887321864654769848710b639e281ec8f3079a440c81e91c30eb21d6c84f8f612f2d4feeae094ef0f961e64478808527f64db40ee88fb0eb21d6c466968311fe3ecc36981db09e23f3c181903d213e3d84757904d1ba24c1c7b295831f424ebc1e688f30ca64a34290953125964cd4984882124fd3e863ac875b2caa4d347d08653251a148496590ae9cf339e4aeb50afa66a49fa7d0cfa11d6e5d227d0cea72b9e14fc335856b092216a443288fea07b37e42468f670dce4adaa77c4f1119a3ebab2ad0c507794fee4668fb30da613c49fd568391ea5a0c0ee81db25b5)) (q (ReplayFast.packedGroup 6 0x53529d4c8cf1eca10d47c088fb06822d149ae93a911fa0f2c5c480852c2e1b1c9a091fb21d22d4c77996ff2b565e44a6a937915f200d40f88f8f030e06249a98f5721f252e439094bb11f60ae447f924b10ca3e9c3ee8714a7532e249198b0d2c2e3b749a090e916a64de4b64d6491de54d768a48f659eca585caaf4f659eca2e2457d8f2d23f656e45aa8ef32dfe2d14bc84f659eca4d728d9cb552c714d7657d8f2d23f623dc5ad95872c2e557c9ae91e11e123ce27b2cf65236623cc0f880852d9203240658339275146ce96c88faa7534ea421d91b304ca3d141984f6591e607c401a8085298a23347b287cb0f8e269c8a888fb019604c41ea8f4f0fba4facae08fa70496571a7b2c4ef119a3eba78bc8f303e210ec78b55999e424d02850cb5516a2434a921d24316fd56ae47b8b5b21be3caab20d6412e4656ac86b55898b8a37f42b285212b115e5e32985c509de4aaab4bcf1523be2d145a9524396ba2da288ed1fb2b733c545aa91dea6bb2d545b4935ca4ab0ae492a5093a37e43e447f909311f943a678a91df2cbf2d145a9558796b623dc78a91dd23be437c5a38b52a1cf439ca984f7d8ad63df28bdc56b21913df63358f7cadb73c64b385391a7464e428e4d1c92db548be478922f22f5554e7d4890b10b61c52bbec55f0ade4b6c47956dbadb65df2a4dd49b11f53db69e692fca9370c0ca4d5391a8e64e441de513ba65a44ea92dc7010dfe3f5c92d576390ca5d8a9a2d297268941de19b9076a25712ecb5450359f5240d438a4f4ba7863d2aa80c8fd2a02149440d912aafdf563496b51238f9223043dd5593a37e564c47f52d989de2334a1b4fb19c023ec496c53b391f60aec9d9576191e608e41ea9760a21f446c4bd910e9f670f3409490f0a6733e1c03095e311e950eeb18943b26723eca767c8fd11321fbcbfd8ea91336540ab4fc8f5097a5a7a6d9c8f70b8a19a493754c3af5a530aa5fd4bf11fd409640e90a49b533a94756922ca41f1b1c3ac9276ad433a9429096a0acf35bdcb3c8ecb241d3d2e1aa8f4aa46313a42649230a043585caaf527f9ebe3d9c432848924fd4c1609493049fff1f747ff535f91fa225ca35501fa3f6585c9a04e598db61ba43874ddf9afa5822a6bc25f027e4bc2be6d0f925b553662a188fea7bb4c944da93dc9aff48dc2068f612f75514e21d9452ab630f2c12f88f32b6200d4080972ea66723f42929282b0033cc421f8fc49f0b14f47c255ad9c1a56b2bc0c3dd2f015a3e069803d019d5f5682694339d46440401494329cab5e6c47e4f259f264f2abf1c48522d93c5e4798129006a0f5478b815b227d360e47c843b27c53e3e0928f8eab8357043a28d832c513ef647c8fbd2f314bae0989000a6f32c3487d8fd8ac935e44b7f57078ca65c1c47950c79f920fe444254e3abf625849fc4e1589260a747cf52d18fba50d2b1ec75b22213cbe79791c69afb1f7473c5651aca223da6c1c30311f537166e288f2ac8f3ddc12582faacbb1d64b215661acc223f290cc6b310ca48628f3c7ef28e947968f291e71d9630c2baec8f52eba2a1c790955f2cba2becb238d832eba2a1c790955f2cba23c457d88f31afa29dcb1e8a9d1536362428992d127e2252470a843329c6481cadf90c70b2616441ff83f72c9135f6bae8a871e42557cb2e88f115f635f447b93792672589cb908a772805591e5868f3514ee46bab24c66b2c9213bc91896470fba4bac76397e31e4a525c47d949506061c5c38c96f0ac9313bc3ee964927d639547924d7d91e604a4bae8a871e42557c2018d7d2eba2a1c790955f1c2a13bcb2e866b2c9a48c457d88f314ee58f454d85130a2a4b1426484910d8e385433593f129ce1c7447f92792faa5a3c32a9801115a59c40c591b4ad1f385427792792d1e062c9994d83aeba2a1c790955f2cba23c457d8d831b0a4c7c53b9402a5a323dc86b9378aebb5d7496896172abe35fc47988f5168a2d3ca6c88f10316533cbe69101170e5b14a6b894711fe0d54bca82d1049a0bfc6ef8e59161a011c1f2829f0d8e1c84b094e598fb2557cb2e8afb11e6396479a88b7099e407cb91978b26864d7cb658f7720421aac6d488faac271accb094da98e7e1dfa968d75d11ea585caaf8b45169e53646bf8e1511fe100c47988f71e125b141aa8b871292074cb8d960120724bb458693af078e0f4c86283e11daa4b42baed6172abe23fc43288f52eba23fcb0b955f1c2a4fc4999818b11fe23d433588b3236a1f7427784910cd636a493c86a90992568c28592fd1c561b1c963575da6f22dc45b993390c4a5cb2999ce152faa13bc2a1849110ca23d433593f10d8e3844ba5933329ce22b493c871b0b525d7446286550c9d49e624888650ad65afc94d5743ab7e124443296bf2f3135f66bf94152d7635f4ba156bf8fba1abcb19870a9e973a8c7a596beaaa32194aa852d191fa23fc9f8867324de4b4457d88f32abe3cd4b2e901f163e2c84ad395ed21b2416c0349279247a13248129752ad770f9497657cd86aa01c412697cc9cb323d457d88f32abe3cd49bc9217203d36a624888651f3d566eb0b8f349aff35dc6bf9742a7770f541dd557b81a201a4067505b91fa1a7441b912ca66723dc7ed974aa49b05c42d4537991ee2d740c58b45170e4de2b87d70f2d89385647c8b891c2a5b12ba1cee52e86) (ReplayFast.packedGroup 6 0x3824aaf52a388764a8cb045075824a41d278dcf1b27f555ceab988fc9d3b3a7474b8ea11f521b1c99656bf9c025afa978c25f25e14adeab192b6a4173c6c905565392ae594a8bdd17b11f13e162ae8f84a8a709b4a29563d89d258f2a04d40911f141de15b90769b031d446c0544b9136512aa7fc25b29fd43de10790f6a23f228c88f4fd586ce3f529d8d3b111f944c61309130a9630af4a584fb19bf63ec270ad0c51c293f8685c8ec7019a1422b70c24b2dc14ffe8df93fea4ef1b1493b54fb827253eaad6ce052b595a36823968ca5ab4b547f04ec98d8e1f1c764901ca91f23ec9f08ec9291e3a92ac3ced7292d407e29692650d42229440954798d961d3ca3c555fa71e149c2c25235827e48d447f5177af7623fa725c8f30ca6392a779c7ef2f753d967b288f91de6157c8bb8f65119a23e2779cf65170e2bec79691fb1e2a2d145a991df1de65bfcbc896172abd3d967b28a871e42407c9a091fb2b0e2d145a995ab23c25bfc79c8b891e124524aaf57f1919e57ea80fd01f2fe210ec21a843f2f925fc421f8fc7087613c4a1394af086a407c7c48eaf2b721d14b7a93fcab733d94bf88fc7284e52bc045808f125224fc80f8a871e424d048fd8eaf2b7247ec78a86f10dee4d74bd490f9168a527c5a993792d9156e6adc843f087613c4813834104be022c04793e11f2656348d3943d0dba1b5c91b889928965ea403180a7079608fc87c8dc3050156e6aaf95b916aa59227c4c08b011e3d945438f21268247ec82694bb1d620ae41188f8911fa23fc84988992d2e3bccb7f91b32abe4f847f48f932fd95f2647d874528cf5bd47c18e769b87370c79e56c9a3be5b229aed4812cae470caa4542789221b1c3ee94270dd23d9c47f4fc7afe210fc21a893f0876407c7b28a871e424d048fd8f151f8e2e249ae803503e2519c7c097c91eca2a1c790901f2fe23f1c9ae81f1006a10fc21a8f8111f60d046d18f65150e3c8480f97f11f8e4d741ea81f1006a2e2449f934123f63c54bff94492c4e4f84b508f65150e3c8480f97f11f8e4d741ea81f1127e00d4a248d8b17124d048fd924126f256e45aa8ef32dfe2d14bc856a182aa040447e8b4511324ec45a9943d0d2e477c3ad8ef32d42490abe4c8fb06821b1c3ee92d114ee368c8a88b4516a6477c77996ff2f22557cbe493e121462a74954851321ae2dfc5b48b5d2d425c4447f5467a68247ec2e593f72d2e2c347798b152dfe5f248d95243a4865bfabffc43f086a3e0447d834104be4d741ea8035171210b4218893f268247ec79e828129723f5c11c823f1d4e23f481588992762374c9a9943d2ffe557cb798f8d2a9e56e4a338ef3292e5bfc0d291b29f8f10fc21a893f0ba6452433581cb264a23ccb79948111f600d46df83411f8e41442b6856b1f2650f4b2c944b11fa018c11f95b09f8f0d0449f91492de6072ca408dbf238623cc01a843b09de19ac2e9843f09221b1c3ee964d1f5e3f1c89195472552368c8a88f410f8a39647bb8ea70a26145442f886b294a3ae448591970c3e3aa2828c25f11e60f548288d959b463654bb0972eafe33d945438f212fe212443ee8f272fe21f743638491284e1ba47b388fe9e4f3c9c2e99149119a19ac27788f31f8e4a84b798f1710ca23fa78bd72d1cb23ebc78b94d111fd509e04984f10d8e5db44d78faeafe33d945438f21268247ec12f97f12b722d54a138d7d17123bccb7f8b452f21509e7b28a871e42509c7b28a871e424d048fd825f2fe22d54adc81f1026257ec8008b0d22922bec79a8b452f22478479c976914ee46baa13c8f322924d7279dd32528a623ea80fcf65150e3c848df901f08763cec479914926b9407e7b28a871e42407ca1391491712509c8df934123f643a457c94d52b723bccb7f90a12dd623fc09f949f2f6d407e24886c70fba407c46684ef1f5e1ba4963501f9eca2a1c790934123f62e2480f88ff27c21f742488fe90ffa21947c993c52bb1407eaaf95b916aa3bccb7f8b452f2143a68df91fb27f24de4adc8b551de65bfc5a29790a84f097c8df934123f623ccaaf803502620f5496195b916aa0eec83588fd11fe595c5a2979123c25bfc5c485d327ba23ec1a09535047e48241408289296d576672c8ffe9e4f4d74975c1f125d54d765c4934123f62be4a6a95b916aa3bccb7f8b452f2159267798b452c913d967b2935d1e4e10ec21f93e12bb21d6c27487dd21f957667b088fe9e4f4d747b28f272bb22be4a1391491ec9509ea13961729a957668df808503e204949f1972927ee194c466963b246613bc13192ab2bb13c9e7b28f271eca452409881f1161a3b740428b89200243a477996ff2b562d145a94f2795f23cb49bc9149284d4d767b2935d1e4e509c80f93e315f25854a6a501fa6f24d74793901f171202147968af903e204c487490011de65bfcb2f95aaa84f407c5c495b916aa3bccb7f8b452f213c9e8a48f64a6bb3d949ae88991e4e1d643ad97c111fd3c9e21a843f010a50f4793965927e223dc5ae8b89040a3e345a28af91e5a47ec8748b532c2e3bcc5b494d5284e5bfaa0cd6ff1de54d767b28b4526ba45248ec8b89203e2d4c8ef8ef32dfe56acbc8820528322be4b0b94d4a75343e4a89535d968a02149ae8b8927524fc42e588f716ba08147c68af91e5a47ec8748b531de62da4b7f94272c2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e943ad8759253623c490494412d0243e4add8edb20764f3abd2c5d32a6a23fc98d97df233658a415e8ea321f25e92b83d3250ba613bc21f83cd255a23ca7aac8f5264a10fc7aa950709de1f7487e4f5591fe4c9421f88f11d563e4c3ac875b0ba613bc8a496431eaa23ccb8391c3079a507a992cd7d11fe23d499293f1030e06240c581c703a644049ee88cd11f652ec755969709de452447983cd1fce56cc80392dd24d21d6c3ac8f932c863d54b8390dd11e149a68a484ef119a35f493497df11e223cc9e0802921560a44144944906ea0decaf48f7700d64b92992c4ef264a46fc9ce95072eee23ec3a288cd11ea4ab42e885cf1ced4e7696e88f2a64b23d4bbb88fb264a4524479813123e95dde2779777241223c2bbbc8f50ba6424ca9a8d7d11fe50acbbb91011d465a5c9ce914911e94e7647983cd1fce56ccbc0939d200e0f849ab81f111e14d5e0f581fd26ae3d54af188f0a6af23cc75585d3119a35f47c9935711e25f7c8559381278204041ba837b1dae0a44144914b2d0d578e8e190aaaeef23d48a48d772a6a50acbe688f2aa0f541ca2988f0aa0f23ec3e3950711e623c40f897771afa09b421d88fb0e8a23fc7f381312bc623d42e9889b2a66377c4a2818b2bf2222497795b507725f3431d86350c823f2486290ab005238cc93a91c32956124ca3f859d0b423e1c76990d91b3e45526efc8ff2a0e5ddc47d843b11ea23cc7f38ddf059a4c926efd50711e623c40f8813108765ddc6be81eb04da23ec3a288ff119a377cafc833306760d749d092d4aa6723cc0989533267223347eb95f92eaa370abbbd50711e65574478513380d6106c0de9132a70b06e41cf9384aa0f10ec13695072bc60edcbbb88fb0e8a23fc47a889b244a59267f488fb1136523cbe08f871d625922912cead097650ac911d2232449541ebbb950706ba46fc47a932511f53cee8689210aa0f0d7c1b095071e7654cca1590f91cf610ec800826d2bc623c405a914d053a0ee273dd5b51e7654cc87c8eab2eee23ec3a291bf11fe1f1c47a889b1fd239ec79d953321f223fcbbb835f06c2541c47d826d08761d14a158eab202a46fc9ef835d1dfa23fcbbb88fb11e223d48b784bb2a425f028b7c35d237e0d7c1b095071e7654cca15843b0abe400447a88ff2eee23ec44d97bb03de07ccaa089890aba09b4af183b907ba0f843e390f92d2e3aac3a2834d22de5a14b54942d2e02396c93a88871ede5de49bd947f090a11f42748ef725ae1ec43d58fc90ae63a24763879505ea1e5c12582911f9a5a6c8a694c90c5202b437f866523665cfa77ec8fb0f8e23d444d93251d864004aa08efd20ae226c25e84bb21e64e3cbe0896d1fde168c8c588232f7d415e8b796852d52221c7b785af090a11f44639057271a3a247ad4e7b9cf612ec7805687ad0e3a9a780d02d27123a9279dd77711f61f1c1b0843b04da0d7ca838f3b2c123c0475582cf25463e1cbbb88fb06ba46fcaf188ff11ea4c948008f992a0e10ec47d88f5264a4004aa0826d0e8a3e1c44d916f069a4fc4bdf8f8128fe0ee47e488b10f6a14841f083dd11e207cc05894b703de5c04148942d2dca0bd27cccf991b9242e410282072d0a09b4aa088fb06be0d843a28f8711ea226c73d916f06ba46fc1a68f812ef2390c72d87b50f5636d47e488b11d524ee41ee88f11d8e07cc05894b72e0259fa79dcf8706be23fc47880b31e7650ac75693e126ba23d279dc35f06c2541c21d900106ba46fc1368f3b11e95ddea2988f0a36701c41028043019d578eaf1809311e1403eaa08653201d3fbe85c866b1f31578e21d826d2bc61f2c3e38fef2c11578e1e688f307964ebc21d88ff11ea578c1e688ff2366514c47855e391e2514c47d87451136578c34a977727c245247f497c12d0a40049e291b72a82396c97a57ed883e0b3417c51b391e623d447d84bb2a425f02bbbc95f079a23cc13688ff02860514951977723660f34479826d27c24a8c47f8ead2a663e1c9ae88f4a36750aca5d8eb1244a23ec7eb874511ea5f0425d95e2a6bb5ddc9ae8fe911f6226ca165697828a40aa849c18b29855926a99942a9b8710d41ae83c09dc7470c29688fd081a3b8aae1c56b2b8555f6916939c9cab46fc3f78e54ab6b10ecada5617ac2e5bf4b3a957d2b3550f65a288f52bde5b1486f8b5d1fd95aae75492652d55521647e869d2909527eb7e8ef11e4136161a68d85049658329aec33711e15bd63ea87c50f8556e68618fe311193e267f68ef1238d3dae47d82b727a536feb798dbf29014cee428933aae7315b4b9c56339bee58cc7b54e9b91e6214474d54afa7f658e2a13c8f90ada5ac2b89d59b1fd93a6e23d8e4a9d2b1a843e387049d2f10cc83b502391f213bc811510b91f213bc2ee910a9d33232474c8e971d2a3a6c7f191e69b37366cb894f219e425bf4b3a957d2eb53f1e046904aa3cb566458a967526f22becbad56c9a3b25b22a0cd1cf27f6477cad59418ab8b571447850a3ab32428ab3bcc472ced5d3e623974eace7311cb395543aa864792be4d543186550e6a1c91e49e1350e46194f3996fa3ce2b62cb7d2d893b7676e8b529d433b745aa4f159dba3c528fdd1fb16a54fee8fd8b54a39f47ec78a5403a806473a8e3d403238d3ccea018b50ac2f585c7995341ac2e4d02790cf211e65407e428901eaabf) (ReplayFast.packedGroup 6 0x50d43ac9798a80b23ec47981292f4a0cdc15b8d8526da4d9c3359244ab9b23ec47983cd09de233409497ad06ba0aec20695cd0d8e526c8bc940524b2550448e81f7256a0ef49f5947710ee516ca2e51798f960cdc7d7543789de2334a1b5759982230948689758aa4b2344bd692eea04723dc81186532e71408e811952522f223ec15d88ff2b7a408caed84ef11e604a447883d511ee23349ef95d11e260f8c1f990beaa4b23fc4669524a2f323fc47b9179204623fc27788cd2a4a1d143ee9618a2f35dbc47e5023a5b223dc47985d311fe56f445988f109de2334811945722f24f7c32a8f37119a13bc47d88f30252174c47883cd2cce532c1de90071eee46fc1ae86d32cd2560c9e993750f960cdc7eb837b0f764ce489d91030fbe56e474596e69e6f23f48f3875b0eb23cdaa92c8f725de23f41e586691166174c47891b52a4a5624939902311f623ccaa092512a9e59a473091bf28ae53a2928c8f71166549447d925111e600d4a4083cb1b8a0d04a498d9f1b4a2234b958eb92dc21ffc7c98e1d0da252263ee8f04ab7b23dc46888ff0ba619a4bd690232b7a553cb9585eb282156f62e988ff11ee22cca2b88d12f5a408c33495bd237e5eec2f59410ab7b174c47b88ff11662344bd69525204619a48da898b11e64bbc47e88f124e65504a6597a509de56f436994890eb61d6479b5457a18a0f94708548991f649ac9ea93d2ab13562432992ef11fa22cc2e99525291223ec7c98341047e515cb95926b27964c1c8df90c109e63e1ca1291c31b864a7ab2dc2cd0e92596a97ac7c725e95ace3639486a32f41949965689ad1258c2b82cc192e0944b636f86e522595016479812929965012aedd4e311e5447e462911eaf270f4cae655d18fba23c447d834111e604a41ea82bb006a13bc2e293df1b8a52047899449227e470c91b95d12f26576c7538f871d721b1c8cb92fd21125aca9efc5c50cd2491273dc8fd10a215942b393c6a44b1ba47b34dc38bfa46528f6c23123d94ce63ea87c50f75417e5b88b732b5a189482f52d5984a5ccca5553a180d60c1ca4b548baf7a522ab86cf670e221f94b86529daa9e4a728aacb651e665a1cb6b5211a1b24842789c8fb11e600d47894d9f91e6496495353518ba64d42ad6cb732b5a2dc286cce031c0a4122a55d0d12ead49d62cc848b26394bbe4598de4a607333c6368ffd26055f0e1da961b200e46fc82d525fadc6497c7525087832a421a8c6d18d2f8540268048f389bbf18c431787c2a23f1f2488f55339eee525a7f8c6131fe15a1ebc59720abc73f5c8c34eef94ee566c4788fed287558266be92389cf339e491c503d8ca6214481e4fc788321012bfec26d2ffa3f1cb04527ba4f6447c7f54e7daace39f47774ef59d663bd29abc8b12b6d494e825922d24a55dde9a9811126894e7634e8812a5cb23dc4599670a57f0cdc95f826d2c11437647e8ea91132540ab3cd67918c137ae7028deaa93f2c54a4f51478822451a934d0c507ca1c527cbcb5d1f2d5c1e2e993dd11f62334b8388fd23363f4e6e98d809e733e4c44c9750ae9f174c466945eac5758ac7534dcdadae3732bfec26d2ff95bdeb7b974e9b9b2d745b28dcd1e71463647d834100c24632b3bcc192ced3e5eb6b8f96ae775b5cb9d4e1b862e514270fce1f1c36449ab3bd7c92ced4ad6219835d256a4e6a9dad3b71ed5506ea0d95f8a56b255c95a93b49b9b2d147f6523f84ca0cd491f539b86ba4e6aa51d1fd2eae528a8c0c75b11fe22cc7c98f6123013c461238f111e153c362959566ac773d5cb1d4de58fde3792877d0ef19fe3c328c6c8fb047e10348c6522f9c0a38246f5ce0d1d9d4e663e583370f815866b0c86c70f6d489e3629226a7d31d144484fb18d961a547d854a398ea528c9f44f9796ca50f28e0c14511f23b648e088cd1f2d56ce11f8280a383051447c813511e6194c47a4e51a37e3942befc8f909de5ac26bdcd7b1aee04b4be657a591e60f34b3355bbab562d1cbc857fd87ca5ff2784cc191e114bc61ae92f0a0870aec821540591e623ec1e6966728095ce64669022a55b0654a1550ad983642b27e1c8b31f8551164328dff09225afa7c5c40d1f1557ae15e95eaa6b323e40429358af8f471c7f68d892df15abe0ba96aea1ef108487b52278d2e489a76cced92f8e23cab46c4912d1a51126c8c8f3079a3642a20d61726f22bea8f2cb0d23c95a26b448fecacef5d5cb3b8ecb1859541e8e39630aa9b13bcaa64f55a2623a8a992c8ff264a10fc21a970711f61d14afc88f4ae0f5c1c2e988f4ae0f5c1c99283ad1eaa541c0ec893f087e35f447a83e5288235ec86284ef255a23cc6c78ed32e7256ec3ee90fca883510447857079eaa541c2779325086a07640e881cb127e10b4218843f1afa23fca6297072f4a5f7c87e87d50fbe4704ad98eaf11e223d42e9919b26365cac9cc9325087e23d42e984ef25594e6644a88f32d020f3407f8d8f1db640ec89b93991f463b4c3dc806b00c637ac9178dcd01ba242420d9133074257a4a2b88b31f4e1ff47e992b710ba132498b95a2ab67510447851c186c2510447857a591ea5e942e987590eb613bc7578f93255a4702bd2d44111e14706757902d11e60f3407f9103253647049e75707aa0e4c9421a94c51eaa13bc0ec893f087e35f4125823d060623d4b83914911e6)) (q (ReplayFast.packedGroup 6 0x23cc27795d5270252248cd875b0eb2515c81a86512c85515ea2b94052b7204fcb048189030e5aeaa44d4572b7250140c587dd1cf223c2b04d457280a56e4b0488f0a8af174cadc86c7280a575409f88f71b6622cca2b83bd291256e42e988f71166515ca02813f2702575427783bd078e0ed43638deb11ee124445990e52702233447b92ef280a06540c995b9027e5aea6f5c8cd2ede23ecb2792ef092236cc6f588992ea219a43f78d7d2692381cbfd88f103e25ca4bc9945303d608340ff8ed71c4e1e6427f94472e7e3b1c71194970e020fbcaf14e2791f608340ff8ed70f76389c3f28fd7230e0fbc20493d12ea65a4c9ec82832eca3f82a44d3af29125feaa80c1f12e520fd478955b9ab7223fa73dceab091a5d9c75155b9a80a4e0421a88990ba610fcaea8de523361fbc3ad87592b7214b44288e7b2a025164752902d255e11ec2c4903cab73501421a85d3270210fc8cd87590eb6575427795b92a4a23caadcd0350ca2590aa92d405086a4e04277843b087e466c3ac875b0ba6590c7e886512a4a40b499c5525a80a10d49c0952511ee174c9ee88fb11e2482421f919b2a9e379445787ef223e22640ee95d52b7249eca3595671fae470c848926728655756aea92d911f553861c69138abab233447f9381280a5754849919b1bca1d6c3ac94e1251a5014aea9325270214b436387ef1132174c88f88511c964a349c0852d0ca65014aea88af2e8e22642e99325027e0f34277965520fe124483292af20121c42725ce9b1c9655e424888211046206c38886e110255386a0295d52126174cba386c72702379445788ab11321fbc94e90e7264a23c409f88f32f4a0f3427781f12caa532c88f8f770922522c763807129c21f7433092c6ae8f23fca0295d5212610fc9c0919b1132174c873842d086207640e588f12e8e501421d9093087e466c3ad8759251a14b499286c7223e379445788ab0ba613bc95e87dd0cc24ce48ea90092aa55d1eaa79209027e23ccbd294cb079a13bcb1f8f772e8e3a9c11e97b107060e2c20890ab226e3a8cab082491b42379c8a55009904655e2aeac8ff2baa4e0444c88f72ea251143ad9009280a3ae4aea813f079a595447b85c511663842aead381113223dcba8875b0eb240249c0889911ee1fbca0297bb1d7204fc8fa500991e63a6c80450e591ee17143ee86691e0a387438c8f66a6370f0c1ef83bc9d73501447b9381086a10fc97788fead07061cb1f52c79f524b1a9c0c4ef270223faba3c7dd2e8e23ec8bc954726d94e068a49380ae2b23ec11a924b05de45829c0c8f1119a23f4a029381264a1f74ba388fb22f2551c9b690931a4e48247fe8c5d2e2a1b1c7828c250ba65a0c09f8c6d11e62becbd283cd247207c483a8f2d2caa061ca658b451d7208f418192a5239e47ec82f8ce122ba104498d91df1f0e1d6c87288f324720f348be813f27924b9c1a783472baa55848e59352a1cb323cb0b90e519fe5e446d6969d2c763042b4eccd123c650e4b078ff72d3a528ab8ac8ff2e2a23f4a029381264a5bbc21d97ad0fba23342e98ec30d8e43f48ea92d10eb23e4c7b092bd0a4244d47b786611f5216649635715a682473c478940527025eb42e993dd11f648247fe8c5d11fa4c9421d8c8f1a4e10b421881d903961f744668c2519a204fc63688f315f6532cbd283cd2c7e585c7bb86c721a245e4aa38f0527f63f3c968936d27a65c545a291df1f0e4dbc4a784112f223ae467090e51b5a478467f91e91fee47bc8fb94a32c1e3044b7980351eae55841588280a1cb585c5a28b4f246e0f34a02813f16ca2d7433490e525fa35fc319967b091a21942a1924ca1ef0f8c87b517d8792104c1a1917ca70313bc46693810ca623dc2e992aaa947334447e90d12d7a528aabdc355008e55ea9c0d38111fd4076a9a94cea70323f4a02813f11e223cc0f894cb2f4a4e0446684ef203a23ec47b85d30cd236cc9ca957d0ba623dc459938128ae501447e813f11e223cc1e6901d20765e6c47b9405119a3e54aa793ea9f2b04fcbd288fb11e607c4a658f77051a0a2c2a18f94aafb1b1c3ee92d122f23d7caa393d31ece12346bf5381a03a501447888fb11fa04fcbd288f303e2532ca0b8061066e3dac2088f77056e4db49b3843b27020f347d983e32afa5a0407f80ab226e378ca8f9560a03b1d1446686c70f8e4072ae6c3cb275e4bd2b49d2fb2d254f2615b92e72791442610a9108a03323f43f793b10dc61b5c7b3540589de501432985d3203150de78a91df168a3b72b7dd2fd2df5432694d90c8a80b23fc2e988cd09de4924a0288990fde447ca1b88fb2b9a5bbc3ee86c72046501447f920f119a23cc2e986c7261a5e7a811cf05206a12448118f6725823eba81ac6c70fba5bbc88f87ef113223342e9919b1bca3dbc7d48f67091a3e4c29295671066205c40c9034a047226481188f12f5a124483b8f670e361c6438e8fa920ca4a447678fe322ea3b02986c8990ba623fc3f788cd286e23ec94e930d23361d6c3ac9798a61b23c419b930d2f5a5ff2ae6d4050ba623fc46688f1286e408cae6919b0eb61d64bcc540591e223fc47e94370ba6233481186c7280a49643ad9742a4b323c447f88fd286e174c46690230d8e13bc3ee94052dde5734924972b2dea225444990c31f52216ca7254058fba13bc466940527d6) (ReplayFast.packedGroup 6 0x5c6ab6dcf052db6521a9c8c35d27215116ba788ff2b965114a6ed0112f814ef69de89af22f13eb6ba795cb11ee23e421a813f11fe3eb4a6090b9041608340ff94dd22624bc41f2825f25a6538c82588fd2c360ee4bbf91bf01160b4c29683d1234a403cb6f88a520e255fcb4f96ab1f0e4ae470f91591fc23b1c4bc93bea9bb5d3c47c843511fe537492e974f11f223fc09f84351f5a530485c95cb11ee172c93793950fba1b4c4a9969112a6098c36994dd113623fcba788f9027e10d47d694c12172572c47b85cb24de4e547b888b30fba082c29687ef27d22304b8b90c51342216cb2a97d91ea2413470e91a5090e420c840569191fa0d74b2a9486a4bb4974abb56df91f60d0476b806122ba458c7eb96deae2f1fbc7b885cb11661f74ba788f92e2e5a44842848720fa3d9c8d284f12e7d537647f974f11f204fc21a8fad298242e4ae588f70b9649bc9ca8f7103fe083410588fb05760d04a6e88fb057610d48c6840d047e45f41ef9186a9bb23f444c94dd288a22cc97f895304c6099c21a813f218a5954bec904b209a3ab479f8f491cf54bfe3f786d311661f74b8b9691090e3d9c97f973f1d8e13c49e28fe529695376bbf94dd06d20dac1f9904d234a07cca7c8ed72f71537647e88990fde23ec771834105765f2c1db97d32f520f4441988351fae3b5c8c3915d08123e1c48494dd20d15dfe1e2977e9f5b5d3c47c8193032a3d5c7d69131210d3eb6ba788f90fba10d409f819503264cfc7ab95cb11fe1b1c7828fad11fa14b49f888f70fde22cc201889927625f4ca0693ef283a1b8c812558f89d2563aa86c08f04e25432ab5c7d92ad55b6eb6d88f6ac970f9cb254e7b8fba4f1473d8ea4a07723dc309926f20fa54aa728d38325e9592e106964aa6173cb4acc8af9206e2a1a778cef12c2d537675e8f68afab10d40c981952e360da4bea5605ab1a517aa9ec47b2a7958ee47c8195032610d409f963b1eae581401a8369296e057ca6e55cb91f2062cae54efb9df645b29dfd3bf2616449a92dc8f90272064ca60515f8e42457a716ce2d24b5459e47d823f0682459ab93cc7d18fe0c5418d9336af1b1034bc6574fae9e23f4ac997270ba63942b93d14911e65d3c47e95932e4e04a41e683e5207643c4aa657278d8e23fcb939592a65b577c996518dafb24632778cef11fb1428e7908ef121454dd611a9374a3bb33548ee51ff984a43448f451978ec61d948cb4ff599063fd2b3acb152ce95286a5091fea3bb528467451f398ea47ca8e7d1cf23b93c5678a91dca3b347648ee51dfa39e477a6bacf1523bd48166939204a3a7349c8e951d19a4e47426bccd791aea41b495d8db922994d3e9a7970ca917525ca45525386d6494a864d0c911f1421e4a49086aabf3834aaf5573879655ca884c42122113fc67f888f69ca30d747284e9b9bee3a6a6c5cd8b1b0958ce6fc96329f873f0c47f4e9f9d3e3a72b5fcdff2d7d45f6216917caf27109cbc95739ae7223e2887d10f11f15a5e1389696a26744cc47b56af87ae5abaa01cf33280558f62ec963ca4ab096c92a4fd582563f52898cd7522613cceb0b8f32a147428cb7e539da4ca4e7475455b99fee47c2ad9c3db2b655c1660897049e1b1c7c786574f91fe5d3cac951679e7a50040319166a107420c3895593ab2623ec2e988ff2b724f7483988f0ab274524ac988f30ba623fcadc91bf280a04fc46693dd11e207c49b3920927a623f444c8de5206a0d041ea96f3006a52046df9247238636bc7858f5721360dc46d894b92f9e018cab38f3d20c6206440b86c7214940d647f88cd2b265014adc85d327ba23c49b393d311fa466c3ac875b09de40d4a0295b9119a23fc2e9959327ba23c49b393d311fa30449778b5d237e226494e8dd32412080c62e8d2715f63cb48e788f3027e0f946be9453191e33fc91c940511e24d9cac988ff2e0e2334adc85d327ba4f4c47e919b0eb21d6c8df8899253a374c977820311e607c409f81d90752370483a824b06065ebc17b92752f0d48e691c960b168a061c8fd94332202477c6ea978307725f0cb0d944f200a0f4cb4a8a8720625d7c7908f2b169e478c5b28dad28723fdc98196772aca29dc8e35035a06a1944b2153d3a41223cc0f884ef027e257cbd294cb21f242ac3ee917906ee551c9e95367a80a23cc47881f111fe174cac993dd119a56e48df813f11ee5eec97788b3246e23f4b34949b12be5e94a6593671eee4f4c031937506f6507c85580af21f2019c8cf86172139564eadc835d11fa100c1b4836b08020fccbd688f3280a04fc478904d247207c447b95931b660f547894db38ba65014adc836906d6413420197ad247223fc47b8669272a0d7447e88992ea21d6c6d988b3027e07c40f5849108020fcc27791bf223e5e84a1993131e7e0184867976729de3b1c7f08f39205a1f7c3ea847924da38ac425925aaf431f743638f670e323d7cb9f96231b653c3647e92651e1a3d7aa77c8fd24ca4b24ab394ef13365e8472390dcab734524adc88fea9d74ebc1de565bacb653aaaeac8f7116659c48c897faab73501447995b92baa1f7485e8e792b7250140c4818725bd39e673c88f0a17b56e447995d5217a1f74a02813f07aa595446685d30d8e13bc9c088f725de5dbc33488b3092223ec9ca964f1ece1c2c354973f2a0223c2aeac8cd0ba6))) (q (q (ReplayFast.packedGroup 6 0x393c7e24d7985021c846bc51efa3e64742762c8af1d8953d699e9201240a3cc4727d1d123e6393ca7a93629bff37fc8e8550d90ca539a6ffd63523e553d6a7a8cd09aeb3bc46ba4f1b9dba35d2a1ecea11ae93bc67788ea0a93f527c750573bae7650f270dcb45281148663eb9218a6d34344ad45605a8f258127fbcff7235a59dc63e8c7f26d2386c7cb5679a15a59e2a7fc36505a253fab69d5ef2da53bfe30f883f22b53f6e47b85c91fb5423e847896d1dfd5d563a297549e473c8c8518f971e362e24ac98b0cace73ff4b3952fda5fa3aa429b860ca3af4c54a87520ba416472460d91d69bc3380c6f04dfd9bf237f26fdcdfb1bfe5432778d3411de25102a4fd1e52b32527a727ccf91c9d474e67b91d2a3e733dc72757c998365f22902ccff240942a667f90a89fef3fdc8f955a9ab5247ba8f8d5a923e159ceb3991f09e673ccc86956d7adae434abfac89b2fe94cce8df83b6b00b60144784dbd9b7a23da881d10311e53e267c48f2e9d3737ec74d50c7afa2431aa26d7d1289947fe8f091fea0cf5b248ff575585ba5d52ad3cb1f1642569c83350a3a14651027f8cff126663aa2819c355008e097c8194fdf919a3f7a881c3cd071a440a92fd7112f81545e3f79516a62b31b47fe9314a463199c918925ea97f22144d9888a9fa722647e9972aa1b323dc2a190d91df2198caaa55298e8a226c44495291fcd5bee7998b649e3f23fc2a188b31e3e5beca5f4dbd86aa36f48304ef391323bca6f0ce0b2df7172cb7d5217a42e58c29cac5d311ee199c9ca4f1991ee172c4598f1927294df66368ffd26f95bee2a186732df5451627e8fc09cc73de4a874fc788123f1a90ad2151cc53de67fe8f78aab3218caac568b91fe20e4b45510987c644228b5c8fd07ae45ac8a28de107323a9a6c4cd8928055f4621f97d0a16f0f9409f90b6a2cb0c1c8b25409a3f6477a6fecdfd0bbe4f2a85bd101200d45fe47b867311fe150c7d5848522fd4cce2de96ccae272c34b89525f9efa5d8ab89c8f315f243ecb89503b90ca4e9aaf2c5392bc948fe15b843b247d543647f86af11fe3d8447f88651f8551162a18865092219cc7d55441a68251027efc7591fbd572e47d8063060e45729f4c89b0b9622cc9f44fad80c2512a81bd1d130015a267599688aba723e40c395d2ac771b1cb1d91bf206e5d3c47c8fad11e6049421a95cb06ba0da41b5944511ee23fc47e904d1d5600a4a8688a520761f7492f8f0524ca4cca81dc8f920764fc485b5317a6724c5aa22c36906d65112b1dd74f11f210d4363974f1f5a58ec47988f903e2502447b9037024a172c47f87c72a565f54b009039298223f49d790b91ff249bcbfd552ba06e5d3c7d688f30e8a23e40f8940911ee172c3e388ff024a1f74bb68f05216e54acaea88f311f207c4a04812527360f341de93a51ba25c749c38ee4ac7723e447981252c755116a2288f8a06f1b1c81b563bac765bcca608159217d40de81b91bf11fe23ec15d974f11f23eb447981f1024a10d4ae5835d06d20dac47b8ce111fa333cb8e904d2e1654ac81f90b527e20654bea926f0fba4c2c7828c8f066e594c92993b702be586c8295037ae9e23e421a88ff11f60aecba788f91f5a23cc0f88125206e502447b92e5234a022c27888b30b963f9ca7d964b1f1623f444c8e072d765f5481c979324b653cc20283c72172102497d8e1d069255acba98ec71f813e2e04788fb057623cc0f88125081a3e2c11a91aaa9f73eb4479974f11f24b9447f8fe7234a022c47d82bb03e2049420e841707fa0fbca6094f329f623f444c96bb20725e4c9a483c7230e3b5c9ec8fd722c6552405391c32e3e055c94454fb91f60aec47981f1024a532c8d58235209a53ec7ea915702ae02a495351aba99623ec15d91ab11e54696ba788f925ca3eb447981f12faa4692972d74f1f5a23cc47c81f1281223dc67088ff11f604949728093191e1f742788f05277a23fcba788f90fba3c147d688f303e2502447b81251f920ff42e594c1217249bcb2a9670a77b172c9de9419011e23ec15d88f303e20494206949b1f16367c11a94a6a83323f4667903f2616530485c95d5a4de5752985ccff18ba5d3c5c4930b1f5a2bec4799037150e3c849fd88f903e25024ad596ff283247fc7fb88ff11f63ff4bae963b25aa5c148f88c6125e247dc7bc91fd26c146aea5391ab27654b96ba78fad11e623e40f8940911ee23fc09291a52a561f749f8926f1e0a4b94b2ad655079a5752978cc712e6e31b2a22d04d21693eb6ba788f911fe04fc21a95cb11ee3eb4a2283e525e255dcb7187c72b6a0d74803941520721b1c13593af1dca530485c88b30b961d1476194db234e231c9a587c70d364e2438290bb1efe3a029a5ce1d2696577ca0852f1ae9e572c47f92f10d965372978d74f11f204fc21a92f1298242e447d82bb1f5a572c47b88ff0b9649bc9d191bf06ba0da41b583f3276223f4b85904d1132266c29691a5201e4b24a7c847d1f0e38b489353a3ae9e23e4a2292f1027e10d4a6093a311fe572c47e87ef20724ebc29695490d2e53729d1c13f086a40e40ff820d11f60aec98d840d22fa4e8c9c894e327b23b5cbf083490712458c030971b29f645a48ab8ddd02ba055c6c9913ca9c723ec15d8435027e4c6c206917d230d4bc6a22974f11f210d40c981950806) (ReplayFast.packedGroup 6 0x47fc8d686c710ca1f7424894e71e0a46c482f92cd1d995f56aa78071030e21940cf97d52932460283cc13f20ce23cc0f88e6318ba2becba78b45171255ec6c1963b010a4f8c21f93f711fe5cac44a90792c7623fcba7906711e64f8c09f808503e2532cbd28f770d8e48fc038820b1f1a061c0cf97d5279541e65ae8c6d1ffa3cb4a0491fb2c2e5e44b7f91ff235a1b1c43287dd09223b14a7391a70e3241e472c8ecd99c25b7291fc8ff2af6572647b88b310ca3c64ae4972caaf70214ba7820b20ce23cc7c683e5008e4f0cabd8355247e01c49a9968f1d9a58aa91fc085041655ec83388f307ca5d3c6c181f115f623fc7318c5d027e2e24b1d88f71de623f466894cb2f4a48fc753824b168a40cc6709518a0cf23fc833935925e5545e44c95169c9f43e47275359a6b2419c47f8fe92c761d44458920920ee1f64b5d8fdd0ffa4f1487e56bb810a04fcb1d974f087e587cae996bb216e46fcbed5359a0ce54c6b9b88fea2bb3b5c8ae4e4faba6544a833c8ff20ce2194b1d8e4f1de623dc03888990fde14b47f480851d862144363920f2a621b1c47f88652c763bcc47b88990fde04fcba7843f135e231cb0f9359111241f47e49065269e16442c4953eaa6354c4428813f0bb24fdca9e958caa635cac7b195311f6e3e4c24794b3269e1e9437191b1102554f697c953c9f6f1b1c76188651fd25cac7b78f632a623e4c457848f296611ec9a7879f1f6e1c6c8328f6920fd41de21d9076a0cf23fcb1d8e4f1de623dc3f78fe920ce5d3cb1d8899027e498c21f961f26b24f8caa0971ca4c7226429693e110a23e4c93193c6a0cf082c042804711fe58ec7278ef311ee01c41aa80cf2412398c09f906706f20d841be90f92202556ca85506791fe58ec7278ef311ee5d3ca298fe92d7610fc9f24e4f91fe3fa447e8e4f07ca514ca9a9067241237ec4af8361220236d49f24dfbae9e419c727945311fe3fa4b5d843f27c954ae0428f8d030e533a9f2d3e11f26219436387dd09224d5c8d387fd0d5e46ecbc4c6df0e2d4f2e21f88b30b964f2cbc493e5099217bcad1506791fe1b1c91957b391ee4f84bd950f788fa45b2919c86511ee3fa478c93e1202212446f08f5f1d4a5d3635796109c9f23f447f963b1fd2398c62e974f1c9e4824ba690f919c248cc02090f7087610fc8af50f7968a01c487b88fd22fa33447fe8c6d041604fc5c4935927c641dc57c8c8f2682585c8fd979120ce5bfc8d6975923ee4c54a8791d319de33c483d83a12a555d36ba7963b1cc6317447f8e4f2e9a10ec21f8fe922bf1b1c3ee971126ad5d365a2920921ee219461288fd22fa33447fe8c6d010a04fc5c4935927c6574c3639077263607bc57c9513191e3b5c7968c11281247ec86896171e5247a4bc891ad2dfe47dcbac93152a1e33848e98cef201a5d34a73833f0696457aa95c085288654ac99b4e4f91fa23fcb1d8fe911ee393c8df8dfb1f6a23dcb1d8dfb19c223fc8df97bb06c20d7c86f8b5b1ffa31b47f48e6318ba082c09f974f171210fca6093e3168a2be48ec8f2d23f656acb7f91ff235a43fc1a092331b2e512a87fd6dd066e1ed487f94b31b513ed69f08fb4af6740447924e4f91ee58ec72785cb11fe3fa447b901127c23c9291fcde128f5393e47b90df16b623f46688ffd18da398c62e813f2e9e2e24b1d843f26b24f8c98d81ef168a2be48ec8f2d23f656acb7f91ff235a393c91f90bf2a22323c67083e323ee23f48be8ed7247e323c1a08cd12c2e09e497b95ef25aa5eca727cc6d1cc631747fe88f721be2d6cba7843f168a47649f18af91e5a47ecad58b892dfe47fc8d6963b19a223fc7f48c112eb24c548fc96d30f6a52cc6fd90111d495ece98a950f23a633bc806974d2f655b4e8688c25191e585ca8792f72da6393ab5dc085041604fca6095d303125aeaa8ccc1111ee437c6478b5b1ffa31b479691cf1e5247ecad596ff287254648d68dfeaa3359dca8c95eea40357bc90053578d8e4b449f08ea4aa33585c97b56dd991e309460890d12c2e583c97b96dd206d5c7647e852d275a214423e8e7c9cc7398cb1d88ff2e3a10fc21d88f31fd21d1444d972b0bb239dab8ece63027e0214ba7963b11fe1d1444d8e932e56231c460935911e65c74a8c935711fa46fc3fe921929ae4b4c81c941504d64ebc9878e5111ed48663638fe91136486435987d710ca3a9438a84bb20ca4deab8ed74f027e398c042820b26b258ec74994c111fe23cc44d971d008e0d549c391bf1b6e5eec7b188f71f9201c490495e9019e44046ea95d4a70f0f94ba7813f1d26226c9699039282a42fc13593af261e394447b571dae3a41dc47f87451cc623cc7f487c72a4249bab8ece6311e623fcba7813f010a4d6444d8e9311ee4d1c9c186c70fba49faaeac0ad296d49be9e28ffeafab2194755848f2bd6522aa95c34b019d39469a38e50a1a741f48328e949cc75d3c9f18d83087e1f1c3a286c7234d59ceb3991f72da2398c8e9531d8bb21d5c4444ed59072562a9b4d1bf2851474eb1a94a123a540de7fe8c6d2dee4c54a878ed12da240dab99cc252e664da2931c5d924c537fe8fb8dfeab27150cac98ed5263937fe8fe9315240a543c6ff9800a06f31c4a7894f52fa24cf28e9d1f323a640da727cce129e9480696a91d6aeef0ae415e97772bd54cf699e9201240a)) (q (ReplayFast.packedGroup 6 0xd8493391c327e939deab485d91ced4fd64798eaf27ea1d649ab53f58d8e4b443ee90fd234e13c427693f52f4e550437686ef1f49549ea5e84ed0ea252f42749526a7cb56d4ba78f89272610fc09f92092a6a4404a5d904d008a4f044798fe927c93eb678490ad206d4e4e1f2813f272549ae9358fad0fba58ec3639779246610ec968948b0eb23f747578f93219612349124fddac76419cbbc8fdd24d63eb43ee92330876522c3ac8a770d8e4b446478a872b323bcc47e85cb2ad22d148fd8c5d07963e2490488b321be5d3c5c48f572c5e543c98a97a51d6e4b548be8a9d1536599498f80e72f621044a26947326d14b5685197912dfe4b54af794032f822beab17cf891fba48249358f571ffa3eb4612963b1eca43448f48c6d0b965de4ab48c5d235a3bcc66892330876323c8fb87dd0d8e3c1447e813f2c5e0d7c87c8ce1209a4edc9f1562f9f123f74904926b1eae58ecbbc8fad0fba48cc21d948b2a9e3ff46128f6521a247a463685cb2ad231748d68ef319a2323c8fb86c71e0a23f41e5823f027e0eec67093e3006258bc3908d8d24d25ed4a5b5233a4d63e24904963b1de623f48be88b30b9604fcba7940b2466061c8df835f1eae5eecb34904d200e5dfca52900107c607bc76b5779a4d61b1cb1d8ef311fa0f2c11f83411f12482445985cb2e9e10fc4d7940b2466061c1af97791eae35e6826802b1af149ae5a2963b20ce49ac21d843f216e1f74a4587590d8e3c1496890d1184a172cab48c5d191e30447ee8ffd18da3bcc66888fd150e566409f974f171247eca048f2923d246b48fb97c111e62bec0f88f2129965e44b7f9759262a3384a8793e2ac7f581ca438f5f0b363d9aa45c8b32bba37f487e87fd278942deb1d8ef311fa3e2485b875b0eb2522c1b081872c7e5f04479548bac761d6c7c492091de623f488094bb1d5601147198f931ec23e1447950b7a4d610fc21d963b116657743fe8dfd278a1f7487e562985360a54b14526b9f123f74b1d8ef311fa45f409f974f281606740cf86c724d6553c85b809325ce4424800900703de43141ef95e11dae522c7d3848d230142deb1d926b0e8a3174aa790671de623f47c48fdd24125d3ca058187216e1f743638f05168a067c0ce8cd1150e2e246478a772f4a382475b8ffb1ec64c7c18197bd28253d8e7fe8c112b3250247948c2521a247a463691ad23ee47ec85197912dfe5d6498a950f19c2474a935d63b1de623f47c4974f28161b1c3ee819f1166172c09f926b2c763bcc47e8f891fba4824ba7940b030e42dc36387dd0336067c0ce917d0b9604fc46088c71ec60cdc04992e722120adc800900727ae07bc86283df2bc23b5ca398fa7240610447c883a12c6646148cc4f63ac763bcc47e8f8924125d3ca058187216e1f74363819f033a22cc2e5813f2f4a3adc7b1963b1de623f47c492092e9e502c0c390b70fba1b1c09f82032b425e9430885cb246e568c264958b1f4e1abcbe088f303e20f349cf95152996023c82687cb21f257ac6eb924aab1742dca0955a39166568a7b1cf63268e400404795eb28262054bde958b29963dda935d5692bba37f4935939927fe1ff49e2931b21fa551c04992e722124f24b8a900127ae4cdc9878305270a4ed2bd2cde110ca5cb27eecf8925e658ec77988fd027e5d3c1f295b51fba10fc9c95233827e502c0c39512a727502c8038187031244027c4d7371f113f763a88fdd1bfa1ff49c94f8991ee3e24ae48fadac763bcc47e83cb068204fc1f2825f243644c49b490f91f5a5eeabd9c8f70b965eca7c4cb450d8e23dcb1d8ef311fa3c6409f8f892e4248ccbd251cf91ee19cca084f899f1210ec64788f72c763bcc6688ffd0b9610fcab48c5d18da30445ad9067150e566486f91cf2e9e2e247948a7721464fecadd96ff287246b48fb86c725ee57bc78494ab262a543c99e94f118e259e4b1891c724662bea7c4c8f71f125724b1d8ef311fa0f340f8917d1166172c09f974f07ca54a4a9a92dd1fce4c146bd97bb04e20a341458285216e4134af5970b246e4e7c8f5949b1b32083417d9247060e3b5c8a196af06ea534aad0c7dd1166172cad057b39fd25eca7c4d5c92c7623dc77988fd027e0f9480386d3246623caad0c89b0f8e5484b718f630ffe56828aaca871e424552aaac8f311ee172c80893e10ce65f042a18f6128224f34bdd85eb0bda555423e8fa4ad0f2a1c7f696871f115fceb1d88990ea2545cb0f97f2a3331c7caa097bb268e46647b084b71ebd5de61a090f91f5a5de299ecce126793c6e6128f1b1dba323c7fe8c6d182243449a08f2923d23f648d6979123ee5bfcabd55698e8a55a2abdd1d32eb2475ab44ccef19e20e8c4219688a7c73bcc84a8cd123a5419e042820b2c765d3c47f906711e64f8c7c6843f2af63f74a988187031239542489470aa6354c4abd4e55a2023952abdd06715f65d3c5a2808511e623fcabd8d83027e58ec0f893f71cc631745c492cd2c7623fc83380852e9e082c4798f8d2af648fc363813f2f4a07c4a658f7720f25f545ae954f18da398c62e8ffd15f63cb45a29409171247ec6c196172f225bfc8ff91ad00e221949f1842d08621f7424894131e0a522c940905f08360d2c67095612de65b72966c8fd0fde22647b191b191fa3bcc5ae88990fde31b47fe8f2d281247ecb0b97912dfe) (ReplayFast.packedGroup 6 0x23ec44d917727061b1cba7955d28aa3ecc47f90b9218a1f74b51538391e658ec7c488fb1136172c9c195b50d8e1f1c049843b027e5d3c47f956911661eac78296db265e4d1c80056db8d8e1f1cb6d8f051e3246448465177a37e45da945c8ff2c763e2447d87452b414f1e97388f69f133e2447f5435a86a1ba48658759234d565e47e88512b2e4f849e34dff98da46b4b3b8dfea81704fca05928b030e0624bf54f899f1204fcba78ed106823d9421d80932aba099491a8e93200223ccbbf81f303de4424b0e818904ca024c21d8341027e08fc1e590071c9e431401594c90d8e0a043908db8a21323f4abb93b111324f6c7eb8f8722120adc8ae4f65ac763b447b2926b16ba3e241019067150e566409f974f1712323c90d88fd199e48bc44c97f30fde40fc6368ffd226230943ee86c721a2483c8f48f052c7e29dc85193fb2c725bfc80c81f12476545496896e92196317429291ad2ace2d148fb883719c24bdc8e994ad2401406690d91310fba3b4447984912031545621f89af2a2948ee47e88990de248ec9d89602a2633e2490d88fd2fe64824b1d87ef11323b4409f913121c207c4afd97f127f210b493194811c1e5bcc6df91c31b5e3ddcab38f552bd620ec1268231200a5b0c82e93a0a1c33b448708f89243623f4bf9903f2c761fbc44c922f199e3d949358b5d20ce2a1cacc974f171223cc57c9577290a21447908c5d2ebe5f4c9fd963910765bfcb708eb31e423ff46368c8f171233845a292f72bde550c8d691f723a6543c98a975714ee541cbe4521b9da20d047c4813f047e0f2c904921b0fba1b1cb2080352d063d5c14087211ece124ca6494b721f25ddc8b893bb1f4e49a2b20d74f1f123b441a0823f2a26482490d86c725a2497c4795371950e5d6c53b8eef26e25904b439630a4bf1b1c3ee925ea43704fc1f2921b226243e2a89c3cb027e10fca05818703121b1ca898f5706be35e487c4ed19f1204fcba78ed111fa22643f7961f0876024caae93c920023a4c4799541264e214436393311cf9587eb0f963b1da223f43f78e1b18ba1d14a334e1b991e587c7c48ed111fa5fcc7fe8c6d207e58ec9178ccf20ce2a1cacc926b1c365d3c5c48c111e522d74c008c8f2c3e3e2476888fd2fe63ff4636903f2c761fbc44c922f199e419c543959924d6386cba78b8918223ca45ae8203027e0f948fd81f124c62bec79093fb2c725bfca1c91ad23ee33848e9950f262a59dc9b593f121ce4a745a292f72bde2dc4b13819703325eaca99536bae9e2e24543959915f63c849fd96392dfe59dc9b58f8d1e462a6cb9080a52ca13c8e53b8f22b00330943ee86c721a247a4782963f14ee46b485191f727f658e4b7f9759262a543ca509205092260047b391d10e3247cca5691dd29e231c4b6893732bde5bec9318afaaca305a4b289140a4c723f43f79262a3f723f43f788f324c73fa4931561f9f123b4447e87ef113204fcba7843f2c3e47ec049955d28a61eac3d8900111e63c14aa09327290a214478e97e8a3f73e24ba7843f1da226bc10191fb18ba55dc3e388f3273e13c47ff51fb991e419c54395991f125d3c5a291fb2c763b4447e97f31ffa31b481f922f199e49ac70d8b8918223ca48e39067150e56647c4974f087e502c5a291fb030e58ec76888fd2fe648247fe8c6d207e48bc667926b1c362e246088f2916ba080c09f83e52c1644041dc97c32ebe5b149cf978107a6023c82695eb049a338480290311e565bfca1c91ad23ee474ca8793152cee57bc97b8a772145471e61287dd0d8e4344b1f91e914ee46b485191f72c725bfcbac93152a1e33848e956c5ab322d148fd8ffd18da333c70d8f2916ba2be47908ce12c724bdcb7f9439235a47dc8e9950f262a59dcb628a77238d3b46ba78f89027e58ec76893930876024cb0e90012ba63a4c0c4922d2ad2401c1f183df02ca4dd29c9ced10d8e5ba462e963b20ce30449c986c71da2549c7fe8c6d25a23094543959924d6386cba78b891e5243448f487dd1e0a2d748d68b4523f62194b88905f2f823cac57d96ff19c25b72b41c3612d055ba63a296e89da330449c98c2520ce2a1cacc926b1c365d3c5c48f2921a247a43ee86c71e0a45f45ae8f89027e58ec21f88c1118e587ca05818703122d148fd8ed101265574916900111e62be480381ef1e4243141f183df2c724bdc82f8ce12e4e5bfcaf7960f26e65bdc8f88e15262a4f2415b8ed7068e4cdc806841b24ae1b1c44c885127b6434c7c3940ea4af33448fc91d326fa5b4462e952128265f047d392572b1d3b467c4974f087e587c46388c1135e1b1c3ee8203027e3b4462e87c72a425db47ff9515273e4f14aa088f30a42468c8cb947e9da33b449c992f29da33ff46368c8f20ce2a1cacc974f087e2d148fd963b118e23046089393184a49ac70d8b891e5243448f487dd0d8e3c145ae91ad10ca5c44a0994e720be1aa48328f2b2dfe5d6498a950f1da25b4c57d97c119c258f493f8ffb271e149c29c915b23a620e46684e15827e3e24ba7940b0312061c916900707c6024c80083df0fba58ec3598e5d1c2a56dc9bac1ef245a024c8be93c9056e3b5c1a3940f266e02c42089375296d5b4ebac9315191e543c7688ffd18da3044b6955b7916256dc96b8f60a72756d4ba78f89272610fc9f29209022254d40c38d77268a)))) (q (q (q (ReplayFast.packedGroup 6 0x23044d7980710a214b4b1d87ef281a55d4be9847d0b5e3f5c34b88351066403c9ce8833106a16bc23e8fe92412231c46088cd0a5a5f4443f818b0576107cbca91b928565f0424296ed278a021404794c122da412c85c8735080a14247b48e2f1e8d4e769f084852dda56348b688890e6a206c40b95af1f554bd6aad980725ea23fc44c88cd10a214b4be887ef116251e49ce97bf08fa16bc8dc900f010a13c47b691290fb25f0476c84cb298242e49dc52f5aab6214497a88ff182223345c4963b161a3d74a1b8f2916ba601c9048ffd212631b4824955b1132231c46088510a5a43ecbe88c8f0fde4e7423e900f2a6a3db4670942b090a2be49d68b452b363cb4aa08edd2cea5b5c6e68f97200250e4784808509e2023cad4937126a642b4a609037217231743e3933b1ff21e9c9b252f5a5ea23ea7aed8072126556c77988feb00f601caad88f70a5a172c3098f5d10f2537c71c96989ebb3bcc47f4f5991f648f4b2287c70d423d62c03d55b300e23fa9bbc8f70ce64ddac03c89911ee214429687ef273a601c47b88b30a861fbc42886c71eba20148055807a022565a807c6c71ebe49fc3cd86fea373214429691b9275a44a476c900ea4531f1c97586c7245149be3e3952124dd5b8e06e919eaab7556c36396e312f6601ab71d55b0f8e5b8c21f86c724524e24aad87c7135e23fca908fe924dd4e2697588f2a4531d14bb6548f913612f4b1e948e9dd3226c77487fd24524e249d7932ca4531f1c3658695202d4e2677486730d964e249148ea8adc710fcaad88fd2dc623fc47b889b2b924b76b00917725b95b8e47f955b11e6230446396e2a65b3b6481c56e39fd223dc2e587c72dc6473cbe0902d0d2a4cb29a3c611268e518a774d6e32f81556e466955b1dd235d447f56c798da3ff4b634d75a1a230946088b892c762c346ba8f2923d23bc4a2087dd09221b1c62e88fb19a223f4a3888651e0a31b482f8ffd212646b467091d715f63fec5ae96392dfe2d14b6e4ffb99a212443ee86c71ece1c64782947118ba23ec5868de11ff657b45a28f1aa3af43446128c11161a35d479491e918ba1244a388c6d11f63ff48d687dd0d8e3c147789441191e511492f96392c7a5bfc7fd91d69dd3556c21f8c5d11f6334447e8c11191e58ec5868ee92c7623f421f955b119a3db447988ff116233846088b8915f23cb49bc911d1e5243dc9fd96392dfe50e45ae90fb135e3174586959b1f2e59dc78488fd1eda2be4b1d8b0d2b3623cc5c488fb18ba30446478ffd212654d490495b92856474c47e88fb2a6a4824a1587d92c763db447990fb1822323c76586c710ca1accb0984912e7a1c64a56902b030e530485c8205274e3d7c837977aa05723f447d9535241250ac8498b8918ba3344a5d904d220240ac84a9673168a483485651d3a3a6061ca608205168a4dcc66891f72c762c3462e88fb26e24eac7bc950f29ea3cec90a51d3a6e633448fb88fd11f654d4904942b21263db44798b8918ba52ec826910120562d149d58f792a1e474ca7a9689212a484490a4ee998da3ff4849932511fe2e247b68ce111e62be487d8f2d26f24fec88e8f292b365b5cb7f8ee92c765112774cf9728722d747848dff235a33bc6788845074a3ba481b90ad168a5a229d5d0d12da143de21f955b119a23fc47d88fd2a6a4824a1590f703e235ec9d550f7ac7651144794f6d83e204c496e8d7b20020d7c826555baab6572447f555baab621e443e88c7118226bc47f963b11fa58044798f8591ee3e142e58f19202237848e7917f1eda5f04816860f0c2a577c42e85870b1e4f344858ea90a2243daaadd55b119a2e2446388c1135e10fcaaa555bab9223fa8ebd75923ae474aaaacce111fe23dc2e58c5d11f6334447e963b2e6e3f046f091cf1d8e185caaa83cd25ba3f9c8bb9237168a556c47b88ff0b96473caef8615202219cc4598fe92f823db48bf902d279a15c42ba885d0b1e3bec70e555b95f65464677947b22420dd40318307233e556ca0f555591ee23fc2e591cf2bbe18546f090110ce622cc4798fe92f8240b43fe93cd2aaa3db48bf938f1c3a25ac426858f1df53db67f4902d11ee172c33997c1239e48a47b6563bae9e58ec09f8f8911f6226c9c1843b01263a4cbfb9383251623dcba7955d1f1223ec479843b027e024ca0595d32c3a06249168e43246a4d6c19c843b24e20df4a8957f78e8a5fdaa05d38308764a2c47b974f027e024cae9961d031248b472188fd2816401c0b294c89c874a2c47b974f270655744798e4310a210ec09f80931d26080c7cd8f8911f6226c46088c70f62434a721cf8911f61d149c1843b251623dcba7813f012655744798e931f1223ec44d87a10f561ec4721938308764a2c47b974f027e024cae9961d031248b447e9007218a56d4aae82031f3655044798f8911f623fca90889b290e149cacf97c0ab6b4e0c94588f72e9e55744798f8911f656d498888fd237e4d6a8e9d1f723a54e0e47f8f8911f658ec3a29383087e55a42eb8e76a7075d3c7c488fb251623fc47b82030e8a1b1c3e3976d273e23cca9087c70e8a3ffc27497c0ab4355a473fc5d71ced4a2eb1d928b1de623fa88bc8fb0e8a445c8168e7ea51758ec7c488fb113623f494595a1087645dc93855a1ac763e2447d88ff0e8a5682945c8fd251656d4b1d85cb1f12) (ReplayFast.packedGroup 6 0x2422b2ecef311fa22cc2e58fe725ba5dd42f5965ca59323dc45985430b964ddc09881f11f8e10d496480852b22504471e8fb909de572421a88b3026247d47f388fd113251d4ae1875b0eb240b47c9929b2e824b8c2f495a49f7323dc2e5843503e204c404295911f723b1caa58193032a0ff47a595c8a59310d447b88b30b964ddc0988fc7239e572480891f51fce23f444c88910eb24b2427795592b26570c88f885d205a4c5a964d63b11ee22cc9bb84352b923f9c7e385cb026247d447e88991122378478c86730a865f149a492c9090a1b1c432901b1c52167cb268e250f3e1bfa918c6c710ca48c43ee84911ebe525438b537791fe58ec47988f71166150c7f485cb1d864f849bb8f931ec245fc4318f849f8f23fc7e3955b28f2545cbe892f511e604c4466955b1132456c3f78fc711625efca6090b925d6022c047808525e65f3427888c7118221fcbe293490fb25fecb1e9047250a122c29294ccaff71fbc45897fb1d764ee43bd9490aa2f545c72e958cadc7018c18996e29f8f4bd47e3955b11e6456c47f852b1c1a382470297d1107223344d788990fde3b3c9758f6d09e21b1c3ee849110ca3ffc7b38fbf0dbe204a7e3d2f511e6456cbe88fc711f61f1c46689af25d613c47ff4fc791fe3384608955b25ea456c4668b892c762c34be888f325d6021454391e5287a3ca4a4f8fc71de658e4b7f943916ba40fc57d975b09e226bc7fe8c8f168a4bdcb878f091c06382ca5695a917123ff46368f6d24525ccc62e96dcab53333c6ff8c5d0f8e3ffaaffc7dd2bfd3c2660892eb09e23ff46478f09199e37fc62e87c71ffd3c267b692c52e593f1e608955b25ea456c4668b892c762c34be888f325d6021454391e5287a3ca4a4f8b452f225bfca1c97930576062c09897c51f8e5304a769093199e107c2028879207e1fbc57d975b09e2231c46089af1ffa31b46478ce12bda581c6f08b5d25ee5c3c78495a923ee47f48e48207163e2c84b91978b2b4e16e47bb8ebd1fd638eca48862323b63e9c71f8e4927a250fa8e4d1c918ba1f1c7ff55edabda4d248c855ed98222c348f2943d1e52527cbc896ff2872333c81f87ef15f65d6c44c8ffd18da323c82d92c92ebe57b4b9d8f092b5247dc8fe91c918ba1f1c7fc97552b0d46468c8972cab0f1b4c1da51c99ffa31b46088c8f2cee4c54a87963523e642a479890ef19e64d8ca788c712cf229dc8e44fe19fc2561a8add55b11ee456c47b92f51e221844aad852b29b223ec3e388f302625f4436396e729d648bc47f56e7afa223cc09888a50d4207c4b73950310fa4ba28adcef311fd53ae9d788f70a6e0d7440094eb22b64e942db94e0aa070d74845c8f3079a440c8455329a3ea4ca49a491bf2a0623fa994d32911fd3c4647b8f112ab6536447d86a10f8e229497a88f3026223dc0f897d12bbe1b1c7208085250e23344d7887d205241cc0c981952c8a405c7af8dd129d63a8cbb890b52bee54b49d24f11aab63bcc47f4f5991f61f1c81486a1114a3d643fc9660aa5b42aca9694491e2142d6479835d1ba253ac85a93a50052440a720c6c711f61a843e386730fba1244720927f11fd577eaad94d911f61a843e388a525ea23cc09897d123ea26bc43e902920e64d24b308f58a9b323dcaad94d91de623fa6e8d4eb2f9637449d254d9aab621f443c94d911ee23fcb4597a4a9b35364b9b88fea9b34bd447981312fa247d446697c511fe48bcaad88ff207e338447b963b29b23ff463692f511e604c4be891f5199e304458690df16b63c544668b891e5221e443e85cb1132231c46081f115f6323c9a48e072bbe4bd447981312fa223fc8fa887d2ab622647039349207e338447b963b29b20aec7fe8c6d199e304458690df16b63c544668b891e5221e446388c115f6323c0c9975d0d8e06541fe910125da2d14820956d1dba3f0c41a95ab1f4e4364b7f94391e1256a48fb91fd2d9623dc3e38ff91e3d5b2e62e9677262a543cb1a91f321523cc48778cf326c653c463896792c62566c14c8fed05fa0c0cb6555dfaa962a1c6f0975f26ee473c8f2949f2eb64124af695df2b765b04b7f95ef28723c24ad491f723fa3a5462e9677262a543cb1a91f321523cc48778cf326c653c4638967914ee3baa74ac6a11d2a598481652fd9c1a3824702867325f94bd697a933b245e23fa99dd33b2ab64bd4c0388ff113226bc2d58e091c0a214429687ef0a7222c4a3c926522b653f4444931d2b1a179c97c847b2abd4cee97a933b1d3e23fcaad92f5300e53f446388c1119a16acad68e091c0a14b4be88c8f2db21fbc29c92651dfe407c8ad8c5d0c323ea46088b892c762c34a1b8f2916ba31b487d8f6d1df22be46708b451e5a566c76e971326f25b5c6e68f972c6250e47fb8fac9f531b1c7d4950c9d3f3a7c47d533ba45e23fa74fd63b09221b1c9f0955b1132231c46089af119a601c97a88510a5a5f443e386a124523a547ff8e9f0e3613a4915933b1cae21247b495af224a3eac97c870728dd53f644c88c1135e2144296963b10fa21fc84994fd11f648f4b22902d0f8e4cec74a8f7b1cae21244238e871d4a51bcad784910e0e3eaac03d2f52ab623dc2d596d911fd49deb1e97c0a5eb23fcaad89af25ea58f493b97c0a5eb556c97a9807247a445ac03d80711fd5036a1c8dfeb00f4bd4aad8899118e)) (q (ReplayFast.packedGroup 6 0xf347509449150e5b24bc8975b2dfe50e46708dfd1eee553cb144dfd9bfa2d7497b970f0d8e37fc9ea8da32d7943eeaba88fd2a6a4ddc90490fb2a563f1c47f97a72c762c345c4946d2f1255d447e937721f646ec57d975b18224794a1e8f292b3207c49049535285633447fe8c8f0e8a553c3ad87591f26317481693c51d56122ca5d90f926a64d1407f968121aa33846c88f771da6525c7e494af1b0236f4b7f96bd1cfe5032bd3c6c710ca12443ee92d1234e43f427686c72f4e3a928ddc8ff1f8e4f847c986c710ca12449ab91a70d5e46ec36f9610a1f75e24a368b892aea334447e88ff26ee3ff47e38c11191e58ec58688f315f243ec76193e11e5a3f647c9943d2bba39dc7948fc9116622bc4558c5d16ba52bcb7f94391f2e2a1c042820500e20d54b478b4519c257a497b824b2e3257bc6ff9745212a122423e85af0e3e3bea7cbd57519a2323c7fe8fc711fe58ec9f08f931cee31746368c11161a3cb487d8fd9287a3ca4a5796ff287246b48fb8b5d26ee5d6c7cb9677262a543c99e94f118e259e45a28eeeaf1355d447e953526ee4824bc493e111e654acaba88fd2f124f8447981f126ee4824a9a942b1d5652ec07f8d91237e4d4c86a8f7719c25a046c788ff0ffa4f147e38df727fa2bec24586cd136a3b4c3ee95469da730445c48ed318ba3f1c99c946d2aea334447e88ff26ee323ca4b88650fba46848bc912314ee3f3c0538e6d040a3e32736d63b161a4794a1e8f291e5a52bcb7f943916ba5d6c7fe8e6d2cfa5b04b878dfea92f06a40d39496af1323fc3fe93c51f8e3e4c3ee90fcaa572a1c102952aaf4f1f74bd386af2f1151b6aba88fd21264ddaabac8ff1f8e58ecaba87ef28da3f44b2c8f931d3607c409887ef2cb23f447c9856d0d9a1d6c6f288af0ba63f7ca4e911f11325dcc335848b256e4ce49a88f531db63f8c7f585bf254e59ac8a0546da8da3044b1d8b0d11fe55d4779943717123ca45ae937724123ff46368fc72ee62beca9c8c5d22aa583c04282051f1a2d140c38edd203a309486886c710ca585c3ee91e9269a58e48d6905f2dfe3b32b07cfc711fe55d4a9c8c5d2c765dcc57d946d18222c34779943717123ca45ae8ffd18da323c54391e5293e5d6cb1c96ff287246b4b0791551f8e23fcaba95392ee651b409881f10fde22649bb92092a6a40bc7e388ff2aea4a7427687dd2a8d4a7644c87ef253a175c907502fa05e3f246e995dd2f7e175c7c98eab1d4643e49a280ff2d0243540d18d911eee3e3405380a91f9d40be8aa937728da54d47e388ff2aea54e4bb983cd026207c43f79209274240bca9a83cd026207c444c8eaf0bae52ec826888700525a5c855910328923a9c1c58e8ca05f483c75593531d4643e49a280ff21aa364481790611eee092ca4d823d07060a1c8a5560f984a4344b078a772d825c3c9b98ce1206d483e44c8f932e56483cac651559f8e23fcaba953918ba5dcc57d946d17121fbc44c93772412455404282051f1a2d149f881872f7e374c94e91b1289e0934a674e7f96ba5c3c53b96c0a2ab3f1c47f95752a723174608963b161a23fcaba8ef3286e2e247948a87293e4794b1c96ff28723f1cbb98afb2eb648bc667946d16ba40fc7fe8c8f14ee4554b878ce11bfd54e6a9c87451cfd5dce29688511fd24f84bb9546d91fe55d47e388f30a5a21447f493e12ee71fbc44c8f932e56223c2ec958d2ee61a5ca36557591fe4ddc84995752c4648bca7695ed11fe58eca768fd126ee55d48a484ef212648bcbc9813103e210d43f7818b083e22649048fc71afa07ac10381fd216619ac15d8eab0d9a15b49e7848b20963d4c76d8e07243a3b7cab88fe0a1673e4c3ee90fcabdb2194ba454ed91fe4ddc849922f2c7655d4b118a8702620aec21a87ef0316107c44c8fc717124baca6097c509e242e42028b4529da57b42968851290a4f848598fe92fa649dca3297e9271e205c40d96ccabdb3384aff95ecaaeb23fc479937721262264428852d2aea1a5c7e38fe926ad5196ac694649e675b04b8756d7adae3cccbc593432e41581eb0396f8a2fb23cc01781f1026245f4a5492a6a6ef4ddc47f4f2f961a5d6c79796072f8d5b068aa93432d814dde47b85cb26ee58ec58690df16b63c547fe8c6d1f8e3044647854311664b24779956919a23174b1895c90cce4e54bcb909d1c7a412457d86171e5a5e3cb7c8fd91d4256ec8f18dad1f8e57249bb963125920d549e188f71de623f4a9a85cb1166427430b978f28fa5e5c2778085079a04c40f89011228a5974aa381d903a252c49a2968f299e36ec6d59647205d36b6612959b23d25b048d68dad23ee5d6498a950f267a53c463896d126e655945a28fecab932e24ae4843111ee4b2477988fd22fa172c7e3956918ba3344bd991cf1bc23f0457d86171d8e41ec6708b452a3157265c488f71bc24b247e397b315f657242e5956918ba3bcc66888fd11664ddc09892db1fce3384ac29583168a5464a3d912100c64592b18d37711ee4b242e58fc72c762d6c6088a871e3237848f29631168a4bdab18d63124622e22b18cb0d11ee437c5ad8f15293e4794add91e32f662becbad956918ba3bcc6688ffd18da323cb7f9439235a47dcaf79677262a543c99e94f118e259e4b188a77168a5f1a83dccef19e241eca3d83a100c60c1cb71919f01b6) (ReplayFast.packedGroup 6 0xd0415d920923da530486281fd040e4ebc1e883c52ae63b5c7eb956f07e6508c82591611d56460aa11c36b11f20ea4a11556f91fa4ddc3f788f3086a097cab78ec5276147b60a2814323da50aa862c8fd0fde10d49bb825f0772431476293b0a2bf23fc8af963b1b365114479515f9b3623fcb5f926f22be23f49bb88f72a6a23cc7f484910fba1b1c4329357286a5d32a9ad7d1079608fc12f8341241254d46da962ca2bf23fc3f796bf1b3623cc937937722be5cc41e59773118e4ec2b98c8f724121fbc9bb825f06825dcc46393b1047e54d487c8db59b6a00acb9894c8a2bf49bc6cd88f32d7e23fc47b915f26ee1fbc12f920924aa50aca88956f1d8a4ec28afd7d12ee55afe6cd88f311fe4ddc4328fe909225afc8af93c5135e1f74aec515f9fd2457a8c1d54111fa14b48c197a911fa22649f687652b1a4f6ac02cf873009504e3ee84912e22504c35493c52075366e9378d9b258a5f44bd68431085a4ac4a0081d5039a4ddc1ea803509e2451c12f8ef3026241ac47f941f2ee623faa0fd41f11ee07c41a08f3d00c60c1c8998fd32f9e175c2ec904d2cae36ac6d7923b225e50a481390cb036a369c1ee87e528413cf69bb803503e204c46df825f20d613c41a08f3d2b6648ec7d75401a6ee4ac493794011b29451e9bb825f02620f5401a81f1068223f48a395b31b0e018c8b380db2cd936561a081f1006a0f540988dbf227f44fc12f8d9522a1500693781f126ee0f5496297d12f5a4ac40988d9b086210b412f94012ee623faa00c035068223f48a395b31b0e018c8b380db01853bce77988fea28f23f411f95b31e7a04040aa81731b8e451ca0052b1a58a5f44958849109e24ddc47f88650fba39647d752b18d8e4b14be888ff2f5a4ac43f7926f2c764ddc1a080351de623dc9048f5710ca470c3ee94e7286a1bac37196609eaf219409883d5006a07c4369826704c63d5c9a98eaf2c423e3485c84910fba39a4a7396bf0d524f14b9f903b2bca44fa958c8ff0fba58ec24888fd02624ddc1ea803503e249bc1a088652386099c1318e690d524ac49a992091f1a3d5c9a290b92d4a595a958c86511ee172c33992b0a58b366c098937707aa49bc96288991af640e4afe92dd11fe3ad49bb813120d6431476281f11d6236bc9d894809d6304c49bb83d504be41ac01a81f10682413475882311bb652e415494851b7e572c79e4d7b9af602143ee963b0922023c27892c502624ddc1ea803503e249bc47f87ef10ca3b1488988ff1af6021427892c502624ddc779968b2f8a4b0a889c8f722260edcbe296b321721994a6093f11ede1b1c8919544ad674ddc1a0803510ca02148e187dd092213c482387dd245e5aca9d8d3b10d2e1b8ca42c8990a5a49dca4293b11d86559c767938f0de65bb4bf1511389221b4c1318e6926a61aa48898ea5217240ec82c4d7ba58a3ad447f52c582624ddc1ea803524de0d0447e92c504be40e4afe92dd1af656cc1af970b05123674a5b52c591fa04c49bb83d5006a07c493783412c764b1424887dd23861b4ca73870b1cea4e7c04284f12752595c07f815511fe099c24894451d4a23da9cfd63b092223f496287dd26ee49bc1a0803523861b4c38594e71cea04c41ea81f125d64e7c74890b911fe4ac647b88b30a864ac4a228ff1227d366e6cd97d12dd1366e6cd874511fe3ad427887c71ffd5a2e47f88650fde19cc459968b1f8d3ad69bb8eb525d63bcc47b4d9b8e8a226c9bb926f11fa366cb0088ff25ba5f44ad04d9b8e8a366cbe896e89b3723f401a8341258a470c47e8131006a07c41a086d31b360d84af391530f8e5db296ed2dd1eda23dab74c6c72dd1470ead986c70e42539aaf3c8fd047e0f5403082df2bce3d5a937d37711f649bc47981f1006a0f54098913f283e470c99f8d892fa22304463908b20d623fc47d889b1e9a1d149678f9d2c8a4a0c767884b0dd61be47478dd89d4b219436982631ece4d4c88990b92bca5cfa845c8f307aa00d4a0f813103e2595c1bf908b27524baa6cdc263006a3d5c6cd970a9b13362447d533fa4de23cc098937707aa00d40f888fb113623f4b2b933f1d4a5f449d492eb11ee45dc1db90bf274a08ec13d909e9d4b362447d53a98116023c9d4533f86ba4cfa937c8fb0e8a23fc7f4926eafdf5fbc752503b9ece40ecb9f4f838ff23e0a6c4c6c72dd13ad621a81312f8a3ad2af7d5ef1b125cecaf74f2f96ba3cbc47b8b0d242e50eab9dd73b2c0e500a7e3c4910fba1b4c73494e70d525cfa99fc131086a3ad4045933e9d6b10d475a5377a6ee23ec3a287c71f8e1b1c8d35377a6ee53149bb8fc711fe549c9bb8fc7086a5cdca5e973703164ddc47f8fc711e65814a6188fca97b4bac27894bcac0b4f84b025737a6ee5cdc47f53779f8e58ec9bb88ff2aea23f4a36932525a3219436384ef09223df47d792d129ce5afc37392b6a8db2e24aba8cd111fe3ff46368fc71822323cb1d8b0d28da43ec61290d10d8e21949a087dd1de25ba49688f0523be317492f905f28823ca457d91e92b3646b48fb8b452f225bfcbac93152a1e4cf4a788c712da24dccaf7973b25ee4d0cbd28b5ca1f751b45c4957519a223f447f937724123ff47e38c11191e58ec5869535285643ec6fc8e011d5e3fa43ff9301220252ec82688f315f63174810802927865a5c7198b4503e2))) (q (q (ReplayFast.packedGroup 6 0x23e2887c58b0b2a443a96cd37711f223349bb92d911ee49e47e888fd06ba23e433397ad2efa442a7e8d37711f24b6447b88ff0b8a51847e887ef11663e4ca3a5279a6ee4b6447f886511f223dc33392791fb65d2a96cd37711f2174c96c93772fa2517c47e86a126ee23e488f866b09de4b64bd688cd20e61d148da924921b64c6447f8ec50fde4d7cb6786c72de9517e9bb92d928be5f461ae88f90cd65eb4bbe91b4a8bf33849bb88f911fa23fc7e8945f11f60aec88f97d10cd613bca9d88f325b22a1cbd688cd236a226491787ef284e4a849248a771f26479c74c97511e665b5c1b4836b257e43f43ea8fe31fd6212c75f946b20b63b3c34b952f1f795b5e62e88fb1ffa31b49bb8b8711f25d3c586949f23ca2becbad96d72dfe50f48f09543235a2d7447e903f0576107c9d08ccf11e656547038b4518225d7c79796772cf24c549be8c7123f25284b1a91f321523cc48778cf326c65b1c7fa8c8f2426362ca288ef4a8bf4ddc47c88fd119a517c47f52d9a6ee23e496c9792ab7f23e427794272b7e3b22bc9d79311f64ad49f894c2a56b5e4c47d937711f21b1c277866b2a7623cc466942725424ad48225793a6ee23e496c937711f2174c47e97d126ee23e4ba7849125c21f7436384ef0cd65e4c8df88ff2bda5c444328f67251e394c72f929b225a38dc7178ddf1dcd5e4e47d937711f25f4433584ef2a7623ccbc988fd20ca233447c866b09de54ec47988fd223e4b8476395ff09221f74363910d24924facb2d841f09221f7421992e726324a64b968f9f078e3adc7d395e12bd20bdc6f783252b894fae9f58faf2f3a38dcbcc8e6f1ce6598c7e5912d1e063d7a832c8f9223e19ac27795ff2c9a4b843ee86c729ce132c3bc877d0ef6598c7e585d311321c6c8328f5f244e14ac83f86511cd63c0c8ed5227a44e5e62be8d7d126ee4b6447c57d1a6ee23e4466937711f25f442b5856d1f2623ec74b86c726ee4fac47c57d1a6ee23e4be885d323695f469bb866b11f15e7636387c52f3947be8fe92052c6a47bc798cf312fa23f12799d37711f25d3c5868afb150e5d6c8f288f3170e3ccaa84c56d2a113cce5ae8f32a4f323e493c97dea6ef4ddc21d944528a623ec76a813127d25674b0088fd114a1a84994559d9daa51149bb945311f623fcace843b0b9622cc7f387452a094fa676a8131288a4ddca2988fb11fe567421d85cb11663f9c3a2889b27d22224b5b9601119a23f47ac97c526913b564798ed52c7623ca76ad59d11fe3b5447e944526ee514c47d85430876024c2e588b31e32226c97e9325099259249a3563ba88a4ddca2988fb11fe567421d963b0e8a37849cb96b720e63ba29cbd59d2c7623fc6f0944526ee514c47d889b04da10ec3a288b30b9619cc2a19397111223f48df90152b3a58ec47f8de1288a4ddca2988fb08761d1404992a306723ba280ad0151f561f1c242848b1d525ae47b05445ab3a23fcb1d94452ff204c49bb843b012607c4ac897a510ca124430895512e12150c2cf90551d6e22cc91794f7079a383431995cf232a3e1ca0b57a5ab3a5e9447f5709a7e218fcb844e0d9c1a38142488e5320aa18ccbb557f9ab3a23ccb1d944511fd539e363885f0e3a539aaced37708765674bfc8131285e09b4b0088fd2736588c47d88a50d424ca483988fb11fa5f2c3a28f58ac47514c9bb539bab3a50bcb5b9376a85f23dcace97f926ee10ec098942f25ce4e6aa17c8ff285e567447b97f92c46062c0f893770876024c09881eb217223f43f788990922219427787dd208e3c3436394e4aff350bc8a488f2ab3b56743a2942f1136174c46697f8ab3b4ddcace945311f55676ace88fb25b250baaced42f0ba623dc9bb843b012658ec19b959d27920adc83b87e5069e0d1c335849111fe21947be8f9f1f4e1abc35495632d1a4a542af86410ada4a6c7ba941b1c6e5cac8cd923711fa45f47b58eb72e9156769bb942f11ee58ec83b959d11fd50be9bb8093087623dca17900103e623fc979934d25ce4bac479945311f655dc80381ef2a8223ec7f4948f27c20f841ee95770e8a226c1a692e72a420a4cbe093c52b1a12ec77b91731cb63b1cb8095cd2fda0bd499991c4af835484be0534da6ee024c21d90012a824bac479934d0d8e58ec4328ec31fd24ddc21d809320ee4f24a09932b2662497c76286650e3a1c6438d90650bb258f475490c326414d3647d87c70e8a226c363886527c2497c3ee934d225550be9bb88f711fe10ec04992eb11e650bca2988fb11361d14abb942b2c9150beb1d942f26ee23dc21d809325d623cc47f8fb111f65484432908f24ed50ae0a28ead097650ac87c92229f631b1cb1d886526ee10ec04993c90fca423cb889277a4ee5cb2979d37725e623dc21d809325d623cc47f8fe927c23ec4a2988fa9f633ec4bf752f3a5e623fa951c26d25454dde9bb92d104be49bc47f85d3119a35f4ab48dbf20e64b0a6dfd26f229223ca6bed37725a249bc6be88fb0682452447981f1006a0f540988dbf227d4b46937963b11fe2334968559d89de5672937d37724de366cb5f915f1dc6457c9379093241223fa771c8ff1dc60aec21a825f06820f2c1ae94ff076e4ab4a1590430116018479f82f12f193b8e47e889911e623dc77190112b2d482647e889922be062c6cd88f326ee49bc77184352d7e) (ReplayFast.packedGroup 5 0x399a8f2cb8723ca2c34a4f97912dfe5b2457d975b14ee57c4b9585eb16e657bcaa191cf1d8a49244498ef911f60cdc62e942718da362c15b8ffd26da46b4a2890c928a24794586949f2f225bfcb648afb2eb657bcaa18c6d1ffa46b488884c928f62d7479797c92eae4c548fc91fd240a3cc48e891f32c6a4df4b3c96d11822482c01a963715354326864902d1ec23c949e696f516ba3cbcb78967d2f92482cbab96d1262a47baaffd5ff237e4b6446684ef25ce539c363951b2dea1f2447a8fa30ba64924bee95dcabff5d3c949866b09de57fc3ee90772a121244b2692d9119a4b9c9708ec7290623c447a8fa30ba65ac4adf8f9f2a365d2492288fb1f4e1f2c75b90551cbe4a6447a85d32cde38bcb4c529991fa0f3494c832f06464aa4b0690c92f4639c4863560d89961324b0688f6a0ef219447f517b8bc645ea96cc8f125b223d2949c8f5252610ec83b88cd0ba656fa949c35129064a4c478808725ce0cc43e5951aa52723d49499077119a0ca49739523290646f447e83cd237e43ac1db51bda52641dc47a88cd25ce548c8df88f10f8e226c7d18329063a021ca4186a1237a3e0ca4e82b721d657c491083b72a8260147f9529391e24b6447a507791e2520c47d833720ee10cc1619292a0ef23ec15b92e720ee17744669279297e23f444592372eea199c47888fb066e520c94992a52fc210ecb9c8ea711ea487c915573991e2021cb9c95412be941de46692e711ee23d42e990772e5623fa973d2e71f463dca973c5d311e94b8697092e71f4623d42e99097119a3a0cb9588fe9d07174c7b95097a12e41dc44d88f4a0ef23c446688fb20ee3a0c8c9954109de44128c9c8f111f641dc8c988f5010e0d449e4833729063dac8e08029278203248a84f6b91f648dc47e88f1066e021cafa8f6b0202413c46697f500c24a5c87c91491b8d5fd647e923711e223ec19b80872bea3dac080842b085e0adc9b683cd2fea503ca189153229e3f5c182944302ea45ac47f83b321f20eb489c8ead2d5e51a47f4902d0e421e8caab5193913223d284bd09711fd4b9e47892d911e9520e13694830da623c446692e711ee199c2ee92792326433447a853d24f24ddc96c908928c23e4c44585eb2be2446c88787ad0b1a1c3aa41c26d2e9e520c47f87dd0da63df4b889763278d520e26493c6ae9f5d3c47a4f73919a19ac7b994829f4723d49bb88f09d8b218c7624dc791e623f41e681012272371c7d1522ba8c249e491588f311fa04048df83cd11fe3e8c3fe87ff1b8e531c76c9138a45748ac3ad94beae9f5d3c47851efa3f24df48f75279916623faaf7cafb2bde23caba7d3772e9e)) (q (ReplayFast.packedGroup 2 0x1b1c47c85d31f4657fc8225207a6ee23e446685d3240d3e8e9bb88f911e63e8c46694689f474ddc27788f8a8d351a49bbd37711e157feaff8fa311f157feaff92d9119a5d3c949866b09de2a1c97392e111e223d45a28fa30ba6509c8a495f10caa45ec92292a111fe3384afc919b11fa33441e691e50996) (ReplayFast.packedGroup 0 0x47a9377240e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000000080009000000000000840008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000000080009000000000000840008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000000080009000000000000840008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 102, 107, 156, 159, 175, 205, 207, 219, 234, 243] 0x804000800a000000080009000000000000840008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
