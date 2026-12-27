import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21642a849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820c416829) (leaf 0x6a054)) (.fork (leaf 0x13a2444688b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e639c718a3)) (.fork (leaf 0xda1ac3282d) (leaf 0x125643274))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbcd722e2)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe619c31823) (leaf 0x133836))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb215c2a853)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c4778d1)) (.fork (leaf 0xea1942a835) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12589a)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1c234467891)) (.fork (leaf 0xba1542681d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1aa2744a815) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1e23a473869)) (.fork (leaf 0xee1cc31833) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcbd9031e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xd219c32829) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x128820)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x11018f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea39462865)) (.fork (leaf 0x10116f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc4581300)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c6985b)) (.fork (leaf 0xde1a433847) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x106a0b) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdfdb836e)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635469893)) (.fork (leaf 0x1021842c821) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x1722844c889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21d439865) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x123816)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2023846f8a1)) (.fork (leaf 0x1d61bc35863) (leaf 0x1388c0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11a804)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14624c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xeadce252)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1b617c2d853) (leaf 0x12d82a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x11620c05803)) (.fork (leaf 0x19e2444788b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc0d7a2f2)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a859)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc33863)) (.fork (leaf 0x1ba2844e895) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc39857) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdd5b324a)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae354698c3)) (.fork (leaf 0xc217c2b81f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xea1941a825)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x122814)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d21a432849) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3ac738e3)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1742d84d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xea1541a815)) (.fork (leaf 0x16626c49883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc7d8830e)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ce1bc33847) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1ec3985b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e636c69893)) (.fork (leaf 0xd619431843) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62744d893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ea1d439865) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x124818)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb7d68236)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7)) (.fork (leaf 0x1922a444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee5d53a8)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a232462889)) (.fork (leaf 0x1b61742d853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1da39471865)) (.fork (leaf 0xfa1b43284d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11d88a)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda19431825) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x20238440861)) (.fork (leaf 0x1b62ec4d893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xf21dc39857) (leaf 0x14167b284))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdc5b124a)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c48851)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcdd94242)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d21c434865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe65c5388)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de37c678c7)) (.fork (leaf 0xc21742d84d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a224447889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c437851) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc658523e)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde19c31847) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14227c4e89b)) (.fork (leaf 0x1be2844f897) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e434839) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe0dba372)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635c69853)) (.fork (leaf 0xe619c32863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17627c4e89b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x10e1ed)) (.fork (leaf 0xfa1d439855) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd55a3246)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb5d64234)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15224444809) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xecdd2254)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1b616c2984b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x12222408809)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xde1ac3382f) (leaf 0x13c848))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc2d7e23c)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023e440879)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdedb624c)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1422644b889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd1d9c244)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb1d5c2b6)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1298a2)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xc21742a84d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xee15c1b817)) (.fork (leaf 0x1aa2744a893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61d439863) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc9d8c240)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe3dc024e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba35462895)) (.fork (leaf 0xe61ac33863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1942a845)) (.fork (leaf 0x1b62744d81b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf21d42a835) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12363f272))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb9d6c236)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x5602c)) (.fork (leaf 0x15623c45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf05d9256)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c63847)) (.fork (leaf 0x105159) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2744688b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e63ac718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xbdd742e6)) (leaf 0x1ce2dc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c4b857)) (.fork (leaf 0xe61ac31823) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee1cc2b853)) (.fork (leaf 0x17627c4d81b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ea1d432835) (leaf 0x1428d4))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdbdb024a)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e234467891)) (.fork (leaf 0xfa1742a81d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e2644b893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61dc39833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x121892)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21a432849) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe5dc4250)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2340e80d)) (.fork (leaf 0x14224447889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021c43786d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11f80e)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4d897) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e43b869) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe05b9370)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13e2744d893) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd45a1246)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb4d62234)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023f4768dd)) (.fork (leaf 0x18628c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12a824)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x14620c11803)) (.fork (leaf 0x19e27c4788b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239462865)) (.fork (leaf 0xe21bc3582f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11e80c)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a859)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1d239434865)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12681c)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae35469893)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xde19c17827)) (.fork (leaf 0x16e27c4b817) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd0d9a244)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb0d5a2b2)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe7dc838e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1742d81d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbe15c0f817)) (.fork (leaf 0x13a2644a893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61d439853) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x120810)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea35469895)) (.fork (leaf 0xe619431843) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba15426845)) (.fork (leaf 0x1b62744d88b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3ac738cf)) (.fork (leaf 0xf21d432855) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd7da8248)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb8d6a236)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x4e01c)) (.fork (leaf 0x13623445883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12b826)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e18d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xda1942682d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbfd782ee)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c64859)) (.fork (leaf 0x1ca19431825) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xda1ac32863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf21dc33857) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdcdb224a)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1101d1)) (.fork (leaf 0xc217c2d857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xda19416825)) (.fork (leaf 0x16e27c4b893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61ec39853) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xced96242)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21a432829) (leaf 0x11862926c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac728e3)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x102a03) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de37c6788f)) (.fork (leaf 0xba16c2a84d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0xba1540e815)) (.fork (leaf 0x1a224446889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021c434851) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc758723e)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1bc33847) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1be2844f88f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x12789e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c69893)) (.fork (leaf 0xce19431823) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf61cc1d833)) (.fork (leaf 0x13e2744d81b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23bc758e7)) (.fork (leaf 0xea1cc32855) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd5da4346)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61ec35863) (leaf 0x139842))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb6d66234)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5)) (.fork (leaf 0x15226444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xeddd4254)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1b616c2981b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x15222414809)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da39462865)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc357f2fc)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c698cb)) (.fork (leaf 0xde1a433863) (leaf 0x110619268))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee19c2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdf5b736c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635469853)) (.fork (leaf 0x1021842e821) (leaf 0x131832))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422644a889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x140850))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd259d338)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb2d5e2ba)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x10ea1b)) (.fork (leaf 0x14622c41803) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe9dcc252)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e2344678c9)) (.fork (leaf 0xc21742681d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2744c895) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61dc39853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcad8e240)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21a433865) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1141f5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xe45c124e)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd619c31823) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba16c2684b)) (.fork (leaf 0x1b627c4d893) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c6786f)) (.fork (leaf 0xfa1d432835) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1b435865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbbd702de)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x5b036)) (.fork (leaf 0x15626c45883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf15db256)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x12c828))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x79072)) (.fork (leaf 0x15a2444688b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e639c71863)) (.fork (leaf 0xfa1b43584d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbd5732e4)) (leaf 0x1ce2dc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe61ac31843) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbe16c2b853)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ea1d432855) (leaf 0x142854))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c234467851)) (.fork (leaf 0x1ba1742a84d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61dc39863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121812)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1151dd)) (.fork (leaf 0x1d21a433865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14585a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1288a0)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be3446788f)) (.fork (leaf 0x1b616c2581b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xba1340e80d)) (.fork (leaf 0x12223c46889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea39452865)) (.fork (leaf 0x10616f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc4d82302)) (leaf 0x1da2f4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e43b875) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe05b924c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c698c3)) (.fork (leaf 0x10218428821) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x720dc1a833)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x123896)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023846e8d1)) (.fork (leaf 0xf61bc3584b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb4561234)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023f47a8dd)) (.fork (leaf 0x18624c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xeb5cf252)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1b617c2d84b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x760d419813) (leaf 0x12620c09803)) (.fork (leaf 0x19e27c4888f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3a472865)) (.fork (leaf 0x1da1b42682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc157b2f4)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xf61cc35863)) (.fork (leaf 0x1ba2744a81d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1cc33857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdd5b3364)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe17c2d857) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x122894)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d21a432829) (leaf 0x1378be))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe7dc8250)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xba16c2681d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xc8589310)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ce1bc33827) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e27c4b88f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235469895)) (.fork (leaf 0xd619431823) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x20230440841)) (.fork (leaf 0x1762744d88b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xea1cc2a835) (leaf 0x141852))) (.fork (.fork (leaf 0xc214426849) (leaf 0x124898)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb8569236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x87)) (.fork (leaf 0x11e23445883) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeedd63aa)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d232462889)) (.fork (leaf 0x1b61742d84b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x640a813024043084)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ca38c52865)) (.fork (leaf 0xfa1b43282d) (leaf 0x13b846))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbf57723a)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xca18c22825) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd219c32863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf21dc39837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdc5b1360)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x10c15d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7a0d416825)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61cc29833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xce595242)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239c728e3)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be33c6388f)) (.fork (leaf 0xc21742d81d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0d40e815)) (.fork (leaf 0x14224446889) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c437831) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xce18c23827) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17e2844f88f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e42c839) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0xce19431843) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1161ed)) (.fork (leaf 0xfa1d439835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd5da4246)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61ac3184b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb6565234)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19224444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xed5d3254)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 17 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc357f23c)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023f44087d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x144681286))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdf5b724c)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635469893)) (.fork (leaf 0x1021842e851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722644b889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xda13425845) (leaf 0xd1d9c336)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb255d2b8)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x12622c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe95cb252)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xc21742a81d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc39863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xca58d240)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21a433865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c678c7)) (.fork (leaf 0x1be27c4781f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea35462895)) (.fork (leaf 0xd619c31843) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xee19c2b847)) (.fork (leaf 0x17627c4d893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfa1d432855) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd95ab248)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21b43584d) (leaf 0x13a844))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xba56d236)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x5702e)) (.fork (leaf 0x19623c45883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf0dda256)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232463889)) (.fork (leaf 0x1b617c2e85b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744680d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21b43284d) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x11d80a)) (leaf 0x1ce2dc53827)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda19431845) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b627c4d81b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023c4688b1)) (.fork (leaf 0xf21dc39867) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdbdb035e)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e234467851)) (.fork (leaf 0xfa1742681d) (leaf 0x130830))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1422741081d)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc31853) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcd593242)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21a432829) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6b8d3)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe65c5250)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda1341680d)) (.fork (leaf 0x16224447889) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de39c53867)) (.fork (leaf 0x1021c437869) (leaf 0x13d84a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x11f88e)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ce1a433827) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4b88f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021e434859) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe0dba24c)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b635c69893)) (.fork (leaf 0xd619c32863) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1cc1a833)) (.fork (leaf 0x13e2744d88b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfa1d439865) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd4da2246)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb5563234)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1b617c2d81b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x18620c21803)) (.fork (leaf 0x19e27c4780f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11e88c)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b23544c859)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x134838))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c440871)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12689c)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x620bc1682b)) (.fork (leaf 0x13225c4a889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd159b244)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x102169) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb155b2b4)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1021fc3783f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x129822)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ba1742d81d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2744a893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x120890)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce19c23827) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe619431823) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de3ac7386f)) (.fork (leaf 0xf21d432835) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd85a9248)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb956b236)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x4f01e)) (.fork (leaf 0x13623c45883) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12b8a6)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b61742d81b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f18d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1da3a472865)) (.fork (leaf 0x1da1b43284d) (leaf 0x128649276))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc05792f0)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1422744d895) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdcdb2362)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xc217c2d81f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x15a29416825)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xcf597242)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1d21e434865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc728e3)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021f42e83d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 4 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x13a2540e815)) (.fork (leaf 0x1a228448889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c434831) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da394568a5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c698c3)) (.fork (leaf 0xe61ac32863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1722d41c835)) (.fork (leaf 0x1762744d893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xea1cc32835) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd65a5348)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11b806)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x85)) (.fork (leaf 0x19226444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xee5d5254)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c6584b)) (.fork (leaf 0xf616c2581b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x19222424809)) (.fork (leaf 0x10d18f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da39452865)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc3d802fe)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xee1bc34867) (leaf 0x110619430))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdfdb824c)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021842c851) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722644a889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xd2d9e33a)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x116a2b)) (.fork (leaf 0xde1ac3184b) (leaf 0x138840))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb355f2bc)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x110a1f)) (.fork (leaf 0x18622c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xea5cd252)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1742a84d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61ec3b873) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcb58f240)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xd219c32849) (leaf 0x115623444))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be36c678cb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xe45c1380)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe619c31843) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xda1ac2684b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x114a27)) (.fork (leaf 0xfa1d42a835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12581a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e639c718c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbc5712e0)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x6704e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf1ddc256)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40745ed5085a0862f4a841d02b16f542068158b78a0ff40ac5bb507da0562dd283dd03716b140c68188b48a0f340c45a35033a0662cea813d033167140f6595903d204e2c7283bd03d163141d64f787eaa0e727cc30e507193e6186a837c9ef0c1541b64f78608a0d727b401f5069914e2afc4555067939641964018928a0c72194830c8cb1149417e34187aaa0bb0e6c7fc505ba00618ec42d8632a0b304544fb50579a16343482ac80513fd414e676900719dd41460ec89faa09f27c481681789dcb27dc0888ee5022d41364ba89fea09724144838ffa9ddf0d9c777836ea09327e43978a9f0e59411e4ba8932a08b2d445a98f9d8c82021c50050238caa02744fe501d97ae40145ec501f97ea2fdc816c9fb02ee1c1c4fe502997ca293c5f350259822304c810c1af13f540be601900d180941065e18bc1172a291c5cb503b9756042c5d65043a0862ef45d58bad206a410c81c902b177a40ec5b58b7b171a410c8159037177a40ec5df8ba3174a2e545cb8b8916f241045b4503596fe290c5c0503b975a2eac5b08a3716c5410e821903b20562df481c8b6f206a2d7c8188b4f205e40848129029205a407c80e8ec31d822b7a80ed01d15d9407e80f8afaa05b40b45825029a0522c4a812d025164540868108b32a05f40bc5a0503ba05640e481b903120662e445c98b7f17022dec5b58b6d16c22d8c5ad8b49167640ec813902316362c7458b8b0b1f3a2c2281dcb2b164a2c9c086903aa08740ac81c9037174e2ea45ca8b97207e2e345bd8b6d20832d645a88a2f16a540fe5cb8b9516fe28fc5c0503da07a2c1c8008b08a07b408c585503b8d6227da815cb7120162dca81cd037206a2d7281bd037207240ac8139023165a2cbc5938b1b163a2c5c5858f9b161140e68198b3ca06f40c45a55035a06a40cc8178b3ea06b40c45a65033966a402459b50319686400c5a2502fa04240ac5985021a04a40845905025a05240945885029a05a40a4581502da05a40bc7608ebf15b940be80e8aeaa05b407c57c502ba042409c58f5021a04a40845875025a05240945805029a05240ac75f8ebd15b540ae80e8ae8a053407c57b5027a042408c5865021a04a408457f5025a04a409c75e8ebb15b1409e80e8ae6a04b407c57a5023a0422bf481190251d723adc56a5025a03a2b8a811d01f15e1408681090231d763ae456b5023a03a2b92810caf3203f27c4577501d93da2b8280dc009153a002a80cc0091536002a80bc0091532002a80ac009152e002a809c0091512002a808c00914e6002a807c005143e001a806c005143a001a805c0051436001a804c0051432001a803c001142e000a802c001142a000a801c0011426000a800c0011422000a7ffc9f313de282a7fec9f113da28227fdc9ef13e6281a7fcc9ed13e228127fbc9e900153fd64f2800a9fe7278c0054ff193c2002a7f7c9d900153fb64c3800a9fd726140054fe99306002a7f3c98100153f96471800a9fc723840054fe1901a001a7efc80b000d3f7640480069fb7201c0034fd98fbe000a7ebc7dd00053f563ed80029fa71f640014fd18faa002a7e7c70d000d3f3638580069f971c240034fc98dd6000a7e3c6e900053f1637380029f871b940014fc18cc2001a7dfc65f000d3ef632e80069f77196c0034fb98cb2001a7dbc657000d3ed631880029f6718bc0034fb18c5a001a7d7c62b000d3eb631480069f57189c0034fa98c4a001a7d3c623000d3e962fe80029f4717ec0014fa18bf2000a7cfc5f700053e762fa80029f3717cc0014f99800e17c40024f97800e17bc0024f95800e17b40024f93800e17ac0024f91800e17a40024f8f800e179c0024f8d800617940004f8b8006178c0004f89800617840004f878006177c0004f85800617740004f838006176c0004f818bae00227bfc5d500113df62e980089ef7173c0044f798b5600227bbc5a900113dd62d380089ee716940044f718b4600227b7c52f00113db629680089ed714ac0044f698a5200227b3c52700113d9629280089ec7118c0044f6188c200227afc45f00113d7622e80089eb7116c0044f59868e00127abc34500093d561a180049ea70d040024f51867e00127a7c33d00093d3619d80049e970ce40024f49866e00127a3c33500093d1618980009e870c440004f41861e000279fc30d00013cf618580009e770c240004f39860e002279bc30500113cd618180089e67063c0024f31831a0012797c18b00093cb60c480049e57061c0024f29830a0012793c18300093c960c080049e4705fc0024f2182fa001278fc14b00013c760a480009e37051c0004f19828a000278bc14300013c5605880049e2702bc0024f11815a0012787c0ab00093c3605480049e17029c0024f09814a0012783c0a300093c1605080049e07027c0024f0180da000277fc06b00013bf603480009df7019c0004ef980ca000277bc06300013bd602f80049de701740024ef180b60012777c05900093bb602b80049dd701540024ee980a60012773c05100093b9602780049dc701340024ee1804e000276fc02500013b760028023000d3b6e0028021000d3b66002801f000d3b5e002801d000d3b56002801b000d3b4e0028019000d3b46000801700053b3e000801500053b36000801300053b2e000801100053b26000800f00053b1e000800d0005) (ReplayFast.packedGroup 6 0x27fc92c89f7164a185c5935259964a474c593525799be404467052559a32403c68d52539a4e207c6945251a4a227dc6f384591bc949466f291591bcd493e72c850f1cb544de89b8e850ae23a0a89bd137140541ee75290191d4d4936756901b1d5d420e8408b8f210648ec81c8b6aa1034204926904520f5493691d8b68a08b2d4482289f501062d4a925c07f00f6280445c89f4a493099c4fe5247a21e3fec40788a4a48b119c881524393f607ac02390e8a483325c1498c98a47f280c895923da21e264291dcb6120462d8a91ccbc117861b7c36c8ffea46f01e4037523594020e1418c83b8a467181434c5231940626644cd886f225548be4fd81d91e460772916cfff2457402c7fe5229940621648f55227902a447a910d00706964882912c845141d488e4ff882f1072184c90b8fff107a283a90bc83b242d488618d8314a43f255c5608950a43b18f43b5521b928a24ca90cce39099238ea90bc8411ffd48564b18954a427199c30285fea423218431c8632a41f19943338ffa9f8327f44fb86470d823f043be520d90fa2802905c38106ee3ff2904c5131ddd481e4fe91c301223ff2902cdad1b5e45ec44a8a00a407280c4c88ac5133141761cb905ca40309c44fe51ff9e063c1c12d51fd9e2a3c3c12d51fb8ab2280a8fcca03139623dc4c84f4b87b23d2c1ef51f792ea27fa8fac8ef11e23fea8f9c72b13f147c64fb86c31f7247be3668ffea3b309d413b827b1ffa0dcc8ec8a0ca3db082c1068ff8a3d30dbc777849909223d5c8f451eb9356239c4cd51e99e5a3ff28f3cf491ff9479634f89f4a3c728c412f51e193f206648efc9f902b6079c0e151dd84ee056c13051dba18a3ff401a8102a3b313ec1ba836ea3af083403751d59022205c7fd51d3809627ea8e8c50108e212428e7c4bf09823ff28e6c0bf01863fe28e5c48509063fe27dcc9f70d863ee435f51c990fe28028e3c56d08de157a8e2c27704dd470e133826d1e4a470613c8ffca37f020407c51bd8db61b7450751bb927a24e449b893b1ffe1b5436b8a0ea37338e449f8e3aa36f224c44b8ffea36b23f44a751b384b628ac12f51b182ba445a8d7c2f3032a43b28d6c9f7012a033408b5143870e450a8d5c8c5119e283a89ac597226946a643886891149469e37086e3141d469639b873b141d443e438910ea3473a2c2cf8e8ca34319c443888a6a26f3a0c7429137136228028cfc88f111a3ffa8cec5810761466e47d88f91ff546666268c62a32f325c13e8c98a32b1b3c3689154a327234445851878e0a461a8c8caa10d91463e08c89f6a31b18d4889518b899e28328c4c9fb224229548745187939a43748c2c92d157624c28c1c6f50dd9460673690151cdd45fe53482b4a24b0bb4892517d88de15728bdcdad07da36ba8bcce391c7625144a38ffea2ef27dc17d811aa2eb046c4fb5173870e155a8b8c3870ab145be33589f6a2db27dc5198114a047026c81189f6a2d736046ca51699be6404c6fa515d9d1e45728b3c56f0aad45964fb82f30229458e3c089fca2c311bc2aa515f8ffe3f544975133a2663a628aed1331d2d44ee89d8a00a2b724e449b8a0ea2b323744ff51578cd61a6a8aac9c7137e283a8a9c56d0ab945462ae8a670aa5453e15b8a650565453647b914b939a1c0c4945149938e1f3c4f551478e2e255a8a2c6650c65450e2b68556a28315cc1078558a27f15cc2ac513d8cee22aa89dc3b514f20eda89cce39098638ea89bce830b063a1289ac20f0abd44ce74990171d2944b689689f6a2631d743ad8ffaa25f43744c8512390da448a896c6bf15521b02895c7590eae3fea88dd11b13e944a638b8956a24f23dc49489cd013227f2892c2210565448e4358ffaa243078c4fd511f8cd62344454511d842a0ad288dc69915521a5a88cc7c321dd445e24a8a79092d445686e9066a22721c43ac86710c65444643288cb115d443e4378ffaa21b172450188f712ad442e3aa8a02a213405c2d6510785e60af2882c5571405440e24884991e5a12fc7fe510193f605d428c9050a1930d4c86450ff93fa273c3bb50fda00a1d3437986eca1f7280c3a690f9935e264a87bc9fd02d609c287ac7051ff543ce1648215057143c680286f30e261bb2877c209057943b615e8a6d056d43ae1f583e71ff943a60ee89faa1cf406c4bd89c713d5439650189a3137e437a871c833157620da870c9af13660ec286fc9991405437647f89011ff5436e501874d156a3fec47f899aa1b327fc40c8975105d435e4e58a02a1ab11a42af50d38d3a27d2866c8892199434645b88b3141d433e1d183a51ff143364458ffea1971a844fa50c9869a3fe2863c6430c7e27d408090c5823a047c7fe50c393fa165c860c09704cd42fe537876aa17b42d42af50bb8b2e154a85cc85110aa3fea85bc553216b0e841cf8ff8a16720d44ff50b193fa026413385430b3e240c4c850af87220e347fc50ad93ea110404280f8a1570e541c98ff8a0c3213c83050a9a00627dc03780731ffa3ba4779811aa14f3ad47625053a0a633e2852d05319ed428e8298cf4a143414c679509fa0a633c2817d02f181d42768178c0ca13740bc6055099a05e302284bd02f180d407e80f8c00a12b407c5ff5093a03e2ff2848d01f17f5423e80f8bf8a03b40745f1508da03a2f82845d01d17bd422680e8bdca10f)) (q (ReplayFast.packedGroup 6 0x426c8458bed212542668128c18a47748ec84c909121122faa91dd025182d41f683e923b208a41e4813907724b14e1e303803b13e94e1647a86f70e9a4bb2912cdd71baa48946ea84431bad489645d8a00a2b3456422c89f6a4471e144ff87890f161e1c91187f91ffe184c41992172449479e803836f1dde479c18a53839dd6047c779812d13ea0da445d869ca42740f48ea8ffb0c2a484a8e1d1c313f942de5018593216d475e801809323ad4e0680281a902de05329bfc2c702c2097a942cdad1b5e4814942521b8ff2486a9bed007101e1ffc3f0537b8ede1db44945379a00601d40375279935a26cc4d7927909314dde802846d02ae05328eed003016a024c0375269935a49a2908d0032421478e13b815b23c647728beca030ada45f28a1ca03070e15b48a18a6d0ab94dd68a18a02a6e740049095183a00a460a9b8d003012e01ba8ddd00323ad46c626091b0a3d747ac50151c593fa05ac8e251bd926e24e48de91baa6df400c03b838900dd4db680281a702e2053280dd01b13d54dae8019144a2331ed488c5113a006444a8a4d01b229144362e5910ca08f0cc4199904713fd4da61a7835520c627fa9b3c2c921dd4d961ef8a7b07c148de0649003012a0e241099236a6c71a243a3905aa6c30f8c51a83dca6bf27d434d8aa521954d764538aad115d4d6e15a8a5b05713d3e7a78f5709294d6680684c102da079c0ae8190a6af27e40df8a4b03814d56501855b150e155a9a9ca030aba29b42ab516da2da463a9a8d00b01654d3e2ad8a02a69b154c501534b8aba280a9a4c77f13f94d1e3bd89fca68b1df44fe53438ef227f29a0d0110fad4cfe39889f8a67b0ec4500533ba00e1f8299cd01713b54cde41789fea03340642e8533581fa27d2999c69913e94cc634b89f4a65f1a6c4fa532da016198a995c88314014ca64408a00a1cf233c8735327a00e0c52871d0e313fd4c9641c89fea64720dc4ff5321906227fa98fd00502994c761d78a00a6370ecc5005319876a280298bc3b91401404e8098464a62b0edc5005313a01a1c3a988d00300dd4c3e07b89f4a61b04044fa530b81f227d2984c0fb13e94c1e07f89f4a60b4004014530383be27ea980d00f06914bfe8068190a5fb405429852fb83b627ea97cc1c513f14bde0df89f8a5eb402403052f3837627e2978c1c113f14bbe0e189f8a5db401437652eb84d627f2974c26d13f94b9e13489fca5cb09bc4fe52e38e5227e2970d01913cd4b7e4ca8a02a5bb266450152dba03627aa96cc99114054b5e4cd8a02a5ab265c50152d39326280a968c11313ed4b3e08889f6a59b155450152cb8d8a27da964d0030c654b1636489f6a58f1afc4fb525d8d8e27da81ac6c313ed4a9680d85d8a117422c9528bcb179a2f0c5e09041206a4a945e5904117822f0c5e686d313ee2eb45d88b9b24ba2dfc06a8b80a06b27d409289f717562ec45cd925d20632dfc3438b80a54b4a948188bad175640d48188bab258e4a94962925d173a2e0c83e923b208a41e4813925920ee2c545128b16a58f40c45d592a513ea2e5c5cd92c524b940d65ca8b9b206a4972962cb7f017a2e02961c20925830bbc15f52bf837a27e295ec8b90cee41a295dca03139a1d5490152b981a2032c7fc52b793ea1ecc31f90d2a56b27ec0b581e722414ace4fb82fb00920442958c38321d60eea957c4731ff14ab680d85c10bb14aae08b89f6a5533bcc7fe5259a4b22ca2818d031176944de89b8e88a54f44dc74352a5a0622eda822d04516a948ee91d8b64a54725b44ab52a1806e3bd41b451d984f209dc7fe832123b20dba94fc9fd01320bec924529d93fe25bc4ac8feb21654a6e12e8a5104c14a6673189771cc94a5e0af8f3304bd4a568018391246d4a4e64b878d19314a4664b878f19314a3e81d84590d7a044a946cee51ff94a2e1b38f4f06d14a26669903b19a14a1e6528ca7192e32646458a7119054a164488a0ea5071ddc4fe528193ea03e451d80f6a4ff25f44ff527d86de288c1b5527b864a0ec293cc325140149de4fe859d012249228e9d1d30c2e27da93ac963243d49ce50090eb24e328041c1842d077149be06985c9057d49b60f089faa4d726a44d18a0ea4d326bc4d98a01064a1242933c3250b021242932c9f50202288c07e5263864a15b4248526193fa09d4137525f83460b1c15d50ff93fa194c87f503d8e261c647fd508593ba183281dc2f105f227f43e989f6a07f08ac1148ff8a057194c35f5151a2a2280a81cc1a3056940de38d871d1ff5410e23784ff0921420680085fea10727f438187870ef5407642d88571ff5407e4fb9059146a046a817c3e907ca2832814c8a91586229292dd25b205240bc80f908d17e640748419081208640dc81c902b17a62f045ea8b7f207e40ec5c08b7f17862f045a88b5301b61a3c4fa503b96b22db481d8b8116fe2f0c5e08b6116c6041435289f6a0772dec5b48b79171e2e8c81d8bb8a10342045c4908520822e7a841d0852082420c5d18bbb20862f52814d0251839496e6188c2f24b6307c8148c20a4b742345f79095213a40ce8128c1aa11b423481990311776496c8418ba4a0672f448188bb517562eb45e78bc314922f02818d25b17422e7c81f925da0fe2e1292dd07f21022e2a83fd07f24b64974818903324b240f292ed04516ad496e91d8b66a4b3) (q (ReplayFast.packedGroup 6 0x15b4a26548f93f24bdc52692f8a91b280419183e7262d522e4fc928b28324bda8a0ca030b2e4502a44c9fd04ee05aca275487833e3fe2a42d02301324b1aa41c7e50fe64ceaa40c4550176109aa3fc2ed057d51f638a87111ff551ee236846b1ff151e601691bea8ef3fe48f69472a8eb05540b8931ea85b27d4060942ca3770e6c06091baa8e705540c9931ea8e30da453b836ca8df27f413c809125d551b680690eaa8274ae4a0951838e22460aa35c8e911d63feaa34c7b128cf1c5c3d554658c8e1e248b1d16315624d12a23c8e9288d518e063940aa8c3165c2cf92d8a8bf07c40fb90eaa8bb24ec49e8ffea8b714e4a2654599f3a27d2a2bca01064a124424c8f2d24e551564fc81eb28a700dc9ab545194624c52a27c9fd25ca28e4900544d8b064b4aa25c7172893258c4ad54478fce4df2957c471255d46fe4fa82d9237d51162cb9443939a27f2a20c2e905fa2832a1fc1610a1a0c949338a8b091d4fa6500832712ce41d49f4896aa87b0c64993543b805a03140cb9304a8730cc4993543782ba4bbaa1aca010ae601e499e5141a282280aa19c7ab044250c63e589fca85f089c1128ff8a85b27d416c8075261550ae0189410a8530c74993542783ce07ac875542586363fe40ab8477044a508e0b7931ea843120423f8ff8a83f27e42868161283b4bcc52b92bea8374be4a0cc1e703d63ff2a0bc08126795056069941388aa109aa08c3250a1a0d9aa07c477281b15b42af540b85da0b340ca82bea377025c03a91baa81327e401b81eb25e149d638b9274a80f27e416c8155257d501650189ab11da4b4aa01c02f03624c12a00c67b25914ffe1ab83591ff14ff647988f51ff54fee3fe933aa7f3207445253f79176110c50053f5917622e44fa850500720da29f9cdbb1b7a45ec6d08d831b194fc64fa930d145a4c229f7c07d26694fb670a8e28a08b381c6ed9044a71736cc6e353939b12368a850cd891b39427e6b18d78a13734e46a652559a72354a92bd25724a94e4664e8cb0a513327465b5397a712321a9cccc71190d4e6e6388c8ca10f421c6315025a04a30fa9cecc25187d4e7e8128c38a743309461c53a3a72a38f49d18e26a72b49449d18e2aa4a349449ca93a11c1149469288e16a72b4e54822939f1bb94e569ca939d1b914e569ca939b1b694e569ca93991b3d4e569ca93971b154e5682b93951af5415e82b92891ac9415e92990571a9d494e92993912136427c6815253a4a634ea9c8d39121424e4c6645391a71e4e44659538fa71a4e3c64f538da7124e346445389a7124e2c6395389a10e4e246325087a11e421c627508fa04a423c61d5025a12e409461353eba00602fc03b821f00dd48b61c0883f10920ddc916514590da18dc801874f0c9e45128c3cf891f0a461a8c6d0030c8a46329f4c8df0fe14f9e46f88c2a7cb25fc3f753e393be18829f0c9df10994f7e4ee8968a26f0c04020507b8b421012927c5a102f541fe2e684d6a11b423483f523ba11a2ec491d924f1791425e846909720f62eca8c0d181226d4ea69d49136a75b46049d653dda7524eb29edce371c914f6671a8e48a7af38dc72353d59c6a391a9e9ce0f1c454f467078e20a79f374481353cd9b5237029e5cdab1b7d4f266d48dbea78f36046cb53c59ab235ba9e1cd591ae14f066ad8d70a77f42246a25053997a414a9deccbf20a54eee64a8ca8a773324c65453b7992a32aa9dacc6b18f9496e92d8c5aa767496c62c507f9762425a846d08d20fe2e1a846cb831739429e74e90a6a1173a6c85350959d3a3a8284ece9b1d414ec69d88c42a0674ec4620525ba762496c6225099a13230a29d8d3b12066427484a908b211a2fc29d8d09918594ebe84c8c2aa14f3a7c85351339d2244ca89bce81226d4eb673f9136a54f39f495353ab9cf64a9a8c0ce5723014ea672a9180a4b3394c92c53a79ca2496283bce4f20ed4e967269076a747384c928d3a11c09409e6f19026a0f3378483c51699bbe45a49288deca2d345a46fd53a1a73e4e846ec92511bd14e868b48df6a73f37149cecdb12737366c9cccd87272f35dc9cacd612513352c82bd2531a6d42266849088a123341c84850939a0a424a92acd012135494e84f925324aa33fc82b8d0ea4ab495468e5253a4a634aa829cccf20a5429666690a4a147332c8515257998e428284fd393213e495c662928919a9495e92b8ce2a72732bc9c8cc9b271f32149c6cc6f271731849c4cc4b210f30dc847d0251845425e5e3923aa04b493c8129097211e2fa45e29086a04b409460a524f975e41ee5c18b98a0fb2c5c83e524d962a41f2853d0a7249a41ec755524da49a3aca853d0a7249e41ec754524fa49a3ac28c0d1811cd6493c7305181a30239d292cd2591cd2493c72f5259a30239ca83bd0771cce493c72e5077a30239c2813d02724a237c2813d1691bfd41e683c92511bdd41e68b48dfca08b41149288deaa08b45a46fc5089a112411482b8d16a08b49546925089a4a634ca848d0912112415c68a5089a4aa348a848d2531a61424e849909120ae344a848d2551a41424e9298d2ea137426c84990571a21424e92a8d1ea137494c6965053a0a6426c9448cdca137495c67550a5a14a426c9448cdaa137495c67450a3a146426c9448cd8a137495c67350a1a142426c9448cd6a137495c6725099a132) (ReplayFast.packedGroup 6 0x5664a77907d27294f3e91293cea08b49349129044a74b4a649d25251a0fa4934912959929de49447175169a44a45a29d7d07d275d495ea779256a4a741f4a77959924a6354a849d4ef21254e3e83e9599271e32da848d4ef21214efea7793bea06741f48195601a0fa4262812d59920fa40929d8d07d27614e5e83e9599272d4e3683e95992719415eacc907d29de415c6bc539fab3241f49cf55ffab3241f49c78cb0a10f41f4acc9086a11f41f4acc908ea12f41f4acc9096a11b41f4acc908ca71341f4acc938919194ed69d993b4a7bb4a649ee5181a53246029d6d2992759496694c9258a74f4a649d353d3a49a4f4a9e8d24d27a141e69129078a04f48946e99026abfb493470555fba49a3832afcc66f0ce63feaafbc2ef26cd57d633e8871114957ce19883d89ddb4afc77692eeabe3069c0d58ff8abdf2804192842d07064cf2af6c17525c957ae15d8a45057957a60d981b51ff1579e4fc850d257e00e401e911aabcb465c65255e392ba258450753359ffe51743fc892ea60f4c1c5109334abc3217c4308ffaabbf14640b89050abbb2734aa1c9ab2a85576e7a88ffca3e727e499f8aaf23e5576697d8a5d2241575e4fc803905b2507aaeaca01070643ac89d55d39aba48b46af55d1805e4c2aab1c8b92ac5573e64b8291193157361f883f91419572e1a583511ff1572650080810b024c72ae3ca030eaa273c96c55c585924d6aae1cbc30da62f02a93ca011b0a45eca9355c193fa16740ba92e6ab7f51744739184ab7b408c32689fd0b3e4ba2addc1ad2b730bb415d55b785de02e415c55b5ab3241f461a9086ab6722e433a88a6ab6323b496b55af919622c2ad6c9f5261228ac98355ab80f609e413055a782c2569a8dfc9f5007211048df55a993f60bb40ba926caa6b1604a9a55a7807214340e355a58e861d244fe82232b470bb415e55a1988e545c39b89f8a7b74a64719953b27b64eb49d39595a2664eac8ae9594a0831f2c3a99040ab3f40dc4a7525b8b92480aac9c0c7059217249ad559d8f6a02044fa53b3a0fa4eccace8c332b36564c92d559da066496aacdd517183d493670088fd1c0541f65f2816317cd5666acc907d270e4932accc9f9249a00f483e5597aaa227d2acacea3214d564e84c93b0ab2319f432692c8a9e702e417994f2ab1f280c4e688f721bd56364fc802d0a02562e0b092beab13263c4c68928ab0f10ec2228a0ca86f079ca1b5585889a109a7e0c9f713fa191c7e092830c2a43d2a66c0b92999560ea8c948d1ff956064e688f7133955fe197957d87ce4d82abdcbc3024a2f02aa6d54d126155e602489f711a227faabbc42f084d55d633e86811ff543c67fd919b0e0a43c2a60d4c113f955ce476899caae3280c432956aaadf00b4982556da5963ea4963556b9406273c96a556995464cbaab3c6cf0da2283aab2ca010652558e31f91c8aac327fc47b8975139a1fe44998fe126493e767ce863f227547c64fb8fff0c2647c2aafc9f70d96191c965555d80560114982555b8a3213e29b5c64d26d5406e4e4901aaab3252c96c5557900624d2aaac1ad2aa70bcc8a75551888622fc500554f93ee184c896533180624c127d8cfb31f624cc2896c9f70ca644b2aa6cfdb1251552e2c495498ac2157aaa3c2cd03460adaaa2c2f313ed5506aa089fcaa87239c96f5541939a524aa9fc6530f0554f62ca855ea9af0bb4a6b553b9c86391489c8e251c5954e63f1933aaa6f0e041b253e7a7ce25aaa9ac0812a1154ce62381fd189154c664b8791193154be61a93a0aa5b1424a94552b8aea4422a94c57b2031549e6c6923b9b4236da820c64d2505423684690412475549603e9418aa470d441a594f8aa4334f46a8551f988e1cd4624551d93f20654a89551ba66a3bac9855519940201f41f5913aaa2f311c0f78c48aa2b36b41fe8daeaa2727e47fe94190066523aa68d4d113fd544670c8e2caa1f27dc04c92ceaa1b01ec143929aaa1731b463a550982c20962a83c56f0abd541608f89f6aa0740f4a745501992e1e4c64c51b79b5a46dc6d754ff82723ff2a7ec161092d3f2e9a28fcb2505406e4bc901aa9f7087410f8ff8a9f308441098ff8a9ef02349a854f58de63feaa79c2cd032a0adaa78c31d1ff153be67d832919f9533e25e94cea9db0b441628a0ca9d7431498454e98dde4bb2a73c9cf0ca643fc7e59344a9bb1e14a6e549393fa1e1ca4954e597862f0409b813d1ff9537ea6f89f6a9c707ec97e54e19ffe43343fb8886a9bf0bcc96754dd8f16283aa6dcda51b75536617994d7835a0acaa6ac95f12ca283aa69ce1d1c62390aa68c80312ea4c92a67c4bb1419533616691aea9971e247ff54c98f124cb2a63c2f51419531663a8c8aa98718ec96454c18f12192c9a254bf8c6e4b22a5ec2b314b20ae27e7cfcf1f9a4d22a5dc9f70d96192496554b994060854a5bc573259952d64fa863f0f7a4cca7b7cf6f141952ce16282e521d952c694f94ad295f40b449454ad93fa16740ba929ea95727dc06982ef259d52a64238843141d529e4fa86cb0c7a434aa32d46513f9529606080c51ff1528e3d8947d0f55528645a88bd22b549fe93f9336a93f25bc4ae8958a93b1fa49be549b8a0a00e41b35499a5d6294c974549781820314a105495a88249b2a49c7032691524611094629fcf3f9c7f58952a89b)))) (q (q (ReplayFast.packedGroup 6 0x472c993577d9356280abbdcdcd20f15de68ea89fea1f7280c48390faaeef23f447b92ccaeeb144480c577385960b04506577181b23fe2bb7d38706cd5db64298a02aed727e43029626aed31bdc976525b8b92496cbb3c8f714055d967c3885110025c6abb1c8f712ea419abb0d2cd26225d62bafc4930932058c28792e2aa7b0884a9e575d8b925b82badd0f11ff55d6623a84771ff1503ea06940f08ea3fe2babc60121015d5631d96d8aea7035c98850f19f123e1439f90f0aea303240678ff8ae9f27dc9558a29231d5d369e793d0ae3f10e4506556f816e065cab75045a08a5c7c506574b82aa42aaba4c8b914015d1e45c88aaae8b3c0c783825cae8727d403d9264ae83203c40a9728ae7f23944ba944aa2d336dcafed5fd1b9645a2b9ecc47234a3122b9dcc4703fe3122b9cc1290da627daa4cd49913f95cde7878f1504b95cd67858f1104b95cce76d8ed313fa0bbc8e1573193ea434c54f91e4ae5f1c5c3da97290f555b7654397172dba41a44ff57258f961eaab6eca870a6a152cb6e9725059227d4b969714adbb492c7898f112e565b7412e572d902627fab92c54b0a6a5c940ac924b04ba3c54b9589f524ca030c85a572ba7ee22e4500832526395ca63a987511ff55c9e76d8ed917862f04a72812913ea570c4fb5715ae2e229c45c9714ae47204c46888a4ae233c2cb885725ae4a2a1cb8b9723249641a44ff57238a965c8c8ac853523fe096412d8f11053a0a5495588d113fd5c8eb928a872e2e22ac925854b0a6a0964543971711560b244fa88b9070e2802b92c5350a9647fc54397172e4a14d42a591ff150e5c5c7888f0d04b20b2414e829513ea19acb91572584be46cc12d89f51e1619e433582952e474aac8ac89ff2e43204cb70571f9aba0dfc6af571da8d61f9499d571ba3ea1f9c99d50459abe0dec6ae538ba7164112b8bc85d2e2d5c668149717870e2802b8ac38714015c4e8dc8e2d1c223862b88cf1104b55c3e50192cd150a4d3ab86c68b0d12466ab85c9f711a24b1ab84c71b11f6253ab83c8d12e0b22e4458570393fe200c86c52f993f24be451392eeae03049436c89f4adff27dc17792aaa0cb25d483256fd8ce218dc3a096d8adf706740d08ff8a60f4c1c4fa56f9870e280442e92bcadef533c09a813b239d5bd67aa8ffcade70964786825eade327f464092932ddf322c650561593ea2e5cb0a54d3a74e57eca6956ed9c864e9ab75d1ab11515ba69fb89f5007258eab73cf1326c944468318aab22215b9601996e383d6071ab70c8af15562292ab1c9af2ac553de86294f6a38309dc8e056df8ae6157aa3cc9f5085e27d40629478adbb0b244fa56db90c6219c7fd56d990ce19449645291992e32649488795141d5b160da8ec706a600bcb6256d7805e0d9ab6ac58106464912b69c0e901de4a2c8625287994e4a1c6408c8aada30e1c2cb91c6ad9f0aec51e82b2ad9b239ca2e8930ad97272c8f556c993fa0bbc13d858f01324ba2b63c0cf26095b167fc91cd26095b0e3029080ad8345644688ee4ad7f54c4a808ffead7b2164b5dc8b9114d5ae69fb9610ad6f0324b5556b5856232b28c5ce391c7648648c556b393f20b3497b56b186d629d41b456af87f64422b3cc4ff2cf149ee9fb88b924f62802b56c205040e2832b55c09526215aa605a80b71ff159a62688ffd128a59a2b53c43d14194a8694592a11ff95a969fb88aaad4757ec70e56a193f2067cb3d569f863e3ff2b4eca7526315a6eb489588ad331a2c3448ffaad2f2804191968cad2b4b3c51d92d0ad271d544e7899cad2341549b0568f901e5822b46ca01262e28b498d568b82de4922b44ca010882020498c56878f964a0ab42d3f7114d5a0e4fb968181320f7ab3fc09913ed59f63d9863f266551660419458acf727e42829670acf351c401a91d8acef1d244d7899caceb1d544e6899cace740241fb8ffcace300e495f566f8652410ab36c0352b5959ae0ac8258acd340247ff5667864a47a2b32c8012675598e4fd804705d64482b30d06311962054923565f93fa4b9451992eaacbb27ec9818a2924d9596e16c8258acb30564248565786521f9c99e5655888258dab29cee3203d594601a8ffca61b19dc34695052619593e78b93812885593647389cb1339541633b86832a0a27d2b25c09925a159260b4819f263d591e98c931700f20c647fc51fd940247f403f9318ac8b416478292ceac871a2c887563dac7a3b947a58ffcac8335246b48d35213558fe4e692d8ac7b27dc08e808f255558ee9858f0b261158e62e580c72a8d51461c2831928a248d28f7c6cb23dd58de19284ff06cd58d695f8f2925ed58ce50189cd246149764fb9035154e4972b18c2591e560972b17c31f06dd58b60908123141958ae1c28331287958a67ac8ffcac4f27e437e896325c558964099608a6df025c9b75161940615b48b051d3a3a627fab11c5c725a5588627f9266ac3f0c84247561d93f20584b0dc0312c33068495f512f940627348975617848208f42485615a11a425cabd8baaac2715bca9e561186ca29fc1b6560f9402583c98e55c994020204ae485812c1f2a0499e560d94020e1cb05c5732679582646886831149581e9fb9159080e22bab02d00d1ffd580e50089af2ac9426683e8c3513f627e46109517213230f462853a9a5324ea29cad225249a) (ReplayFast.packedGroup 6 0x3574bd08d5eb19727e401b92f731933bc477392d0b18f5ed49fb840f20d163161c28ff8b1873cbc7fe58c1870e62c2c5fc2150b925f0ac5ec1572b9562ee78e9248b17327e414e85b30b7a5ab497b58b7abfa3862c5ad5752e4562ce1ec8a8107b543be16390eeb143628496c58b1a1d655fc1ef808f1ff962be10495eaac3f27e4163816126fe3bb497796f31e5e473cb0f8ffcaac7558c50058ad82ae1242c55d33d1e1e4c5ac54c17326ed428ec0f90a2a4af607c92b50a5b03e42929ded81f2779414ec0f9052a0af607c82b58a793ee11541c1809926ca3b9487558a58ada11a424c58a3abd643b4bd654eb93ea58d4a7558a1956a4b5ac4fc99f2acd5c1e3359706b13b3fac7ee93e8b137167404883dcac0b58147fe589986564c9ac4bd3f71026447c9ae89f510b21104500589591ee624e4ba8958b1234abc27f84f89e473c8c79092eeb11f0bb4159588d81a201249825525a62e4c6418f9524b117158c2b49804b113085416497c2b10f15a480c58858b8e6172c41d0b5220962064fb987f81325bfa9f8c9f500664fc2c3ec38b10ba2802c3dc175097161e61f18f0907b161de82e8ff927fe50e2c3ac42d0706109ac39c2c728fd61c61c1838b20d143e6501885921f161be0b082c729f201e412c586d9406219496c586b8cd21ecc3d5537984360e8404a9378b0d3057c2608496aa17329494392932a15619e47892749ee33dcc7b88496b0cb160412c58638a1e242447e8490b0c34fdc2198441114e617e42c8a00b0bb56ec51e94d6b0b7311c39c8c48b0b335744248d5eb0af465c65058558ad64062c29c929159624aab34ce391c76251cb34585193565932c27d3f7293561368078ffeb0975cd4ba1584993fa0bbc9748f252491611e82184ff30856116a2c9332b0873cb424c584185de4922c1fc2c72de55cce0469732b07b09ec13a8a0cb07706bc892582d903a60b2c1cc74d0e9e3feac1bc9f5059260d64fa811d2e855a9e22396a6b0675bcc94b8ffcb0631c14976582fa07a40dc4fc89fb058e4d6aac0c7432b0160b634097ccb057204c830582994065f6496c58278b0a15b496e582593f60bb40d69100b047026422a83d8b043280c47697c0b03f330cbd98cc0a7634ec461a8c3cb03b35d46b9838b10ba2802b34ce392cd238eac0dc97513fd6066338905aa5870b1c06981a325853f1e2c289ab26313cd612c8f3504b53ed67da8fc71ff5605e2c2853325b960565318256b02723dcbd65431a0760afc8a7820928616046329956cb01f280c4739092b01b0cb4993562793f21ec4b13580b89fe0c6c1b3580993ea110401c9280b00f19ec33f8ffab00b07b40f48a0cb00723b4898899cb00318e496457ff9ffa470403f97fdae6a5cdcba29350aff72564559894eaff3172c0d682beafef27dc22a8ee4afeb10b41928eeeafe740fcbac931ea2ff031c166917f056d5aee80e96baafe30e1cb8b96bb14015fbe4e992daafdb275c2c98928afd70e1c81783e0afd35ed488788a4a8ff0824a3f57e78f9619a496554678f9619a4a3357e5a06e1f2cbf1c6690f555f8616491cd056945be8b789f4afbf5f648ac8a832dc15f76a2c90caafb700f484057d98716216450053739f0e4dcabebc43114195f5616480c7056944b64fb88d722595f4e87597c8af832164be057d181a65552be7c1f303f643aabe6c865119a22929b9d03d26e55f2e64b828d19315f26500931514624c5abe3cef924f55f1640d881d22555f0e15a8a4105755f064d59092a76f280c2b7970ea7774eec9db8c971932323c6418a7119015efebac856d26a53ef69978fbd26655ef616493d3842a0afa849ca0325a62ae496b55a3835a568a9b6c15926d952564fd83e907ca509ca4a55fb93ee417422a8f4b25195d86bb08a02a79f4f3cafd5027a04e57ea9e8d02727a1428e8519092a06740cc62a53b1a762315aafdd5fb27a54226afd8e1ea1234244a7790891a8d5eee8488d42af7342446a050799b9e41e2bb8c0d72ee15ede06a866d13ed5ed606a868713ed5ece16e89f905c21f0c4fa57b181aa1a144fb54338e961c5c3d89432ae3b1fd4b8e571b9f165c6abd7cf8d120a4754194933aa9ef3b6ca7b57ad9406085cb1f515f8b960b2406381ad28fd3f567ea87ff22be2ac4499564f90b259dabb2cf8b2ec95be61cc96f8a82f28042c09416ad131614b44566f8fce59bab24c14f2c913c6e78d964ea86f50dc4fc55b1ab62280aad3c2d92b4d577e0d495deaa87550c50155ddabba280aa73d4e713f940d633487c70d9e40d2a4ec8e929395eae27f850d0a1e27e438b921ea9231724a4857a98e8e18eca005475832651d2bd3ca031356239c4c9540386a6500a8a9c8f7140623f48a957a588d60cc4a1457a38b0a26ea878cf8d21e155be024956eac570d3423d962aaf4320fc90588492c0959a62699668abb357644fd5041a08227f2a96c43f2a595e7e235839706624882bcec7450de61c44976544790ae511abcdc21720421e941595075865241d2ad0d5a118914e769d7939caf3319448895797917219ac45553efa7de27d2bcac9f7011a4aaabaac7412ea95e4e8ad91bd0f72434abc8c81d10363feabc7c9cb25ad463e4fb918f14824b42bc6d1a120955e2e4d792d4af13273c96a57879ed22832bc2c74925a55e0e89595dcaf03280c2e392ccaeff)) (q (ReplayFast.packedGroup 6 0x40968189024a72f40c4ca19396a71b40c4ca1938ca73f40c49cf55ffa062650caff5087a062650c843508fa062423a846d03121194666ca19198a713650c8189388a76b650c9da53b3b2864ecc6358c7ea267468c899515da34645728ecd81d1af95de6ca18c68b35f650c63351c9b03a35facd3d9a70a2a27eacd3d32b02c2138426d84e909ca669cbd987b5257e3bb48e499af2656058426d84e9334e5ecc3da92ef09ce085c3ad87550eba1e5c4fe97790b0a15f42b7857723b227eacd7d32b02c2136c27084e511ee66ba8e4d6bd1172206c40e8949227a44c401891591eee4724898849109364a5c12f96f313565014c01985132b63ff4b3a8f4d13fa167c1ed90bd04ca4c7a8e4c49111da26aca02899d041e27344fe59af9eee66ba8ecc9fd11ee146c0e681cb25ae47642cf92e4aef3138426d84e73036124424d825f04b23cd4a2c83ad2aa25de48e459a7b34e4cac0b099ab322e27eacd3d2bd13fd66ae27084db09ca23dccd78f778b0a15bc96959af89225e9c4d583992cea44d44fe4f3586de3bbc7ab91c0a3b309d4beb8eef23b1645ec8b9459042e4cac3aa89fd326227fc3ae875b23aa139ccc0816109b613a4c0d88f70a363cd42c2857d0aee4b5c2cf89c7137e66bc38b895b0e4e25944af935f2ace469c4fb8455253e026417d81d525a166be4fe940933525f5c8ec9499013266ba79ac51b09c2136c27384e93036124424d825b04b23cd4a258f7705b65f5ca0491d8b35f5c1c4fb5917842e4cac3aa84e702c2138426d84e9322e66bc27384db042e4cac3aa89fd326227fc3ae875b23aa058427084e9303623b44d5944b25ae167c4fd991713fa660428d9409335266ac24d8f57238252648ff8ffd099a669acd7c4911e9e27ec2c289fd3262660447b851b25ae66ac2cf82d303d20ba40e39489006e481acd6d91f0e4e4afacd5c577334d66a616981e925dd669ebeb8367007a22e499951c991da26ac4ad891d2391664ecc9836eb22f0dbcaa89981322e0daaad7c8132b5d66960b0856f0935668e35586af266d46468c892cab343466cccfc705125166764ff88d73337185499b532b89c21394c9c4fdd940615842c4934a9f633ec48668fff1fba4caacccc8031265665e0219304b32b280c9a58a6b2599664eaa89916a9971e1ca6559919172663e33b88a6b31b55441b3598b82ae4c7acc4c0313119661e0b0856f092166160b3931eab5f22e433b95aeb30719dc3d554bb93ee19a446b94bb23e16606219949aa0af650cc0e90311a92415aacad1a3275a5652cbfd4fb28c565f68cb8c80b2f727e40ad92f91e5e097acbccca318da4e62cbbc387305159c628789632ce227e2cbaca0310b25012cb6c0b913ee031cbd8996d27ee27fccb9c8d132e3204c454596f8512283285bc58d0b326012cb6d96d017e030ca3d82a7063647349b689fab2db65b406382a701860ac405f947b216e02e44fb89ff2c4a61f442c9416a5134a24851596d817e030ca3d82a726da27eacb5c9f90072658acb4c8f72575659e50189ad2f0965968e99050b2c727e40ab99618a1a4afac32c15930c9657e4b18956b2bb61f442c9314b2b73d647998ffcb2b31f2ca34c73d28d13bce7898ef32de9655e43794a2b2ab1934c9459538a1a0d92bc5ca0310b25e2aca8c16130c9468e8d18e8b13ae3a328d1d1a313f94a1e6489286b29f280c47b92dcaf9f517cbe7902eb29b15b45018585289a2b4c96a594b85220a347fe5949842a4edaca3c19b13f553d630294f4b28b055ca11594398ba085c62f55e593fa320c64795e4b283280c2b6838f259964fe5018399327b165cc74593b940617141c79160b273280c10a93b6b1d3280cc74934cb26f12645288494b26b04b49684ef19de23ff2c99c47708ea5dc2c98c59731d564be19297591dbe0d9ac96c383140617248a0592bad4638c2c94c80f102a3feac93ca0308de4dd6501859726e9649622096d6b2231104c885923864a410aa43c1a5290d643e8f1990eb2434e4492b591b864a646ac8fd387007a27e29f5c09707124faac8ec2cf2a59646e2b68498b2333fe48e690b526e1645e01e9332b22b3c9c799944eb2270c941b75911806a0dc29c5d0a12715643e8e08ffd00fe0982c86c3e114720f8ac85d0eb070e0eeac84c325091d63d62e598f4b20f0bbc06994bcab57058416c95aab20b1104c6a5903a83264060ae92f0b1ff40c44fb8bad2af6423ac7ecffb2db64ceac7dc597253d63e606792aeb1ef05649c058f581a6535ab0ad1c12401425e81890972c2940c65bf8b81206203544fb585798ee322cc2b51718b2e45c2c79d01d26b9610604c9840b1e35ee46aa58ef8ada11bc8b08a6b2695534ebbd94d2a9fb1404a7e58ed9ff2025c1ec58eb88de17141cc9506b1d32a3c8fd58e78e8a1d1c7fd532988de4eda906ca01241a2b0c9945097a12e4234ae18bacb1cb194c44358e3835a51fac70d12b2262623c4fe51fd94020e1c2b9807f23fa0fac53a931ab1bf1724bea58dd8e364bb2c6dc92f157a24c281cc2c7042a40e2c6cc329064a558ac6bceeb1de60daa774cee91dc60daac6aca01064a5722c69d1e521a65cc401e97b3257d5f5e21497d6af1b56ccbc6561993f200b4b0c560587ee224cb025113a046026488989fca7e327d408f93f0b1a335749058d5eb19f428c6508cb4b19b) (q (ReplayFast.packedGroup 6 0x57c11b96d31efe581cba789fa9eff64dc93e8f6913fa597c8f48f7f2b9a53dad07d2eb33e227d426d84e73036280c47b875d0eb649f427098132f22512cc9b8f57257627f4d0792d70b0a612c94b91e91ffa4fdcb0398d71dd24d748b65a0ba4065e9cc9b82c9341627d406384db09c2280c47b84e709d213948dd5a0bb4163cd4d07561793ea49f49328f5721893e06b4a89f6af0b280c4d797849e6b204c4ff5a0bb4164a6c79a98c713fd597e4fe809924fa3d5c7b48eef1e6a597c8e18ed929ee3e04ae65a0fb3e227d426d84e724fa1384c0d944b326e3d5c4fe859f13fe58944fb98350132597c5119861341e4704b0b930cb41f52644fd565f93fa3bbc79a8ffd1e4e597a975d81b140623dc3ae875b09ca67c44fa98132f22136c270944b2576139c27482c9237727d42198367005e64dc4fe8f351dde46ec93e8f572536681c03d85851ffa4b5c793859f33fe4bac82e8ff9084e0f549935813b036280c47b875d0eb64aec4fe99f113ea138426d84e72f62682cbc8944b30c264dc1b38f3501c24a6ad06ca03341a0824c0989fcb41b67c44fa84e90592139415a97d52f8627dcbda972313fd682e06f80dd06cd6826be297ccb40f27d4219984b23d166768ea999cb40b280c1c798eeb3e367c433b99f12f6e1394d02866b33e168164fb955513f5680e409895ab3e322e4cf85a01a912481acfbd00f23dd52ae0468ffcb34f26fc96b59f1b3e2669ca5589fea4270854cfdc2092f5a27f2cd3d9f110b227eccd389f933f627fc27287b52fa251144fb59ff82b24c7acdfd7912d7967f6047812707e24d42c20d84113f967d63fa9538b37b0e642199480b3f767c44ff94ab11ee67eccf88859337967eecfd89cd041227f2a55c85920d166f626d84e113f666f4c9b84e709d21394aad851b0a2a67c447b99a713f2606ca5599f505e667f4cdf9467303613a427284db09ce23dc4ff84e12ab6146c28a89fd33fe64c481692d912521d743ad87ff242566fecdf92bb0732552c93799f7282952aea5589f6b37f11544fe99ff0132075496792d101a2635ccdf5213a4263feacfec9cd13fa02642cf949904f609d4cfe54aba88a27faa33c75528cd484e8009212b3ff27f4a27827b33fd66f6cf88859337967b6ce299ecb37b67c44d584e511ee66f4a2289feb37b27dc22a99f52cea27f4cde809903aa52aacffc9fd289e09d4cfed7d71e6967ee10b8215240567e63028fbcb3ef0b04beb53218ff220fc99059f581a6536285dc399217567ce17282c1057567c6cf88215140567c627084e5276d5fc61cc97f0a8972394a2559cb9562672acf7c8d1115967b6ce599c89f5f3ebc86959eb842e1d5416382b4b3d3075496759e79e96470acf2d03f2699678e45c9332b3c347549fd58018ca26002cefc2f324dd67761b19356b3b71d443a991d52e5247d4cec53fb8fce23bc9fd59d98fce4feacebc0d929f1675610495bab3a754547fe99d19b5a0fdc6d759cf843242f2c28c85330a1673646c92daab5f213cad759cb9f263e5ccd959c9aabe47c2ce3d1ab116159ce6d68daf2a2a59cc8db59c59f223e54cd9536b8c724daace1c7e70ffe4ceace0c59f0b2e47aacdfc9fd05f65224816816f20ba4ae49939055065624a42cf9206b37b27f494f98fb0b3e47aa7edcfdb29dd66eebd987b532f54b167cb8f9523de4b14550955eb373325cca58c98af1b5e4446688b0aeaf184481b97571ff566cea2e8933230a1fe4cdbc7031ffd42f60aa931eb22f275483257878e064612a5bca03071e52dacd3c4e109b613a427299a72f0e645ccd890bd11722164cdb9787217a216445c97b720d227facdbd9b733665e3496959b7842e0b1c15a59b5a0163ffacd9c94925a566c60b0932aa88b204cb8350bda17a085cc8b978709c2136c0b08209265627f4a2288592f0d51164e692d4a17b42f4cd384e909ca0b1c15a598db31a434ac3bc7bf0f72283a85ed9172f0e42f410b820913fa23dc4e69202a17b669c272925f058e058406989f701b2035cbc384e109b6139c274981b217a5f64430885f30ee27fc4fd82ed039a074c4fe92ef263e273490997711f0a4c9c82a99a0a17b27fc85e80d32e0e27da85ec81313fd61de259937730ed645ecd384e520720854c8b88b92f0e2164bdb88ab334e139492f8a41217a27dac8bc2150732669c27290392f0e645c47b84e109b6139c27484e530360584cc399a52a0e2a54a2299b1126155262c59548b36324cc8169055263e4c9cbb85917842a645accbc02b332d645e1cc84e109b61394cd2849f2a0d42f646889fea80b5d444fb50779b5a0fcc6d753a39282250c50759a1b3423feaaccc16325dd53be4ff90b315424c92912c74126d55e1e50182152f0d493641f8ffea0fb213c46588aca72b635c7fe581fa0aa24bc5589046ab6b40b48c2578789ca13849db53aba75645727adc36706d63d6cbc353db9172213c9ed50318ac2159c50653db8cd6233445659ab909e2334bcb59a78cee669a995c58513561242cd3d9a726561d240b0885933564af44ff59a7a6562164cd351a3a3464f6aca1d943206256d2c0ed94320626074c0f9394a5336074ca19031303e4a6483e924d244a53bcacc93a320ed4946c0e99432062607c928509fb03a427a929d9432062607c929538fa062650c9c753c7b03a4f1a8b5d81d22d5) (ReplayFast.packedGroup 6 0x6a4ed4999b0b1db4174c7650bda9f242f2d49c8fd093a424c2c2848eb52311a4cc351738ae645cad47d77105696a3628699a4b51702441395a898c7669e2d43cd6723b16a1601c96b2b47b68f4aeb89fab507083c2cb9166ad0b6224b428366b5030dccc1e5a7fa7424662d3ec21904363fe2d3dc6712d7569e63a09590abef02e4afb5a77887a68d2d3ac74120b55ab66d68daf33a60fec1f996acb4e7298c9735a7193fa082cd37c16f253d69b6d0e8e3aa6271c0c49e86fb0f0e4c4ad35d2b92d5569a612d8a4b04b9699e0aa99fab4cb466463b5a63b0c6254ad30d4991e964702d2fd055125169768cc9398ac0b36b46d795152c0965a6cb48a02a2bb1c0c4a39184a58b191c96253a5a74a4a9e953915cb14727e40ca82c70b92291450188f7314607340b099fab467165cd19509fa136633484f5a5b9a7e3542b02c8972c0969666d09a579ace47646c64f659eca3dac9775a5580624d5acfdc9f9058e065497c5a3d93ea68f4cfd92bd13fd694ecdc900f2d7d67ee4fa99fb13f268f44fd82c713fe22e4a22906913ee5edc8d75a51ac3a5d62b78cc772de158764fc82c72c39693e80792389ebf5a8c73c8f5eac37586c4fc597980624afab78cc812de2322ccbc5a4d93562672d25ccb5214569268cc8c771915691e0389310b48b0f8cc3c9628b487025c9b88f4b00e23ff27bac0993091682e5ca89f513ee2eacae19396b3f727ecd1e89f533f64af44ff59fb93ea22e450189f9058e23dccfd81953416204c4ff4f5f9c62390c9d39594b4175af49ae97b7220e27dad20ca0311ee2734be29202b47f68742475939940660e487c4f6982622832d03c099256568f6d1e9a071efa106c2068415084210944fa89f91ed264e40ca89fab27327fca22993913ed3da64fc8a0311ee4aec28689fd06de0d9c7778f69006268fc4fd9a41042e47b496997a7341651842c28f3f07c661e40b08f551ebe506497799a9091e0b6c7ba5a4193fa27d44ff944513ee026417d974f29124b3c77981d507c26904a27516791fa23dc8b34f759eea2832d20cf49238168fe50188f73036651c4a7881313fd68f6d0385c9140623dccfd89f9058e10944fd8195057a07340b092f8b47716242b291fab0ab0b6cc2a5a39842a27e4163856f02c2143424892ef08ee11d40e69a37aee20afad1ac36f144e0db2d19d7592a0d68c64b095e322b627144985a2f8ade05842869759092168b647e88e534371434cc350b1841e63ead08c0cb012a4b3ad03c9f513f2606c4ff8813340e1154d089a07327227e40ca89fab423280c47b9445312a253c289994713f6554c95d871d13fa0264d08841d072e4acc82e91ed21626512d08d553257627f404c82fb28aa280c22a89f93422554c95d89fd013211544fc9a1b042e083410594612b960f64cc498e0b437554c95d89fd01320bec4fa867728aa280c22a88b92162108c2078367323e679c2cf946125ae1e5c898933310f64df2d08da0b3362085c96b859f33cd638679f91eca1634aec4fe809905f627d433b8a0311724b3c0ea81cf21624a7c9ab98e10f2e167cc8f937d25ae21ec999593993f227eccefc2c7042a677ad0ec4d109a63ff2aa9c0d32aa5686682a83d8b17f0b1cc5f5a0793fe27d4a2289f6b427280cbac93b6b41b5a64c1558df93f6637c28d9a0d33e227d427084db09ce13a42729a1313fa681c4fb94033432139427399f113ea6834d0389f7337a27eca019a1313fa136c4ff881331be1384c0d944b343a4564c0d98df13f627fc409944b0e2e139427399f113ea6834d0389f7337a500cd0989fd09b649f42709939326e59642b78f570922611c0b190c5342202e44fb5a11a6f25d3c7fc808f200e47a49fb9a113436229ad0ed0292e1a5ed438b99392cb215bc9bc9a1d092168664fc949b007210f42239a18b4576014d14c2d725ed689e3829768b43327e4cc39357280e6864c0290b50b124542d0bc08f2e9d681ed0989fd13fe204cc6f9a0d33e227d427084db09ce606c3419625330227e4a259959042a15bc16480c7340d684ecf889f509b6139c93e89fb13fe204cc6f9a0d09c21394c0d820f0b2e684c1079930b42758244fb809905f6500cd09944b13f2526cc2782d9318e22bc8f09a16a807012405b9402b44b601c7fd8615210168664729a18a9ff04cca7f58dd8de21c04c6e5a23844a6512d10d3e30c1d687e4d79580b43b058c7fc9831200e5a62d0dd8312d3168664d59674b2731d54c9c5a1793ee456446592ab218a3bcc7a483dab42b00bc9825a13acb242d4a835a1192925c34453530d9196204c4574f3585be111cc2a56598ade59628ddc9b7136a283aa7bcffb2f53193cbd4567791ee272cb3b4f7fa136427ab2fc0c701725ed4b9189f6ada73e7c8cd5a0f907e53ba975cfa71ffd604e10a97d4acf71cfc3a08ffab11310cc1b358dfb41a0854c6f84e933e227d42729a0d0592622415a89f72f6a5c8c4ff58df89d267c44fa98df341b67c44fa9a0d13f20b6427481612cf5682e50199b125a5683650188f7341a4aec4fe97850412280c47b92bb13fa67c44fa84e109b6139cd058a0311ee4aec4fe99f113ea138426d84e730361d743ad98132f22512cc9b92eb341e28ac16a82df13fe58944fb80992da627f44fb809905be0b54515859f2cbe581c077974f13f55b4e96b85852656))))) (q (q (q (ReplayFast.packedGroup 6 0x27fc4fc9b3333c23e2cd068a870b62145c52a99470e3a3df4ced86513006603420f96f5353150e64fe859527f6083cd3b92e5039a075c97c943b02aa5084a1c8ff8b01b27d4219900313f20b6401c963b261656b4a2c940113ee58b4cc49421339e6ce4ae58ff904626034a0d5a77b50269dcc1e5b3b93f2606cd899b33359227fad9cc5870aca4d52d9bc50d06cd6a06c1e83793501678638d99e1206d65bed829a3d2b5e27fa9fdc81f06a20d2c9fd903720065084a3b58039356273cc015241992e3264920996eb66b56bc4ff5b3388d2686ad82da3d13f217244ff982b360a5ed44fa82cd007227ec0ca90ed039a523a848c9cf2ae55d5e3398f832ead549650084412a495fce7688ecd2fe54b1696289f6b0df3b3c763986ea8cf1ed4a335a7b9f0669eac6ec8fb0e8a6372b8ecf871f165c729b6c46d04224db2b62cecb1d925b129ded3bd2121414e8299090a77f4ef49df53c7a0a64efa84ad13321294276899909ca39347249e35b31a392364abbcd1c91b2140ce8199778a7634ec4bbc50a599764292cd7cc53335d6cbe4eb859f13f962e615598b89f633ec45005a33841e68cac8cd4fb32315d7ed75975eb28365045015ad3b5a627fac0fc331303d5efebdf8a02b41f683c4ff5a11b42227dad1dda3b140545ce8b98a02b0032154c004fb590b25112ce1c8e93385676642899d8b1f763ec4fe59a9b35227e2cd6c513335963bec778a02a2e345c45015931841e64c2961c5cb25855f9ebf389f6a6e73e0c9b9571b9f0e5c6abe0d7c114055ebe7c597aeadab3b6c76b96d4a8a35144500515f8412457aa2dc8fd28b56a2642d9a88b44711dcd115ae58b626b92d13c8eb344d61562889854a44b18dc9125379816a4de2b24c47d2c913c6e78e8f1aabbf577c4fd5035a06a27da8c1c75111d61c148c157a5870a5e92838d1d320e15bc68e989f30c316b76d6e96f0b2b73c54cad4fa59f4a3ed292bc033023e07ac02392f4a7234e4492b5b2d899613348625b2b8e0a5a1ad94c07523b96c9e16c9508a7474e8c71d568793fa194cb435b258ade4b32cc4c3513311475e03c91d6b6471c14c8b5b13b626575c4fd540793f2064ca0354c38ca2530acf4c9fd13ee0bec04c99e931f554de01b9536b6276c4cd1e89ff2b5e27d2d23c089348d61ce0ca9872b643065c0c98ff8abff57fc92b5b1f93fa165c9745989832e6622cc9d99313e969b6d368e38b63b204c4a75b1b8e7a1eaad8cd2491e0e4b92ceec36133b9699ed3389f8b327664c1b5585799424a22d6edadd30ad45b677498d722d96a06d4091c0a14744c4c28538fa71e428ad1cc22105de49bab3ed67d13e9628e4fe87050e7e4d1ac09c56f2eb24b32d89c9fb2bae6c4c4fc89fb032a604c17698af858e62bac09da3d302627d44fe89fb13f20654d8998a32aa627dc46688b90cd669044585813b62627e44fd81950b92604c4fc9a2d347155b646594d0b33b27fc401999cb4736c4c2e489f913f60654d1c82ed361968e64fa9b130b9227e44fd8195347a606c4fe82c7317e68e4d86821513ee40ec15a97b7119a557e4fb865313aa557c965956d28ba636c49987030ff647babffc9f9032a6c340b081cd33f5478e8f185732ffd6c5e2cb9a00b62b19c433a8ffab62727ecd1e9b132bae27d2d89d72113fd6c467d08ffab61f15b4b87572191965c82d86c2c7042a0aeaa84c56f2a116c2eca382b4b6135d64cc35b07a3324e6ad82c8cb10265d729c8d397232e4e42bc9d79313e96c0e092901eaf1b22e4335978caecb206cbb2523ba47641e2d80d2ef14424bc284cd099335d47666b491d8b17b62f4a045aff923e242c4ac5afd9406412cbc25afb93f20b340ce996ab5f31a24bc85addb5ba3282c3cd87907c56bdeae59330b5eb0cbc9b05af393f214341669a9932d6572ad78c32f1ff96bbe5e1812d17816bb647b894eb4f73e24d3d5aeb893229342495ae9916623144575ae58a16159cd725ae785e60afad72c43505c64062ca2c19332896866d0c892e9ed304bc7b45493a8ca524c7ff5ae3954e420ad70c9d7139a6b7e501839931d16b769498c82b5b723944ab522b9c7238ec8bc84d309a248aad6cc0c9019e5d440ab97f2b5af5a544fb5ad5812e572ad69c7f91fc224cad07c7f9341d6b4649d87f91265688e0c99a22b59f280c11085c931d15a5604c82fb2d294cd67cc8f931f2e4cd2d66c4d109316b2e4099a94b593204cd4a5a2983d268a2d63d0891c616b162658498b587647c9995073a3a641cad60c2c3057d6506bac9940b44f1cfcd135abf892a2a3c2475221aeb24882926cd5d1abe61649265abd8c2649727d7cfaf266562ce82a98b2b57716248825ab993f630d4a8b938cb4ff27ec61a951734fd5906b2091d8b56f0bbc8775ab5b52a254c2879a90b567049c5065ab1ade2465c6505aafa832523a7edcdad1b5e0fcc1fd8a0cb2c327e401c9960b29365245014fe19fc23f6ad47c215090211fcd475aad82725bdad55c50f326d6aa68068ffcb54f0a3497f5aa58942127c2609a44b5470b9c15e5aa193f21434b0d526193fa0ba49305a9f99724292a29c9f92d5a514cce952b180fe4ac2d4ec8fd1eee123ac2ac5b108626152d4dc469239e6692d4cc03931115bd628689f8abe7164c7fc90b52be561e6c3c8ef59dea5bd2d4bcc51335d6a564a98acd129d) (ReplayFast.packedGroup 6 0x637c2729b59330d6e1e47e894eb5771594d5d5b6b92662ac449759b1b2de2164501596fb1be606ca7989fd13f265bccd884d936d56cae4fe89d536556e16d109072b7070a1497f58dfb1be14344fc5b81a06e689c7fd5b7f8f36253adbec8e5339558e64fb82f334215ffe3d4894eb6b3215c42d90372369637ec0d94f331be215cdac885b206e27e4bff89ff36de204c8da9986a69f1b4c0815b6f90ae216cd15d03735916a4601c84332611458e8b189fcb67b408c3c69344b1bf5ffcc6f9b3d352227e2dacc4db2ffe11bc2b79b5910ba27ec42c934b0b12146c28a8a5d13f267c427389f5293600e421e844734562832bffd7ff14062164cd8d81b29e6280c4fe875513f268f4ab595c711fa1434cd857ff93fa606ca798a032ffe2b14d5257ff93f61464c6f5ab5a9f25fe2d52ca030eaa2734ca754f393f627e4a799aa50a3227fcd5a8a032ffe2164db757ff93f65ffc50189fb354a146442c934f347963fe4fa8b9731fd6a964fc9aa529e658e42e39a2d129e204c4ff5639b54a5ffc4fd5571931e253aa89ced52a256a4ebbd93ceaa273b4c76b9512a0ff35ac8e45aa594062164c6f555faabe27da7b2c8cb266d682e5ca89f513ee2eacd0595c33625477ebdb92c4b62764849499b32b1bf637cd89572d940611a42c991049f9f6ccc9cb8fcea9e727eca799b6f109e2174561885914065cb44fc85c914da16cc16384e51efa06544fe850d02c25874aeb941f23be6de4a2a8f65335227d40e581cd2fe643b44ff97b5140615bc4099029223e45644fb975108ea6a348829aa50a3e16242908a0d345a24fc83f981f09aa4c9c1f78f5706be0f840829012ae5b17244fc82c7032a686c286961d2bae5d64dbc89f5039a43b406489f713fe5cb488f5b6f93f20b1c27289fb032a27f4cb79b6f362668f4501850d02c2575c4ff9b79352627d440981cd2ae258e48885b7ba11a425c5d6911f172d53cea79885914065ffc4fd4fcfa5266482aa3c1e72ba553cea799b13347a4d3e4fc89fd36de4d3c0b082c713f627fc4658813032a5ffc28695d733f66a4c4fa81cd2ae25b84b1cc2172bd55e6e06982f32f3553ce4fc89fb032a67c426d894d13fe27d4a7989f711a258e40e69a84ac7358e4aa397b520516de64fc82c736f16a16d4289f8b4c7698c4a74fbb8b8e21645015283a5063eec9a454bd84560324a5e4fbb9f763f3adbcc16125dd618e78c9862b56b204cd5a5b77869e66f2dbacf8f236d3f5e7eb9336b6e717241639a8ea4b7273492d5b71b48e3fe2db7db3d30414d3e50184690ade0854d75849f269d6db66c69045350d562e16c958a9f9f24c4aa68fcf1ffd6dae5018755139a4aec96a88fd33616da628081610b02126a84ad095214d6d9e3d99982b6cb165c85a855ea4ff474c93f5b63a07e673adb0d0dd2ce96d7e1ab8423207e5fe2daec8b933dd6d6e31f89f4b6b327e4d9e846f0a02661adabc42b2b096d5610b87492699557e46b955eb69f0e64da75b538c9a4b1ada8d0551006608ada7c4552d01464e3419192b69b0854ce7c0b9339d6d261c394b8b15f0bb4c575b399dc24acaa98d531247145fe0d1917ea5cb5eec6aa50799b7241e28eec22723b969de46997eea4c326aca0d53fb9786469c5e051518ae60e1c89a56818b2e5a0281cc1a320722904d8659ef8cd667baa4bc215227d6cf6c6f9b3cb69740fc16682beb4df27f42cb822534dd676eb1a8ffca8d71a2c344969928d66d0e3f39664b3030d3ccc0508b8e7a532c3b559999396666284ed09d2115672ece59334b68f0bec04c845533cd65564fb99552e156b9e10a82c72ea26b9a89fc387227d52dea5b8a91368d3d8e7b18a0cb3b323bccec59cf859a0654d735b05a11a4e82d65cd6b2ef162fe1cc98beb683024c9885b47871e44faadcc1952b716c2e01c843326156cf6d9e981b362668f44fc9b0b368e6d044d588ed2d2627fcd6589fb14aa6c14d4c850f10262562da0db4736166d044fc9b3d347a6c4ccb799cf347a606cd9e9b0b13fe6d0c7c19b4736826c4ccb799db0ca26d2ace7c9fd0b2a083cce780c5292e27ec8a89475219d673e4fe820f30aa1654c0d803913fe6d0c80184332b5a673cca389fb0a2e147452a93fb24c268d4d3b8f6325ca28340eb9b3926625082ce7c9ff30366b22c06d03f24dd6d2e80189f93696651c4fd85170a3a2954c0680c5292e673ca5290cf2b966d22da5d81b35916d2699384ad22a160364fc985505b2400c219803926124c2cc069459280227dcb1699890b0e1594867942104324d3ada3db0b303668f44ff982b0d126d0ada2c57301020972d85c21513f26cf4166981b32de27fc409965f36166a52da0db41347a56bc4ff5b43b3c26b2ada0db3d303668f4cb789f9042a27fcb9097d5328e204cd4a5b3f8e7a61aac5fc59326996cf6d9e89f713ea51144ff5b35832a6c32d9edb3d13ea6cd4d1e59df832a677ad9edb3d13fe27e4c0d98bf328e204cd4a5b3d93ea68f4b9089feb2df1394cb75af1b5e24d82a0dc8e72ce95bd64ea880330a56ac66368c7527366ac2c01cda71b7550e604c974eb6774ae49595b3398da4e34c90997d2bfd6c164fe93fb13f565becb789f5360a68f4d898f7d13f26ccc16c9b3b0e36651c4fd8a550a2e27fccf090031f1668342d88a87287265bc4fa9a3d360a6cec38d9b1313f6)) (q (ReplayFast.packedGroup 6 0x72064ba970d3639708ee118952b8ff6e6c97dca5725f571f603f83eb263171ee8169050af135e245015c7992c600e44fc5c7780ee5adae3ad8ab1dea4c5ab0ad61513f9571e50188652f135e2456795c6b80f26ace035c73a07e5d44a6c5c71afb22164be4577faefe3fe28eec07723b969de3e5897b34ed713e3349c4f0c0a491ae27dc4f325221bcd12591389fe644ad67ca0307326b3ae37c81f33de27fae36c9fd29ba1cf48b15c6b90ce5c82e34c97538cf204cbfd55978b0a15cc96e535fa6be432c99794592b2e4cf2e32c209034e0564a115c63a2b211544545849b0923ff2b2bc4412cad718610a85732c6154c67e79531324156463ac9590b8bf415440183dcb8bb280c3a189cd21bd716e500843f0af60c9498b5c5993ee048c22892aab7971c44de551039ffa0c848815c5793ea00d408f9308b8ab4e24d255c53a2b2232c1ef5c519b7257f2e27d9292c1171360b5926d1e5e513ae25c9fd01325262dcbc277372d7126be79120b88f4fdc834569f864a611a794ceeb1dc64b42790cf211e525762df5c85914020c8cdf55a6993ee5aa47fc8049203d664e93e9992b50309dcd404f2593f63ff4a0c8f252cb96a0613c9a8106ea0df47fe5c1f80fe707cd34524ba7ee2804875969d262e492cb4f5041a05a41028f1c2c723c571164fd94191ffa05b4b2e5c4382ea0bec1395c4188a22832e1fd1d3266d70f6b12871b0e3a443ae1dcf2321d570e686e8ffb221e4df2e1bd4551ff970d642c92bcb8673c34e0f5c3180fa4c1aa92d4272a4970460cc9c10b85f079ce17556394022164ab15c2f82d649b2a4ac9fb292a43aae16c501315970ae03b9306b8536bac28084911e5a43aad61d33d06ce5164d615c27b15647a2e12d3f723d159364d6964ca92b05aca4a564d90ca5932873c7cd21cd47460b091d0b7bb6f745015bd790b26f5c5015c2395a22542e10ca030b2650849a94f03af660b349994f0f9e1e3c0c1ef4f059e263c141ef58f3af2263caddec9fb032a6ef2b4eca012d3a4c6ae0fca011e2a5a74e0a5347a75e27ec61a8c3d268d707663a95e51922542a8c7ced91da6023c87583deb837706c8c78f131e164c6ae0dcf031e124c6ae0cc9f50c7e22e48695c1793fe232c4098803266d705678a8f0d2635657e810995eb8270fac047811d26a170462809436b81f0c941dd5c0d8b8e4b52e05d1d5344970264fc89f5007258eca455add93ee023c9b28f1325a14e2684b93af187a6a5c63b938935ba4662d14da2913f156569d39594b80f280c42c92d2b80b258c4a85a1793ee0474d0b55ff990657fa9d1d3a31c716c06d8089f8a5bf23f423792deb80701d4b2d5c0186465062dffc9f7175a55ec9cf5bb1a55e6ec2acbc4372b2d6ff6501910f25a56feecac819513f16eae03c9310aa67311c62489fb2a666eaadfcd0230d6e4b3ac84dbb732ce64245004f279e663c9c9735bf793fa05ac94f563f94061d54b1f5bf59e423ca4b2e5bf3885a58dadf8c9cd365e27f404c8f4ab7df1d5496c531da63661f498d931d2e5610244534ef1a91e58d47785bed940621948fc586d9406272cc365bebafb20f9cb465be9a1d65a32df3d03d12b56f9610b95c4b7c70f7c8ac9336ab17562c4fc558d93f20b64ac6590193f243aca139900b7c316dc2e18a0cb7bf091c11997c2b2fb280c2e394b8ab6f0b2410495b6a71f27d404082d930116ac683488af101e5a628ccd097275e30f4d4b93a123326ac4636938d271e65f49445b1b8d066c6adeec59522096f6e0af84c109254ff650189ab27f96f668989460b793283ca6a9bc8affb661cbfe5bd182be6f44247565b82c2596a9fed3fd25a56f5e42e885937216f5626284cb2c596f4e7938f21357d610ec218490b7a33cc479381e4b79f083c4fe5bcda1ba60c2845c6f921156f2e48092eca26f44dc225580d85e66032dcdd03b37354c1605b9304b79325b44ad5b1b8f966c6ade3c68332b16f163e587552fc56f0e89892d2a4c321649305bc1a2d64f22ddfc20f29313cd62d78f34b77b60149365bbb833250640f254c785ca531ada1c8e936855a1e4fe97292d0d6ee632989fca9db53b415f5bb794061d2487c5bb594061d24dd9c9af2d7d5ff68e097fd1ff963de10598f6b7633fe48f698f6afc71ed4bf15baf85f627f2bc4ca030eaa5e22dd6c1ad0b9613e2dd5c1f51ff96ea609a813b1ff96966afe9a591b6d5b2e50188532d955fce0a981652fe56e9e4af895ab74b2344c949028b7471d24c285ba185f64402baac6892ea96e7ec949060a9ef42e4a7b5b8983626e22dcecf271e625972dcdd02d20a16e66147828b1ff96e5e0b58272a8eb0864a3a5347aa5e566cd4b50138246404a9a1d343268e2adc4fe57fd80f65ff2dcac8132e7d6e4e2c88a0cb723083c2cb9104b71f27f42ca8175249157b64fe85952bd96e360af8ffcb62f6c5c4fe56efadde692a79ac5031e6954be9ce952f335d6e2e107856f31ee620a815c7cb2055620e2cb9882b363171c05c99b0b30f09dccc354e98e0253a2dc4c1a91ff1661e0af91b2b36306b417997bcad7f4b5456992d2af2b27dc08e9794b2df65bc40989feb0b3280c47392baa78735244ff93c5278635746af98591aaa20fcbdc96bf29e7328485258df8f226134ca5596fb2de637cc0d94f313fe1394db789f90a1a606ca7999b132de) (q (ReplayFast.packedGroup 6 0x2054e7d9cff27ee200c46589752cc24cdae7fc8f739fb25d44a75cfb9006232c7d0881512ea4cdae7cca01070671f2d39da73249173de7c38f832b3f23dc4ba959ea7cb085c9f25661b9e23e147c1966126d2172c8e9861513f627dca0a89f701a610441e994deb9eb272cbc78ab525b173ce16494f9057973c67cf8975382d73beafe917b1b6d4f962a892d8af4741d4bd193e5137973b686e8813235173aebda87a7057969364e79a4cb3b32044cec5a4d90a623b4d265ce988d272867fe91cf3941739e4fc9947291e509c4fd5ce592ea27fae71ca0308de171cca450b1a05a1c144fe90b113f573864fb859701320bec7a592d11e0a3ff2d8bdb2f0b26614a9e9c2c727a56f3ede79b16b9bf3d447ac848ea29325ec8a45cdd8a0246c2e18c9f5218a70c47fe5cdbb85e43aae67c5bf399d73661a797f4a293236c8a45cd7869e6fcae6ad91f2195734e1a9942ab9a3165ca30910f1405733e22992a4aa6b0b64a9a5b938b126e4ae4ec5850ada6ff2dfbc9f902ba079cd8050d9aaba3fe2bc2ca032bc25e12da8ca03224647e2e65c1992ab56f6ec348a7737b56c96d928a02aa03465ca8089fcb31f4c5cb4693f7085a663c4fa5bf5b73a6fd42475cb98b8e471ae61d7b30f660ad2a16c45530e960eea6b983aa06740cc62393b12c02308460f8a6118914c0e50089f5088223029c4ca0111761122835c50f12cd4e1e4fc938720d541b6c8f906ca0df27d401d906eb86f1ecce1b5b47b68e27f2d21c20d34856986d3089fcb4632b34d185ab5818e6ad2dc5db8b140551ae427946ab6bf0d64daf5ae7832a6b9abc6c84f2f196636cc689f4afcb1d54bf25613841e584ae05d0373815540e7c49502a10f421c9c45bcd9f0a6f32cddc7b3337571568439c54b027604c5015883b106280a848c86521215d5e7c39756b33b3e0ccce5c7db8fa2802df8c9cb37e16f2e3ad9bcab7436e844fd5c2fb85e27ea8f1c97513fd6e46dc88a02b5776aec5015a91b52227d2bf9cec92fe540ae81589f6b6176c2c4fa54c390aa530aa5bd4b71405525ea4b8a02a27f44fc50158bfb17e280a990d32113fd6cfe3e59b3eacef214cb3b5909b036147aa26ca0325ba2b24969540f9336280a8eec39523b9704e03e9c12ab2321c4ac85c11b82227e2dfcd03b37f163de23998f6b1bf1e4cc6f5b29841a6ca2bd4c8552f514bfe216942ab97701fcb4e578faf1e280a9f4ced71da654cadeccedd1db254caa03c9fd23da5852c83c421320e0824c9f583bb0766c72c83c9ff04120d3c4fd84210846207cc839407365e165c2ce897511ee7224c4a894f35a627e42879947311e5c2438e910f37b2464c4cd937d0ffe3fd448b887727d253baa03c9ff320e23441a7834b06a208244fd840b08421064211881f12ea23dce449895129e27e42879947311e1a0cb84871d221e501c7da8a01397627fc7da8a01391227e447b8975129e651cc4792ff05da25d4b8488f7129e1c748878fb5312a72244fc99470a1e05bc7668749140227e4c6c940f289a055cb1f931732125024cad944ea5ff3fe404b9294b9775154e6691c13976572c0b7815533524bfc8f1963ea5ff513ca4c946f20760bf4a0c8ffd290a4bc497c92ff23a60d7416d93032f923d9c8175407869e27fc40f89fb391227e4c4a850f06960d4420589f50072501a9f4cfeb27d1501e4fa89f9280e50b47fc5ccd94020c7c1f397c8a97f21c4a5f5907869e27fc104842113ee641c211841313f650e420c8421069e08244ff881f399a730c4fb82fb3972732c7888099259e474c8fb9b5111ee7224e0b894f21b25eac4fc83df1e96651c450995b1ffa50640ae9bf725e258fc1ae9abeb20f641ce4489f8b97327dc04c9b2f0b2e16748fb88f739125c244a797ab13f21c748879bd937de4b5ce5c97af0b0a24a4499902d02c27274b0a5ccd93fe23b4e669b2f0b2e47dcc4a9709363a1c748879bd92b62245c9be5ccd93f627dc17d8099259e474ca1c9cc323ee705c7828f4b372e3ff2e65c9f705f60264a4c8273388640b48fb9b5111ee6b844945cc991a625cc8a45cc78a1e708ad03da0713ed50e6a1c89f6b98b5064d805cc393ee0bece5b5bd9a21e6f62e60db2f0b2e5e2ae5fc59b0b1e6012e5ed0eb321972ee04b9294b9731ffcdec9b50ac9f26fc87296d12c9e2802e5bc9f701325fdac19c161058e484cc195cb59406273491f5caf82c272bae59c81313fd72c64769966b95f1434933541da83a27e2c5dd8bb140572b627f8eeeb17744ac8975aadb55a280278fcf1f31756fbedf78a02b13f2694c4f5cab864247a2de1dbc31405630e9369c8731855a2e4fe82ed2d155afeb5f8a02b9531f049705ca794020c948ce5ca5902627fae51d7b30f6a0ae28e8c581063a47428bfc5cb22fd6c467e29b10b9430c8cd755c9f84ee079c97f5c9d89a2123ae4dc1610b026054ca85b6988ce3ff48e7832336d15b3681696ccb86f1ed4cdd9c369eab1d244d692dcac5f280418f962f1eaa5f22e4cca01064a505ae4bd73723b56ab618c933cadef5bdcd568133239d4fbe08e93eeb92b280421780772679540e37f9502b56b0b24d5a599d93fe25d4cce5c938a0a5ac2e48c31d0925723e5008573071e4cf2784cf151e1209cae46c97511ca5feae45c03506c9722647b9c68b90f49b47739050b90b1a0ce41c8d12051) (ReplayFast.packedGroup 6 0x10b44ff88f72f560d9cc8f836f2fea5ec44fd8383334675245008325055a0a9c14f8717206e27e4a1b900724e65dc4a219826b3475c943d589fd0f8e7194bb8942912ea4154cd1895b29de4cbc9af8feb1fea210ceae504193f60a7c15382ad05627524ead9d5f14020e0c3ae842d064a27fc47b97ab06de5fd44fa90412ee250a482a897529de210c423964f2f56280438b973f2fc6256ca2b87c712ca7572b27d4370b0249caeaed155304d757e4fa89ff14025894e1e989711a221c44379d5f120e713ceae9c0ababf5ec44ff962510e221bc5008325312e5eac1b3991f38163bbc1b797d913ea65cc45a9c3d12ea73fc4ad9a0f3abe73243ad89f50f666cfcc3598dd13f627f43e391ef2c9e6634a6a8f9d382243aaeafc58138fa492c8f4896332f575764fc991f2821756eea49904a61f04dc03e930ebab3110401c9410b377280419285810f6a66ec4fc850d02c23bb49395d558ada0e1ceaa5d57a8b25caaeaac5970abd6636e6a998cbaa70dacc8f927d265d510eca29442ba9f0c949385d4594020e0ca46526f8a1a0c94ca8858102c201fc8e7849aa0837194e88904133fd753686e9cf4ba930a9c1569d4905460a7cea689f724de0ac4ea289f53a9e27faea8d19b3061753ee1a93b6ba8f13fccf884f8ba9b0a9cea4856f3a9a0ac4ea2841d259a751c4ff59f7b3ee3ff2ea6dd4313fd752e18b9898adc700dcb715d49940675144fa9d4913ee034ce1a89feba93751450189ff3a8f21644fa88b93966464a82fc7c720bd751606380b913ee27fcea1c813390966160a99984ba8315b49318325127e126ae9fc81d21016b361919accad673ff4a0c80332d6574f6a9292f6ba770bcc0d680b93a730b4415f5d3794021614192960eba6b40b40b78ff9200651f47fd90dd21f974c6e9889feba6721c4437947cba63207c1a796089e63123c0b58f3122415e9e42c97a6ba5f10349fb9ab0b2f327e428292af02c265e2e96d1b1269270c676d9c30ba5702ecbd888a4b20b64145005d2993ee235c81550d58b264352dadd27d36b6664a81cc5c72071749e0d28353266174964fb868311a23ee2e91c9f9058e5072e90ca0311ce659ae8fc5850b0215bc50088592d7d7476325888b110d746e38b9c22ba27746481e9d13103a708ae8cc8f910362562e89d03d2336255ae8ac9f70ca623343e58683259566d6a8f99b52a657446e329442ab270854ac957258eaa5c92d4ec86539e964e640d881d32713d3e810871713f60bb415e52a9ac764aa4a385b2db65a58b27b1cf6d1ec574261689018a9fb3fec3fe98fca89b23b4a265a8593f20654d425d0b92ea6b42e86d8c302da3ff29fedd0f13f571860409c60b827164c1c3957eaa3b0e1c969544d935a5132ca5c42f38614c46039808926214d268d89ca0b853011c80f556f86b255ba976c34f37594fc62c2898b26954ab622b92acb09314148649ccaa483490480a9290a31f145428d8a0cba1f1a0ce8785c72f62068c4fb82f327a555de28a9b92b6bf0bcc1c385c708aa6d7cabb52fd9e924bf2df8db2f139a6fc48c79848ab2f3fe4957998aba1f743c50187a72f621e8c34186890d1619dc4fb90dd13ea0b34ce795970a021e9c3448a030d16437434189f73a1e19dc4fa99cf2f621e8c3d49bb727e21a24501868b21ba26b4e2e820913f94fc690989f5059a27dc50093f105e6280c0d1987d221e401497689cd041227f2976d2dd304e6fac976870513fa4face81831d08e270a2acbd873242627f442c910f139a1c145009597269205849f8808104ae6facca5561983ce05740e35c29b8525a32e81c9f734d23fe4e8190c4a5db280497690fd02c61d8ca1b96192a3a4d24a7d9c13063a7052e87c5010b961e9c3448a030d16437433b89f50d0627dc15482a50b8216d415097b10f52068ce8793fd0d12280c34590dd376e280433b89f50d0627dcbd89d0d203e04740919d0b28326014a1394fd071615d4b4b54fd9402280c86e96bf225e659c96c858513fa3c6c9b783232d2e132c1c284991ff213acab75d0b8d12280c34590dd376e2804816867713ea1a0c4fb97b12b32590cb4c912f25b2401c4fe8f1b26de500c7fc53fda7fa19dca9a89f4a7fb280442c93fd24064aecd9789fd2912058404c96e513fe481ce8581610a02171c2758a032d7e1614a7e932aba17068c8779d0b140670d44fa81a3058e082445d90690d121a2ce7593fd3a12581c40f850102c200e4190836b1e9e3d5cd4e5d098a0205840d182c7259e5bfc0759d09038d743e4fa8a0321ba27dc2e085b53a1e3eec50093f12a6a2804501910f034674444fb81e72b321c144fe944f2cba026413f82810a2a7452e88d0eb1406443c80289f714020e2ce3b8a033a226facb4690c53a25745e4fe80992c297456e2c8a0cba1f280c86e912f3a1e4b62e89c31d34d174462c2982738ba743ed979840ba1b40b43448a030d16437433b89f50d0627dcbd8804903925664b219699225e4b6480389fd1e364dbc7fc5599a5da43f4acc5d0b8a0a00e49455d09839227eaa7ecf5329f9741e2c2853725b9741650197d9070657745005d0393f6065c17d804925697406501856d08d26f72b30d5f122494b1e28784ff384573ee3018611210166664ba9998ad4b10b4b525cf190ca232c40a9cf139f622c2ddcc9f720760bb4ddc92c6b9f7)))) (q (q (ReplayFast.packedGroup 6 0xa7c7a08a0308ea2a3c23b91cd13ea3b84ea189fe9dc328048b88387064a54b44fe91fb0f9616242c89c0b13f269443d989fb2b3a5a7498b94592aa210e488d9805323e523ad28c9f90a1a2a3cc379a50b8171c5cbf14f419e82204c4ff4f419e8227d4e8f9d49054e0a8cbd8829f2d7a2804e05946713f6522477089f52f624c7438b97e30f8e7324ea488fd116a22f4e2790e537914c76cb989fe9dc33b84244931d21d64dfc277972513fd4dfebd896bd14020c94777989713fd4c7638b89f52fc65ec4b5e8a01064a4c74a2c937f27ee71c4b1289fe9dc327d4a3389fb29121c5cbf196bd14020c94e8f825928b24dfc9fb8ee1064a23f487599bb12ea27facddd7fb337613bc7774ee1b8e258944ff5c0bba3e702cb9289fe9e873d0c7708ff8a6ff22a435797309e83752406180bf255e5c944ff596193f20584cb0559d93f21434ace5c4fba9211bc4ff972590265c92aced59d13f1702eea48a8d08de23f415682a7053e27e4cbc9b7902c23c0477c8eed04c609647979bb720832804875969cba935ec415382b13a92207c82089f70172034ce059c4f1401702ee0589f4b89f27fc82089f7017227d406982b1054e6c3ce1a9d49103e41044fb80d32f620a9c1589b0f389e1d2419280b913ea032477082ad05460a7c7a082a70562752482089f7361e0324e4490c9055a7524e448a7f103e713c1539c890e9227ec9bf99ff1e2e3c6c9349263329d3d064fc850d12ea3d044fc850d0e920c9440f99633316055c01b835f1e4649a4875995b13f6510cca74f419ff243248038f4139ee5c2447b8ffb13f65fa48879c9d0c6e444ca1b9159331e632c875595b8ada5fc498b5d1193f643ace4380470a365f3caec537f92ea512ae27d04113ee034c05c89f50192752440f82b1055a0a9cbd89c0b14020c942c093b7389e4dfc4ff9c8914fe4324cff8159205a499c24d88e7127e25d44989d1113f54dfee27829f2f620a9c15682b13a9241044fb80d3103e02e44fa9c0b14024edc2c0832513f21434e57816126fe126c77688e7257e24fccad835f2f923d04ba899ff13f640b4e88918513fd713e14f97b1054e0ab41589d49208227dc069881f017227d4e058a01276e03241519c4f13fe4324e4489f91dc649bae27d36d13f5702e45c96bd114e2174d92504193fe4104ea4881f2f62108c4689c852c1222a4bec93f738165c948648ef9394d5c96e1e9cfeab3b50dca1390eb006e523ae05c9ff11a25ec4ea4881f0846410445493f72c1221bc15682a7053e401488789ff0c2a57d4e7b90e338167214500959d200a721450083252c125f64afa947d2e4a713cd1289fd13ea647ccc295193ab9702e8029963323e702aeaed20b2c21410615382b1276d598e31e8ffeb26b27dc0239934b61f6c3c501559d8f625674c325d5b94065c64814916114013b8e4fd81eb291e3b8c8c45d558ada4352ea4dd49140216044ff9d551406756c4fb80d3017227d406480cf3a92280415882ad054e0a7c4099111064a23dcbd5966313f24104b3189f93aba756c4fb80d33aaa280c47b97ab05620ab44ba829f3a922804a968325017227d440991110192033c15382a32f62554421c98c711524684e31987110de40dce7f895b312271d450188f72f562804192942932ce1d54ac7981f1fe2246c7f78fe913f61264c1891aab2cf415447b8a01064a27dc4fe809931966fc48238929121e40b424c944f38666872e3ad7512b2e4014c569963205a443c48797db105624ba820da351dde41044fc8a01064a62b40ab998b25f2126c7919c751eae0e2ccb39832a0833fe41c29429246a62ac1e383c921d60f048209b5537e20574934994eb063133c808918eacc77574ead89f701a6755450188f72f560ac41568975053e7524500952d064a02e44fa88132222032406782a705465ec4dca9c8909221264c488f2d2cc628041928a0311ee5eacdca81590921598e7fc9007070a6264a1490552cc66e542488163093227d43da8717140623dc4098755139a60c491f914d24365d5c3028fff201670947de5663b84e554421c9c6313ee27f404c8a0113f6598c81681d512524b44c6b9bf0acc727ec4fe929f289e163ce19918f1ffa3ce4b315d5dbab627dceaa8a0311ee5eacea48a01064a032406782b1055a0a9cbd297513aba6e54e44849909466242b27c4ff2ab575764fc998b02e227eaeaadd491402756c4fb80d3017227d44ff838705620a9c40992cd21aa5ddc4ba9d5513fa157cd9780c9019e5ec419297ab3aba5544c6388a9234221bc81b9cff2c9e204c437903712b673fc46290e70eaa1ed4dca896512be1eac821991b0f8a058c5079bcd1286443c4998605105674fab27c9f92c9e40b4ac4893120aa75040ab977eac9f0a9c1589d491402756c4fb89ff070e5ddcbd582ad0abe6cbcd6c943d208e0584ea05d5d93fe756c4fb9d4914020e1c15882a72eee5eac192855f055a0a7c98b98ab291a0f1ca1491e91dde6e547fe89f91e466b62cd1c32506de644ce6359bb8a1e13fc4ab5041a3ce4a5ceafc15f0935756eea48a0105620a9cead8a030ada5c3aeadc9ff1026752450083253ab627fc15882ad054e0a7ceaf842d11ee5eacbfa8367323e4104cdd875b0eaa702c4fe8581200e5dc4cc29272b3770a7c15382ad3a92756c4fa82b13abe66ec8208a01064a) (q (ReplayFast.packedGroup 6 0x76f44a75dc3aaa210b4cb952fba5f64142ee0c3211ff9624e4099892bb7f443c8975553832a554aedec8fd395d6ad61799ab4b21b065488357d18b965f42ed4c8f7242561f6c3e88593b526432eddd097172a1104040908d175602e4e3091dabb737074d4f4fbb8b963eec95e5db793ea19dccf15db5b65e14fc96c588fabe2623aed9d907337976c68fd8a9322094dfe7c38f8326fd6b061739ac0b8df0d3ce375daf91a257d291ec9cd0e8623dc878923cbb5b45644688f80b44b27e40ad9a2504bd76ae2c28573354972ee8759cbb1ff976a61f38a00bb4f27f40488f0725d17576eae89f8bb4b40dc4a75c4d93f671344fe5da38f5e1edc5074fefb65e3fbac7ec80131f97686286871713f1621e16785b30a22621aa1aca01072a50d2a3ac48128e96a9e0f3815b354d601e50192cd11fa11bce7e4fd7b51222e4c795c77870e3fe481f9c76a7834f046a48d54b183164cc60595593ee1a0c4ff88d132aa58247eb9806bb3f27fc46887ff32524cda9d0d09727417676079901ebb370e64c115705909e5c12ecccf471ea20f8ad54d72735de6aa491c5b53987a6a5ac03c9f7300e6d4c7fd5d97940240bcb464f759eea27f2ecad08d212e2eb43358b96bb2723f447b9948a177171485d5d9191ce61b2a40d907290164961a99924a9bb1f34a6e5d8f9ffe2124c895ce9935a239c7f84ed79db63b7476b856d39d14aa6984928b255176360d180d333d64b0c4fe59e3b3c627d28abc9f523de455ad01c975340561fe4fb845530fd762e984963b1de176263d188a4bb0f24b4568892abb0b280c2c984692285760e45c907cbb03323c6525d7f9406164c1c39352bafb6bbcd295d7ba3ea7012ebccf451156219cbc85c2194060e1ce104f15b86a27fa783cf071e2a0f7aebbc7c50f5575d6a3e9bc4b36b616ccda5cbd870672f2eb9ca01070e15ccb4e51a9b456204c8d45d71a06e7322eb7c7a50eba1d6ce64549b8632526aeb6c8b93ad718fc3515d698ae666ecbe3924abacf204c4ff5d658f665f94eb1c6372b2175862208a0127ee216445551f9986a27ec4fc8c2123f1704640a9bc2ae8f2164ba34f9da05222e440e901d11555dfe4fe859730815e5ec3e83872f2d7096a2e9b6aa47f25d4db79444b6ab25d44098958af2f5e5c500512992c644a2c18dccd34013fbe4e69840adbf164cb6f5b49b692280a82fc7ad20bd3fc6d97859725b9659e5008383085a7332caac9f70f9665529b5c85b26d571d649d893d33913b8e4278ee3140157b64fe8175390e57b4dc78f073a19757601b81eb25ed68967958f2f25dd49be8e9981b22026a52e7adcf514053b8e432886929715cceb9989fcb1971ed4cad54439f5a4c92cadc71733053c8e381893d11ca24b2da2db45140154fe3e5953eaeeb15fcbba547382de51cacc5c1ef0e6a27e2cb1c7cb2e5d66ee76e8ed913f2056ca0c99fa9e2f67ec0f589f8a6ff40dc7a05c3394025cdc03f9c3326a13c069f19070af8f143c4b19454b2b3578c951592f940202042b99aacb4a325843db88bd134a4b82e53c9f70da223249654f4591522b1c4535c4f8dfa1ccaea4d6db2e414a269cb91972511689e38d9a26b39b27443e7897333995da695a8ffcb8f771ecbb4544da89a280abd8c2b1054e5ec4ea49c4f1e8a280c23a8a8f08ee5dc48e6975113ea27dc46699ab1402729cd28992f13ee280c547850d13f265648b889fcb25f64bc40f8f432e2a5f1c454592faf627524e278f45140611d423b91cd2ee25d444fb89f533562334e538a01325e5544b52886711525e44d9582a71e8a75245018a8f056211d423b9771239a27d4e27975113ee66ac8b88a00a1ef09dc87b592f94020c94547992f1e023be499e5a519402280c4fa8a8f34a2702c3e5917113f9729eea48f45140611bc47e87a51e8227fa7a2dc4f2f623d1405f8f0101ae3be406489f513ee219446699ab11564fdce5351f9aa2e46627a2dd491e8a03649579759389e23f4c3687a51e8227fa7a2dc4f3a9221947a29c4f10ca58944ff4f4593ee033cbac8f4523f1713ee2787990f4a7524bd8937f017e3c0406b8ef9019227dc78b87490eb666ea78bc8fd140611bc7a089fea6ff7524e27937f11fa1e942378f4113fd66ee4fa9003337e5e445009ca70b0261bcaa889f926ba22a488793730c0a1ab4997537fba924dfc06c92af389e1e9447e8f4113fd73268ea9cfe9dbf0584776537fb89e280c3ae875b3a925ec4bc8937f08e211cc27792af239a400476f89f5221e66fc4539cc914014dfee2787a53a9223f47a089feb9934fdcb1b4f458f4a752447e80cf255e27fc7a0c9753639713e156829f389e1c5c4fc89fb1e821434a1b4f41b89e27ec38b89f9055a14347a081eb36f13d067a080d93a92035cbac9c4f13fe034c4fb80c713ea1c7438d88fd1e8a3ed45014f4594027274500832524e5605ed979816b89f3d0406c9d4901ae5d6450192af1dc227fa98ed8c3289d3d06ea48f4113ee033c06492af2eb2280c98e9c8913fd4c767a089f73a9223f415682a32f620a7c98e89fd0132713c38d871d39a227ec78f97511e8a3cfc9b083d92b3a45644ff9cc91401713e7a089f7019e7524064975914064abc77089feb993204c814531d93ee033cea480c92eb2280c95788fd2c7e21c4437903713fe3b864099cfe9e83752415882ad054e) (ReplayFast.packedGroup 6 0x32b2d94cc212c024ec44fc90993c4669fc8469b29387a2eb2f0fc9f9059a0abccb05e11b78a3084b0093b121327842de2dbc5186a40cade2c9ff27666f144ff9e1f18da78249e393bf195a508c6369e09278e32b4da289fb2b02280cf0595810e7a5afc50189af3209508e64094232a15787e4fe9e15278e4efc6569dbb18f6787c9a3908d212e2eb4ed68b96bc3f280cf0f9a39211a4d1ade2cc7927764f1c9df8cad383a6f14edd9b7b1406786ca338bad211a4d1a9b9c81726e56deedbd85c93c3676ec10a952f0e2e2eb433487cb2fc61d443a991d526e65cbc4fd900705926234c0693792be154be846952f13f6673c60f5b7b975642349a3588d805e06ac1a8988cbc372e5c84b9346b2b7234434187171026656ccb993732bea1f3c45a88bd20965354507896f12b56f166569dbb378a32b4edd9e1b1026508c9a3908d212e6dec5d58b970d2a5c52f0dcc81191e3294f0d908d268d6f165019347211a425c5d68b9711a21a0cde287110e2a491c88795910d2644f2f0dd7cb2b9e204c65682c9175a2eacea1868311a265cc05c8a012e324fdc04085733c36476ac41d08d275d68e64098bad3a861a0c46897193931787e50182090b92787c8468bab347227eaed6cfb53209508e38b93473653423484b8bad367e2e5af05c8592e2e7262ac0c1ad0592171cbd8947ebc4731ecf115b4598da78249e38cad368a78249e38cad0e2e4efc63689ff2b02782c4fd558193f668e4de38bad2b026ca44ff93c7195a508c024971710260bbc04c9dad39022292a11ca030a7a151c29a82af05de082404c942331056ca6d949e213472204c177871700920264ed69905390240a2f10ca030ade5d64dc85581a11a280c05c957b04120b24a3f98730356307ca978c7b250e31dcca18b972df26ca4c095b45b78e27daa11c16f284608fc1395a39940602e410482c90b9268e4da281ab219e6ca4c095e2398ee4a1af05c0b9059231b4f059e23135e2164ac05e23b93228042a6839f072a788af05d9693209788eaf8947ebc3b23b493a5e09859231b44ff9e113c120824f0e9e230172782cf1089fb2b6e172440994cd183e54bc84690973b2a6dec5d68b973c2e4fdc45c88d12e9264bcaf85e2193f6643460f952f211a425c5d68b973c426352f11cbab211a4d1a9b9c61526e56356500844131a978867da8a02bc3f54bc4fd9463183d7876de38bad211a4d1aeddc9fd1906465cec05b45834e51faf09c9fd19024a4cec05715842a42345d687cb212e2e5ceca82c932b61d443a997912e2a784c13c9b44ae2b425c5cb908d175a0b24f099715140211040409dbb0ae6786e18f933cbc331cf47c487110de66f32f0bdb292e2e229c45c92371401785664189fd2766465c9dc5e13a0525aec35d9372bc234ecc63d93babc1f1434b0c5e0d91ee58faa85cc7b191e542af05ccad278e02e4f0482ef26cd782664089fd27664ee49dd929318da31e2f03c9ff333a47544ba919b129d78162c2856f281d3f6ebc8895aad5b5ab410082031fb54bce4738ff0b1933ca4c6492f29e0b27dc0478f0525a14476163911ca6ef05c49bb5b0b859a6c2ad89d3792b95430e816870513f627f417690c2a71b4e34d8951d78722475af01d20b32a578064089664b333473cd0e9998b8ff27ec81d902d38fd72ae27f9caabbff1a24b4c97912cc93efe5008325071e709aaffc4772cb16c4ed8995feb6033b3c7639a7d38054a8e4af92a2b03b607434189f6b03b60744ff5c0193f2055c0c998ad38026c02ed2c8f70eaa1614c13967510be28028d9c15736013cce79991b2ad2f5a5c500581db03a23dc4ba89fb3b4a20447df867713e97696c0e88f712ea1a244099da49f7f5fecaeb4fb79f6e3efc9a25dfdb7ee4312efdc56d1dae6b34db5581db03a19dc4fa5df992ea77e2b4bc3e72d2d6076cd889faa4a34944c0e8e40bbf324d449484c309314a9628d92a4ab2f521cacb5481885e5202b6bc3a1216a4324b6b56578ade511c50083870102595a7a9cf530921541e1079506bbef171cdda5df594020e0ce665dc5832a62bcbd89dc4aea701cc0458391043e5d4a8e0cedb1da60b248e0807b04124a6a9a0c7bb268177ce40f834f115977c60a88165090a4c7adf4ca01070e6fa2cedc9f9063e1414ced59e5b3ca280ae15c9f5294a70aaebbc73d0f5a75daef7d9d93419510ea219336bbdb280c82590f8a8cb27f439e87cb28c977aea8b89fabbd3171cb685b71a0ba6dc2ef3c9f7011e3c14ba7565393f660140cc965c9dd73bacb295717ae2e7796bec8a02ae93204cb8b83872e9222c284dd7b50cee0aca8ecd1d91a92426ae4cca0108827262ef1ca030ade5cb2d1bcecf1d9a1724d1b5de19d9e0c6cd17521591ca4852c72c9d531c9467650080792339777e20083ff300949b61a785c509f149fe890927f24d957464fa808108820b24ae85ddd88f2171ceea5a6b9d9e3b34d355ddb83323b7476c8ed50a327112b3ec9f50cee59f2bc5ca03376e2b4cbc55dd98b0a15b4e2e9dd7a1ba280aeeac2152dbd774e2e597d4bba3273c8f2d12b25b155a6ab491e4bb9f47748e55dcd8192475aed1cbc317825c9cb8098ccb2b31ebccac9da2bb97516403a90d2abab3b647698a01085a5752ee4c79104fa27f2ee3cdad112236bab6fc3872dbd6d06a7d9b40bb8b1724c395dbdb52a))) (q (ReplayFast.packedGroup 6 0x3e1c7c58f8d3872443c4fe966f2cae6d847f9891112ea3f527f9c9ff1f0e3e2c7c69c39065227f4887965736c2607483488770b0a4fdcb07966f139a23fc3ff846f10ee3fcc2c2832909fe410c4ba849936d6486c4a182512f4578fea1a9b88acaf27fc7c38f8b1f1a70e419489fb0b8e401c0d69657288e13fc2379e3f13fe595ca2389fb035a3e347c3910f1f1625d4e1c8329101e401cecf91d32d3e11bc27f85c72d8a40fcb2c97e0ad3f6d744fa5e3f93ee78fc4fa9d4706a657fce395657acae11bc2e389fb2cde06b4500856f13fa27344ff8f871f163e34e1c8329101e443c47f87ff2d3e13fc24c9df912ea457490d902d36d6250426494d93b3e4f848e9851b05ea41429f0ca01070e0ca44ff88d129de510c91690750fda4f844258fe533de22b44fa97b5088252cce849d96a9b328044ff87ff2cae11bc4fd84ff12ea27f47c68f872cde23fc7c59c39065215bcdb59acd13ee401c2e39e3f13ea13fc4ff880f1f1a3e1c88794d914020e1c27f846f2d3e15141158229207e4324ccb9c271ffa410488896071e1d5366a6c95ff2ea178fe17981ad280640fcb675657acde08547c68f87221e27fc4fe87ff0b8e27ec0d68a01139a3e2ce1c832911fe401cb2b89f72aaa0bccbe19751059677c44ba8387318e24a4be4902d3a2179061229d72acaf3e347c3910f1f1670e440788d12cae5b844fa566f8ade27fc7c38f8b1f1a70e44fd85c7200e7774500966f3c820564f1f5e4186a606c4b275e3fb4fa42d486a59c390b2670af1ec4413a6d63161c498c4bc774fdc21688aca2df27dc466868330231f2cc085371841a4dc2bf7c9732fdd5f562e382152faa5f448b75b0bb61627d2d23c0c90426691ab0ac2bd14be0ae2956c59b255961ee28c987aa95727f4a559614bc7327e40cc850528a978de282926ca49b49344ff5e35869e7562f19cff928f605649335e31b36a6972bbcd7793c5f35246a85e2d8d065f3276fc9f9058e3b7af15c9f701323b92e16cff9255e70b2eabc9f5323e7354eab9568bc53068c16382beb757025c1c49baaaa570a04266952abc4f280c2cb9acebbd30884ef4582580fa583a773c5c708de13e2ad4c9fb035a56a47739824baa32074ea89790a68b4d14dcd9342acf36a04b3c5c2993ee047ce1459d7abd6675c8a75e25a1264b4c10b94acb1ab27f404c94ad14c65702c97da6d024e462af0bd1d52ff5425e84b99af186a4e82ecac0d305e60aca97dd2fb13f556de4fc850d26ad7886eef9418a3b70ca41b2513db65e165449952478e2e5c56aeb89fab01b6484a999a5ca3cb27348f2552fb60e633cd259e1ba32e518adbdc42f282d4b76b009883275e307c5d58b9505b264329cfc9f71756570c9cf5155b52e566c846526ba4d6455496e564b93ee0becb2558af832a62ba8e3c597238d68e64d588592ce96bd6a0c9af53b5b50641f783f530094d1e18f9ddf260148ce4fd97cf2cb9666e7c189ff3252666aafcd5f90f6a48caa85ca030b2645caaf2d2892bc9782e9d09a5cb68b407495e5423a16a778af04cf093a1969fe46588671149518e6409a5cb7771464ddd5b29892e29dc2495629b236610cb145db993fa320c8cb8c8b29e55bbed3296eeb7af2164501856f37ad423684699af186a6c12ef5d39d34ca77ac60f53b5a76a76e2829d39b25124eecf099052a7834e6c94493bb2bca414aeb4c3873ad171ee4759c7aba07740c4fd5bf193966fc2cc7d98f14014096c419024aef335b4bbc5b319ada6cc28e4cd6d23915eeebdd93c0a1335eec6ab57b9af724f02da6d7b91aad429665190a4b497328cd255033a06631e2f0fd03318f54ece81993b2a7634ec463c5289a76231ea9cdd3b12765650eca1939aa733650c9cc539db28631da84bd09727394ebe84b93aea11b42349ce55998e9a5662db8d2b936e172eee5d8a00abdb57b44fd56b3832a5aca843d0872511739e38b9ce6ba1b74344fd5c2b9d9e70aaee8ddd114056d067639b40ba9b75345015d9f9f1a767ab27c4672c9d53f6c9494fca18708ac8615e0191f27802ef8c1a93be168de1159a36bc472164d0f587d90ca61f2ec6c5cb3b196b6e4ba9adaa17742ec5015d91bb22280aa40c3832901701ee038a02a1ef43dc4fe4f559eaa280ae9bc9af3a6d75561c39d54bac310cceb0579787325e5a9f7d3ef13e94ab617b92acba0b0e64e825329a652280addcc2f3377173ae10b9ceaaf4f5e9c5015a9db53a280aa81cf8d2a05584e2349612b8976cbce255bcd8eae6f32babcf852ead72c6e588a02bc1b7834501537783264dda8ebc0cb23ad46468c889f6b14362845015997819e0d4c0da9996b4d70e6cd355ddbbbb627eaab4d56913e976c6ed88a02bbc33b2cef05887887e621ae54c965117a72a2a00c64d0ea65002a39c20b28e54f9647e93e4b33b3e14cce5b4390a26d0abf9c1a72fe5530e3a094c2bc2340748c95b778b8a6ddaf0ac8e738b95a5622a9694bb734eecedc5053b53e414aedcddb920a56f16de28c212c024ec4f0a9bc5184258049d89e11277e788c4ff9bc53c224f1c9df9e1f195a6d346109601276227e44fd909918f6784cd94820928c56d36de29e11278e4efcf0f9b4d1405788e6368c7921327072f0ade15277e579461096012762426463d5b4d984258049d889f913f64264da69e2317564234d3f5e1fbc3e) (q (ReplayFast.packedGroup 6 0x42dcc585c7f93fe52ccaa891a10cee229c4548a01087e29d421c917d284e07a4416882b38fe14648c7999f1f3615d49965c7fa3a671fc33b9551115220b43e589f738c63d1481d91272bbe119c99a9364b33f273488790dd333d4cd604a9848ad0719dca599551140245f421c843f13fe2804a139cbf10263d1445491590d725a0aecec0e33b3945f6a599551140240ec8e9842d088245f40ca91892242606c816933523a640ec894819509ca43a299ac9ff11ca19dc3d99971266a624c7fb882b118a258449791bd127a5e4c997863d25d557664108823115144a68be94b31402110421695510cee40ec3d991d3225245f481d91d303325764874918913fe40b4f245129832a4624890981b205a2394894914711ca280421695510cee65c4c49882b121e24ba8a3d147346245045005a3193fa1f2c3e287cd344e68c47d197912de218dc30f8faf3c864ccad18c8e5352a22a44ac8fa134625bc47f1861f265e42147d3906ca28f239433b87b33b0e3e8c40d9147266618dc9c29790bc9352cc500842d2aa219dccb8981b0cee52ccaa88a01085a10fc0cc851b0a2a7924e2989fd0f9a1f148348a030f6620ac4629b1709c268c447293f125c2456c4975c539406280481d91d3256a165c4099c52bc9352cc500843f085a554433b89ad11da7924e2e89fd0cee280481d91d3256a73a44099c52bc9341a4f2488252b11714e88f88a913ee02649479c5321d604ac817517da966280481d91d322fa065487491892242606c8168f7d2076474c8be819509ca43a27becf7d032a1434220842d2aa219dc3d99d8711ee449c40d8fa3228e4ccc31b90371ff60a84acc4f7d940627fc53a8f7d3036554433b91d33b86204cde9867713ee204ce31903b01325ec49675bd3b7a61e848da4f6788ee62b2de9c50d37a615b4c8d98ad1ece493c827517da966280481d91d322fa280c0ca91892242606c81689ff224f10b433b955123a6770c409997113ee718c41591273bf145f64ff867729665544500842d14ea14348be91d3207606548c490e9303644848169bd320e2770c40999711e8a45649a589f70ada14348b8999534460264e70964b044e4b3c7a198d6a6974d2c3d091b4a6971434de9856d323662b49a58f67209e1644927d24f0a466422838c9ff102679228a3cfa7228e41c4d10906cbb0f23dc453894f2e123e84887517d940215b4286903b23a60664aec904308de43a48c489ff205a0574c8d9ca5303645f4f2498eea2fb27f43e589f73c9245f4d9784e732e2718c4159d8709a25ec4e0d939522c9792645488a710565622865cfa721953d5650188e71ea93c06780860ea70b40dc9c24f0fa19213e2f22ca01064a15b498b5e43a10a41b28a3c727228d6e16dc2906cbc8f02e480f5c3bbaba70eaa59c7a129654f8e9f19072a96752cc47e9e4723a6280419297b108e611c4e93919d1ff1791e7a089fea96752ccf2394b3032a790c4729e451e1d791e5018ee113fd4cf650083250ada4cf2f22d81b2251790ee578a009e1f1434b0354b3a07652cc78794b3032a13fcb034f0f94063c3c4d688e738ba3d54d9789fd3c720824c184f0fb95e2802b03ca0128aa7334cdd8573397552ce4ff8a01372a72bacf7c4b1096e4bea9f0c9fb032a509c8c454d9a046537aefcd7b129bd5f8646a88c738d9739640f9ce5129d46ee3e687c5237545d64fb808d023a45d2b2cd75909313d1e7a38f5133795b167798f49337968f6c0d97fb3479481ed9791c5240d5a7e8ac84552e8d563647e994709e2253aa43c9f91ff2521cac655f99f0a3e1cafc5a3991ce68e28f8c859133951b63fc9c5f28da47c2d02c5c53409767e0929d6caf4715bcbfe4ff39916595e8cb98ceadaf31b4a97586d91fa61b2892c9ff0ffe510ab05c0812c154cb698b968d263627d4a2c95510f664cca9bdd81d2d7d6d864fc850137ed705e4ba9c16acff456446888cb2cfe3d2abead62513ed723e341842f27ee65ca88dc81f22b2104c4525da5903e4fdc20588a6a29716242b19352a38f784c6369c1cb69b34f4da65d6b8f6675aaa77c56d332966f61ed8a8507c172e61c39cb8a5b725cc4e892daba7316cce9c4f8d8b927652dbddb7b1401541e4ff87ff13f6541c7c699bd102225d4a7791c70ffe11bc1a784ff1f7e2164bd788ff12ea171c80389cd035a751c936955b13ea145428d914b311249f4017922d06f669f4c239da5223640c28e3d93113f9446e17296ce9f7f28042b6842d1f7d730e4fa94591df6730c88d5295812a4a52cdec9f72a0e171c1a799bd2a0e27ec23789ff0ffe171c4fb91c710de5ebc1a781ad3a8e50b450059bdb37a27d28e3c9f701a6541a92acd3f24a978fe81d87cb05653e36a8389fb13fe401c7c38f8d221e511ca4e8a01085a78fc4ff8f871f163e34e1c91c713fa443c3ff88ff13f6541c407971d288e28044e6949d071e10b4be49c8f28b202044fa97d536c224444ba89ff3bba3f52beac9ff2fa25f544fb88d13bba0fb44ba9443338a67b4cd991ef26f62a9c996566fa98e453a8e3c9ff288e2804a83820f071e171c8e3550793fe171c4fd9507035a401c7c68f87221e203cb37912505da0884b6789f531ee5d444fb88d12dc1541eb3789ff1f0e3e2c7c69c390652443c4fd85c7303a41a49fb859708de13fca8398f72df25b5c4fa566f93fe) (ReplayFast.packedGroup 6 0xc942b69e45315678827f9da651fe56c1ed329b06a1973ea48655ce780727352ececa013b3a03c407680e739ce4c6287ec9f708aa27f4d3792b92a1d76260cd819939fd656e42c9a1ea24f3e6c8935779a1325de2889c7ff36d577b686e92bab34b669440989feb34b66944fc9ded1406444ce4489fe9de725bc4af8952a22766943d989f90cee1c5cef68a03222628048e981ad064a13fc77987c70d561ae44ff88f721ca770c309937312ea656c1c1834f3b1243f4cd1976f221e683c35198dd2cc53bce4fb9ded140619dc0d699a50f6627e438b9113140240ec8e997b1064a13fc47b90e5234a5c5c77988f70e2e22f445a9bc92f6219dc0d68a01207647dca2585811e416f264fe87c50f9a6f22779dc632a1e4b3c4fe8095247a6a94800976b0b0a4abc77951a593ee7834ab8950f13f943f64fc903b0f421f3c50187b33b1221c488790dd200a43f437990e5205a448427f8a01064a27e4aa888bd116a469499f976f233a4322ec4c4ff14020c9433b9d313b1278ecca696372ede57bc07a935e9de7474c81d901f13ee280433b87b31e42610c4fe8ef33c32443c7cd932d07ce43ac862812d265d3c8680f89f72a1e718c7798f211e613bce5009551262e43ac7799818aae3456422a96e0b0333bacb5c5deda2262804cd289f923a61c5cef685c705620aa4c0c87cb0d7227f4bae981b236a55c49ba58198e2e60644ff8a01064a15b41c3903b12ea46d4d3191431fba0944b4e5dedb34a444cef699a513f219dc8898a0133e21f2ca1996d113f967c68e9903b334a27e48898a013bd227f43e281ad070e15b44ff99f12c9e435411595deb3e36e5427f8a01064a15b4237838713ee6fe44fc99230932738c4ba87170cee23dc4ad896512be67c4128927ab3e322a441591ab12866daaef6c9f9303227fc4fc8717140215b41c38215300d6066e4489feb7f30d3c21694149fbb0f0c1e592cea22719dc45c91130f961ae44fe902911622164f1351138cee22e431f903b23a627dce319113207666944fc8fdd0cee22e44fb9c6323a65ec480f9bf93032767c7cd871723363d044ff511394065ec480f92cf3b3e444c7cd9dec9fbb1ecc33b85c7035a5fc445c89f738c6474c23784ff2f62407ca879d9f13fa3e6c7ee84ff08de5af442c98d933e249b27eecfdd21e25aecdbb834f282a49b4e0c8429086204bc8c75bbf93fa02642cb9bbea1d325d4b8459a5b34a43a4b8b87b3296618fc9c188b90cee6644bf88383081210645019603366d43a6a5988b90cee43a47c086ab0d724adc842881313fd421621988b90cee22a27c0d9a50f6652cc31f91d3207643a4ece9db71f3619dc45c8f8120e6187c842906d370a746ca59978b0332171c81d97b127a543a6a598677117243a435587cb0d721acceb592b713fa60647cd9ded3b32204c4ff50e9a9666694bc589f721d219dca5988b91f0240ec8e99c6339c259f41a8834b3422108c4ff8ff9203e4014ecf8f9b370a41cc80e861f11624214416906d0e3e254ab3ec9f721d219dca5988b91f0240ec8e99a7b3322215c81b9c23370a59f4ecf9e46b9c373842e4941513ed7386a5988b913ee19dc87487b32076474cc0d97092d763e6cbd8967d360675b2eccc8b90cee524445459a5902627fadc2cf9b0e4e6e12ecfc8b90cee1eccecf967ca1d352cc45c867721d21aac3e586b9256e27f4bc59ca5117219dca4888a89f033ea47d39d6aa1d343a440989fea1d327dca59978b21d20d3c2e29414a1d352ccbc588b913ee19dce3187b30c7e4e0c8e9902921d23e04a0c850508de0c84b088f57334943a6a5986772d7a5e2c0cc903b23a643a4ecc834d06a6137c271903f0ade5c3aeccc677296640a48e9903b13fe20ac0cc90e9303622e4453885734f63d14b5e9d992f1627dce3185050f6618fc9c19ce113fa5b1c27085c72706602cbd89b4b33ca76dcd978f9b33413e064fb903b011e3e04947973938317666a5988b913ee19dce31850503321ecc31f93832076474c8c489ff3bb676641a792a12b5e6b72eccc8b913ee19dce3196bd2052229c7a28a0313ee40ec8e991890b266b744ff81eb03ce50644168f4b065e766404a9a4530f268d4aef9b6f36b21434c9b53838072647cedb5ce193ee4ad4e7093832c95577eaef90c8a96719dc50094b328565544c3889fea85750ac40989fea8572804a5983872e2e40ec50183832dc21ae44fb88f73c1a60a44fe942b365e0264d39542bae2e0e1c1c19e0d13fa05bcc62942b3672207cb705b39a2b21ae44fb8099367170b61929cd3385952ce50094b3085a5a0c40989fead075a0ca598a01087e29d421c917d284e07a40f681e703d6554433b903b23a63d1445491590d723fdc4fb90b723c6280cdc99ce107c63c14b4889fd2832606c3e28f4d0a1a27fc4629d8711ca6dac4ac896122b5761e0b09abea3c719dc8f19d86ad0727fc33b94b32aa245f45008439087e5a0c40981e903da280cdc98a0103ce07ac81d88a922b24a942dc8a933116410411a9104a54b07a40f68a03372628040f381eb254a622c820823523f55a0eeb3968313fa1f2ca598a01088210fc53a917d284e07b4aa886772076229c8d09c7f3162443ceec9e19224e4cb2ccfc871333d449e7d39b84b16327dc50086770f66474c7cd82b1265e4cb42e0901f0aea3da285bc1e703d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27d4ce789f6b4ef69dc4fc9b951f3569de4fa9a77339e27dad3bc9f5007269dc8e99ba313fe750c30a8975288e6e5421983990a1a6e044fe8597320e50ecd4c94253456066416682ed3812522c20b9da6a84b400c0ca9424b7036a24dc05ba3b4ee6e8c4ff9d4333b264fcde44f9b93f21c5c7cd9626b02360444fb5a77b4ee3eac7d38a01389e27e44ff8613271e27dae27c963389d55b6ab689feb4ef69dc4fc86fd0f6227e44b19b950e2e4b8c7cdcf9b1e0241bad3bca0134ee4e3c4fb5a77b4ee23944fa8039140211044ff91412da228028a0cf41228270f4c839410a28328041c39140b4ef2804d3b89fd1fc223944fa80390d065194de39bfb059a27fc4ba99cb0a1a3ffccc592f6b4ef4e3c4fb598bb3164c4aed0d96d28153f86eaa8a00ac7341b46455bc993fa1cf4d959bc8a68b27f439e864b0f124d128c8d0232321639ec7390371ff60bb4e3d4f9f9f423e7c3d556138d1269fae27c7b10e2e713af1bc1993c6d422e7c88f9921156cded9b901d288942168428fa923f6164cb09995b042a6b7ab09c9fd0732584a842cfa93ad747ecb019d6b13ee421410b873d29594216b019085102627fa892d10f114d3ea650091fb042a7552a9ec4692a794dae4fb82f32f62407ab4ad69513ed5e1650188f721d273dcbc25d6bb66e75aaca0d4fb02de565a917ca030da21b3c9355127b23e523a87ec9fd21fa27daa6cc2211e4169d63a48a02aa1f27dc17d950ea1fb0bec87e4ff399063fcc4fe52db91aa4b6a7e6c80312ea24cc7e69064a0db4e74acd9a649f9305549c0521d88de751aa65d4cb2439767eed19a86a3f747ec8e986773b3e3f24500906d34ea6a244fb845529b141b67e48a013b3e41b4501912723f553664fb80d329b1449e4ff863f0e7a19dcb0187b336ce632c81b85c913f2401c42b944513ee449ccc49b6333c53f268fd906d1f92280c2e49003245e0d2c1a8903f328148beb0191fb20da767c39e842d245e3f24501838f0b9214340ca98cb282a27dc9b596069f9347ec8368a033b3e19dcb0185c90e7a6d9cd9b922f0f665e4481b900713fe25d47e48fa91f4e184c89289f711366624db1932e9f93580c8fd906d3b3e280c1c7842d366e1cf4db38fa1206e27fc8cd89750ffe6dacbc89e27245e401c0ca91d31f920d44209903f14061724d7099412c723f84a494fc98b921cf48e9941513ee3f84bd89493266240fcd70522fbb3e1cf4b0198cb13f1767e4fe91fb3c4e41b633b91fb2c061ecc3a487ab035e41b4bc58a01085a27fc1c183253b3e48bc15085cb39125672917c7b32c061d2433b87ab20da474c8fd8fa1245e2734bc58a01070627fc7e4874920da5e2c50091fb2c061ecc33b87ab035e3e848e9922f085a0e0c1929d9f07d65ec4ed089ff05da641cd3b97f506de61d4a0a90eb07860f144fb92c5256a51b4bd0981b13f24c94ccf8711244a64a27e4d5413c1a228c450910f21d23f247e29bf912ea5534ce4522f8e925e2c3d986770f5627fc4fe82ed13fa641c5008383085a06bced083252fea767c1f283e921d605ac95a922f224227e47b58f2f28be7224df0944f231e0a64a94506da3f6580c3d987490cee1eac7d089ff20da0e644e69469366e23dc4ba995b221e59d42c29d9d0c264894a499d6538723f7c7ea506dac0647ec4fe94698e921ecc33b82ed0b921eac0d797b10e2e4f4c4fc5a77a2b22344a8751fb8f66580c8fd8a030e9219dc3d58fa134ee474ca345d9fa276095498b546994061d243d986770f566cdc4a6910f3c1a22944fe91592f620bb44ff88d12a1d47ee8fd960313fe51a44139d9f0e7a4216db38fa12109767e8fd89ff28d223444fb882722b2580c8e989fd2c96767c7cd90858cee6cdcb5d5469a3f627fc33b88b932e147ee8fd946913fd4a0e88789ad283547eed3b9de91401773ea019dce9e430bb4bd882bea2cb40b494f53638e925932d3bd60323a66cdcd3b9603366e19dc8e989ff10264d8c7ce9d6b2d7645644fb8f9b3b3e5ec48b25a7794061d24db38fa1221e78344fe97b105da27fc4099c3d23494d8e4ff946913fe19dc500859704424d8c4fc819505da5be44099603366e474c2b683252f6263cc7d092b713ee449ca87932d2ae2567488782a131d151a64ba88130cee580c4fe946913f2143439e9b67035e2804b7c87b30ada767455099733b8669dc45e927b3c8a488ca2c942722c64d5c3539ce6bb3b5ec450083252c0627f439e9b67035e19dca3489f90f66474c4fb912705e64cb480f959d284e3f74ece82a105324484790977723f640b44e69282a56f27e40ca8a010cee5be4ee19c3d3c8a63a4150959cb1e7204c4ba8ee1236a4dd29b1c81312ea1c5ce4491b5228575ae33b8f9d11721ab435a9d6b26c63e6cc794f81b4ca76e2d9bc7450e366d9ab01c79d334952ce8759316bc4328042169e20b6a31c6cda8553d871e15b4a9e521da43a3ffa936da873661577ec8f932ca69362ac9a44f139e2644ea86ac4f5220173961a79ce4b74f1c5cdd359f190264442c52c4a731496066b909c6b10c668aabeed7dd24f53cc69cb9856a12326b4848535f864a15b4c555e3ba8b26ab299fca01088201dc99e4f219f52432c997945924f5512e69e9778bc2f25d4f0b5217a42e5342de4c61529ed3efe23784ff1f7d598e4289e009f7f0d3c7df5e219402) (ReplayFast.packedGroup 6 0x5fd4a04953706960d440ab90b31ff21ffc801959eb817702c4fb809905f62eb4bc28ff1304a27e4d0f8b95376e545c610913b0e920c947d48585135a26a44d18e1130d657bc938824b2b3961aeb00939b212e4a249dd88f7186a4e84d3292871a6a4efc1928e7713fe73dc4ba9709312a36148bd850d1a921d247258d991b8619dcc359cd1224a783496c98b32aa2320c7c089c71fd654dcbdc93fb22d6421c9e48d3d380e5d346a88da51b765decb5191a31c3257f4a939a871f4e484c8e14fa993fe73dc4ba970911ee6ff2bc2c9ff39fe5e14e1e9bb7303a60942b68ff13b8657bc1258fa8aa7b1724a9e578593fe6094e0589f7376e15b47f89785369e57bc125959caf0b0c942b696f9303a73dc4ba9709224a61accc7927b049656727f8c9ff102623dc3a489af304a5474e058ff1376e27e40b089ff386a656c28687b312ea5c24e7b97852bc2607417692f136b65e14c0e88f70e9226bc8f8863f0f6625d4d7f99c3217e567c10795bd24214bc64fc89f701321154da7942707564bc4d1e8f2939b560964ff881311ee1d2450089af23e2702c7f89bb713f205844ff9c350c7e656c2869a1f0f665e14c0e96f905da6094dad989513f2058428688f7293e25848ca9cd53a456d6e4fc9a2328126f3c1909abf1eb23d5c7a69b5b35aa0f72c12dc0b376e27fc500978505da5be43a488f7135e3fc4e1a995b13ee026422a8f4b28126f3ad0fc9ff1026702c89d8749343e60943a488f713fe25d4c5e5a1fb76e27fce1a9a1f13f16f8ee2f9be2b76f27d44fc89ff376e2804e5e9d8913fe1d2489d9c0b11ee25d44fa9bb7317a6092e5ec81f3ab162f64fc850d37ee28041c1842f2a3262f4eac9e03302e0d2c1a890e32166456482a9cbd31da055ca045825940227fc4fc850d12ea23dc770881326fe61ac38d819b387a7344ca689f7013262ccf018441064a6092f01c9f90882780ac59d0e321664564c595bb793fe27e4ddb819b1dc16ede4fa9bb713f2143479d8edb1e7a207cd4c831b059a65aa79edc0b13fe27e44fa9bb729225e1279dc9f90a1a27d4ddb9a1f103e6a641908039283256dad0fdc0b13fe5244bc25bb7b8161d2447b89af1fe227fc4fc850d3a863b844099bb710b227dc0cd981d34462294d0f82fb01320124dfb9159216a58f41ec80392d523cec79e96849f3f1814e9f551dae2e5472e05c9ff11ee25d4e0588132ff5702e4ff89fd381661acf065c0b93fa656c50089ff38163e7cb7c89f9032a14342169606a53b1fe494e5c0b93fa656c47b89ff13f214347cf96f9303a0654770881326fe1c6c89295512c0d3e7e4fe89ff1f3e27d44fc82cd032a656ce054f9fb0d67832e05d9cf13f161ae47b8ee126fe1c6c8874fa993f206547d45983916a578ab13cd3f1aa25902eb3c56f37b561a62b79868a6630b3401c9e0ea27744ec4ff93313ace589c4fe9983120a7592cc1dd672c4e27fc7da8a01330610b41c187b30e926694c3581af381627e438d8f9f23f6474c1928fa9234a0a5c2c293e1262d4cc6b139d670e926694c3581af23a65ec4e0589f926621d24b1399a53ace0bb4c3581af23a647ec0ba9051381627e47da8a0127c24624cc1838332ce5064ba9989b066212a4a3b51a5940210b43a48fa905420a64eaa9bfca2771d24b1391fb23a6759ccd29c0b30d606bccc189ff1f6a29f4500838313f23ea414b829923124f849bb81eb03ce44ecae58073399a3ff27d4ca01064a0e0cace97c8b3071d24cd2986b387a27fae9eca0113f200e4e9e58bd93f21434dfb8a01064a756421783832b067254c5e596b93f227d421980390a1a65aca529d8aa0bf1d2482f5d678e92759c4378871206e73a44fa8859320973a6cd29b66bacf759c38b8ee113fd759eeb3962713ee115447b91d301a6543c4fe963f0b924212eb3dd6723f6589ad0fc749343e26bc4fe937b39d1759e4fc88f713ee474ceb396273ad6660c7d482f32c7e469415394ac9e2b27e42869b292812473acc1c749334a1ecc7cf819513ee474c33b99833ace0bcc1588f15114a229cab889ff259e4164b228a01105655448c49023283252fc8079c13209640dce5892d3267674dc83a945901ce1fb486593e2b16f549cc5b5dc99932772464b4fa79dba3b6cc684f8f9f1e3e449264f999f2e3e649265e1d9da63b54c685627ac4e1c5c77089feac4f575c4fa5ce9b5ae45644ff8813114978d6f1a81ad34ee280ce749e3510de21c481b819513f2589cf0e8fa71f3573a6d3b9cb0bc6b78d44fc89ff10265cfae03cd35289578d6dd19a7713ea280ce5888a310de21c442c8a0113fe78d4acf5ba3b74627e4dca89feb74769dc5019ba313ea474c4ff9c0714027484437887139d2185455091a911ce27fc4ba8813387a639c4ad84e738f259528d4c975235173a6d3b8a033a4227fc3a49c0714026e8ce7489f523a627dcd6b82fb22b24ad4438886f2e2e1d24b2688e713ea6e544ba8813206e46a44ad850f38f2110416698093aba4bdc03e90eb2832676c9b08f4906c95136501874928996e8ed3b89fd389f280c4e68f54b80f280c3a488ed380d6136c269532a71728046c2917b2715673e5008387088200e42869e452a266402f01c03937ee0c94f01530fa61e27d2d3bc21534ed3eae3819556b4ef69dc7d5861313fd3eaed3b8fab1f4e673ce2789f8b39f)) (q (ReplayFast.packedGroup 6 0x458a9f9d3f33c5e3692cb6cd99279a4f246d2917b1b06512af17de2f3661652e76d8ed91da627d405d994aac6b2f0c36f8bc0b04b60944ff963532da6c2ccb689ff2c6a6094b0389f7017258d404c996d0e2e27fc4ba9825140608842cb9acf102646d4d8e9c8131e6280481491592566719485a9166ac0f27d438b8a030442165cb0385c910267204c7990e93b7a2802d85c717140608842cb9acf3a8663cc500596dac6a609450182210b2e27fccb69acf3616609450196350b2e6b3c4ff936f3a863d229b7d825140658d44fc9a232f620884176936f2c6a27dc04c89f9032a748cbd8982514060884a0582ed3a72165cd6789ff344625d4bd89c5913ee280c2de881313f20654286933100726a14d1481ed300a40c4b1e89f90a1a77f42a38321358958f6b1e935322b223f4bff9028a6df28041c393750ada4dbcb4b84753a056c2e4fa91fb3616750c50092b731e56c2e501859704426b3c4ff96f931d20a8440990e913f206544ba89f701326f8cd8589f70cee204cbd889f9032a22e4b5d8f9d38c61c74bed967f3102779c2868ef0b61756745005d23b2da58d4c128a0313fe748cd8591fb0cd248fc5009d5d13fe76844fc819512ea088417685970542204cd6488d10a1a1e8499b9485284e717aeaed23f1402609450196350b2e525a91fdd23304a280c4ff9635247e6c2eed089f9032a27d4a4882cd3a8628042869b0aba4727fccb689f9032a25d4b1a982514060884176859713ee0264409850d3a4647ecb7c9be33aba609450189ff13ee23944ba88132ffe43a49bf99df2d7575765009427054228045018597292d748e4ff89f9304a280cb1a89f52922748aa13c9f9284e7574e1d92f921d63cac139596d93f20654b1a9825140608842cb89ff32da6b3cbd8846926ea280440986773a8675ac45c90292df243a4b5d89f7366e718cb3f871d2fb60a84ef39aaebb430e641c39d43140165b6b1a89f9032a6094501822105da165c4ff89f532da7684a4882cd3a7216f47bc89ff2c6a27e4c128a0313ea5244e914f7988d24dd4a898a013a8627dc04c9c4338b23de4110859713ee0264e218195315211a4ed082ed073e0e8429a9a691e22143499891029ef33de4c028039291d748e4fc9d2336de28027bccf7905020a0cd785b37ac6a609450182210b2e27fcb03ca032df263a2ec9d19b34de400485a567187d66f8ad9dc9f701321154d9d5dfdae2e58944fc96f9073e0e844fa9b213bfa69a2b1ad6350e2e27fcb38982514061724ec98f40a7a71c5c4b29c22ac6b6094b38963527a6280c4fc8195073210b42869606a7a759c49e989f913fe27f4d9b982533be280ad9bdb3713ed4f4e4fc89f5059a59c40638195304a280c2e49635073227f439e856d042a0584a3c808127a65d841319ae120766cf2d85c5733a794a560659294ac6b27fcb1a9825140659c450089fd13f26cdccef89f6b52327dc023812d26d558eeed18fceac6b59c4c128a0313ea031c4fc82cd0a1a065401c9635086658ecb599a9136160c844fc82cd2c6a4a2c1b29af308263bdcb625bb786966edab38c9ff12ea27f439e98251406204c87496710f621c5cb9f9bc73a3672048da87ab0a1e40ecbd891bb070e450c2b6832524c6610ca6e844138520204c8554ddbb7a3f74128969ca37727fc40989752ce25fec47c9d1b12ca1ec438b9c8113fa1cf43d58ef321d2280481488c523765374ebb9ce90c7e69ecb5d876b29ea74faebbc9ff2ce21c5ce4089fd3aee204c7799d1b12ca280481491ab202e1ec439e87ab0f9a23149d194dd237645646409293378e2eb4c41939b277234d44ba97fb186a30f48aa92893c264efcb9f97b12076143c4fb8e11236a370cc128e791406392c4fa8b9737fe55ecd0b9c2920da322ca7993c32b2a1c940ca82cd00721dac9989d8b218d565660f9d930b7a16ccc348e252b2a615c9cb8c47189254cc0fc81ff141a0fbc1b9843d20253f764fb90eb008e3f72edec9f50c7e22e4afc96bab0d315bcc349102bb170c84d165671ace227e44ff881321d225d44fe982514061434ec59dbd13fa27fcb389d8b0cee27e4286982514060e1c0ca88e536de6d54cdd9dab058e5154b0390eb208229d49968251335976f6ec2832523f676f4ef0961d2bfe1c743d08ff9246e65527a4c9f9032a0b34ce75d8b93f21434c128a03310e0e1c0ca89f508820b34d42803903da509c0f497b1064a673c9849d8b3a8627dc0919b9326c23d24ca95d2393f227d40ca850d08820e1cdb79606ace328044fc850d2ce21ecc31f93833a4559c6aeb89f4ba470584e915b6f902625d4ea189f7032a2394a239b6f36aa6dfcbff9a2b257a41a431d89f527ee0b249c180b926160944b385285b78e27daacac7cd0f6236645008d83380e45ac6d293cd2e9a4f54aca8e431c625a8cbbd8dbb240a771c94294d521a246ec9705b378f966cfc38e9b369fe3011c8c45bb78072143418d9888abc7578c4b68958b04b27fce4489f9032a60928e1c209238570f61cc839d376960964ff88133049702e365863d33196096c1289ff39fe702ce1e8383376e19a48a48ff113f21434d0f87b311ee44ec1929dc321665e142c289a913464384938927328b264048069cd52ace4a748f7578593fe23dcbc29cf712ea5c243a49bfcb7c76f8c4ff50b3864a27fc4fc850d12ea) (q (ReplayFast.packedGroup 6 0xaa415089ff09fe110419293ef2b061614cd19de902d63fbcca759a39ffa64dc27988131eae668aa78dd23304a6b3c3a489f739825ec42e085b52ffe0aa415085cb27d627fc0d69069329a4fdc9f79bd509ba6092deadbd52236599adeac9f7340e50e4dea90c530866614a785bd586466f5424c5945b9826094e9182a927d627e4ca298d4afff6094e9189ff1f7616d415485cb3bd273049f582ed13ee0264bd89c5938526b3c3a481ad2ffe74dcbec9ac5200a1bccf0c8901379640b494f858f302e6facc79811d0242463c98e57ffb04a748c1549cc127d627e4ca298d4ba6f5afc834994d09fe0c94e9b927930865ffae60dd2313ee0264d6789ff05da1d24bd889f50f6673044fa9d2313ee0264d67982513fe0bb43a481ad281614642ce987b314e46d4b1b97d910e221bcd6294a30de67864de599a52b82249cad496713a1973065009c3510b27064e60969f04127194dcb91b53bfa681cafd58a7b04a748cc3d81750b3a77a4d6787492f1627dc04c89ff05da5ec44fc85012362629c8da89753a065f64438886f206e73a4df183eb21d6011cddd540bba466094ef49acf0e925e2c4fa89f713fe47eca0591b524d25f64438886f385e58f4a3e90dd373613fc854832509ce680c4b296972a5a3dec2bd9c26b73770bcd6798253a4627fc4fa9269358a1bccde5902d3c321d24437887129465f64a059de92f1627dc17697b1035a4ab4dcd804909fe13e41a694fb3b7a4a7ce268fdd38b55a5ed67981b2d2e0c94c1288713a4627fcd6286f309fe146c28a9bcb205a1d24ef4963d21ba4394f0c97d901320bb40d69c4137c671c42c793f7087265c48c790112355710604c902f3a22577ec21827f302e4b9a996c74937c6605c9965c2fb59e49a4bec9825281646d44fa91fb3a4677a43a4978b0f6627dc04c89ff13f214044ba9c2f0a2a146c192991d2bbe27e4c8e83250a3614540d689ff0a0225d4bec91b513ee0264bd8834d06a653ecca29ac1219240bcda0931137c651642c79937231e71042289419287256dc7b49ce6abbf23dc97b82c3205e6f8c2c798172bbe3d6a97bc325304a27e42808749035a4bda854d825359e5f64dfc5c2fb04a1404d6792692fb2502ce9189f50f6627dc04c82ed2f6206b495684f9064a64741a9834d29f66514d6090c936824c44a2c9937388270bc7fe90a935223bacb5c90d2b883132c7a684c5388261f2934d8253a4677a4d6787492f1627fcb5f84ff3a6e09449345637b59e1d24e9198253bd25afcbc589ff09fe74dc1289268a81727d4e919825359e1d244fb809913fe0bb42e582a90b8216d427f940b3b7a138cb1b8325358a1bccf0c8901379640b47f79201304e08fc2485637b04a13fce919de9359e1d24bc589f50f6627dc04c89ff05da5ec4ca696bf20d24fdcb1b966728020face9b9d571e163c34955936b079e0754139540b93f2609427f85b5054227d48fd9d233bd26b3c3a4978b13ee02644ff82ed035a23dc409897528165f6419292f6a817204c47b82a90b965ec4452957125b25b04e169bf0b58b21c4c949ac4bb7b609427f9d233bd26b3c3a4978b13ea27dc04c89ff05da06b4ede83251026502cd6286f3379640b47f792332cba4a7c900994f38e2163c79c927908723dbaededde92d7e74dc1289268a8030c94c219317384e43ac88d9e2aba07653445296c1385a43ac192998ea5ef5674df19817262e4cb421c991f397e4bdae91dd23359e27f4f0c87493a066074a005d03ba466b3c4fe9825236a740cede8a010e924adc27f8441064a27fcc92995714025ec44fb82f338524a14bec95192fe6560c2c29aa4a50b2804ca6984337d27832cabc7cb2c1276bccab5583b086560abf9c56d37d63ff4c2197f3063a71da95bd2b73a4676f450089fd304a0e0cdfc9284a56f748cd6789fd3c321d24c1285c728024adc40989fea56f4adce919acf13fa6094d8d9d033b7a2804bd882a1139a1d24c2d8441064a13fc27988f73a0e47a2a00c6890d16590c8975b1b8b8e27f4f0c89cd0f621d243e59b1b0e2a443c8979c0d280219343b29162a56f6094d6785c73a46502c4fe57ff80fa03d47fe8f572d71740e4fe89f53a466b3cf0c9dbd14021d24c128677236a6b14ca69d03359e748c4fe9e1913ea60948da9ac53b7a5ffae81c4ff114e4fdc192849104a2583ab4bc8f7374d5ffe7df9e0cb58b19dc3a4887110de443ca5199a52c7977f64fb9571255558f638a96c2a8171d2438b940a9f3f1c5c7cf923ca81748f4e748f9eb0b727dcd0b985b27dd748e4fc9dbd395e28027a4c4393c8940fe81f9d54a6df13fc9765dbd93fa656cd6754edb9c66092a63d4c729d963ce5009a69063a5a341e183cb2e9d46d640989feb59f738cc12590393f25ec44fb9a9105e6718c95599031ff94aae4fb808f02524aaae67c2fd399d61ee233859d065e12fcc3d5e35a3f678d2b03ca033722090cddf5e31bc626482809c451202544068e99100b7474214dd1549ba3ba1104864949b1ff163568649d58b75f6ebcc6a5d378b0a57bce239d36abab2284500832513fe641c21695ef2baa68d4ca697a11146438ad85dda3272170b6bec8389070a61c4ca6955138596136dce849ab0b74fdce3153819ff2472c0a79380aa3f547cc2d984ca7e736649f94f0781223c1ca4c5cc58916121ce625e2f8d52) (ReplayFast.packedGroup 6 0x5164179809513fe439c54689a92c7e27d43d990e53a1e456455f88992d825d3c7d7933321a6647cc8191a72e026404807897107c23ffc82a914ca623204c94187493bd223f44e69977304a76d4e27847308e227e4bd89d271ff206b4bc59c5d0b0a3bec9888325151a47ece8788a921c64fdca4693172a6e3ff41f483e5231e6fd277dc2991df65674b4e54edb04a13b4ef45db5bbd211bcc125283bbd260942378a02a5fb3d3497e54f19fba75cae93c0493a4d77a6c129de929e24a0c5009db529da2164ac09d20bbd36094a789283140227f4d1c9ce2a50760949419de914061d24eda978b32094a0ea78928311ce26b44fe873d3b6a4984e2e951d08824cf2941d4f1250627e4dca89fea5076094eda8a0325066c3c114822b31a94cf6040933ca50727f4a7898250b8e713aedad82513ea76d44ff9283304a47c481f9de913fe0bb4a7881ad389e3d5493b9b95043e0874c2489f89eab40fcc129de9140676d4a788f55138e26fce90886f10e25f6447381ad13fe27d433b84ff23e225d48da89ad0e924bcce1a9e35330647c4a789e35207e6094ef48a033a4221bce2791b5135a1d2497989ff05da27d433b9d3523e240fcbd89872ba6b27e4d62963d06a60d348029d3529f64302cc1c4f9372a660c28a851b13f227dc04c991d25ee4c74df15283940270d4e71531d858640ba860d0c1219147c6c1281ad207e0bb415491f124ee27d4eda903f304a27fcef48a0329e23d54e9089c7137e21bc43891fb33064c7293bc51902ea61ec93b598391ce19dc4098975206e65cc4ad905f33054c764fa9db5207e60944ff9de9140653c4e1a89f701326094ef48a033a425f6447385b5054227fc33b91f710266e5497b5277a4ee4c7281fc9f53b6a19dcc12903f13fa60944fa84ff29e206b48f891b52506556cc0d89ff11ca672cd6789cd338a506a81fca01236a5af4e715283b04a47c48da89f529e24a0c47389cd389e0d341a989ff207e25d4ce29ad128354a0ee7198249e9340bc7a4541b935a506c437887111ce1cf43d99a27206e4a0c7ed9757123e532a8f8d82529e2171ce275db593ea19dca789db53c4e26b43a498250b9627d40d691f1070676d4c129de929e2789c4d6874913fe172c4fa81ad11ce748cdf9842d37f2593cc8f91b53962437c4509a51322627dcf1a889f138e438c423922f2ad147c6500834f117223b4ea391f12aca2634bc55d23b20e76d64fa86773b6a748c4fe873d29e27414c1289f50f666b3c4d688e7139a4984a0d9827113e13fc2168325358576d650094f113fa60949309ce2b59f738cc125d23869e6092a78d4f10cee27d434189f7304a500c27f9d2305da5ec404c9c593852743c4fc868b0d126b3c3a4981d21ba5e2c50093eb08820c94eda994526f65f64b2195192b067864bce9891302d4deec1294f10cee27d4d678749303a5e2c5009db5328a0c942209d2327d61a0c4fb940309fe0bb4bd8809938b270a495681ad26f6653493c9e3d308601f47fe9891098a132ca635db5b59e1d24a78981d2f162804192867713ea1104e9193eb0d121a2c86e982509fe1a0c17697b13852743c4fc89f705420aa49f79db52fb2590cac19e19302e5e72edac32521ba13fcca6912f3b6a47a4cd2929eb02f605c8b259a582de4322a78d82529e246d4cd29d2313fe77dc4689acf05da1d24bd881ad09fe7584e1e9825359e1d24e9189ff3bee2344cd29de9064a5e2ceb095c8b87b2804e42978b320e70f497682212b0a552428a851b3a72531aa78d825359e171ccd287492f166412cd2c9ff3bee6b3c4fa91b52e0e2804e91982513fe77dc4fa99a5236a53c4b1e88d121c66b3c8a487b30e9277a41928975266e1ffce7698253a4627fcefb88d113ea66948da9acf21c653c4b1e9de909fe25d499b87f9064a1d24bc587b3320e7364216945711ee702c38b9c9d29d2763ae76d11f2c1276bce7688b5117a6b14a51947d21ca1bcc3e38a0f29523fb47f596b9323e1ccab83c8592e0d53c6a789d232f6261cc4fc59a585da60940d6910123f553c6e9189ff13ea77dcd6782ed29e2204c4ff98250b9645247dd8a01064a0aa42e388d10e9206b488f96093b5e4fdc45a88bd10de6b14a51947d3aea1bcc4809bcb38e21f1ccd290e524d640b41f383eb21c63fb47f5931d295241242719a34a9e360944ff89f51f762804e5789f8bbef6094efb91b5359e1d24e9194f1140227dc95682ed01325ec4e609c59035a5e2c11092c13a760b14ed984ff280640a48ac943901ca656c28a9031365a6d940ac8496b2b76094a0184ff3a466b3c0d684f932b60d34d379918bbef6b3ca788a0110b277dcc1254f1b04a7304a7899453a4627dca4091b53bd24fac17680992f627164e149acf0e925e2c2208325280654acbca807d07d64564cae88a4aa576244a95851b330954aee6089f7304a53c4d679d23328a500c22084ff3bd21d24bc593eb05da0264bd89c59385206b4c4892c1058a661428a918f205e163ca9585751ffa6facdea52ad8a364ab2cc2c4ff3bd24fac0d684f911ee43240b799851fde43acca799772d11624619284ff3bd20bb40d6821d29f64324c6288f73122599c8f385850aea05ace2e95df231d651627e857b088a7422a78dacf29e221bcca2887128fa5f64e6098253a4627dc17697b138525ffcef487492f16)))) (q (q (ReplayFast.packedGroup 6 0x6d0ebaa9790bbdf23944ff897512b22584ef79b4313fa275439e9a95206e530c328879f21064b6ca609c6d2fc2485a8dfc9fd344e69dcbc58a01237e488c4519791059a69e401c80c72159488e8df9825389e27f439e86530f96488c8b15def91ca25744b68958a447673447289ff12ea235c4ac8961244546fed3b978b140227dc05d91bea79745ac9e551b394020e3ceac850d267e78841a595cb364246cad3bc9f9389e27fc4b1871735b5713ee27944d3049713ebc59931389d705ee0b89feb89f5e2cc129c4f0b8a5132e27c9fd304a27fce279a7711963e7c4fe978b36ee713ad3bd08534ed5e2ebc5871713f21c74c12871b2db627fcb9096253bde27dc9c78a00af175e2c40989feaf175e2cd4a897513fd77fe34596db3bfd5e2ec129363140627fc465978b13f200e4ee78a0128d62394e658813374647744ea9ddb12ea13cca689c93245a24f47d551dda80627fc40984410072066440188cb13fa4774a4d82252c9227f42ca817505f66c64dd09b8923a658449059322b74760944ff881313ee5824dd1982513ee5e2c4fc819928d627fc4098745365627fc38d9c1705da49badd1d99d2db5732ec129363140611e4282819913fe232ce659ba32e0551aeee78a012f1627e40cc982513fe200c4659363140651acb7a89d53a6271ec791881313fd3c8e79189f9280600e40cc89ff10060bec8ee949b02de089493f8ed1270207bc98984f3261e5342791c97511ca1394e0b8f233a16510c8e993451ffd71eebc59c7b13f14c3e9169c92ba6311044fc850500720664c1288cb13ee3e7ce8a861523f65b6ce9882cd261e522ab7addcf14025e2c4fc982526c6280c4fe96f5280669bca4d56f5a8d660944ff89f710265824cce96dab8f70664c1289ff1006232c9b18a03374672944ba9336a8d7773c500978b13f260944ff936314064014475946b2806526cd9189fca8d75e2c4fc8745304a27dcd9589ff033251ac38d84e5382e0bb48e99c7aa8d76094bc589f9033227fc9b18a033746705aee7d82513fe511cd0689ff304a5e2c4fc81993b9e750c4fb9a2713fe27f4dd091d3382d773ec1289ff3b9e5d54a35870512ea5bd2ee7c9ff288e609442789b92f1627e446589fd3b9e6ac4bc589ff304a213c4fc8199119669fcdb084f31026534498698dd245a4fd2d3fc19913fe60949b18a033746705ad58d46b35625a643a3863b34fe416c40f984f065222149065dcfb04a213cbc589f926c6280cee789f73a627562ee7d4033b9e3f24a4d5b898a320c6418f9b892bd951aec94946b373d42c685889f69f9308947e4578bb72a27fa7cfc9f70d0640aa941c047224177a64ff982523f6705a7b2c9ff12ea200c4098f64a9df280c1c794eeb04b6094ef484673bd2609494187491f3e2804237978a9f3f6094ef48a8d1f3e743c9f592af064a6492e87d2833a1e27f4f0c8f9f3bd2609423788fd38ba58fc8879001255e01dcf1e4f9f93fe27d494186771f3e6354bec83832e4563564fa9d0f25063e7cef4982508de47ecc6a89ff22921d24bc58677151a1ec447e945b10e221bcd62947d2f3a3f0c82f94e93b860c944ff88d113ea439419289ff320e227c45189753a414396872881f113a25d4bb799132642455a872d0e513fe22a487188b5117a52a493583651fd63fb4c8f8732a8b70c944ff88d113ea19dc546945b3a625a94c55948d2c1e25d4c899cad1ffa5164990900d3b697486bb79913341e455aedad1ef33193e7e9419de9304a27d4c6a89ff08e65ec44fb8f9f2fb26314d0388132ae13e7ec129de93a1e635494189f713ea3e7c33b874913fe5ec4eda88fd37f27484d62979d205a3bec21f843927ee204c4fb8099255a23f423790e505da27d423881ad1152718c46796ff340e53ec95782bf1fde6104da08f3721be163ca2c8a0d13525cc480a91a69df777a447e982513fe6b14bce902d064a27dc95682ed08e22a34bd881ad38e23bec176829929f654a40249c489df70afc11d944eba436094eda9de931aa4a0c4fb9bf9064a02644fa8f9f0cee1d24237978b13fe0bb42388a8d2f6223f4a2d9d2128c241a477d881f29663c9c0b5848f1e564b9a77dc9f701320bb4ab896e1340e53ec77d58d593ea27f47cfd2833a1e47ecef4982508de19dc7cf5db5b04a13b4ef454b3864a4fdc44e9cad28b652cae87dde9304a743ceda93eb13f211ccc6a5db593f2743c16692830e9276d4bc598253bd223f40d689fd38ba27342c29977151a74f2e87d2830e9276d4c1289f93a1e27d498897d93a4270b44ff531193fe4c4440989f93b6a75944fe9ac1323a4a0cc129d0f0e9277a447e90e513ea47ec4ff88d122920c94bd885050f665e2c0d690e3294e4fdc45a88bd29da734ca9b9035255e49aca548097202a25c4c8996b909be647ca4a932ca94f27fc46889f5294e447c4589cd7320e575497f991f39864aba988d82509da77a2d60d82513ee77a44fc97b13a4e11c4eb289fd29f66eac95754ed88e227f4e9394fb37564aba77dd15911325b04df892d8bacb27d49419db53bd223f4b1f886f3aca4a0c3a49de911fa2734cbb89f7304a76d4239847113f25ec4e938ff9035a5e2ce2e85851df653b4d609bf913fe64744fa931125061d24ef488fd139a65dc4fb98253b6a11cc23889f92f62749c7fc81ad2f1671742c28efb2d6e) (q (ReplayFast.packedGroup 6 0x11a48b089f9140227fcef49e01391e0e3ca528f12bab36094500932522c223f44fc89ff3ab225d4daa956d2b1a143cf0158efb04a6fecd3b9161264a63bc23489f713f22804ef4994b3c0163bec129bfb31de4584d3b932508d27806c129de93c0163be9929a77304a6fec500856d22c227e41c798ef398a72547b35cc5b98a27e2c77d161032a27e2dfdca030e926fb2db3c38f2e31756640f9d58a64b60944ff916113f2204c9929b670e9278b4df6949137f56d9ec1293250d066d9cef489ff1026232c8b089f9140269dc5019bfb31de45844fc8a0129de1084eac58efbc025c64c7784f33ab14c96db39de9304a705c8e989ff102625d440188cb22c227e450089f7264a21943a49cf10a1a23dcec49bed2a76652cefd969513f94c96501916136ce77a4c1289ff1006204c4658975264a27e45009a772a32280c4fb9ae522c227e45009a77032a0b34d1b8f66aa3378040cc85013c0611041c39518bc0327fc4018813119625d49929c173c023f9adb3d82513fe204c5009b6721aa1d24f169bed2a7a6fea86ad82536ce66744ff88130d06705c8e9897511962804501856d37f64354501916113f26d9cdfd9a230b2a28042b69825382e474ca7793550842089ca1d97a51ff14356b1297192db66654b8482ed21a96fee341916113f227f41669bfb339d6d9ec1289ff1026232ce0b91d322c227e45009a7713ee6d9c432874939e21434e959bed2a7646c476b90c535ca407adb3c9f7304a705c5019b67210a6094e0b8a0338022804d3b916113f273742808ed713fe200c40988cb12ea4c94bd882cd27fa5accb7495d8b6cf280cc1289ff22c22804d3b9b67340a280c500953d36cd6816f009a0504427402842d16113f2280484284f33ab170068b08a0134ee70042e29084b6cf60944ff88031026232c4ba9325382e4584d3b89fd0e7a6d9cd3b8a01140615b44fb916113f210bc1c780bb032a0b342e493532a2642142579d2cb6cf78047f3960336cd78064ff88132c2625d4b84880311964c9438e90372db67464f0088af0a1e3fd4c4e4fe7b902708c7f395d91fea3f9498193e720d56b968b089f935ca0bfc8d94f13940201f47899306ba5b74b4e189ca0a2430bec0f5804712ea56348905c319db270c2e96dd2d149a06dc0dc93ef2502473c03b9c9136417286e508edd388970064fc9cdd0a02066476b856d0b8a7004aad5161a2c26094d3b89ff10ca28043a4994d064a1104e449cf130da13fcc0e93692cce01f4b07581d90ca1a24c0e553bac262294c0ed81d3a9944ce899953b274e66bc8c09094a2c3280c500838722c24ffc2e38a02a2c360944ff88cb140669dc9ff8a010ada45844098441064a62ac78c559bab366d4ab76d9af2cd25bb278cca010ada648c78c933eb147192c3c498a2a67f11bc500856d088213fc1929e45267e4324b1494d107026442c31d9af2129722e8649c26a7ff1c5c9ff8a01140660942209c8b26be68144ff5c8b8e2e4ffc5019825391668144ff5c8b94062804220871734ee6094f228325088215b44ff880312ea204c4659325370e4b1cc2196292416722ad02c81311967204b8c5af9b5f25b64bc85ce59b423e3cd2b5025a11a566c81254d3a7aa6b2ca694f5fa7926b2cba694db27aa5dec7af53ff94024ffce729a05378e27f2e72ca0114060e3c2179a770ada1c5c192935f267e7394c3189fea7ff27dc05d8a0114064ffcc9d829936bd4ffe38b8a01071e10bcd3b856d064a4d7c99f9ce513fe618e4ba8813258e6e1cb335ce5903e1084e7295cb3846618cbbb5c3f9c3270faa69d2a729b6534c84a53d7a9b64f5aa69d4d3335d70fe70891332a764e9ccd7909d230346048bad3d92d4644e471259439c3244cae19cd352f714f5e9ea977b27ba64ac84a8e43274e4eaa9f6d3ed1c8142268448e32ad475a8c9eb5133ad4638ca853cda71b794f366d293cca77736946de539ba7364eea9d9d3b327754f7673b93dca75b39dc9d653ab9cee4eaa953ce7927b957f673c93acb35f39e49d552c9a8b24b2294cd2992066580461e93a1335e31d49439a9f31e26b2c6d28dbb2ef65a8c7188c8b319e34f46a89a871b1a36846db95fd1c3238b47229259254e4ecc9dd93bf2f7245ac9e4974d27b2460485391331d4575a64b19d68a6934d24500595991ca6562c7ed8fd1ff542f676490bc9e0f3c1c4fe5af79d8e6bdaef6dded140547968f28a02a47b48f450156b3ad6627e2ba2d7452e6a70cae67c59b399d6cee7659b3aa66306549985d4fba9e28029afd35f1401422e3d8908aa1231d0c848514b870e452ac36c46f30d9582eb058a00b3373e14ccd5d3b8b6a74eab1ec6732c7957e6afc89f4b40b68145015a73b4e627f2dd5c20d375577c610c9df0a73b4e74ca15bcd9f126f329ced09727395e56bca917522b270fae15c4670a324dbaa49d49113f153de4fe89d50e7a6cac3e597a913fe667446b8975100647548cd90b929ee510ccfa9492ada727fc4ba97fb2da64cdac46c56f01760bccc4682152f7a601c0d390ceac5b1314b164f67864a15b4eac850d1ecd73161919cc4bbf769dcdfb9dfb2d657006280842f32964314e009c2b27fd3d9e7b395cab4ef69dcc12944d2f161724c1290851ec969dec12978b289a69dca4891bea04b4094d4b51bfa37e27f4d139825368646fce279def3049) (ReplayFast.packedGroup 6 0x770694b9dc0b0bf16142c0985f21254a5e0af9297365146665d689f7172a27d4c2b9d7d23314a665008325085a72bc94c92aeb37f241c8258675337d4ac69d8939aaccf160419297f52cce610c95850bbaf661ed49775423a846280a7c4cf890eae44baa5bc215296d6e362169298b59b3d5cc9b59f993ea402c8c696671ff64fdc33a99f8a22f68742c09117359a6e32a19c9f9058e65e2b3bc859129269ecad9904aaddb0824177925eb34f2684cd35a33873203440659a32a73f2e549cf89f4b01b1344e5d543f8b0250fabe5cc6d2a2a6744be5980cb87f38445008d83380e36349e68da12e9a429cbbd9c3f325645a49ec8dad1b5e545495388972dda4272a98cc6d172a4e84d2e953113e95a564fc850d2d295f2eee497cb2ce56f1e4279720a92735244ff9a9f31e2701cd6598cf3b92574aed8ca030b2e083c2b796f93b61786ea799e1b214971466cc8d8d1b4245a4e28951533a24284a999056b25f04bcc975627ac4e3632830db2f0b2e480aa7bdb711ff95a5610882132f3e58747fc5215a37238fab0fc5cb036a03648a7561bac3653e4b0f5d7dac6a75f29c6c9f705de034ce5b556ba25655aaba3d7b7148a5d1c55f96bc9f2727e4d5d9caeaa6354c47c9938cabd30e4c1ca95e8b7f30e0c2e59bf8a113386c8445b6983460b1c2c08501344a068c16381611dbe5bccdb45be9a6fa1ffc4888934b60724849be5d6daea2453a82bcd3520ad58b691c9398acb3280419284ff2bfe11bc2c08f452e325544e13943521916aee4fc84ff0b025874c3792aea13f45a4e289515213e428294cca01072246729b3c8652e415bfe04c918b08a25bfcf15812734d943ced7799b8a71b31b4c909d7d27196f9e4b19be6b8ef71dc166819521e6280c4ff88f7320a216487c965f2b494c968b593d69fe307ac1798ff0a7af36648bd93d6b8ef71dcc8290f314064c94f1189fd05da21644ff965f26cd59462e597fab8ef43cc50181ad13f272244ff5cf59406219447b9cf4a7af4f249eb5bb5988e3124b9d953303f26ed298ac5410a764d6a879d0f32bad6726468866b339174262b39d08a1e743cc40989fea1e743ccc829325262a0884c429c770b9227fc4ba88d12ff640a447d9650b8ef4c9498a8221310a0bb4b6781ab38ee72244ff5c778b2e08841769c77216a63a2e32d75938c94c56c8289fd3c46738c98a5251a4a24a6298ac9ff12ea27f4878990521e6204c4689315264a0854d5d90072b8a4edc23b91ccb5770854c8289fd21e66a24992975b2002571405f9a12a62b172481497fb2ca323e4aba57ef8fa2234cbf75743ab5a5d0cb285587940240bcac39314ac0f02e4883559bab36425aafbce4b274d73f64099cfcb84706b40d79c22a7f31a049fc5c77834e08a4b6750f393fe4c9487985c7102627dca6689f938ee27f48fb9a6f2ff6722447e95f72c0e06ac85a5c77a64a27dc17980b938ee0b248765c77a64a27dc17980b9385227fc87985c70b92204c2d985bd14da71dca6689f9035e069c0d5829b216a4de4af8900712ea7224e4692c7370e6aec2b7831b34c65964c2182512c5a1ef4d3d975b0cea75b2b16d83524ca58b47fe5d6d93ee1814e9f9d6d23a66c0a879d32513ee0bcc05c90f2b75b1454dd6568d9006232ce8e5c7793ee66c4e3b5853a66e6c44c295c77a64a27dca6689f938ee72244ff5c77a64a27dc17980b938ee0b248765c7794020e1c4fb82f3017270a42b694cd13f206bc0d381ab38ee3b3c23a831d2f7e5a34df483c723ee50a440f92153086143ce115bb587fe10045065c3f9c2270fa992c9ff264a60944279bb52d2a4c94a7b90612d2a1a0c9929825292660aaa7bd4f73049418699296953a865a54c12906108de4c94de386832cee50cc85d5bc7b78e27f2a69d8cd2cd2534a899ce1122654f5eba693d6ad2b27fcb4a89f736ee0bec8309825264a213c4658813100625d4c15930d3a565e54b8688bb2f566fdc83089f7264a5a54c129403109e60acb8688cb102674acdbb82fb100625d4bca9a7737f611bcbaa9c1723a677fc858979cbbff6094c15970d2f5625d440189f705f66fecd069dff200e0ca4a17859701326e3c9249177205a54144979a1d326d6fde4fc819900726fdcab6920b24ae7704ca95695b6ee6094e0b91d32d296ddedbb932513fa575cbaad82513aa213cbaa90f113fe55b4e0b9a0d1196200c9868fad2cc623e4a9c9d1d10ee21e48458ffeb6ef4184c129bfb36ee27da830d32520c2781cea189febc0f4c94c1290613c0e6edc01c850d2c2610ccbd4884f018e0b34a48933121f66bf4bc6900125521084cbf5e0793f21c5c992982520c25ea44ff881313fe43a4f035613a64a6094a7b9061a64a27fcc1289f720c2204c42788cb3a5656bcc1b5c0f8ada703a830d825264a213cdda9825264a69dc830884f13fe705c4658813100625d487491d32ada510cb4a982b261a584cd06868b2da622dce8c90731fd6187c9ef906aa0c341844fb982513fa2754992884f13fe232c409880321d255b4e8e850d00725e848ed8039376e6624219947108426d8a8edd30d341a22ec8ed9662aeab207440d97552eb5623638b8f41390273ec8cd506193f21c5c4ff9c81264a6094409871713ee4184b3b85c931194c96c1293253ab261b42379a74bab37564c779a77264a6094dfd847708ea))) (q (ReplayFast.packedGroup 6 0xc942c082f32f621ed4c219621326e056486498d73a96012480f8f0f05520a842e085b52e6a3ff48f484cb1eae1314aa88f693aa53c3e4fb8a01246e13fc1928581308658840ac90c905e6635cea58049035a3c3c28a851b22ba27f410498e32a1e5b242289772ba9728042c08ff9318a752ce5d58d793ee011cc6b901eb08f5ec4e44821514020c942c089f705e606b42e3992308de611c15f824529e272e28b6c9f713fe27ec179916d058e06549319553331262bcaf594f913fa085ca9182110636496ccc481610a1a28042c09caf215e10b447e962f315625d4a0c99fb10265942931c9f513f627fc4fb916d24c60b1c0ca82f3195a3b6445c885920d25edc33a867139d643bc89789fc9db3370c4fd81610a1a065416396e32a2e2e549d78c6d256234d49e389ff1c224ec44fa8a011b0a1604192943f395e47442478e2511fa392ce4493671842425c76c8c3518ea7074d3693a1353e54bc9925263858e14340b082f3366a46bc2a492632e8e28028b6c9f713f645b4be889ff391227e28b6c9f522da27fc4099a7b337e2164ad99dc92e8e27e44fd89f705e67224ed484ff035a74ac27685c10b6a1394b0a82c131326ebcf1298bb30be1ffcbd799372656129ca678245046e721ccfe9244b13377244ff89f9391213944fd89f713ea45b4ba39d2b035a25d44099a7b337e2164ab895b305e662640249a0713fa2734c5d87ff295e4142c4cc9fb13fe45b44fa881334f62164ad999bf12ea27e4e449da9035a77242769899200a67fce1c8ffb205a3c6c7e958999c4a5d1c4fb82f32c2a0b0427985b50b8274ac27f95712d7a6264c6291ad13ee401c18d91e5326e27f4b649e2b1ec662028d6cff9012a46b47729ab31b0627fc40989f522da21644fb93672ae227ec1799dc92e8e02547728d4913f272a445c88af119e6ba4d3d99bf391274accd3973d3b52585416085b50b8225d4ad98d991b86307c6568bad1a6a38446368b9506520c84e1c99b90e263e244ad8c8329125b244af962d33a641149fd8d3d186a494cecf9c5124a16acec9b9ab3348e444cc5d5a47ad923d8ac4cc9f705e662647fc8095348e5adc7728249048a1244194832138723ff47c49488b567687426784c935653d8e7b1836f06d63d749c49137270d62664fb90070636626499391e520aa27f4f159d17240e52ba7e9cfd31251767e60f89f9175a27dcecf9640bb9345b44fc89fb13ee27fc4fa9dc92fa27222ee4c81339127724b5e552d848a08c4af5516d93f627fc4fc9c8913ee2804192858105e627d427f97d1035a204c91b916d035a13fc50083250b0211bc10a85c72bfe648ce5c8f0f057654b412285910a2a0b048179d72a2db45b4276847108e675b28b6d621308645740ac89fd21920264104916d2fb2709caa8949913ee5edcba89c63313272ecc6b8ee92c9552668838245046e4c6c7ee9498a2db08244fb809902b228042c08325308655c48b68a01019e631cc629c26a2db441c959916d048a6314820515d93ea204cb1589cd11ee25d450089f7246e13fc19285812c4264dc0b1815922ba486c8649e3326763e0c7c390010e3219d4e7d8ff9318a3f6c7ff943d384e25944af99f9303e55443dd89432dd54cee887962102b227dc91b84ff05e655c48f290070ffe4cec7ea97511ff2665c0249645222d78ce3899bccb01b28042c089cd225672d4c14980d230d6e36500832537195b5650085812a5a40bcea75c51b8a23862dedc75d10da4b62b15ca0113ee48dc2c0936d05e6119c27f962b37b65b54f199751332e01248819cbb2fbe59128e8c581395e61bc8e88473255e5d44e935dc9af6e5552cdac5c933695b9e4fb808f2dce5d3a8efc195366a447481d91deb57b1b34d5e5b9793ee0bec04c9b3b372e57ea941c1eb250546665ca93a118da425c63a8c8b233143ce8ae8ffebb032eb44fb8b95275e31b49d889f5383a760487990253b92693a992d7b928964c92b6eca0313f251d40b084690ade5cb4b8794232dba065c78a5b1993fa05d417685953631538e25d850729c559bea96966eb517167410482ed02ea09e4d45544193fa0b6c116944132293b6650085811db23b6ce5d9717306572a64d39ca8b3ef31b460f909718ea27e49ce908f33ed54b6165952cae3f647ca0f5bb59402311c624973b376a07e4b8f9e44b32b15bccca9dcd08ea7194b3059f7b19e573c636952f319e547ea80951eba8b28041c1858138fa75147fe5a25ade627d4d128eed33ee634ada8c71d36a166d6bd89872ac836a1cb208fa71f3266d4d99542f9b427874d2b579d9402160403f83eb07064c6a858ca01070e01fc1f5931aa1e74ebc63693b1383a76048799024a33369748cc5dff80626c22baac037058e507aebec195058e058428696e336ed3d7e5008d8522f63d7a846cc6d175a423463a8c81191627f45ca93af276270744fb89f529e64294ebe9398ac5b31b45d6908d18ea322c4fb8b952c5a633cd25900f33726bbc9cc5c65819e7192d3eca0301960344d3e9812b7f70b1cc865a7787a20f5c9a95bf7aeb24d4ae32c0c938ca5d42b16d08d18ea2e544fa8c8b319e692cee4962caf2b684c067914eba57171caaa530d88ea57c4eb65711ae222802968d4351ff14bfe50092ff25315c46e6f8323262d47fe8ff971125a16dde16381610ade0854bac9a2f2de6) (q (ReplayFast.packedGroup 6 0x1604c4b866b2c1e5c8c03f8079221e4014e4484ff08ce43248f45ccf8a36733ae6cc9ff13ea72dc7da9cd9391627fc4fd8a01064a1604e4489f933765d549395cd9b9162804e5b89fb09fe7364a81834f25fe27e45008325085a13fce6c8fbf0b0227d44e6966711fa587c33487552c7e1ed4c14889f3585587e2e59b8d255e13fc50083250b02587c17a82e524e65b540af9abaaccf599c500550394020c942c09273333f27f41768209291172b6176961eb577131c2475c8b93ea722ce5b8fb513fd5556ba89554b917722c47e89f5396e19ac4ff89fb14021604d5d9c8931263b84cb9972313f2143c0cd97d933760584a04924ab5776aec4fe820913f60bb4e458a01064a16044fa9cb70cd627fca44989709de65ccb919cad2fb2492ad5dc9ff396e27d43359c8b11fa11bc27f8a01064a1604d5d937312ea625c40984ef2e4658ccccf960f3b5e21bc88789890ff2516481e9e332a0647bccc687233405722ee5b89ff13ea3ed44fa9cb70cd627fc5008581064a72bc4fc9c8909fe58840ac98972e46583cbec8079391572de4fd89f7396e6ebce5b921313f6610c4fb89f513fe45b4a1f8a01386a6624a3d846b08da4ae42338a8b08d223f40b0875524066cbc4e789c31392025422a905d1e960f64255969513ee27d45009c3508aa41749b2974f1ec23d2cb73871705e6487cbfb95fb12ca257c3909359354e469c142828b027e050483d8403112253543e29340b96f72dc4fd984313ee67c4cc492130a1a05848b689ff13ea4a64ea789fd20ca27dc4fe809905f61154cc4850d02c206641a7847108e678e495784ed23da417495c93710cee504ca4494592b5e10a4218928d348672fccee90bb3325419683298c913fa27dc22a85490aa2153c2a1847734663c1cdcb58c9b19225d44fe809905f6115447e98e113fa026417d88fd200a3b441058f1d34e2513ca039b2f20c209e4190875d3ae2217c3ff9e05347d638682e98e1365e41843ad875d3ae23e1c42f9e0512ea23f490193e52262401c3ff97af36e268fac70c9fd33ce6384c115a3fb47e24ca832c97513fa0bec47e816110a6200c4e5906527ca52c4f02902d0a864184a279bdb0eb609e48ea9d7122425ebcccc848eba9f23f4cef92baa53327ec4fb921333e2610ccc49cb711fa14340b089ff14024a642c08325091e753c4fd984333e227fc4fb99892532484cdc6975922da7834409886f10e2567aea7c9fd14021604ea783e907ca57bc21683251026624cc839d89241268d4ace92731eda51028e8d02d34e572dee5b89fb13ee27f417d89f513fe45b4c21921333e24744cc488fd08aa0264ad78975238623f438b89f50f6a66242388473255e4ae482e937128b276dc3939a02a3875fec40b881122624184d38905d1e964e348e15cb793f627fc8b69843242667c4e5b91d193ee662447e929912ea204cbfd59f19c4a484c47e98430a1a27eca8b816122da27dc69a89ff1c222e549d78c6d25624ec44fa8dc3386a19dc5008d850b020c9424799f123a2308484b8c75383a4efcedc91d113ea27fc8b6921330861434e1a8a010b020584192848f0cee23f44fb89fb0eaa2734baa9977224a5d5447e89cd14021d54cbb858103321384dce977328654496770937f1026066c38d9125221e5544b1f998f233a64040189a2ebb7327f46419db9232e026464597b922d653dc7c98a00a9ef392c770937f1026066c38d8c35221e50249d0957129ee6974c2b944b27ae15442a7854334c153de500858134da53dc03f83eb2e5661c2bb9c079208153de50085811c7669b4269807f208147464fa89ff22da70d4500984313ee27ec8e89c88ad2b5e7ccdd8f1726da5a54a7b521393ee27d44ff916d308672bc5009c35242611544fd99890a1a0584bb989fd28e641749b78f0513f627fc4fb916d30860584e578a0113ea70d447b9773331227f4a39809905f61434d979061042e5224946849110b27812782d8c913fa27dc04c82fb34e605ac7a59a011ffa47b4782831b03a20724248822f25dd63264fb809905f6115416398c8a6df27ecc2189f513fe45b4e57936f14015dce4ff89f713ea45b4c219caf140270d44fd99df32d1484ec219caf22da27d44ff95af1401599e1a784ff085a599a946c9f708aa0c6c19092b936e24a32c21c9f513f627fc4fb916d13f2610c9099cb713fa082447e9c3505e65ec4bb980991e3e27dce5b89fd2f6270d422a9a0730fe5f5c4ba820911fa1ed442c92af1172669cd358677102672a4ee59ba70dc2671a78fdd6f20c23c7cb999b96aee756bc4fa57d788de7222e5bc8fd257611bce44521393ea27fc8b6984313f627e49b7dc3513ee0bccbd88859391206b42e5834f26de23dcea385150a36484c19097f9058272dc1cc954b2fad72def0689fd29125b24e5b987f1ffa049cbb957d7afae5052c21c9f722da27e44ff984314026fe438b881339fd610e4ff916d13f227ecc21871713ea204cb159cfeb08727ec4fb89f913fe7224500923730864abc02481ad08e64324b639997200223f427f89f522da611c33b83250b020bccbd8897510261384de8950f140243ac19285812c7e5f644379c71333e72ecc06836331ad543e4fe950f2fbe3c3a98dca0121d64c6c92598449e1f492ce3158d7a0aa4c02c21ca0113ee48dc27f89f513f627fc8b698470cee) (ReplayFast.packedGroup 6 0x50d4b88941936126956d909a549e2f27e4ef0850d02c215bc10a961d33760b1c0ca8f1736ee5bcca84961b3b823be477b8ffd1dfa23f498a82bd0642737c4ba82ed357e717c4fe84d136d575f6e5b8a03042a27dcec09cb7140627e4ef089fb13fe27d4ebe96592dba6154cc4839908aa78dc87e85c50b764e0c47e84770a765d64db89a6b012a51641ef8f4b3b5a70dc0cd9cfca70772dc5019d8113f227ecbaa82c73b8170de4fc850d0ade4d5ce1b9382a1fb72dc50189fb2dba27fcb2c89f73b0227e4cc48975073243f4f1b84553afa778428681610ade27d4821867735be69f4bbb9a13363a4dfc8019a6b012a1c6c0cd88b9203a40dca2c974f23aa1ffcc6986d90dbe66dcbf656ddacb227ece5b8a033b0227dcebe89f90a1a15bc4ff89f50cee5b7440989752fe2686ced89d7d0cee204cbf8897513f25d54c9192bd34f6215c81b82c73b8211bcdc3592392ea75f44fc850d02c215bc50091fd064a72bcc919abf345a698c29d958d343a6dac3ff9691206e64048019dfebb6327f4ddf82fb3b62165cdc89a83013209dc874958d26fe5154b5d8f0f33cd686e4fd9cb7140676044fb89f93bc215bcb87847735cd77060b0856f2de67704d0d565993ea27ece5b8a033b0227dc4ff89f93afa677cb2c5e378a1a2804dc683253611410e4fb89f93312280cc2a9de10a1a05842b79e3908de410c0cc9e3726aa4b3419099a90a2a146c7b883a5219e2834acb9df1089e074c0ea91ff1ff959660b0856f2e42232c33b88132b5e218c4338a012cb240dc192897534c575f64fc850d37f658740649d7cbb0372dc5018215396e280c2b789ff13ea760423499f50b265cb4a8593551402217445c90690cea19c48cd59f5b96e280c2b79d8108d227fcb8785c7102625d4bfd50fd93ee27f4501856f0b2e6e44da38475008e43f28eacffb23aa67d2d8ec975140615bc966977708de6c72ec0c9ff396e280cec089750ade1724e7183992eee204cbfd5d81b96e280c4ff89fb13ea7604cca9ce312ea204c45c89fd223e5fecd3d89f73b266a0accadd8113fa72dc50189ff13ea204c4ba99952df25d24c938a00ae936a0cbfd599593fe25d44098a013b0227f4e5b8a0313ea6654468866b070e5d2450185c73ab55d26d4197fab32b76044ff8975102628044fe9cb7140627ec4fb8387332a171cd4197fabb0372dc501856f13fe27d4ec097490f9619ac501881326e61c5cb7c98cb2c12658cc0387510ea63f642e39e16ae9327d4ec0866b13fe5d2445c9972ae93280419289ff13ea76044689cb7140619acba49dc32f9265cc45e88b52fde25d49b988131b0a2e549d78c6d256232b469a93c71b8638942b78e112762738c8bd83e51c965fec47d9777345a6a0cea485b30b7a307c6408d99212e31d4e0e8c8b353e5ee48b593c92e9a462c9ea92a7212a66bc9d38e4332565deca6d944b2482633a8c5d18b20224e8aec0dcb7140615bc4ff89fb13ea27dc40989753b0219dc3da87172df2601c17997b10b8e0a84b8493d32ff63bccdc39167365e4a5c45c9991205269ecda29bd722b2233cc4686052c7a57e499791d328b221cc43a901f259e4a6c09691a72046637c99c892526854a5e4fa89ff396e280cec096f9102625d42b78717300e171cbfd916711f234d4dc382a1252e4f4cb848e4b0b7a16cc96389fb14025d14e57991b31a2307c7b99bb5172a4ebc63692b12762425ce0e93bf14020c946c289f50cee5ec44fd89f705e627fce5b8a032df2370c7128e110b2e722c7ee8c81211a3664eb997c92f725164aa8916b2bf25cc4cb8972f1fa223144678c3527464664da68f5ebb0327fc4ba8813396e280c4fa9d81190254c4e719a7b2ff66a0c8cd86752fe154c6ec08c8113fe25d440989f7396e280c4fd8a01070e66542e39a832ff5760665689ff12ea204c6e18e25396e280c4fd8e11172a4ebc63692b113ea7604d4f93bd2a6222e4b1685c7378e69ec72597fb3a26466c4b2895f156630d433a860539f674fc69a959b11525764bdc8c75118a233c6af8c8b25223524c6792e51a7a41fc6a8996d350e5d349f9977b32564f649539095335e4e9c721917927461eec7de562daa6227ecec08b95275e31b49588cad353e4ef44fb82f313fe72dc5019b35183e58b4bdd89f5117227dc17988131b8638945019ce3261a65247258d831a9223f423b847522d65d449ad914f39460b0416581ab2be242d4c7496b734766cbc2c89459208a34d469e8d51350e70fc6cc884f2d1a55b47e68fb0aa6372dc5018a0113ea27fc4fd89f7070e0c9465689751026370c2b79ce321624c3472597fb0b6616f447e9a2d11f6459c8a58c1f376a722c6cc8c351c2236144fd9d81353e2e549d78c6d25624ef4b1697bb22d628048bd93c92e9a72dc50183250ade42c45d689f71c4a27fc4fa95311a7e4264bbc94d329b63e547cb95012ef648e492991332c8262dae45c8133a92232c1e6867511525544be4530d85e6280cca4923708ee4c32e5bc9ff13ea72dc7da8a01391610b4dc689f513f672dce6c943f13f25e7c1c1979d28ce27f42ce820905da60c49b697712be2572c86c579d94020c942c0927107d20f94bce979f371a4db4bb895f12b963fe4aae91cf24e605b40af848f0a0e1424b3785c337c25f3cdc15c8bb9b22804a1f89f9396e27d44ff9373064a))))) (q (q (q (ReplayFast.packedGroup 6 0x566c9d7928913f627e4a8b9a65273632b4d4f93bd3b4e64f44fe929319026924c6797bb032a6dd4d0582f336696dd64fa8a013356280c2c99b2f1b32370c6c189ff1a92701cb138975102645ac6d09ad3214e5dec8139b751406164c7129b2f13ea19ac4fc88b90c7e5e1c89391ef30c6551ce0c5b759a6a6dd2c9eca03041264f2af3dda713ea280433595b9140627ec45c863f115627e42868195366a0b1c0b0903b05da579cc69875f0ec278baed3c9fb13f256e40ca8a03073264caadcca0113f627e44fa95b93c4627f4176819513fe5d1c8775243a2b2490c4fe80990a9a14fcd8f967f3b4e3c92adcde2313fa082416395b8b6eb360cb138da127765decdba909cb267280c2e48215364a64cc88e51278a1a449c76a9672a13346e484c9acb22d6536cbbd902727aa4f7484a93ab250e6b1c8b48da134ae34d492a4fafa1e227d445c9b15296a5d6ad85c9ff172a589cd859a56bb8f73f44ff520593ea18fc9029dc72c0a61dc7d74ee59b5e27e46d6907733a60fec772803731715e5e4fc8da127765dec2869797317d3e566c196271b424eecbbd994336eb6dd47ca909eb287650c8ba92a722724252767d6691d9d589e6a49626a13b384484e512793ea5814ce986cd02ba634adbacd83140245a4dba909f9a92427c4ff5c1993ea22e4e0c95692f66449a84ed94322ea4a9c84e9139b35e4a1cafb91391c4a5442843d01d36b94d361cc85c936e64d32847d08f190627f48128ff3210e32b4c128c32a14345ec8b495111b3236149c59c0721424fb4c2a907932564e969ec95f72749476669a91d8a44349b4d2b922134025a8ab1cd0252c714e969d293a9212970160d79c0513f1678ecf189f4a44345ec9e55863a1326b2ca6d977b204e696cd2b8da122d26b1c9ec92a730c64272b51d74d2ef65a8aafec9fb186a57f2c5fdac727b24a9c84a9863b35e46e494355fdaa2e6ccab51d92b2d4657f494398629faf17247eb88b9244d6a3e2e48195042a0b1cd4798be9d9f4a1ccd74ecb9d963b3c9105775887e0b6cbba4f8994063e147c44ed19da2067485e559ba75e566c4fd53ad9c8a4eb2afbce452bed49667229258abfb390cafe52879c8657da9e6ce1b1c59426669f9098a74b392c9d252a79c964a9a9eece4b27b94ea672593a8a0ff41fc9e6516ba2d64f329e4d07f279147268e493c8b4cb699494351d9a3b26cc2b6bd1d91b1d5d56baa89f8bbd777acb6b59b5b36a62baab5d56b14056726ce489f6aa7f2754a9f4ec99d926bdad9dcec93675452e8a58a02bbd74094ef5512d841e750c33588d11026773416395b8a9cf21642e489f70ca6235c4e79431366a477cc5794e12076539c8968615225575a6eb48a00b8674ef4e195421b53e4ed4e195dcd8b9240a27f8cff113f54a56cc492951ff16ef621c9bbcb5470b0cd514f31972a425c9d09a6519166b2ce039da31e616f762b99bdd3b9a5082e10d237384153f61ca9dccad8719d4b6156e18e3a1c6c4fa86772dc247d47fd94fd200e0ca496856e1a006194443387531ff24b24d5654b5a96a27d2d26d12b349975ee40989630b92171cd3d9d7b207a215c47796e12e3620a44ac5d7b902669ecebd8605102669ec4b18953243e75ec47886753a7e20b47ce569390b223b44d59692a9c7145c1be94e2bb2b7654aa29068ae23034cbdb88133b056f1e2e49bc6b5370c84d4d52d79406267c4e092d6a5074a0c4fd5435bbea72eaa18c9fb032a0b1c4fb88d72a9e50c4d5e576b93f21ef4bb55b69b6d227e28fec9f50eae1d644ff9929222152d630294b4af2f5e5cdbc5025a04a27eabcbd6ad22d172de50188593042424c4d79cb6ba4f033ce9352e993fa0824974823b2c2951ee50082c7032a0bcccc495eb085a5144a7c586f93f21434b0e819528aa0b1ca0f99bb26da2804ace83250b026314be4986f06be51ecea5576b8e325daad2ac325058e5674be45e2193aa5e1a88adcf12229555e38189d5127a25d44729556bc1727ec61a9e0abc6f12c42579360a993191ca645b8daf6e19dc8d758559b3245eca6d56d7adae545ccfb5e0baa2e782a9c5cd9927155da6501976925b16d6650188ed25b177068269b6aa8635edca185da19406239ce5a5c9f82d6727a78bc0990b3a710aa07ca031396239c4d58853281d5da656792d4b3c718fccf156ff93ee0bbcb7f572797825c9cd7781072ed176feedf8a02b5bf172ceca55458cd6551484d5e15940626b4f0a5abdb57a27daaa8d51713f1532631e86cb299154fe39e87870e0654faaa0d03913ed41f60ca82f31f1a426c83e4fcd91ee3f32d71c9fd0e862734d719540bafb5edcf1f4ff1832a3fc291dcd9922f648eae77d7b70cd2535ad9fd037367d4e4e9c99ceeb40345ecc015c9f82b6727aa6cc2c7032a5362aafc8e512ea557aa37d7b131c55e1e49e9786aa3f477ccd95a25a8b26892ae7d5cf2a3d3b4e769946ebc671bd4f195d81b96e280c10a9d80a8df27f476d946f14a66802ec0dd8113ea27ec4ff9cb7140675f4aa89adf13f23c5ced085bb2eaa77044ba85c536b26152ee0ca03058e7702d6fc9f513f627fce5b9d813afa280c78b89753b4255442b793292e1e6b7c2c8985536b3204cdac9444b0ab27e4c2a9de10a1a6e34f1b9e2134a9554678b866913f2778428681610ade750ccb988d114025544bcb832523fa) (ReplayFast.packedGroup 6 0x16f4de3975d070e71ac6e1936710c630d495a93a11fe65484d8c83250a1a53f428683251c4a36144fa89ff070e232c4ba88031026510cab69c170cd66674ee1919b2a6e4d7c4a7895924566344d88922131b6243c70854fd93ee68b4b0e94fd129e68bcbdf9b2f30a567be4fe89fb05da27e4a049b3539e96c664fe82ed032a4ad4c43822102ea6c64cf7918925f6482ca0c84a3268d5026a048f08abef204cafb540993fa56e44ff88132bef25d4afb97fa9e133c246e18cad172a4ebc61090972bca6a7c4fd89f9032a545c69a89fd05da56e44fa9409195a2e549d78c21212e5794d4f8d351a9263c47848dc313f627f4adc82210b2e4854bbd985524da30d49d0526d9a9227e4a8b8cad1fe6548493699bb1da548564fe8597044232b45ca93af1842425caf29a9f1a6a3524c7889ff1e12370c9e097b913f627e4a8b95b922f6366490a959d295a69bcc7d8f75205a5bfc69a8f092b3a48544ff89f513f2234433589fb13fa08842cb8f7534de56e4c43838710263c240ca9029064a63a49ba85bd08ea770cba89e45354643ac817803706fa654ab7fcbad2dfe4f3c8e493c92a42768c8475409940623dc61a93a11fe65024bbd9855380e361416390f939d664e2a04ccad172a4ebc61090972bca6a7c6a498f12b7245ec6cc93c12f7227ec4fc9517140627fc61a93a11fe654848e48ee11b8627f464193cf28126c2c4ff8a0313ea19ac7da98972e465c5cadc89fb13f20654d2a5b0b975a6c2c4fe8099140623dc40982ed13ea22e487c8859041264e47d288af314255c4bdb90072d826cbc9599bf12d160e247fc5b0b9b0a6c2c6d0916927ba6ebc7125409ab7227ec4fc8a03032a27d44fb866b1f6a625cb91971734a93b4e76998d0adff389404c89f9310e165c1c3822112ea0654afb98e90a1a4dd42de847531265d44d5196ff27aa4a9c84a99af250e64ac708890f091a24bca0490eb38bd6db6c9592a7250e66bc84a559da42a370c4fc89f72b3a27fc4fa89fd225a27eaaceccad172a4ebc61090972bca6a7c6a498f12b7245ec6cc93c12f7227ec4fc951713ea27dcae18bab211e54848e493cf0cd6621c4fe8597070e08844ff81951b0a63a4ec285bd1c4a770cc5f9e4522d20fa4ace8da105866db290ac9fd0b2e56e41c38221195a2e549d78c21212e5794d4f8d4931e227fc6e193c12f7227ec4fc951722f636641768c8313ea30d49d08ff32a4247249e79215295a02647ba8e25363e67a44ff89f50cd6770c7da9e26b3d32eb4cf48d85361636848b49ac7064a15b4e0a98d121423dfc9c88bc135de6fec08499e6a42b56e44fd89ff13ea27dc3359dc31f6a789a850d17b22d24e2c85093cd1c2248549d259e993fa0884409819505da216445c96bd115e7654ab897b733d2490af13c38713f20654d2a4f0993f227f4c5789fabaf310b4ebc55f791fa23dc501822126e975e69fb9d78ae275dec6d0902723ed64e650199392d7947de8b498bfb17e47da9eedac727b24f7484a93ab250e5c4cafb51f79c22650aadcc9f52b7247dc4fe90f11e1219c433a919b2bcf785c4ff4f09940256e48fb89fd21e227d445c8f09296a407445395b923ee27f45009e23140617244ff897510265fec47e9948a3ef56e48fb89f5140222e478494b52bce789cd3d96bb23361c4cee351f793ea19c433a91f72336719c4ff4f09902627faaf3dc8913fd56e6adc8a032bce29b44fc89fb13ea3c24bdb866b37f627da784cf092b72280caf385c91b8616cc2de8a6d195a30d45ca8c212742566c4fd89f92a2e27d450088b90c7e360c4ff8813378e65ccbf89dcd38c636645d69a191c225dfc9498fcf2b72280caf38a6d13fe27d440997f10b2e459c5ca89f9184256e450195e714da3c244fa8a01117217244ff9973175a27ec2de85b3378e204cbf89dcd38c65dfc2cb967f38aa5a0404c83d91fe23894d0c8e11119e25d4179850d032a624ce218fe930ed3f3e6409a49319e3f3c4fc850d032a5ab49ab991f006e3c0ca1b99d29f9f6994ef18e24b4cb4ebcacd928927364e84d329a9f3866701c8b5974d29b65decca1992b22d24f646d092a72c4e42547e799af17862f04d77992f250d61dec3b92051daa3b92c3bc9ff2b72280caf38a011026773446788c513ea1724de38d99172a4ebc61a959b25124e6c61093a113f627e4a8b9a65195a6a7ce198dc31b06701c8b5974d29b65decc9593d9254e4254cd792871c72250cc3b99e3058e5c7ae2ac9fb05e630d40ca9517195a7154b939bfa9fe327ec17981951fe205d478b84b13c115dfe17989f9032a27f4bbf859701325a040b5967f1e0e76b47fe9935383168664ff95b91406579c50088133b9a27d445c85c932e62eb4de38d991e12718cbf88975172a4ebc61a959b25124e6c61093a113f627e4a8b9a65195a6a7ce198d4905e6370c2d985bd14da06546c188e5312634d448798f134324a4ce218c8134923cc4c67916b2a4258ec6d090a72ef6409cef18e252f2d3c26adc8a032bce17244fa8a01117227dccb989feac7727fc5ca96272c76695ae21c9fb0b2e0264b40967f07b24154db58175388612c478498c2b43327f4dd7977f0b2e02648169a18abcf56e4af388fd3291579eadc8a0313f227ec0ca95e713ee0bccd8655e7ab72280c10a95b914062804af3885d31d230d45ca8c212742)) (q (ReplayFast.packedGroup 6 0x27d44fd9cf50cee27fce0b956d11965be4ad790e923f6280423483250ada75e4a9b9348b36b204c4ff5d0193fa7404adc99b513f21c5c4fe951f39ea27fc2e494eeb36b27f4cda9d01ab72547c4fa89ff26ce74044fd59b593fa547ce7a99b513f553beadc951f13ea25d440995af29de2802d9fd5b92a3e27d44729b3f2dfa689cbc8971d0e3a63f448e989313fd5c764728f4113fd6cfe4fe95b92a3e4d8c4fd9d01b9ea27d44ff9c172df256bc8fd9d01140154fe4fa96fd344e5e444fb9d152a7e6cfc8f788632e3974061109d00a9df6e1ce7f94eeaa3f56e4c1289faab7356e44ba89feab7356e440d88f92a3e5fec4fc551faa3e27ecd869cf52b72401c0ca940913aa23e48488801125240b4d6c82c7235d56e6d869cf52b7227d4a0496fd322e27e4d7588fd11ee43c4d8a8faf13fe232c2b68325070e75e49a983cd262d6bae4fa9409361a5bf4c8b89f921e25e44bfd5b11845603241595917ab720c94d869cf5345a6c3484889f528125bf44ff9c171026645cd88894ea1234244a8f9b0d39ea27d4a0496fd2b726bac4fc90f12f225d6c47c97faaeb727d4a049b0d2dfa56e4a8f9cf521226bac4fc90f12f221ef4234856d064a27ec179903d2eb6400430296c32ebe474c25284a7094641440d390ab35da4d4ad75c4690ada0c944fd82f3032a1434d7598a5382e128ccb25091a09a27d4a049b0d2dfa42444fc976b2eb6258ce8c5091a12225d44ff5091b61a73d4adc94092a3e4244b3289fb042a6fec0679442accb2394431881b1002599448a9d853b815c4ed2b94db2e253e8681398bea8876c34e7a82152812424447289f52dfa2754a8f95b913fe705c40988cb10060e1ce7e9b11288624d4c298fa128ba6f74c518ffab61b6c347c68a03391227faa5ac67529693e36adc8387361a3e345d6917b1b32547ca049293195a2e544ff8813391227ec61a959b0ae6085477088fd11ca23e48b39a832eee452ce57950b1c22164464085c90b66307c7129827064a370c9d08d8521626ed4b779a649dc36c34e3489feb04f27d4d3d8faeb61b6c345019409139a23dc3a192d910de56e4f0a982732ee7174f1189f913fe204cc4a8ee113f6651c4fc850d064a27d4163943f02c21da43b399bb34aa515424799ad39764fdc99984d1230e6c52d86db0d2a3e5024adc89ff13f227ec0ca82f33b0a14341928975310e0e1c91b8215345a58740b09b3537f66de4bac97bf335216f40f693753a826cbcdc99b6b230a10e42289055205a6954bf5996f021a4beab1acbc313ea2f0436c963512ea2394dbe9c2533666aa482a9b2f2af947266a491c91a6a5482d2dcd4934b64762d86d5b92812788c4fc89ff13f6547c7709947102662542879b0d0a9214fc2b68325070e27e4cdd90b1351a3b7c8758ffd1e9a4d82d86c9ff2a3e27e4770994713f60bccd864f8da8123e3461a8b95285a307c9d093af2b364a249cd89ff391256e4ec28e25140615b4192838713ea4dcc4098d490cd636649498cad391a71a4afb9dc31c2223f48cd8c81238e450cd449a9f365e3614f22948d315634d4e1983ed2a6663c4a649a49319a633ca90907f1b861724af2542dab723e3419289ff3912280cd169c689f1b27fc4fc95b9281227d43359dc31f1a27d433595b93b86234440989f92a3e0e1c4fd8195285a40a4d2a4f8d940623dcf118743139a3b844fd9977328e6952a16c2f30b92034ca168f8d297a08a4ae5551fa81227dcbf789f50cd656e4a8f8a0311ee1d0c4e69d6338ba4b64c149827135221bcab487bd247a40f430292a3245e5f72ab4d4092a3e280cf1195b913ea27dc4fc89fb032a23dc3a189cd305219ac4ff9dc334a95f76bee9568aa3f547cc3a99332b727614712940921e217246e185b30b7a0e1c5ca93af175627d44fb95c3204a4a24bf7866b252632b44ff8d4913f6204ce469c6926e657dcee1911f1fae384447e88f92336320482991c73c8a34d445a88bd1b0a450cb3d864d353e0f941f69b2f21065ee4c78918b299230d49269221273e5484b1c98ceb267547c2e49932b0eb56e44fa89f713f2547c1c3866b13fe27ec40988d13b860654ee69a54b26727dcc9989faaa3f56e41c389f713f6547cc99987511fa52e2c3ac9ff30ea71a44fc5875ab720c94d16987522a61434adc89f713ea50244fd951f32667614192866b13fe2344d5e881312ea6b4c0b091df21e66afac3ad15313ea50244fd89f72b72547cc99866b13fe2344d5e897511ca789a8a9c9f72b7227eca8f9933365e525ac99c9ff2b720e1ca049e2339123b84c4b89f9328e6952f13d49723be164ccd9551f93ee27fca8f95b913f60e1c0ca9e273265547e4fc951f2bcb56e42b689f513fe4dcce44842d12ea0e1ca0495e538d208a4115919b22a661d4ec2842d13fe23441c380d701b25dc4bdf90071d9641541e3999b3c8a6a24cd05875ab966a24c3a83c33c89547eadc8387365e454ce345e27ab7210b44ff94093c467224f1354b78b9252dca8f5b73b6e6775283fdacb20fe5d34d2b922134023684b34977b2a2a47dadb6d3d52ef66db2af2c8132bc950264fe95b913fe57dca0455e592ea0e1cbbb97faa81350244ff88132ada705c8e98803119625d46a49cf51a6a27f44fd82ed2b7232b45ca93af13ea27e46109517032a425caf293c1353e5ee4c7899ef0b92) (q (ReplayFast.packedGroup 6 0x27ec45a81952bd640ec96586cf2bc6627ae8ec8533a3a5382de6c91937997716ab39dc513f266ac4ff5819ab7276044fa8975303166ae4fa89f70cd666acadc9d8111ca65ccc499cfd295627eaee2c9ff2ace77141c795b90ae627d44fb89f9227a194c4ea9d8111ca25d4aab88d713f65a4cdb994b70f9619a4e9494bb2fce474c369900f12ea10b4e7c9435283200dc97a8813341d52de4fd94b70b9250c2db9c42d2d2627d489e89fb071e56e42b989f73b026dcc3e586693a52557c0ca91d32f6251d476488132dc273fadb9c9f5227a27ec4ba89d52b72760447285c928626dcab49c9f5227a27ec40189752b72760447285c92d2656bc8ef5693b3b227ecb4994e6bb8b56e4500913d3b8a6084ec051dfa3be6a3ca189c24bb8b27e450089f513ee66ac89e89d52b72760447289ff13f666744ba95571006235ccec9a4d0b92771410a819528624334c7290b90e0a6c8cb4397ed2699559eadc9d8111ca559c4b1989313fd4e765018dc3172a27d44fb95c3175656e4636939d22f636649d793b1204a707489e9d8111ca4ac4d5c90a5277a5eec84c95fd195a7834d52875510de21c448d8923206e75444a85567aace27d44fb89f93c4e44b450189ff13f67624f1395672fea27e2ec4d8970cd6204cb919d892e2e6952bfac42d0a1a5fd4ea25567a25a56e489e98213b01789e89695b9227a7604c108a00b66730ccd995497ab7227d489e89f70cd62344d5e881312ea76044728fb53b9a525cd979e2713f560fe10a983eaeab45a4baa99d2a25b56e4ec088e513fe44b44b19892a0ab56e4ec0896311ca624adb9c19536e544fed9789cd227d44b64fc95b913f627fcec088e5312673f4287994728aa44b2c17c5733b865116e669cbaa25b56e4ec088e513fe73f4ca3989312c227d489e89f70cd62344d5e8813293e5fc4bf7897513f608548968fb5288a511cee6902910b660bcd158417366a6a3c8ef903b384a66cc82a9b2f138a0f64ab39190a25b27d433589ff10265fc4adc9d8111ca624c4fd8a013ad215ccee19435223d6dce8ef9b73336544f6adc9d81227a2394e3489feb0a32394e34513d93fe44f44fa86772b7227e44fe9851140644b42b9937d13f664b417d9d8111ca25d440988cb39fa624c40183872d764dfc87499472f8e4714ea49d79286944f64ff9851140656e44fe820f13f264b44fd82fb366a62bc4fa9bfb26fa5edc0ca9d8111ca204cc49913d3ad23d12c28c9f913fe27f4adc937d10ca27ecc969d8113ea4d9cc57985113f627f4cc4912d23ae0bec2168383375e0264e669763205a69cc1e6945136424a0ca03537dab727604472937d38d227fa9bec9ff26fa280cadc89fd225a0e1c2b989fb325a0bec107948913f263ec8168597220a6ebcec088e512ea204cc49958d2f8e43acb48890f125d4df64ff937d172a4ebcadc8c6d276276ec95889fd232e320c6109097298a53cc9de89f913f664b404c82fb225a760447289f512ea204cc499d892f8e34d4f0597b930ae6f3c48d891d25e63e3c9bf90e938721d74dfe4f8f9b8656e44fd992d375e3894896917b1b3227f48cb9d8113ea32b4d5b820932425edc7c790992d7a3612de7c9fd01326ebc17d820f0b2e0e1cc7d9bcf34c240b41f3969b2ae14df64fc992d225a27ec9be9a6f14054df64fc89ff13f656e44fe98af225a0e0cc969d8111ca204cc49937f21d27624be3910f22e2246c48e937d378545c64fe820f0b2e6d1ac96d5b93b022394c969c6913fd64b6896992d13f627e4adc89f513ee27f48b88a030cd6760447289ff1026770cc49937f21d23ed4ec497252f8e443cefa820905da75bc9039b58b25b27f44fa89f722e2280c4fd89f9315e0654335912d13fe770c7da97232e2e69528b8c9ff13ee45c4adc89fb13fa44b41c389ff102625d4ec088e5085a64b4dca96bb12b26b244fc9ccd0a1e651ca2a82ed379d45c64688813225a56e42b989fd041e27d433589fb3b0223948b8881312ea27ecadc9d8111ca27d47da9c89223e253c8059894a2e345c4ee69c6939fa624ccb9900b93f252aeca39d68b25b62bcc969c8913f13e3e4fe82fb1f4e78747c798d1240e52ac80596ccb4df27f4107859734de45ccecd8f3f252947164fe820f238944b650095b93b0244b4501997523261d6c3ae89ff288e75c28c9c9fb2b7227f442c89f5117276044ff88e538d2511ce7e89f91f4a62bc834512d940244b4b5d89fe9f435dec7d056bb93ea19dc4fe95b9041e22e44fd9d8111ca25d44099b952df256bcd649b5526fe43a44fc99472f8e5aec80e8597368e464c4fb512da25a27e4d6d8a0113fe56e4ec089fd13f60bb410789f511ca25d4e449d7b32be60ecd8880cf34256b6e89689f9140227dc4ff89f52b7276044b189fd041e27ec47289751026511ce449adb3af64dccc1d903d0e26400c843841d01b2604a896c9fd13f60bb410789f5140262bcd9a82c7032a0af4bdb912d227a27fa896c9fd13f627d4c578a0113ee44b44ff513d93fa56e410789f5117227ecec088e5102660ac83498933b9a5c5cbe391590b2e0264d3052f393fa05ac87b9a73042e4bcae4fcb95186a566a8e2d1c5393e24fc89e5851b0a21d743ad99e1399156e64fa95b92a3e740439e96fd13f666d4d9f871721e2632cb0196c32336579ad9fc9f9367e1434adc951f336a) (ReplayFast.packedGroup 6 0x44f4a298a0323926fb43ab95b93b026084cce51c9ab72514c5019d81227a472440f88e5393e7834d52887110de40dc48d8950b93f27ec8e4881f2b7276044729c9f032a7012e4fccad13f6514c5019c9f2b72760489e98211b0a28044e691c9103e23946368b9513ea27fc4ba9c8d312627e461099bb2f8e30d41639517274251ec875965713ee66e433588d13b863894bc399ed28a2574c81d939d0842675aa29d5b93b02514c8e4881f391a27faa29d45313f2621cadc82c7378e08542b9913d345627549ad91c9103e760447289f513fe27ece0b89751196200c17999bb032a677cdc691d330326fecd9a80cf0b7a5d741c38f45312673f4e359c1f10c64fdcbe398531ffa51d48c49ddf2c8d6f1eadc9d81378e472440f89633a364d6cebd89feb78f27e44fa88b9042a68ac9ad91c9103e27fc4fd95af378e41f2a29d45313f568aed159a7b13f168aeadc82c73456085482a857326b676044ff89fb032a6144cbd994728f54afe95f8eed06ba0d7cbe95a2ba6b668acf0889f8b45741549ad95b93b0227fc4fd99df34566144ab39c20bc23472440f95b93b02258ce8d9d7b13fd41564fd9453a6b656e4ec089ff30a266eca29535ba6b627e482a89fea6b727fc9ad9e1113ee27ec1c385733b5606544fa866b2b72760447298933b865f1ca225e1193ee472440f95b93b0223944fa88b93c22525a9adc9ff13ea280445c89f72392207cadc9d8111ca0b1cf0889f5140227ec4fb866b11a2472440f9dcd042a4d6c21189f513ee19ac50088b932e57846874937f3c21559eab399babb5756e4cdd9d8111ca71a44ff51c9a39227fc4fd905533754726d3d91c8a8ab22e442788aab4f756e4ec088e538d227faab3d5b93b022394e3489fea39344f4adc9d8111ca4724ab38a033c1a21c443790371e8227faab3d56734f647244fd89ff328f56e4ec089f911ca3d04ca3897510261434a2a8387227a76ac4fa8677058e677cdbf9a2b39760c7c98d991f283d707e10a8573383e5d2cc1f51c993fe56e44fc82c734f6559cec088e513ea204c8e49ceb13f60654c499cfd0a1e5f1cbc48573042a677cdc68387383e3d147fe93f72c5d5e26ab389f514066fb49b397892f3573ae8e49a7b2ace27eca3dc9f9032a0bccadc82c7227a760447289f531265f1c875947b0ce219d4dc69ceb2c66280cedf912f0b0a2434b8b9cbb230e55fce669e370b1a166425a843f377951eeadc9d8113f2065447298932f8e43ac91b8813227a27d4a3d84572ae21144e31971727ee75a49259451140616142bc857f139a48c4c02900134ce3fe2a3dc9f92b7276040ca88e531265f1c875947b1b8634d48bd8d851b3231b45ca93af276232b46109097383a5084de08d492a2e6a7c89e93dd13f256e4ec0819511ca624cbe390eb28f6370c5ca93af18da4ec46109097383a32b4d4f8d491a6a63c44b08813293e45ec6c28d9928426f0417982c7227a15cc10a8387366a448ceb498c12d025d145d688a91c4a58d464098d123f24e6446788c535965484948985534ae6484bbd8da11efe409c8b49ac721414f7650189cd186a4e84b2b9c072a426154bbd902727ba56e4c3753dd9c4a5e1c9ee95d334b147264fc9567227a56e4ec089f5304208548e4971137f627ea8e4da7b2ace70868bd95b93b0244f4c1083871b3215cc4fa88b910262e549d78c6d2762308484b9c1d195a6a7c4fc82c711ca35244fd94212a2e0bcccef8195235e6e34d9a8dc32246033cba39dcd3126527ce318bad3842233c46289612f8e30d469a8e252c6a4a4487598f123f257f4b4091c92a42696c640975520ae5b5ad3dd5b93b0269eccaf9b9513fd657eab38a0134f675ec4ff5657b60e595aebdd5b93b0227ec4fa913d05e6608410a88e512ea7224ebd995f36225e52d3dd4532acd68aeadc9d8111ca27d4409937f21d26d12a29c9f913ea2804adc9d81227a60844ff89fb12ea204ca2394533456677cd3d545393f256e44fd95173b0228044ff88131a922e549d78c6d2762308484b9c1d13ea22e489e98211b062394656821533be0bcc0ca82c728426fec6e19b35371a033c06497110b6616f4ba39dcd20d2624ca4f8d9922b2233c46297171a6a143c4b08c352522514c9d09bc1360e524cc6795212ce6164caf95673ace66cbc2b79bf6acaf595ca3157559b323684baa90a735255d566cc8da1214e5decbaa98beabe751d4af9808f021e0434d7a9188ace7366471297872ce6574cb895463a8c6692abc4d5b93b02239489e956713f2034c163978910d621b4b8b89cd12ea66243aa9aa536a275c4de6910cb31327e40ca82f333120b1c0698a01085a643410b94f93a0e0c64d5697c9315668d4a968ef533f55e26bc497ad321966e6adc9d81227a6084c3789fabc3b3e9cf0e99b8a24727fc40988d12b7227ec4fa866b3b022394ee699733ad2624acceca01140644f432995b93b0227d44ff999d1006235c9b391230706639421683ed2f925ebc9078ffb2ad644ac9648fc6aacf559c4ff95b93b022394e345567aace27dc89e89f53b8a280cce69a093b8a280c4fc89f7227a559c32995b93b0223944fa82c72fde19ac4669bed10ca085cbe2980f25ae4b2c4585a098cd66824df659cd940627dc89e86532b7276044fa87cb0cd26734f069aa50eaa729c436886b133e6d44cac97e4a597)))) (q (q (ReplayFast.packedGroup 6 0x4b644898921249621c48c392273871667ecd48a0311ce5c1c4e689fb13ea27dcccf98250eaa1f2cdb4999f2e0e66a450188e725756da6db4963f3a665f8accfc9fb13ea27dccd48a0311ce5c1c4e6999f33e6785433595f536d16a2e4fd8519351656a4233987b239e757c7fe5b6993ea19ac500858128a613fc10481ad13f278e4cdd961d36d20b1c0b099413936492cbc39a24b3e7514c2e599f2aa87280c42c9542aac7280c4739cb6b33f280c4d589f711ce27344fa866b10b2437cbc187730eea1854b85570793f65c1cccf945313fa0824ec09825335206b417680992ac648dcc7c8581064a43bc27f97c1296a583c9fb8a0331ee4324dd788f712ea13b49338247047e568ce25944f2f6a5d44816987134be50a2a5aca0310b252d2ab1d45309fe76044fe8209140627d4500956310b25bb419489f92f8252d6a5a92e8b33f27ecb8389fd28a6667ce679c1131ee749cdca89f8b82366a450189fd041227d442c9c35382267049c69b3b368e69c482e5ccf93f65c1c4fe945305da667cc7b9ccf2dc651241929237229e514c4fe98f7246e4324e6784ff041263d4cd48a0311ce5b2495682ed035a27d445c88591356511c9619d950b6a5d1cb11922920d26704883911938963e941609a8132265ac421c83a70752647c775983d231e4d848f992fd240d453eab89453219213fccd48a0311ce06b48a7955512ea033c803847110266f9cea58871318e3bbaa24c9fb2e0e733ca2989fd041263d4cd48a0311ce27d450088b910b226aca239d952c4641a47d2897510265122ab8d9a91406514cc7b90c911ce026417689f512ea204c276896312b61c64389910f2ae2681cdd89d4b3c563ca4c63980aa5fb07fc97e5d95a8a606b4eca89f4adc727ecb839ccf28a627f410498f53352280c4fa866b2be9749ea298a01246e432427f81ad058e749c0b092af2dc6752ae67d9a913f243bc9618a00ae0f66a4501945313ea27dc33597073b0213fce6785cb24b228042c084f32e465f64ee15ccf93fa27dc4fd97073b026094a2998f705da06b4cd48a03229e6754123824b049a733c192962108e25dc4c4b89f51f6a280ac4bd8972c1d733e4fa99a914063ed4500570793fa27dc4fd999f3352514cb839ccf2f626eace0884ff31ee4324c399b9509da78e4b0e9d4ab0e7514c4fd89fd399e0824c399b9513f1704650188e713ea21644d594473821733eb8399a9140627dc4fa866b13f6514c8779ccf0b9657d2e67c9fb2e0e43bc4fe89f513ee19accd48a03399e27dc4fa99a91f6a280ae67d5f533e7514c0d6820933e60bb48a79ccf395a035cdd650ef8b02514c4fe98f709fe0bb4104999f035a66a450189f513f278e4b0e82c721de497c0b090eb32825d1c95f969d00f25b52afac8e711a225d440997232bea21bcdf3570793ea27dc50099a91f6a280ae08dc112e0d479650189cd11ce4794df49632af07280ca239782b21f514c91b98f7219213fc10482f3035a0b1c8779d2702c25d44ca092af2dc6643c1959428adab4abcea55bada55e6eb4b6a5c0da8a613fce0692df37be499ac7cd4530496094415e98f92c414ba6501945313ea26bcba396bf25d21d3cd9790daaee76314bb957c1a29e6f7c15d80c9019e09349578490a587280c47389f5258670d4b7697c113f95bb6a2989f503465bb4ba39ab6a587280ca2992c33b1a2164aee89fca75b27d49b9923ca96b27d445c94b4b40f033cd035d9590b20824eca5dc394020c94a2989f509da770ce135941870a0e24ca098c4a79b4f349ec93ad2756425292cca03135e27d442c97072d7e20544079838a7574eac92c8e3f23724fb2cd4d4530b8e27fccd489fb10260854b9f945313f6204c994954b28a64ca442c846f0ade27d4c98913531ee70d4dae83a1073e5014c47554b93fa552cc129c6eaa9721644fa9453035a7652b9fd40d304a5cfcec0540d842a28041c3945308de50342c8954b3aaa454440984ff0ade06b480c99f31e9213e4d878a0122a227f41c3913f2fdd6c3eec0962137be6c3ae37d2613b01765645c8fb53b2a27dacd4c21513f627e40b0945309fe0664cd4846f12ea15bc9949c6f140272bc1c383252eea7504eaa940d11ce552c8589b2f0b2272944988f49205a5972e37c9f928a627ec0cc9e3908de204c4fa88b910b271bcea38fb531b227dcec09039347219dcb5e96f922e171be42c945313ea0d3ce379c352a8144fe40f9453069e0d4c1a68a010ae65c3ca839b95227d406621f82cb203144fe50085732e1e5b7c89f945338e606b41799df12f8625d4165931f11ce28041c3857313ea6f9c8c691a12b7e4024925531f9402514c816931f3a227902b2ed45303322804b2e9653283210e4e6654b99026233c81457ef93ea27dc33588d1357a4dcc4ba88132fde2394a5c89cd3c6667b4cd9910f0f9246344589be7387252847ea5ca593fe27dce52945313f21414f1c89f50cd63ed4bf882c714024784c17587385da497cbd898729e93514c28a8f49231d6c3e4ff89f711a2514c23789fd361e6b8cab0838713ea27dc33588d13b866af4f228fff07da53228e4d4532a0e60e28dcd1b91c214ece9d99e1fab36787add6d453069e13ecdd65453a8a6280c8e49c8913fd47268e49453140644f4df695b93b0227ecae3982113ee0bcc10b89f9058e0654af591fcb043) (q (ReplayFast.packedGroup 6 0x27ec40988e5070e49d44a889f90a1e71e40ca952526ad7186a299c7705922804e3089fb102606bc4ba9453140202042b988e5070e2564be39040b3b3514cd9289ff13f66764d0698672bad7876a259e1d359553ce63694f2bc3b7874c2b5b25b64a0854dab856f35f56d5eac987170b926d5c4ff8399042a15bcbbb8f40ab276c94ac989fab80771dce0196fab6af27ec2e49b25018e0e641a79b571e6a0b2410a97f905ca06b4c7584ff2aee3b9ad92c9fb0732172410a9b2513fe658450088593c3627dccd499310ca6272ca2981ad042a27d42e4880311ae221caab90cd2a9e75f4d5e5557b352555cec05961bc3627dccd499310ca6272c2e49453035a7604476821513ea0e3c2b9842d32c227fca83880311ae6af4e788865110e77741f69e21219a5e6491a8ffb200a461cbb89e3f38e96586a2981ad042a55144fa5931a8a664c44fe5e1bbc36514c4fa9961335208544ff89fb035a56bcd6f5961bc36514cdfc8a00bc37786ccd889fab5f771dc16489f935f66584e0181a1376e3fe2f0dc9fb073217244ff80d30ade0854bbb82f32f7a40847a04f2d9e5a057cd945bef94062734df75421b83a5082aa8dc77266d59aea7c966b1ff153cea7995513c3554d616489f92df665827a7c2091e9d6deee3b8a0136f654d418e94f8ab470824ad1586584226192a79cc6d29e6573cf0d541d93f20b642879c7928395eaebd59868b60315bcd804f33818e720a796cf2d1e65760699b9d80b64b514c2379b24af3366a443289cb140227d4bcc865128b2221c1f69318af6f19dc4fa5337a66e5edc4fd533793fe66a446593371402213c4fa88b9102622c299bd3372f6e27ea99bd453266e14144ff99a9119673d45019bb3353a2194e78936911fa23fc47396a53072734c192994d315a6314e135cf5a8a6171ccd49cf5266e514c4fd89ff335227d4f14950739e2472416394d9042a6cd481c95bb207627dc4fe90ff228a43d2f14dce328a5536610a933713fe66a446594532f625364f1489fd05e640aca9f943ea66f4cdc4fd97b793ea19dc33589f70ce219d4bdb99a928a674ac50188653a994cde99b89ff3352232ca2985c737666a7450188fd11ce2194b1096a504a60944192960ea66f66a4e7a933728a627ec0d689f913fe66a446589f508de3b8ca0688b93be64872a06c9ff281a27ea99bd45313f606b44ff99a9119627d4bd893370b8e0a847dd8a03353a5694432936311fa2404b5f9d2f2c42161419282512c1d4cdecd49cf528a627ec4ff99a91196200c4fa846f236a3b8c4ba933723f670acb904f4d9e9a66f2c2ad85539c94f2e9e598032e9a5dec9ea992b254e4a1ccd79094b9cb54846cc9ce49f2322ec2199068b8ef71dc4fd59db8072676ab82c8cd0cd65c12e72dce51f224eeae2cc09938b13e86e40982aba13111c28485b33a116db64099c82a78b370c9e29c0722d6536cdb65a9b8a1a047cd4d90c4a14f36846c18a011b8645ac853974d2ef63e84c95916927b236b46d79515254e225c7679094b6db5d34db653bb9b32360c50094db277650bcb025ce59b06512ca908d831402536c9dd9ce5236d3e9e42788aeabd3280c2e382c932fa0854af482b4b767280c42c9bb339e23e9ae41c0b92f6a720c4fb5d978102765c2bc9586b767280c42c9bb2b74b55d4dd24fa78e9e753288ac9ff3352514ca839cf121ea4452815d9a913ea47ec815521da8a627d4192921cb35366a44ff57cbaf963e9cd2c59a9b352280cb839e153c4623dcc125e2393f67854ec099a914065c1c4fb9e23275a66eac12c9fb3b02514c0d698253352280c4e6874321be48dce0699bb3b0271743b489f50f7a1604501874328a613fc4e6923d3052400433a8605255e4ccc933825124f57036ec089af10b2703286fdd81140628044d788f721bd66ee500858128a613fc0d689f93c7266ecb0e82c7395e11ccbb99978bc2b66a45019707139a27ec4739e15304a1d54aa19e153352280cb83875513f66094473945313ea4984b1f9d1f140221c443783253aea78e4cdd986f24e6492aaa1c9f72a866e54e935e15b352280c4739707139a27ecf0a9cb72766749c50188e7139a25d44099e3312c6256c38c9cb5221e6c0c9185d27940248dc2c0832528a613fc4fc99bb2c3a61bc0b09d27255e126c768893f2b694ececd489fb2e0e72dc6c28d99172a30d49d9959b3c3e667c8e38cad353e70cc500917b3782785464089f513ee2eac9cf95c30cd62344ef59abd380e61549b98a010b020c946c28c6d186a27eccd49453172a27e46109e39337661bca8b95fd34a649cc71290572c4e370c9c593932476422481393cc9f33589c7d39a56b96f280c4739cb69f4f3e9c7cc9e1d3c614dce4fb8a0311ce2734a2989f512ea204cf19896326e6256ce5a910f23ca5564a4187030ee26722ccfd9a91406239cb8389cd28a627ec27f98f7333e558c3aa954314020c942c092373516432486f963f32ee244c4908871230e70e48009bb1255e411ca145563b3525c1cccf95631402514c4fd9e15321e401ccd49707333e558c50089fb28a60824c7a9e15321e27e450189f50cd657d2803c9f931ee401c50092370b020c94a2984ff13f606b4ab884e509da057cc265007a8a6280c47389752aaa401c4099e3337ce3e0ced0524b94021604cd48a0311ce27344fa90df32ee) (ReplayFast.packedGroup 6 0x8542e381ad33620bcc4fa99a9213622e47a253dbb64a08542e393db2eca27ecc2e9028aecb23444ff53db93ea4f6ccd4582db64a0854c169765349a72cc851988513f95f56bea82f313f55f564ff97d5279627dc4688683140272648da9b66a7974f2cec057d5b64a27fce1a89f510b2171cbea89fab96727d4e599704b7cb56848af89fcab433e7c4e69b252b425c5c20d841d11ee6f92ad0c5cb018e3e7ce4c885911ee56827cfdb251405604642789d51006232c4fb98111f3e1854c7286530f964334b948fcaae8712fcb7b9742acdb047cb365479a8f262bc0d19dd3364a280c8bf89fd0b96031ccf59da92b1e5c5c42c8585355a27eaa3cc9fb28f26c945015479a8f227f48af98aea8f362bca3c956f293a6deaa3cc859364a23dcdf7556fb64a62bcab7835928f227dc341943b2af2474c4ff9001139a1d543e5925d2e1619349a7904b24054d3e9a78a00a8f3457c4fe534f885e031401682d901024d3ca3c549db15e5c5c1cc8a0311ee6fbc8af89fcbb2362bc5019d9110ca73c4898949d330162becd49d81364a27ecc5795c73b2227f410b8199058e172c79058af93f666a4d928a0310ca760447398af2fa227f44fb88cd13fe200ce7898e52f062804216838307da5f24a4e9dd0af9731b4be55aad841227f41098211140202040d682c908824324d5694f9239a500cd0a95d1005e27dc8e995790cd6040c369925cb5f727dc05c9c28b2170204220990abb2f765c4fd5aa193f205841639aa135f66edca7c5535b60227e4ef09534ae430854501821704125c84bb44f519ea2582aecbdd9728a66414b2f978f3b2e514c6238c492a2e27e40fc973b28fe54cc1908edb042a15bce84973513fe7224e3488fd11f223ecb8785bd2aea27dc81092c7326e3d642658a0d2d4e0dcc809557591a255d48145735902627fa76dca03391227faa3fd47f2aa2765ca29807b1db65e3c164951713f208542b79d092e6a27fcdb69c6937b2499447d88d10cd63e72a3fdd972a2e27e45019c8913fd597eecb951713f22394e3489feb8c371845015435940608549b69422af1f6c9450188f73b2e545c4fc9c6913fd65f650182170412480cb90c9cd13f9408638b90212c0d6e664328a02b7b327dc6248c4703f25cecdec93e92a664314d0b84572b994d465008573070e4c62ae6c07b13ee685cae6808f08a24d44dcc8a0cac0f0b24b035d97bb2e5c8442c9ce2ae43765cb8b8a012e42280c237997cae43765c43299053351765edec93e93b2e66a4ec088e52e426c94bc796cb0b0a28042169434ae43765ccd489f52e4227faa1ac3832869765eecb81ad0592597c4fe99d52f6251fab2fd65f13fd568650189cd37c9597eecb965f3b2e6c940638a03139a23dcdf2565facbe5f5450189cd11ee6f92bead65f042a66c4bea95c4b7cb4b64df79be4bb2f27fc2e585c71406204c8889d972cbe0b242e085b5035a311c624951713f21cec0fc973b2b423e648838a0310264444b2f82c904120bb4ad19e0d2c1227dce2c96c91419441e4fe89cd220e171cf065107a20e171ced48a02a20f5854883903b13ee2344ed793f926ba406c82590d1134248c27ccca03102664148885d978b96171c50189ff102644442e085b51892311c0fc973b2e2e216450083253b2d44464fa911133515b3ed9289ff38c2171cb678f9913ea66a44fd88cb100608540d6954528de27547718483090a472cd739555200227e48c196db2e822292771c9ff102627fc2e389fb035a25d4d9299a91dc627d410a95451006232cec188ad14024fdc2b99b493bba0e1cbcc9114ae83232cba0992930025b643288a0128b2221c1f69d72a8df51bcb679c610b8e27f44fd82152b766efc11c846f2e1d51be7cc99a9364a27d49b389fe9f337184b6799b113f55b3e4fd96cf1f3227fcd9289f738c251bc7c28f873bba280442c98b4a8df71842e389ff364a27dc46893cb042a51bc4fe8f992d9e55cc3ac87550eae64a4bf495c4aae7171c10a946f13fa2734eee8a0110b226acab956cfa7960b2410a8f9913fe27dc4689c610b8e541c4fd81ad28de27f44e696cf1f66749430a912b1f813ecee3085c7279608544fd89ff28de27f47cc88e7139a3ecc4ba99b29f833f047db9590ad9f40ec3e596ceba4b27dc4689d251f725ed415a4fb393f64f2c10a89f738c2171ca3789fd30ba27fc4fb861311a249747d989ff13ee234440990e2b0bb5ed434195c4a8df0b24a37985cbc430b2410a89ff13ee23442e39e210c2627ec0d695bb13fa45bcae296cf2f6a6ee2f10c9f713f6272c401886511ce0b2410a88d10b8e56ec4fe86533c426394e8e919f14020204eb953cb9f3227fcd9289f526ce66a27ccdce338c156ee0d68f212b7578766a4952131e278747cc93ca9f4f232c7d35c61b8c25cdce3c9453364a27fc4099c83042a0b24e119c79364a27fc40988d1205219f434091f53125708e4fb89fb3846441ae3cd45312c671e44fc850f2b1606544fd5737a8a672641c38a00aa374c64a8d97372bb571864ff9c6133b26c944ff89fb3a8627dc17994531026720c10a82c911ca3d04dca937f21d2511cdaa81af0f4a1ea44fc9b45203a3fec2869c79283a5ef4e9c88a51f2260d4d149a850b7a4564940930929d607b4ed6824f047a4b240918a0d3726408c7a69108b8c37184a298a010ae6))) (q (ReplayFast.packedGroup 6 0x5d0cd948159284600bcad6930b047a4424dd483212602482ca685ba988d25b3ceb399490b7a514ce848ffd375253fc50694e313f55b3e10a96cf1d8e3b34a115247a48e5f34e305247842a27fc7cf9453248e3e844fd89ff3bc65be41cf84692a164edc7cf9d4313ee514c9bc9d671c22491c409856f2bae620c7cf9d4313ee514c9bb9a9b2d51620ec4196b5054a16f415785b3306e50d49b69c292f5600bc02497d52dee2b44982835b35294db6152936d34d1620e84d8c6d13fe3e7cea18bad31064ec4a2989f72af62e5c8129c1d353e50846c18d991a6a35246e18c1f33ee63fca909c0730aa45acbbd93d132863e54be5970d19015aa6ef196f9073e5c5c7cf9d4313ee514c92394232d5200bcad69c81388d57c6af89606ae1b738ccb8c9ff2a8a65c4e3488fd2e1a6f5cbd192bd388e6db4b36597193fe750c4fb4f9fb20a514ab4cc2f335f5503e16498649f233e44a07969920c55e8ebd18edda0c627fc76e8f9f32e13b768318f9f20c6165c76e89fb13fe204c8149d4322b259fc4fb9ad7074202640248f47216a6e2cb6795ff248e731a76ecedd20c6280404090eb08824d42c2bd8573b2e6972e8ddd1b0a1e258c19095feb52b254cd4a9b87355565c68318813119660accb8971914024fdc2b980811ea15e8e831909b0592083cbd1506393fe204c83199a930c2491cc8291c130b24b1ce7f89f900720b640b094792b165a84b12999109ee27dcc05928100ea521a831c81320c67644dca89f930b26412dcac81320c67644a3c924739fd7646a299d813b226e544fc5545aa8a66a29e2cd4927895db6ec095452efa435cbb695b0aa8b08544fa9b251196514c2e389fb035a5514a2a5da9842a76a2cbec21532f96a6e08e9a9aafab5f54ec055e9af9a57a2dc5c46f2f9a6e2a92ddb2524b6280a796cf2d3b0159b6b3689f4b6db031cdb65a83b5065d9ad16da2d2ecd6196e3b9864b07f71dcc1f5949af9a6522bc0c2152f9a5e02aa8d55129e540cee3b8c6d276240cc96e8c32a66f30d4aa88c6d206571dee3b9336b86b71dc99b5859b0b2280a7cfd7cd1f3d50d6be69434bc3b5f34f0e515f939a280a853d7cd214d4f16be693c49f2b5f347ca5943af9a650a7e6cfcd1405508ebe69422a6cf4d9c5015677acee280aed4dda91405542ebe6950abbc75f34ef1560990ca280ac03d7cd300d75febe69d7ea7cb4f945015cffb9fe280ae71d7cd39c573c6e788a02b91372245015c39b872280ad09d7cd34254cae9958a02b0c3618450153b7af9a4edabd7d7af14054d56be69354a25744ac5014f91920a280a831d06314055ec63ab8a02b56b1d6450151c190b2280acb4c8e71405503e4838a02b0b327fce4489ff30b21a0cbe6940f38ee65a48e08209356a2164bd882c909fe3e44b0497cd281e65a48af89faac135824e1a968f102a44c4bd39d1f330e4aa401a802f2ffa0c8493e91e91eae23f4957848f25765184801809702c66e944fd9bcb05da4742c2cd9692f9a503ce3b89f713f627fc8af9c35356a61648e082ef10b2026410490f705925ec4c7185c13a7613fce2b87a70d161a2486e92d935f6712c9039a81064249f2e2bd40309fe5f347c89c572cf23ff4e25929b064247ac03a836f255e6b32c2cd7cd281e457c4fb82ef38ee4704104885905921d5495d98591f12747c47e88ff2d326bec83497fd117672aacb4d7cd32d227f2d5ac9ff2f9a503cd5a875513fa5ec416489fb09e6638ad5ad7cd281e5ec41649ab51f163e1cef689fd13f613ccc715ab5903e6ad4be69d1f2f4e70d442c9c8513ee5ec4a0782c9069a0d4cc1a94f922360d341a994f938ee0b24be690051202432496c80751fde096481681633795446eb4c911b3b4a715c7fc97bd200601d4b558eff007651f47fd908123a6537c4fd4ff9a9f213fce3b8ff9255e0564d948f2d1ea63ff2d5adc8513ee5f34a07835706b26ad44fd5c85869e207ce4289fea81f66a4a079d80bc1f0b6401c9e0f2b4e14340f59102af7b0b2403a80bf2615725eb189c96afab047408f9102b62357144fd5021a8a627ec81095d6af9b5f34a2989ff13f67224aeb5535aa6a27e2be6c5c713f65f34d8881ad2f625f54bde5b11b6222804be6988513fa4984ec05b11b62227dcc4289fd2f9a1d54bdb959313fd5ede4fa99a9364a5edcd959e2d10ca2334e8a88ab0d226be2ac9c9fb2aa20204ac98573362227dcc4289fd2f9a06b41648441070e71f4b0695a110e221bcf1c82153aea58c4bd8951abc7327e4f1c99daab4327ecc4289fd36225f34ad0962513ed564ed8889f72f9a27fcd929d42af9b6c444fb97cd2b2623444ff57cd93f65544be699a9236a0e1c10a85730b8e571406180bf01020b24b35831d0882505a8dadb1113ee2804ac988d113fd564e42c85c713f60854be699a9362227dcac9985d236a2292be6d7cd362227dc4fd982d14027774ac99b1113fe78844099110af9b564c4fd8215362227dc2e39d81236a6174be64f519ea24c62d88c9fb33620bccec09b112d9e48dc5005b1193fe6c942e389f53b0227ece1a96cf035a6c42c42d8853b025b3c9ed98853b02239ccd4900313fe541ce788ffb218625d483358858b8e621416498e313f56216bd88215310a27ea9edc5c708f2083c9ed96df1401426ee3b9336a7b74f6c40989fea7b727ec9ed89f7364a) (q (ReplayFast.packedGroup 6 0x424c2c29e1735416f968319be513f569068319c77348228040409de523820b24b0385853b5258c2b03c9fd23825d9c8495a41a3824d9cd209da913f6418cbb380b905920bccb039615035e41344a75a41b48227f2ef2dde513fd6c468319367238276a4d885de593f6418cef29c892bad77968319de50172470416489fd22be500c27f936713f606b417997d12c0e73cccbe93e5042e0d3418d92d52e424cac11896772c2d5f469b397d0a807418ca0189faae4347044fe915f2e424f94c9b5de5b20a418a8e0d06323827794e4c536793f64d9c83198592bad4d9ec829063a0c627dc9b3945337f266a4b049d8121ae2804bbe95b0a6cf66a44fa936713fd418e4fa99a920c64d9c4ff5063a0c6172ca295063a0c67604cd496cb13f66e644fe89f532d2435ca2989ff26ce3f34e8591ef2b8a6754e5682092f6673bca6b80d7140210b4a29834f13f66e644fe84ff064a1604c7b9bb1331a42bcf1d506393f66e644fe82ed28a666a48319b9913fa4404e0b506393f606b4a2955c5ab8a418ae7fd5c539fd435eae290d6b0b35714c2c5767ab8a5d9a8afd5c522bd3f36ae28fcc9f1357147c45367ab8a4d9ab3bd5c52ced5826ae29608a7cb57149f25c89ab8a7222e1cd5c538715b2eae296cab4835714d20532bab8a4caa96ad5c525a9424eae29092bbcb5714ef255b1ab8a56c2eebd5c53bad5ec6ae297b0b56b5714d5a51c1ab8a4702cb4d5c532d15df6ae2977cb7335714cd488cd373227fcbb68803140263941f695c5335273c4401976d3732435cec089f536b256c49b3912b0b0a5ebc93855c5ab8a738c7cf55c5ab8a55144ff55c5ab8a27dc4fd9355059266c405c965b235e27e44729c6913fd57164fd93552b8a19f4340821530ba171c8fa89ff13f671a4aeb55c5ab8a27fc46888133b995716e71965b042a27ecae280bf0186684a9aad355213654d4ec05355a6aa6c9484d856f3b0238446368dc3381e28046c19ce32cb65b3c6568e253b2e0854e8489fb186a4cdc8768c8136da571496e85bd36a670749da94c51a6a6a7cbdc89ff102671a447e88f911f63cb4aba89f7175a5334179902126f2307cd7d92c706366c14ce984992cae6974f0e8e3b243269b42689b2d2a1a57329bcc21526f257c2db6dc0f14027604db689fea1db738ce078a0126aa76044ff9b6d2cb627ec17690ed38d2069c0d590b53505703ee079ce32cb5703e1c39d8108820204e0789ff281e6c94e46909b3b020854bc08325088202049aa856f102625d4e3488fb11f255d44fb9021392e3d64d4a5781bb027234db689fea81f7604040940f0ade11bcbc095e907264732e46c56f1f3e11bc1c39780a6ab0b24ec0565bacb64d54e469a7528a6426cd8082d902c227ecaeb80393bc21434d9096192dca3ff41909a2d38d227fa9aac9f92cb615bc4ff9c6911fa4d544fc9c3518da307cb0093b1186a3b749f49b53383a27fc40993d30e2e72047799c8d2cb65b3c71289fb34ea685cc6894531a6a6f147088f9f2bfe0c946c19b253a8652e4c15902913ee2eb46cc9159118a011cd829ad725226c1caa88c8130ae5ee4a2590a734ae3524a9055ff93f2514c76e803513fe204c38b92c7391a596caff96992b966222b4cc9ff1dba514c4fd8f9f3a865a644fb535593fa083c9aa965b32e23e7a76ec9ff102627e438b8975258e4f4ce408ef3391a596cb678e25386a15bc61a89fb34ea685cc6894531a6a6f146368c1f2c024ec47088f9f1ffa69b476e99d10642746c4fe8c81352a6c9ca628f57383a49f4c858d83278a27f4e3488f90e2e7204b2d8f9f28a660acd899810a78b3664ae59d43297240a45d688c5360a4a44aa898572789572e409856f2b960e64210821b300d685e4fc9c35391a596c2b789ff38d223f410a8f2cb91b27fce4694532bae27eae46c81339193b76d3a94531dba3ff2d93cc1f2c02765cda95a75acb669d4d9389f713f21c5c7cf945313f627fc4099c81364a40a48ac80b9342d6c9ed939b252cb56c9e7cf9d4313fd69d6a299a752136085403d9b26b4eb514cd3a8217213601ec7cf94531f224704df78f77302a27f2d3acf9128a669d47cf920322be27f484d95aab4eb69d488595ab13f9596e7cf985913f6575ca29581582c20b64c0a965aa6ab165c9aa50638d06418ab67db252d9e700c60f924728a63e7c4ff8813206622e488f89f7286a27ea819d247042a514c7cf89ff08d26db4819909b3bc65c5c2b79d7f1b065b3ca9a9d671c220b24ecb8cad1a6a204c6a48c6d1b862e5cc25909731a27074a109a9f31e26b2c7d38d9922d65d34a6d8dad33a60ef4ca493f7115e4d74b6089f705e627eaca4d453213611a492396cf3ace3e7c69a8cad3b2e3844a9a856f3afe360cca48215059227fcdb6984b31a235248198c6d172e425ce0e9a9f31e26b2ca108fa71b32370c8b5974d29b66744a7299d320ee36bc2de85933a125d0cd948159284600bcad6930b047a5abc86294ff17562834cfb94e336663e52e01d45308d20854ef1839f0ade0584e01983f3c1e27eaa1ac215286a06acb0354db972e425c4ff88131a92426c6368dc31f3e536cbbd994322d23684d2b95212cae71a447d88f92aea63fa7d3c21528a60b247cf89ff08d26524db6909b0ade612cef185bd0b265b3ceb39d091026232c7d397cd34ed3e9e1df8fa727ee) (ReplayFast.packedGroup 3 0x83189ff26ce6904c328a011e6673fcbb3906305923d3cb8a5367a0c65d9c9b3986514020b244fd96152b456196bb389fb05da6194831976738ee0b24040820932a227e4e4489feac2b418cd208f3313fd6196bb3906326ce0b24040986534820824b0a91cd063a27fc2208f332b91690640989feaecf5d9cd2089f71f124704b9189fe9f1369044fb867d238227f47c49905325227fac82d0632ece69044fb8681238227f433e99053bae424c7c4935d10ee70e44ff5767a0c65d9cdf28f9f018e27f492d9b10aecf418cdf289ff2ece27f4d5a97b12382)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008001000000040000000000000000020008060000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008001000000040000000000000000020008060000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008001000000040000000000000000020008060000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 77, 78, 87, 101, 174, 204, 219, 231, 235, 250] 0x400088008001000000040000000000000000020008060000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
