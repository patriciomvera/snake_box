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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82c0f4486983d223e242bc3630b6912fe130825b0935019603284bf11f51d9e13387669007129c2eb85210a3520062eb87fb9136221a3f6c54109391fae29f859c8fd304043e747e783d225240f147cf860e0c0c24f47cd9182225442b88d48f3b137c4638861115e23623cbc89311561e3a3cac6190f11196632c865b12151e4e38789a10e251e4644d889f05c51e3e44689af11111e363fe87ff09391e2638f871909411e0623e871f0e011dd63c087748eef103c3b687758f0612823b3c2630935169e2d389850b410db647f835d06da23f4452875e8ec30344069849e8ebf1a7c41b880a8e130b4c168849a88cb0d8c3fd88fc881f23ec3b484650ed90b2620785f2858f0b24163849a854f0a84153849e8dab358c6b946c38aa22f52360c55117a51afe2a88bd08d7b15445e744e389c62ba235dc4e315cd1ae62718ae48d6f138c57146ab89c62b8228ac51515b51a1e28a8ad88d03145456b467f8a2a2b5233ec51515a5146628c8abc8cf7146455d46578a322ae231ec519156d18ee28c8ab48c73155452e46378aaa296a31ac55514b118b62aa8a568c57151c51d454d8a9a28aa314c54d1451153e2a78a1c8aaf153c50d4517941a155c28b89fe8bd3155c4fd45b591fe22c435988248b5b1d443eb87b68b270b3c24d45778a721692287c50f0a22242a2b9c8fd0d3a20dc40640b38166126a2b1c4a509761d1c25a455997ce1ad45f44551979212ac5e5454b957e14bc56045498c1e1844309861509421cd439c890a842323dc10885430c051516030805c89a30ae4181824905f501ce268807311ed146655884a7156514565678ad10a17151447f44f9957e24cc56044e595d62bb4099c1330ac623ca271cadd09722b7a062c0c5150d13862708a97150e139427085530aaa2a5c2718a4d14ba29bc2708a9914ee2a02272ca61125a298a271ca871486248c52244e18ab213e42aa8a5f0aa629442a88a410a9a28c428584e50a2a14642a484e309c235c46b789c089c313844e744e389c627722a4c54913cd146628c89f48a2b145450244e589ca2852285c54b144513e62aa85530a8e15342a78a7314ea298c52e8a4d149e291451e8a2b143a13e428b850b13fa27fc4fc89ed044227aa27cca0d09f228222acca771509155e2ab89e9094627aa2abc50b13d9155652984b114a9154e2a38551147d151e2a985550a8e145c2858a0f142228244fe89ff13f227b410f89ea8aab153c50f45538a9a28b22a8c5510a9e152c51045518a9a28ba2a7ca17095a28622a6ca25094a289a2a5c4e50a8e284a272c51509ca280a28ac5190a2a27ca28cc5490a3227922a4c5490a9635bc6b689be8a9713844e6454989c6276a2a3c4e50a2e2802272c51509ca27c228ac5190a2a278a28cc5190a8e35b46b589bc8a8f13844e5451989c6276228bc4e50a1627ba272c51509ca278228ac5150a2e35ac6b489ba8a2f13844e4451589c6275a285c4e513be142c28a8d671aca26da28ac4e11389142e27189d289cb13942858d691ace26e2285c4e1138d13964ea84e391da2742270c8e91385137e00489690015137600489670015136e00489650015136600489630015135e004895d00151356004894d0015134e002891b000d12e60028919000d12c60028917000d12b60028915000d12ae00089130005129e000891100051296000890f0005128e000890d0005128647788eb120d127e47688e91209127647588ef1205126e47488ed1201126600588e70011125e00588e50011125600588e30011120e00588dd001111d646b800a88e7234c0054471917a002a237c8bb001511b63f5800a88d71b0c00344698d82001a233c6bf000d119635e800688c71aec00344618d72001a22fc6b7000d1176343800a88b71a0400544598cfe002a22bc559000d11562ab800688a7155400344518aa6001a227c551000d11362a780068893153400344438a96001a21ec549000d10e62a380068853146400143ff89ca001a1fbc4e3000d0fa627080068763137c003438789ba001a19ec4db000d0cee26c80068667135c00342ff89aa001a16ec4d3000d0b6e258800285b312ac00142d5894e001a162c4a5000d0b06251800684f712840034251893e001a127c49d000d091e24d8006848b12640034243892e001a11dc495000d08ae23a8002845311cc001422788e2000a112c46f000508862368002843f11ac001421b800e11a40024219800e119c0024217800e11940024201800e118c00241c3800e118400241ad800e117c00241a18006117400041858006116c00041838006116400041618006115c000412180061154000411d8006114c000411b849e001208cc22b0001045e1148000822b089c0004109844a000207dc221000103de090800481eb047400240ef82360012076c119000903ae08b80048197045400240b581ee0002059c0f500010286077800080ff03b4000407d81d6000203cc07f000901d603e800480b701e4002405980ea001202bc05b0001015602c800080a3015c000404f80aa0002026c0510009012e027800480930134002402d80960012011c0490009007e0028023000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x160e2c188f285c70b8c47d48bf89561a3a405c80b11f9209e41388fe905f20bc47f4829905223fa26dc4db117d209641288fe905b20b447f444589ba11123b7c76f11f51dae3b588fa8f3b1f6c3ce422d895608b23b6c76d11f528e625684a8946f0e4447e4a35894e03e2170c2e111f50b9617288fa85cf0b9c47d4a3385d623ea1adc4d706b50ba617488fa8ab712e42ad4a31894a017205bc0b711e1030606088f0945f02e447840bb817623c2012c4a3004909662698258872f0e5c47e438f871e23f21f6c4d907d9054e0a988f2945b05344794053895a014a0a7c14f11e505460a888f29457129c28d41af835e23da0d8c1b111ed203640688fc901f203c47e457f8afe23ca2bcc57911e516062c088f28af715ec4794811902223f2510c4df11b1201e2f988f48fcf201c47e465783ca23e20f3c1e711f1153e3f388f8896b129425a444789be111a23fc8fd10a2229c4044037806e11fc47940898cae02245528aa7153a2a6c53b88f101b22a1c5458a7b0a9e282653084f114c502265048a87144223c453b8a7b0a9e29840448a628297052c479409b84d609c424d40998136026424d4a298f6e269c3de45b1963e16c459048bb917623f2513c3610935289626f8431088d11de25186c9091e11da2bbc5ab0aed282e1de89570775281e5038a0a94132824547489d913a34da511c89d1a6928865048a9093fb27f451b49f393e6291a3b4c8fb0d421f443b44a1f91ea184c2fb4a1d98720aa461d4a1b96e2185c5b9478598fa1e1463f4a198b7a05fc2508a1789a6127a50acbaf04122eb2509cb7f17022dc45b98b6512962d72508cc390e4230ea507c07300de279630088f6925f219c47f48ef8f1227942504677912a224c4854637877a254c1da463588f61bf2104c8f9041219dc47b462b91f207c44b441e191f207c40f08555832a064c24d45538a8616722a3c8fd06ba0f2c1c84519894611da28ac8f70a76184430244f791de23da271c7470e861272270c30506022422157cc39055e30ea062c92f141e028e27185150a9a2b3428c86370c5613842a385530aaa2ab454d8aaf14c229dc0628a61153628cc05188f0818b28ec52780c514c62a7427b8a44818b29745258a5b14e22a040628a928c5718ac53586348c6f29dc31b8a81152a13845574a0f89ca2bda497cb0b161224bc27ccaf909f22bea497c54d15921a1c35d867b89ca2bd22a6c67b125e282454a854d0c6e2a0a497caab14122a3c5438aa9153a24bc54d4a098a9a18d653b8a7e8a9f145c533454d8a2e18ac53645178c6a2824507854d0a9e281c28b4a0f93fa28e2504c9f31491281e5038493141113565dd84d5177928365fa84d317ed281660186d31809280e65587e51959280650088fd1a16214c6844a019a120f3c685489d913a34cc4538d30913b227447e49ff9aa613746aa46399ab6137c6ae46378c5629c431c89f30aa62932315c63713fe27f431549ff93e6292a4feca3311ea28d403288f089cb139447c45598ab223fa4fdc1ab11ed27d6441849d0d9e1eda472c8e5110622124f9ca4300e629124f8cc33188a311c4f7cc39187630b44ac8c2493db12c424f49eb9132172c44649e9849a09ac11649e78a72168a4f2c69b0e09278e30986110f112786395890a8e4b1c2c38a84870e461284392890a8e471c8c39449df91ea14b447a88990cba17e24eec5f911e9276e29685f8873733bc1cd8cf08e531ca425049d98b4210f416a84a0933b23f4406899d101d275e19d83f70a0127564e8861b118517c62f888f493a70604484443d8b3a10f42d049d18c3e188c3c449cf80d6127a2c9c2cb0b2506ce0d988f6939b23cc09883d5029915f62be88f2826704cc47c48a7914e23d24e5c08b011e126a39ec36b06d2126a399c7330e7a12824e4c50305fe13fa4e3c76911f52716206835d0809202640488fc938733bc41d8cf093830ef44aa83b6937f23e410581250fcd26f63e987db1215119623283b683832dc40e08b729377032c24f48838eb6220a4dcc6cb0939009e01388f0920b1d6448249b79a72108c69d49058d961ee244ecd311a66241444e88fa92231f7c48849a9964a2cea4d1c4c30c0d1dc63b888fa932f1acc432870c931323dc33984c90bc223aa4b4c1e111f1259e1d0890892cb20a44d0882c922319e44884963876a257c1dc433d85ba0cf4282495d9a3a136468f4945928a07824a6c6c70f7d0c2663e830918fd251e6778cf110862114250493389421a6c3b8492d98ae31a2493ccb709ae32e248dcd3d1235248e30588f69207240c6a3491b92063512483c90711f5246641a88331215245e2ae853f1005245641f890a9223231c46c482b905623fa120c2411221244e459853b1049244635288fc921f23cc2be844d0af5243647f8827136a20aa475c8eb11ed241e173894f05d1241669884151a651e2e3c5890a9207350426d8d429203150c41248ef8ce623aa36cc6d90dca1c3a476c78d110923ae45985430c01238e3ab88e291cf1c7442686fe91cb17842ef849c91c71d5424e48dd8fba1eea46bc85110b223f41ae83b691a716744c4859e91871c6c38e890a8d6b1ad447f48bd91e615ec4c48578836f2dc40db8b728e1b1c344d2870a91771a8444b880883c7078c47c47778eee23ea0efc1df11f1220e3ac849c884b136c21241e991f2) (ReplayFast.packedGroup 6 0x246c53349bf937e23e2123c247058a14024dfc1f1137d2fee30984a097ef08344844bf58aba158424e4bf3969e2d925f8c6ff13321c025f7c491132d2fb630984c70c0d2fa64048451102124de47c81df126e195a5f3c8f70a6e184451e4be588ae112451e49338d4209ee37e827b0e091dde47d87770eea12f44994be382622f861e689c097bb132c25a4bd5827e0f941da48a99152105447d4b6191f612f45b04bd38dc61bac4084b4b900e0e1c4ee4ae791fa2b7c5a5476995ce23da395cbbd05e51ca647d88a50ed1024604680910935189e49783b88c3b187431086250e55187630e86250c4e1884394890a8e571cac2504bd191fa203c56f824f058215e25e7c8f7147a181c29b84c30f112f2e29d8a3c979301cc03684fe978f23c401780e5017524c64798a2d1262054a5e2c8fb047a0c0c5194bc390ca154a5e0c12d09352ef6039807109fd2eee1a88087066125964b288fe93b31c2c387845f13b12e1623d85189707048c51a4b6f89721f3a563c8fb097622945b0409981322b1a1f4c33307d214125b6c8fd114a1a844054b6191f61a843e64b5789421e243548714969723f4408880f0d3a14ac2504467901e119c4044b258fe21fcc24e4b178d2e22fa57fc8fb097a28ec1ff876c95d30f2c49e4ae78986184c572c923130e181a56dc7f115b52b8e20a840d11152b860c380f895bf20dc41c84a095bb226444341b38d2e1a3a0d8c8f7036224940d94adb8d321a3a49ec3b7127a0efa513c35f144d2b6647d8ad1159a018c4834ad780e6132c17b4ad5846208b2093c0290122049c0124ad3846a08b2568c16902da1f3a567c11114692b360b4816d093d2b2e04e8ac786a20cc2562c6f10dee202220ac8a7082a23f2561c7ef08ca0f2c47e47d1805605040124345868a1f4447d4abd84ea09dc24d4abb8fee1fe424e4ab98b9623d255bcc8719120c246388c5b18c108de11a82370f9b23ec3e389c68cb71f2426e865b0f992ad647880c1123e02ea559c3cb04be0eea558cc5f18e52abe62f8c6e955b30f46284aab982a30a2554cc15185d1a063408a54954f2ddc5c649ff93fe2d82552cb4b16c12a8e5a58b668d571aac59d44e589ca2c5a546caff162d294e2728b1094a32bfc5884a4f9402294c5bc4a0193fe29445b149ff93fe293c5a649ff8d56280459e46ab8a8a27fc593454589ca1aac58942c7894a004c163854489cb19f42728b0080bb129404580610312017250cc5b702ee28622f4c517151617a44fbc9f9154519f628b867d12bb27dc546489d92ba2272526ca4d113929664ae8a58953f293452c4a9999da33f254bcceb19f92a566768cfa952733ac67d4a91999a337a547cccd19b92a2664d8a46950b31ec6464a8398f23232540cc7b191529fe63c8c8a94fb315c6354a7b986a312253ccc37189129d661b8c4a94e7285461049e197322782538cb9b13c129be5b78b8294db2db45c14a6b96de2e12534cb4316ad03160628b3294cb0314598451794ca145c5344a6594ca29f231ccd4b0c71299e6a4863894c3352c6a74a5f9a92353a33dc67b1635297633d8b18818b19ec0628b1c8c5b18b4581467b94ba19ec044c6bb0d0e02242a68aca94bb18b45834a5b8c5a2c1231ccd4d0c71240e69f8902913b34bc44e4a599a5a2272511cd2b1445295e6948a2292bb341c4ae4a4d9a0a2572525cd03149929266808a4a948f32a45244a03994e291a493cca5124e280c6584927924e32f250acbe51429281e5f18a0693fb2f844fe4a5597ba27ca4f0cbab13c11fa65d487e88d732e9c35c468197461a02529cb5f14a32d24527cb3914032c8c4ffcb0f0d57139457e467d954217a2272c9f909ca18ee355867d15862a7c31d44e589ca2bba4fcca8913ef299453c455793f2155a36ac9f70aad18e636a863913fe356231cc6391ac11b5636a8a0113fe355a500c6391abd25764ae8d1b140234424aec95d1a4929365268d191402343a526c95d1a45292e5258d1714023432525c95d1a4129265248a03196929264938cc0948f291c5018cb2948f249c65f4a15942a291c2ac8bf2948f28346004a15940a303a503ca07142a15645f84a15941a2ffa503ca05181927f64fe8a070ab22fba503ca0d17f927f65028c0a93e727cc4fe855917d927f65068bfa93e7281460449e18d861fd450a8bb88feb13545e347e98d821c9450a8bb68e4b13545e246b98d7e1adc50a8bb48d6f13545e146818d7a19fc50a8bb28cff13545e0462d8c5a18f635c8089158e1a02316c4e515e517a62f486298d6e19fc31e8ac48bd3139457845578c5a27cc4fe86290aae17a450345318a6223d21b1c8ff06c61fd447e44a99a2624bc68a42eb8c1e184c30a86110e4a1aa425084870e1e1c8c4f04117895a16f428784850951045608a88fd11f603ec08b82eb0fd20e4222ec6650a0611742cf40b3919e23e41dc83bf028a02ca07cc4a70276044407c468f89561b3c357868e948b23e4098862a93cf16ac4f349e9895627a2521c4a500de0172520c4a500c20af402e491189be2442108c2050421016602c807905ed248617e892105ed24ee3dc89790f81079647c8969127607922fcc8f50bf625cc2fc4a3f8cf2137c43587e311b1245e3ff8916810312c40404a3d8c1223da302c60511ed28ee2fb88f48beb17d447a46078c0e23da301c60311ed))) (q (q (ReplayFast.packedGroup 6 0x77a6c7cadf105936363a887d91451362e12682b915a5362611882809b0f126c4e580249b0b129c3b344778ac211da4b3ccef19e20e6c4b34d8396e218845b94d8191e607c4516452f820614bc4794d6d874623fc24f88431ad935fe44d8d7699b31a8c66c4d7d87ca2aca6bdc8fb047a247a490c6b51241254617c895105ed26ee0a880491375247e47d8a33123e0b92156c11b055a127a6bbc8fb1aee08fc6bccc2911f935de47d8341146525fe4bf88fc930b23fc4178985105135d603288f09ae323cc1ea8d709ae71f94179497f901625fc4084d71806a052a6b7c89b100d35b625684a08d631ac445f4d6b8b5a1f5c36889f49ad31f5c4cb4d678fee358a6b2c8191025358e3658b169ac305e40be84e08b6b21942da4d0b91fa127455d8d0a9abf220c4484d5d8f961f1c1714bdd841228f2298c7ef11622242081c1030a6223f2234c70504f611a425045cd89d22f720c6c5cd031a23da02dca2f00b602ea6adc8f90876024c66f4d59856e024c1a68d0c82ef2c7c590817702fe127a6abc35500e20bca6aac8990f22354e11f88fc9a9f052c0768a2c9a9b140c4ba850681af124428140d581aa035c4844d4b80de2902282c209040a1412665c43f086a221a65fc12f029531ee45988ec8cfb17a433e80d981b22a1a23fc8fd0d2e11fa601c8fb05c2256c17144a9895232fa55fc4a918f62afc6238c551882300a5fec4a917f929362548a4c951331ec5444a4989522922493cc7b124d296e2a58a5a8d032f5c34049fd97ae27f2503cbd7140d29ce5eb8a7294bb152c52e462d8a9618b2272c5570a96139233dc54b0cf527fe2a5855713fd28062a585571401294e2ab854b14a5293e2ab854b149e2e32355c54b0aae1aaa2a2c54b0aae151233ec54b0aae19f22f4c54b0aae17a264ec0c514d12a7e2548a9e913b12a444e4a5989522962525c4a914952a4655f8a90951f2afc5474a0398f6280a523cc7b193a291a664cabf19911a8e55f8cca84831a8c12088fa9a9313a43ad87b68093052c02481509a8f04e409e849a938f23ec24e874d0d2a271a6a2c143028a126a6a1c3bb127e0efa6a0ca13168a2d3a310c6250c42128269fc8ff09422b7c354882a99430a8c1ad8908933323cc0f881310295219e43383b48edb1abc650476b8ed626643b6474d8e961d3424e4d3d9166334e44b8cd29a6f0f940a083b49a6b1244432870a80cb019447a4d3391ee22cc2a18a3c9a6323ec19b8906997323ec62e8309197134be3f78adf101d34b647c813f1a57080c0f34d298aae152c2a288698b6226a2152c8f903e204c443442a385460a944844d258d9a348e3e387b8998b0f5409483ba9987172c47b818d18f3080c43446038c06263c4f245cd8b9a23d2532c6130986181234cc8fd112e1a6440440c58a96299463c8b0d1582348c0624c7994ba0312560ccaf15f12afe66183631989152e55f8c79157e2b04692854b11e9349608188f298f323f42988ac08aaf155c4784bd798f22f5c47d4c7b98f623c2691c62d0cf5348627484c90969347e47c80850416323268ec4ed09162e1268dc5b115f534660fa86d5100d00ee0978d06804f00ec01380249a2f0cfc1a189089a2b0d1c1984d138f960cdc49d49bf91f202144df4d1199622f1424f4d0f8fca1f6417e46918d221a9c45f40d9953a036454d4ce399c620b2686c3370661342e34b88089a1313a4276849c993f1f1c64f4bed97da23da021c0431a0f00a40124d05848a0b042804d038f960cdc3df4d018442087c27f4cfd8a0a090c27f4039804e00e40124cfb91ea184429589dc99eb1acc418485390a60f3a676c8f310a214b445e43cf879e23f2227c807089e28ea675c5ab0a72167a221c4430b3d338e2318824880f105c203840499bf23e40f8813103c533760988cd7879a0eda625c7891895300e6298c6718ea300a666cccd11ed334e3f78888999b22cc5e54c4998921c12155c2ab093d331e1e18908981323e41018c08998316ac2504cbf99d22a645fe8cf919c23392349c693117d32f62088424997723d430984bd12f932e66308cb798e2320a4bec8f50bea25f451d49a391ee1e244f189a2996b13244f245e994ee17a2614c89911e91b560f88c2911e9155e36a80370aad32ce60c8c2c8b832c7c2e08b20996323ec0318307120d32be58f817116410c4663e831118fd32b6479849f159a00bc4984cab99aa3392654ca5f14cd329e58f85bd164132965a38b4e9947082c0f1438787fe0e1c3b643b18ee20ec44e34ca18d2a22fa64fc6a304f5326e0c381890935267e387899f0e213246243870e90b311f442c8bf0991b23e40f8812503c5322e47a861101c932262d988c297b32c7c2db8b2097af2f5c1208bd898f7327c1a28ca098f32f5c3518bd898e71a844094c6f96e218845b94c6b83e607bc484451d8a3a28aa62fc7e518af121c3c94c03950a2adc5448c97151e280c6014c0f8c1e303a625c4a111de1a6c624c96b0e0530f63f28c3789221c3a61ac52b10721f9a5e5c8f70c222f2a614c52d11e5276e0f888f303ea276c47a40e591ea07d40f889dd0a4e23ca06fca9d1536037c072849e984328ac24e4c1588a22772607c6151215303663a8c86981709b45ea4c09827e077a602c24f04761402601ca9319962ff4600ccd917ff339c67b4bfd953e292c4818a5714be) (ReplayFast.packedGroup 6 0x391c5a04e5f9c8e2cfa72ecc4d18a9396e3548b5712de1c42412c541104939663f08e57891a1c2a4eac9d50f2a230a5fdc61117f5043607f8a348097043451a402d809600b41ad4e55806a02da729c2bb1bb539463e788fa9c9f14945b74e4d91e600d447980ff07b6052a6ddc0ef036134ee3ee80d686a70d4c2234d398d42386a60ac7451b7525664ac8c24936f26dc47f8d39117234ea4dbc9b711ed284e5b58a1288af115c60a4e4b8c2e06fc47b4e4981fe2b3a723cb35031a2cda722c3d51279390e47b8b5d16d23502720ccd919cd38fe36786d1093938ee1a08e3a8a8f23f411f8546978304d45e04e3d954e1a0202ec06f057a017271dc031050138e65138d45076d25fe47e883712fd249617d892505f938de5b881bb16e5365e0df8b4516e62d3c6cb4e35840a04c40f88085086a07aa719c205010a0a92718c18d11f210fc6964e2f91f210ec6964e2d90a60ee233ec67d141106360c688f89c5712443f087169c531f7438b4e27983a30c2712c49b00de0bca711c9cb1489388621a8e189c3f14bc6b84e1d86ba10d45f14e1b91f61f1c3b84d1d8d9a347270cc1311c2f0f541dc4cbf91e600a465f472d806e00d43814727988a27c461c8c3b0e5a30643938d831c2b1ae4709cb7b1721382615c849a92b70bcc4ad82f49b8f38244424a1f943e371a708c0ff146d383e2db859e8d732e7435c4681973a1a023f4cb9d0fd129c65ce8a7093c32e744f04e0d856e0bcc17b834f09c1382e50c859e9c13264c4474e0785f20bdc3f286b50e292a6624980450fba1c3a254cce111fe285467384a9153233545fe8cd1138633da702c8f90406077a701c7dd13b1380620584449bff23e421a8d2c9bfb23dc33985430986180a6fdc3cd077537e63c98df789122d5a3a0c89b0e8222226fac26d1be70f944b147fb8e8a1fea6f8c8f3006a2662652cb7f1426286c6524bdd83c61f6c5ee4bf18f1223bc23e8bf09bdf0f5409883b69a5b23e469689291811170e58f85c3164131be63788f48e5b30e43968c3a9bdb2df45a28aa48fcf214c1e587e693631b44247870a904f23fc41289b1104d37ae33985430c1935b66848d8c855f33bc67888451ad90aae61c8c3b055e0aaa6f4cd09093a1b343df452f8a5e23d21cbc8f50976176440340eb91ee08140d780eb13f503d607a83969bcf04840c1855d0a4614f46ec4de58fae25326f1c5d90ac537862eb85d909391cce61c87331875377e29386110b56156a6eec4ed14dd376e63c8884984722a4206888c973f07c447988a51b412e765cf865d173919ee611867b189f250c58a467b8cf62cb24a1cb1f1642250c5864c4d989e313415fc2bf0e9223ea6b6ccef1ada33c26eccabb1841375e47e852d0d4237563f38dd393622022286c50d0a2612826e8c92f07690b6e16d84290939373e497882c9017133c67e4043826a010a0b7c8fd1016266c407416b82de05ac4844da38aaa368c51a4dcd95f6370c6e5c8f316522cac6578b0d14a1251647c809303e21f6e47c894503c519d633a87db1b9322d45104dc7889e1282642c8f71166172c5e58bfb14791e2e2488c0a8f0b320c642878518da2aba3c3c7870f15336e47985ab0a52160263cc2bf0e8a23ea605c6730aa529be3a887d90f6d24ae47c89691256079a535c43b1815228645084da929729bc5358b7116e62da45ae894b16b52dbe47e889910112a4615f82b71451265647a88991695229e4438995111d1cee47c813f18f11a9661c873b187515ce57388fd15be229c4c088a5101a15cc35284a116de28ca395c41f0e55291e5238a90951f291c54746b98d7227f252eca5d1659308e33d8b2e95231a8c5484a158d46336a503ca0717ae28546114c1f940e307a60eca071839326664c8a028cbb19740fd88f08cbb23cc32e88f49b6f2af46db4da78386369a6c5c09b0936289c6c54d2f9a5e23f257fcaff11e9173639f84bb0b9935fe4548d7e9a3b158468e41f583e207d436a858094cb299447b40438106010a3b6c6c50ed937160f881f50daa15ea61ec34d1879317e1a68c5e9b23225c3f7888683671fc40d947d184ce1f42574c26515d11d7e3af88fc858f00341634d678eb2359a23bc47b08ed35b61d28d6c95b70d7c15c823513d11dae6c888f8859f1dac47d403b811e00ea04fc189013e0b3c52147438e862b6a6e1ca5b15193706104854e9b7f10fc44544cd8b921332301c60311ed36f6458888e9b77226c4454db9826223ca6dbc6d30f8e1efa6dac7411162334a6d9c8b10f1d02563df81e3012a23c26d8c7671b5f0f2c1db4dad992e280a6d3cda711f904f609e8dab808a00926d4c89b1111369e56f852b10153696299851c9b470d941b3849a8be323d42f888069b4323d432e852d0be23462266c4bb09992a265448a8e9b3f270c47f46ab8a8a1aac6cec9a9195e2c326cdcc83192733246498926998316bc66049599872256461d49b98d9a26e24c7c7dd186d260e30389830c0922a645488f4825f04ac097849a8be3263c2f8488190fa220449d4d9991ee2d6c50d8d9796ca2dea33ec8f114ee19f20e0c02f02da05520dbc1c1036e24226cac8fd0a5220223a9c74f0ea61272266c753099a12d2663c145001a099c0158d8697030f246634a139702284c5ad8b649a4b1f1c3a28d25120a12726c9c2bb083e27126c8c1e71252)) (q (ReplayFast.packedGroup 6 0x127423084851d8a353202cc429074e0fec39e8029004a030451684930522016470544518d8e12443ee898f0b3e34d46fc8be70b6e16cc45688b5103e3b0c42788c2885327045f0885307aa30d423442978e7a39a20d9c8f711fe150c47a88f10f8e1a844978e1b11e623e409881f108a21b1c45b81b3057619cc3c584910fba32e46f484290b3e1efc04a87f30ed213c44c38a451cea3b0c429829712a9114647f88f5114a23c43e386a1125e25cc5638b610d8e06cc23788ff03661b1c47988f9026223dc2a1892f1c3a19cc24887dd1bd2167c3f984610b7a0b54228847488df263c3ee893b1bd21e2447a88f713c61244339853d0b8e2f3c67d846f0b3d2556104818d11ee23fc2a188b311d633341fe882700e635cc6fc477391ee12f43098772818f08240ca818d010a07c409888a511ee1a844aa80c70e7925561db8def19ba214c61a827b0e0a23bc4f184bd0ee71dcc49142978576255447988f903e204c44e0836906d6272c75781e107f600a401280271a9e0a5c1488ea4818f00a401280c7018111d63968d8088df11bc23a84731911147e5928d630939118647f8adf02de23fc56f853f08c1114642983d5079a2044404845108d1118628f846109413b3627887dd0f7d34fe6a7849e94cf150c6714a5f94be299a45bc8ff0a8622da4c3c8ff130e34fa724ce491ce13b0654e850d15353ace2f48a509d2f30c474acc451cbd34ae47c81251a55399647a8b4514363a5270dc43511f11ca615d84e105f1030606080bb156a35d439448b791fe22dc359882698ef31dc643417b963e05ec59049738f8e386c3b7c9730edd39265ae88f71d6639246f6454f825e153a730cb1f1cea2c826d1c0150026368a6f3c1a10bbe379a663c011001e331a538ca71140d27864f08a069cbb27845394a619cca298252fce6514bd29f672e8a7c98cf39746334e5f9cba319252eca5d1cc119ee33d8e608fd32e5c3f44e359656397a45cc8ff1172108c47b4387870e23ea703c9511c0d1f463e888fa9b4f062c71a4da5842e369a33ac86b0ce932e63a38e968f0b15746d247618f0a32e216dc22b05b50e761ce839f0ec13936398872f181d37362428502949f2a7454d8ec101bd21064208cf08d03293c34049d593aa33ba672c83d19e132de38f84890e2d326664e8aa2913b320c6d68c9319b233546738ce519ee33cc5258a491139180e47b88b7099e19cc2a1860298a732dc64c4c4382a224740a74aff9b9a397a21bcc4318a5097621b825c938f23cc0f8812b1c991dce19d8772881f23d420789c7089e2bfa765c28905013b2615382809d8f1e244c74e49993a365e2698d9702ed048e0918e4892eb1da45e584a08a2b25d428a4ec58582090c2cf4eb79d6e1a024f6ccef19e2251c1d283a313d90a3e1478c5a9d8723cc74c89311d7e229447e4ec189a6143275fc93102a614bc4044ebd91f21dac2a7808f0aa93aee33189188c3b2dc430e8b7299532dc45b981bb19513ae647f88370d5220ba69fc21b0402086469f4eb396ba2dec6f68eb31b0539fe0278a2e942b2854673425d869a097473f4eb7939e2a9a75ac6af1a693ace6538c9c9d631ad44ad4eaf91f2272c3154ead91f2024c3154eab985a3102187ca9d01d22a6a186c30d061e242255fcc2514222afa754cb950fd13a9e5948e5e9c4b164c7124ea58f9e0bf274bc4bb1d2d31066208c529d47226c2ec88869d4300d46c04e9f8a1e2b7a731cb7b1cc53a765288c9c9d371f1c49d4e99806e00d437e4e978b923482150c2a104b1398e61686b997221ae460c49d593aa33c261dc53b107214ac308855a987332745a849cf993a2a9239bc7cf139d1a9661c8c3b0d4a1cdc4854a239446398a74acaa51c793a4e6498c19190630b46388e919882314c6304e8f890a167a746cb1f164205dc2588e749d1731b45b48ca5172a1fa460e8b6516f629e46188b91188a1ae472e8c1914fa2afe6168abe939f0bf417c824b139d3a265c886b89d0f127c15382589d0b3274741cb5116c93a0612682f281d701c40754c639bc21fea62dc24d045927561d183a5093d1f46350889707611e166318c710f0a316c64140838082020c3e849d193a227526b9c6b51ae539a6734849a9cff0b3419c80930661399e5558e66870f23d425e838712f939f63c182ce8d3f1a7c4094e4b96e2392c5b94aff95fe128273dc449105d1a9e28588d28d271a9c3494e798a7a28aa2c1c8f30b56149c2c14e7791ea229429685f0930f261c73b4a53961a294c73c4ca99c96127a44ec89d144632a273ccc9d1a361aaa73bc201043239ca73ac5b70b7a1282739c8ff15be20bc4b286a90a761282738cb7116f539be29d896488a712c4250444388a6110a72dce5b0941271e2eb85d9138d07b60f688f89cdb03fc4cc4841907a21044854df98f1237e2230c461105525be388896f0e2907b60f681ff03cd39ae47c81ed03fe078a62dc30918b532a67328e63195139a638489e89c8f295c73144a9936e12a2355ce4714121aaa55fcc4d136e2afa694ce47141234a2733cc4d155929f66268a7c925b313449644e5941213924ffca091c8e27fa500ca091c8e2802529ca0914a5293e5048e47149d151650485448bd328242f44c9d9c8e26a25acce471939031672380c516872d0c5ac4e65936e240a731c9b71235314e6268c529cc3) (ReplayFast.packedGroup 6 0x37ee2968b6e9be31e3424e88830d1d302e04d8c0a985b043c6164cc587ca097c6624def9c2223f26ebc3e50eed14c644c87510a61374e5a58457094136de47a88a5072e2aea5f8c8f3079a39b2414c6c717e11cc621a8dee8e5f117c23588288a931cc439785489b4723d451d8e4d143d12fe25f8c5a9a8f0da44f4454f91f2272c49b81950a9d32966a38daa96d72d3c7218b6b1949153e47c81f10a9d366647881f11ca90bb611f82ec9b2b10d46df4d73878e0ee26b1c3df077134f65ae8680908321046774cfb8fc213143bf4c43988623ca563c36306ba2222438c87510e220ba3a3c8fb0e8e2b1a58bc6af162d05de0bb85b111e5026615b80988c5706343154ce598f20c0c48f4cd38f9e247a64fc18d1c0a2ae447b4c9d85f21f94385460d9166130c3064c8991ea22642fa4be797ce23f2398cc0f0e6215223b0c8510ec1317e3e389b9127503d607a8a3697931fbc47f42cb97922902134c2cb04d131164968a7e985b04a456681669817010c24d499d91fa14a441c899c97ef07fc5fb44698d42225c3b0846908f62aec6ca4be7914a2f9a5f7c8510a5a22ea5f3c8fd10a2375a5f2c42106a52f7644d8944979f140c4e48abe930f23f442885230ff222ea31ac6cd0c69042e07e810b1b451dbe64f876e8fcf374c3f34777825237ea3bac9b908d11dbe3bb87750edd05060a08986964b0e641f6480999fe292a071c8a91011014e0718052957f20cc41a8e9e956f04a470b4a859b8616c47534a618f1a1ac24ffcce519dd261e09d849a92e70d3419849558e3e317a3b6c7fd0ed9251644589b5110d1c8e60e8e968b671504507407f925e01fa266c723181d058e47c81f11d5a024c0c68bdc803300640b1427d84ee16ca0b1c017003632b203fc07f00b31d1402c415b988a29f203fc07f07ca1d1447b88ff116623cc47c88f50b96226c66988891b7e23f41b18cdd0da6056c35987ff0ffa3424266894482b723e447b88ff11661d1447a85cb19a623f444d8dbf19a233fc693816311e623e447b88ff116623d42e5874519a623f41e6812502b622b4478416395f623cc657867d1b863a9c1f28c6d02c6056c13e88f0928b39643c649239c7a22de50d88f48e4f23d44ff8a1b1c7909f65c488f711f223cc09283cd11ea286c5ad8afb0c5a19ec5a28b5316d22dfc7548b4f1b323a2460f80c514da29c46128c3114ea2d94608872714fa337c68f8d811ab62a1c0528c8f14ee2a6c2a2827c915b3a8447947618d421bf213ec8f5168a119413e46b986ba2f8213ecc110d7209f2254c35d1b61031e4f280c7147909a61348c5a84fb28446228c25185a31046338c75150a2adc5478c1119c223fc6d68abf095233bc6788c9310860e8c3b08e8d04fa22b245ac08519bd01fe3a2807e915b309441eca111ccd12c65228193032a207a063c333018d0aae15584b10e6509f664e827c903f1d9c6f74465969e366203fc07f11fe180c47a407f80fe23e421f843b0f8e09fe363893a818f20b46718be5094101fe47880c7125e01fc47988f711fe23e40988093157234f447e83cd1166150c0f88bdd1ab60824475833311ea226c666888b11120d8c23289c10da61eac6fc407f91e623e409888f7018e23fc459827f11fa0f3440f8c1111ea226c2e5888908ca1b4c03f481f91e6031c497827f11fa0f3466888f711fe150c6708b0d0f8e323c47988f903e204c45c48cff11ee22cc6938afb0c5a2c545ad867b018a23d45a2889b1436172c60a8b5314da22244608e5d06c611944e086d3184a19f45088ecd14a22f7471a86150c1e18443098b4f1d1637e46778cf1107a26f213fc8f711fe2ae469e427d96b6399447b407f8f8e09fc13e88f307aa23e40f88df11d9a291403f87671cfd1ece1328dee8f53130c491477394c218e23b8c6950f99016602c88f08b8f33342db45b384ea16ca02cc8f31c36031c02c88fd079a0d7449e8163025223e43b58c8d032a064c27887dd1b6d031e47988f902621f1c02c88fd06ba0f3470d85c7076e1b4c06388f511ee23fc29c821b038619cc64245c791e623e4098805911fa0f341ae892f1c36171c1db89c10da623cc3e38771018f031c47847718da623fc3e388f511ee1f742488d350ce6302c3df84750d5e0b6c3b445c791e623e4098805911fa0d741e68e1b076e09d413b88f10b6723e42aa8eac88df1f845f7446189222722228c7891cb50ec625e8e7c875f0ec4234877080b3386c02c88f108c20ebc1b5836911e6114404885b288a323cc094845088c323c436387c71c3623cc06388f511e2016470d846107ca23cc49786a111fe229423745b78ed211d22d9c1291ab607840af8d0688eb1e245ab8c5688df1b1c09488f91ab63ab40c981950412063455e87690fba0edc66e8df910a630d2230c05911e223cc0948e1b08a31b1c3e388f311f207c43ee8163012910a647c81311289016602c88f10f8e386c47986c7018d0fee3ee8d348367307c61840c791f204c40f887db128a3b32060c1f91c0101660d988f5114a23dc47887c70d4224bc70d88f311f2356c09881f104123ab40c688ff0a861dcc02c88f711fe150c47c81311d5a06540c98abd1ab61f1c36380c680b3180c22882cd197223fc2a1819503262af404988f303e204c445287c70d4224bc70e8d5912e6016447f85430d9a1b2c3d987a9164a)))) (q (q (ReplayFast.packedGroup 6 0x19d42a186630b4608a43c4845512190ffe38c871f190a23d2147c6630f1208a626387870efd089638e88f70afa243c3c484c717da1dfc22d8786842323dc47c808511621fbc114813f193e1acc11587ef11ee23e404286b311621c7411284c70efe0ffc3c382110c0e078c22c8e9e844b1c7c112422b891e1c5a114c6b3091e150c38b8bc319ea1c6c75d42258f122b7c29d8830828f1d443eb809d038a131447c88f10da21acc458822b044a08a40a385ad1bca1c5c46388c1119e1c7436f86e5051e06342b086b30e1623dc1d888f88ac323f42b088f711f20214263877f07fe1e1c108860708b622d40f184590daa15e22b0c7ef0f061e221d8c4770a8623cc42b8be2851f23e40428a450ac223ca0e2c09d11f21b440e2843f1bb907163a888f1098a23e404281c5040a0a94479847b11ea219414788fd0da21acc3eb84a30ed6195c09981430cba123c4cb85830e2e1e241d885b59a96362a147c8f9040a02143a887ef054a23d4479889908f62144147876b0cae04cc6e2428f886a10fc6de41c591f2027447886d11162128c08e8121031a326c0c5887511ea23f40e2843f1ad6305411388fb10ca1acc3eb8adb0e15071647c88b110ea23f447a81870312131410286d10d661f5c3a884a3010a22d44798865122a219426288f9040a22d42518189116221d447e8a2711ea326c0c387510da21acc3eb865d038a36c414788f90946326c3eb826b1d8d0a3e4b18e97051e23cc23d890f045608a42da428f99261e2414782b907610a3e2518a270da21f5c246870b1b160a3c12088fb0e7e1f1c3b74c93891a1c5a48ac7db026604fc24789970e2e279c3c48d8b076323ec44d83b0898b027436886b30fae22c43a88161023a04846ee8d091bd2123446784c510ca123447c86b31cb21c5c36f86e50f123b5c35988b1099e1e0c5f18e7b10ad244e6498309190521d667288f48f0723f441c883108722032267c3630fde2f8c47e409d91f21b443eb87511daa231c46087b510ca027443a809d1daa1ed43c188f712261f5c76a87b5013a1b4424784ce9227123c23b8bc311e63ab44784875891a2e146dc89148f0723e4102847711e6356c47844578a76244c486887508ad02764328ed50f6a23e43eb843b0da208a40a385b510ca08a43a887d70da23b5446388c10f6a23e40a3891506a20274359870b04da1c5c38c871f087622c425087830efe131c47b88f108523b5a2dac6b30e1622c423b853911e616d4413836317c223f276bc47711e51e0e3c188fb11e20adc68649158d661c2c13687170e321c7c38e871b11f210ec4588ed7042e24544b183b910a63b4c47a4ed78942131667d84c507ee141a48ac70b07ca14e422e891512193a8675088fc899f23e421d8519170a23c447984291ab6347c47b8209099e340276ac7510fae3b543688161024234243e14ed58fae3b541368ec69dab23e421d88f10f8e23ec3eb848f1ab2265a766c40311093b1e24789969d3b029c05482e29ca31d9c49e4e2580fe0ef269bc2711a6d111e21784469c471ad43598924888f0d3c2234e0391e604040b48c429a5312dc26084b494a719f452946ab9a521aac4794017803a005c63c87451ca225426fcc219042e3b026a3c35d11fe351c1b5840306d2386c71188f89a8f23cc5f388f49a73206440b870c99cb22643f78e68938b386c4e24a5d94ba2c7c33d862d12832bec57c8941164132960088ca4897f1d146724015802a12fa530c18514c130d67638afe98133a7447e4913922623fa3f8c7f1162d1ac63f886b08217003c08540c186860302542cc3511f90ec61d888fa935b024c76649839a7223ea49cc88d135a221a49bc98311ed17863ad85e091db0b446a3474b8e961db2021c27100851ebe5428afe8e57006c00b817687f7007c00e817687d323e464d8c08867b230c3c942db87d20cf464442d78842106c0b541df90ca23fa037c8ff11f209b413b827506420cac193832d0da611bc16d841f04da09dc13a88f919360c841958327065a1b4c037826d04ee09d419086d306d6389435a83fa80df10140ef81311a8a23cc252806f013e0be416b88fb0e8a1db449c41df9936077c10484910fba34d435a86af1c4a1cac2538d0885b712443ee8d350d6a1abc49b82091daa326c604886509221f7469a86af126e08241028e03028e22e46fc84e909da1ebc3da82db11d937e64e48df919d614e422188f302c623c2701c7dd1c061fac68489c89dab389417984a71a122ef249bcc9b03be24dc6a288f3094a24e673688f491cb22cc47243bf876a24e41df4ed391fa1fbc44c8ae69da3251447f4ecf8fde36f2763ca5b150a3a2c57c8b15161a0f9455b4a5394a63482761c3630e7a3784443442991f210ec21445298a5234ba756c2091ab53a9618382e6915b23cc1ea88ac9d432264444413b82760dac31b493d87960d7449e4e9f8daa265274ec52d1132203a42ac8fb057208c417443cf90aa0f3a74bc853076d3a2e75385b115fd39f63638ec69ceb0da41b584031d5d348658688f315f216c474e46b18d2e1ac22f0c5e11a4139b668e8917093939a60c6818b0f1d38ae4328e2a9ccb1ad435982f69cab172c459878e9c9b35d41734e178fde23f2234c8fb0f8e23f444b88511a721f442344e118d6a2b4a705c34b06b535be6b788f49c031d1447d823d19c9) (q (ReplayFast.packedGroup 6 0x2be43d78ef083d33bcc0f48d41087610fc68e8ebb0eb613a476fc7dd14513aee3c688fe9a833aec68f8af91a8219f275dcef31d7604c40f88b0d14ba02145c48ede9d772be43168e191a8107a677981e91a823aec68f8ef69d7738640f48ebb171202143168af903e204c476fcee10fb627847548edf1dd1350675d88a797123bc20f4cef303d2226445387590eb639b447f48a7886a10fc0428ccb114e063447b8b5d171208141528b451a8122d675489e083d32d140f48b5917123aec5a9894b13c23aa47748b6b040a22d477bcaf90cf93bd65138db083d32d140428b8903d206342e588f716ba08141528d4195f218b433d8ee116a627845b48ea91a8219f633e87ae83d3233c77984350ff623ec1a08b451dea23f41e58b89010a19f43638a5b0cf63b845a989e11d523ba45b587af1c322be401a81f103d2061c0c48c9b0ece289c6c487211b1623ec15c88ff15a6219435a87dd0e293bd65c48083161a19f452e8a5b1dc22d4c70c8dfb9bf62782779cec717122bec316867b1de33b8c5aa89e11d522d145b54eef96aa390a776c5e914b53bae5aa8b5114253b9e7738b7e9dd323dc5ad8a1b1921170e725872b0b862452773cb5d16d13b9633d8ee3818a2d544a54a25857228924f5c363144e23fc4f588fc9dc303144a58edf968a2d4a69ecb5b11ee0314536894b14362d1c5a94b818a2a168a500c4071701248e50089231a7935ee6bd88fa9dbb1a445fd4d7b860635ea5c0c3b117020ef26aec7010dfe09046ae422b978208aa6a5c3371a95103e25d840e8e13010c3844edb9bc21732530c7c911821eea471c1a111c62982669c8fb0576334a69fc8f304720f5469f4ed9879a04a450546819c7a1a044c9cc6f13253b5e47e88990fde3b4c250899b1b4939de47a84bd1ced3b5670d8d929b1f363c47f481d903a25ba766c49d094a2af2555c6c70eb21fc23bfc49d0a421dfa21bcc41086e2564555470986aa1c22763c67d15fd37de3c4879310ca37da6f9c1291be525363ee894c9d7719ec75cc67d14b51b6e36d86e90e1d3ab612f813f06313aae5138be09d4b150c47f4d598876356274fc8fd0a4a2db2740ca5f087e1dca401c53d100539ee1ee8d72807b034c01e80ce9cf3272c652c49b013600a46524e5b9bae23f272cc88318f5393e2428a389c9323e421d8d1e83d304940f44e2b82621f6a70ccb0d0b6235aa6fdcb6b1d51258655b896119890a76249829d0e1937d63ee8d489bcb1d6c6944a5394a62a92087c10f11ed30c672788fc93631acc43289b094f329d453c89591861377e3598e2a88cb19f457f84649bbb1f743578e3f0e151c2624d87091d0137561f285969b9b19f45284dbd87aa0eea6ddc0d100d2033a6dcc8fd0d3a20dc4064d919c923a22232c8f9171211947444d6b962a3a9a406c80d11f90dce67789c306e623f26aac8fb09c2247a075c0eb11ed354e131822c9a9701bc5dd4d2b913233d647f87ef051d0a8600f801b054133960c58d2a9927375447e4c9196d22dfa33cc6650cf2242a29bc5371bbd32366128a111d55316e58f8b210b7216fc485430186920c044924bed8e7a2f52229c5c308a52f0e479816d0066273256ac6d304be34d24f5c8b313d5005e0358016956f0f9412f8ab6853f0a9c14f4ab984be3862150c7cf04720a82533cadf157e3732512c24d15a90a3e45c841f1119059e243828e807f00fc0b68166932f23fc3f78eb8840308641008ae708b1115e24e89b908ad203640889811019264e71b8a4e922b38dc50b8d82821f043c6dd431987960f941e042e191f6104418c82e0828f1e340a348dd8d8e237207ec1691261012e07e804a921f24bc1df487591f6215e2068d10906323ec0318ea48fcf299c47f47879392140c16284a087570eac1b4878393961f6a3bfcbf51cf11dbe47d88a91132354c601404f809e289a256ce4b09591d863a28d908ea734244dc87ba846708cc62d473f827e37d233ac47b0ec10f3e1e787e6895b286c6c188f7095a38dc24f4657890a16bc2d3460581362f522d6c0af0156300a2d1c7691796268c72d459781360ed22c1c08f00563292229c5c108a605da2bec555080915863a88146873b0e7406a4465831623d45a284648a5307cc22244fb8412078a263c853098b24bc1de445b8326043222cc8531381115e3a986b087ff0aec44341c18382127a1f8c85103890d5e1ab8a2487630f7c1f18908851f1c7c3c9422b8936289c086422991721e3a113c8a907e22232112c71f1921088629484a08423063476641c59bf623f20a3c8b11b7a264c442405780c2015c1a08d54813b21943a887d7013a071447b84c50da21acc458811d0242051c11481470ea21f5c04e81c511ee23c426288f90da21acc45888c71182233c1088131027e23cc24787171786279c38e828e8423084447e88f711f2021435988b10442084447e88f711f2021435988b10416327c64681e311e623d432e847b0456089442986e51bca089c385845713821e2442b859717d9088624789970a861c5c5e183b110ae082411089c117c21dac0f18853031a197411288f4845335ac3e082270f921f1438b871f0e3211642a182290f3a2ae427d860517f623d2114c8f70a860ffc47b87d70ea2165c38e86b31162198c48582290f1220fc48644598fae1acc38b871d0ea21f043e488b11786) (ReplayFast.packedGroup 6 0x323277ec3d301813bee3748792852f08c414b4ef98faa1f143dd445196e22dcc637862508a13bde61281b31dc53bc6035830712a132767328c9c9d631e4c38887e51d610ffe63c83fe9ddf2d9437b8dd31871399e7738e669dd723cc56c89309dcf06b40e187329dc7284474a4e7f876a38b44b183631b711d0e65c874309392fb60ca8bec9ca339fc7284ee18f9e25423d4c6130f51374e1fd8a4e8d0329dc6e688f1139e1a0220cc4190809119e0b784671ba53b2645887409d871cf455e81269d77326c088822a9d471a744094e8b91ee22cc2d14437886e318269fcb151a7d0e3e208838e9c8b24bc1f287149c2f2d7470b4c419a56005a616cc2d093d1fa661c87e89587310456147e996ba2d9472287e89cff23ec1a080611cfd0e7e60c839e9c2f30e470b4c999872326218bc31702ed08ee122823b0af10e7e52e839e9d1300e46724e45968a273a565c265066a2b2a412c75b11fe22cc441878d104929263b38e449447288c67f8a489cff23ec11f840d05c5397e0e182171cb7086c76b4e578f960cdc3e04e3f8e8a22423d9c6cb0d2a1eca70bcb651a81382611f82809bf7004c007812d1d55379647983cd1c052d1e7748b4716d527ae60c89ea86330d7418c49c5857627126e1c1951a892aa660d8aa8920322cc4804d7d90ca061424888028afb10342be4cbd857a3822651c8f9010a328a592c1751649083e210820e96d323cc1e6804895ff19f470c8afa93df2c345b4445388a6273a1cfce9515fe27ba134c8a71c7906f6130849a835f01ac20d81bd035d06e60dc839f1979027e48b88fb11361d3c7368d750956027a11bc23704d125a632e896885f3107c16682f89ac305140134d5983163b5204fc09f1a89151e297852d11fa10342a34d4b86c61fbc72d473f88761cfa6a0cb4511ea38544f08a1b16ba273a34fc4a115be1a7a4bfc8fd0d3a25fa69fcea7158217a269ec9cf1582229a672c8fb056e3442665c8ad01da35c2639c85118e5319e08e8e3f1cad311e4718e42983f37344e74b7f8d421f1c382405580aa39fa2f4c5e91d4e38d44a18eb296d33bb458a8e351c322bec759477f96b21dfa45ac8cf11c6252c77488b489cb3bb42724aff988e397a561cc4718cd29f66238a7c94f3307c53c4a5d983e30ca52dcc1d14f127ae60e8c328fd32df43f449e196fa3a2249cca5d16a524a652e8b54818b2974062467b8cf62d4a471c67b16a9233e33d80c48d571aac55148a78d562a9237bc6ab16a117a62f48dc28dbb214437b4499842e1b721e7c3cf11f9125624a84830932230c3638c48900706846ee431984be0c6213ec95704f915762ae88028fe309b46ac476f89d237922c1cce511f1116e15b8d4a802f1d4400b435791361dba119c25b0465083e107835686cf0d9c22d43f187e223f2130c2610b051ece0b088e2853b24bc14e47af8412033603980cd0a110a8612582a084230d8c10847718d8a1fc2085c13902151d3e47d8d1d09c61dc424e46f78a5a2b7c35088a510251ac6365874f0d611b7666085270b09144e09f8ac311fd07a672a88fe834b1fbc72a401591f207a454385e9002a296c33d8d3d168a2d4c7748ef681eb233c55b40158f5e1ecc21d8435087e24e43d9843f034a10ec27888a7171210d43d78015094e03d43a28ea31a4903d60f487b3034a229c5c4808b011e24a449f87af150e17a452d867b094e03d433d80c50de21bdc28981c5144e2d146be8b531c321dfa07acef1087e10ec27889050682097c045808f1a3a220c6f0893b19961b7436b88a911321dbc0e28063014e0f2c11f8a2701ea0a0200ac08b011e07a454385e914b619ec4e58d8b09560ae4118801511fa23fc4f588991dc227847548eef15fe347448b88831d8524e647d89158e8a3a8c4008c5e81eb03d4153477f929637ea289cd71138e14bc5b741a58f6610fc21a893f08761ebc0f48a870bd2296c33d80c51712350401a81f11a7e1fec28981e9150e17a43d787b31a8207c401a843f086a1fec47d834100b607a454385e90f5e1ecc6a083d503e200d45c4893f14b619ec06281a51a9e38dc68e877f03d22a1c2f487b31a820f540f8893f006a353c00f8b8914b619ec5668efa8eff055408088fd168a22641f88b5319961a5c4a5875b13c21dfc49c451391f60d0436387dd1bea29dc02d80bb168a2d4c4a589e11d522dac57f8e8b1a3a139454e8bc70a2624545bf8b6916ba1dfc75a88fe9a7f296c33d85cb19863b8458689e1162a3aa47458eee92733b9c75441a5887e10d43fd88fb0682097c6a083d5006a2e242168431127e296c33d82a7050236241208239047e127c47e802711320fc46958c9b199624e457f88ad054a31e47718d6113c2254475481a51ddd348602d804d1a7e3b223d9c1e9150e17a475d87b3114f1f743638491114e1ba461ac79311fd229e04984f10d8e26b44d788dc8f6707a454385e914b619ec12f8c35114d1ebe0f48a870bd20d8c3d7843b0f6635023d7c1e9150e17a477f8b891df20d8c52d867b1dfa2be43d78ee313c23aa47758d2111fe04fc6be8e169dff07a454385e914b619ec5c48ef111fe34743ee8491122e1ff443288831a123bca778caff1de13bf61b1867b198a3bee70c8ef09df3296c33d8aff114d3bde5388ea917113bce36d894c9d773504715c1f11c5535065c48a5b0cf6))) (q (q (ReplayFast.packedGroup 6 0xd24405872900e613da07ec08f11f60aec47981f1024a10342be823501f9042e01688f311f204ec47f84cf02ba022c47d82bb03e2049420e841707fa0fbc3b581ed021623f444c8dd51382109c22c83c71aaa138468b824105ce2dbc053852f1d7e055c5c1410b91f60aec47981f1024a006407e82351396042c095887502ae02a449840fd803223ec15d80fd11e5057647c813b005a23cc0f88e2103c904ee01688f311f207c42c188f719c223fc47d81250476024c64787dd09e2059c09d88ff11f21f740b3802d11e607c42c188f7024a22e41fe85cb0ed608243b4815d0b4504ee2e5813b055a023c47d82bb11e607c4092840d1af615f477582351d390ab647e8ccf1386038c3b58209048f1da478640e399fe31745c48eff005a2bec47989bf150e17a447188f903e2160c7748ea9116a38d449688ff11f60c24232854f1dee32345408c6101c62a2463b8a93113903f674e80fd19a508ee01688f311f207c42c188ff024a07946e087dd031a1da40b38e8b02bb13141e68f0c81c731c43018c6c80a7272c0f0402d91f223fc09f84351a0a23dc071824707ca00b45f38cb90f8e1cfc1ae89631a6e2704363826b10a615543b582091166172c3a2865b110224ec46380530f8e1a6c34987050c6a1fb4397405392ea21642a48d32805b341447f802d0d9608ea016c8f9027e10d418c876b041223ec15d80e31a0a23dc47f85cb0ed200b41b1835d06d20dac1f983f111fa3abc4e58899133614b40f2896915ce368423e8d7505aa15e2016c8f9048e0c6409f84350ed600b447f8d0511fa1fbc4e088530a5a2dbc34b823a805b04fc21a89c103fe083447d82bb07861034753840705a60db468b84e110620d241c482e700c218140858a3510ea0ab40ae8157005a014a1b6c8fb057610d409f83c3081a3a9c6aa4319848e23e421a8193032a100c30242eb82ce0f9c23a42d386ba2802123c8ff1a0a35f411dc9891cd904ee68189af1e05038e68288f711f210d409f88ff09321dac104820b041a07fc09d826106320f9412f8bd512c21cf447e8e2d077220741b1808b05a614b41e881e512d2038c452899d173e39dc34f8d7517a208ec51887af00e625e4602413b91f210d447f82470b6623e447f813f086a12643b582091a0a23dc2e58769199a1f7436989530be2254c13186d3048e226c47f88f9027e10d424c876b0412341447b85cb0ed233343ce88b30fba082c29687ef1c7e2304175892f1342216c262813b06da272c4ba81e5090e13344ef45f191fa0d7426284748b6724f45f340e391f60d04270806105d20b9c12080e285d71fbc3ce85cb11661f7447c89971ce60bac24389db0f2607942788786848f23fc47c813f086a12643b582091a0a23dc2e58769199a1e740ff820d041623ec15d8341048e23ec15d84351ca2103411f8ea707be3552123c8fd113217c46be88b3048e254c1318267086a04fc49784c502761cf44e584a5058e16cc78542478fde1b4c45987dd132e39cc2438793048e1e1c03984f11a1229046c245f1903a17c41b4836b07e6272c0f281f31b42138472645f191fa22643f788fb0a8e0d0415d8e97076e30240e283d1106620d412084e11aaa0ba42048d75121239e42f8481d878a358a24cc8f9032606543b3881d04c2126240ec8f90fba10d409f8195032612a43b38d0511fe1b1c0b388d711fa14b40c688f70fde22cc201889907e230246978a6510ce1b8c40e4b8189d2378a09ec08f04e204f2405c7d910150f9e5c088f686a70f9c1a94f0b8fba3424785849c9e2b23dc309876913b63702789ccbb10510d4e10683529dff18b47768af9137e2a1a758ceb10cf939e626b86589c4310d40c981950c0a0da473c4dff9bc214c26e2c47b1b89153e47c8195032610d409f8a490ece388401a83691b0e057c2a74d0591f2062c6ff450f8a1e28e2602cd05180a15e209cc8f90272064c3b5431b8e420d6a16ac2d51ab90b8647d823f06820b8218acc7d18fe0c5418d8c6a85db10341764ec38a923122728c13b1ca13ac65608d6a89cb17a456084e499ab08d448f4c6799aa319a71acc25142229ea3b1c7630eca3bfa674cb151c692a5666c8a9498cf33646744a8398ea2a0a467c8cf14d903160628a6c96b32d645364a9f919e252a313c0c5129505066938a9e804b349c52c40119a4e391a006c011001a05043138a990049267e4cf8eb097db254464e494986d63b0a24cc94917d9108610d8498879f0f2c1e74215884208523d4c7a911ed24060908c66892f240447f4495892e1252401c18510053a9e21683c8884f109c77e4b2584e23582512c1af11ed1dbe1eb8b248d571bdc35543678bb21dba12dc25b144904ae095836684c3003413046f78cfa1bda272c4e51d4d3a8e56f8ea309413c464968a809c130f6c7044c8d98223232170c2a70546018c17044cd899a1c4a787c85307793c3647b88b30b46131c7694f0b89461234165849a87870f0c1ef83bc8a53061c09142ef91f608d456982ef1465083e1f1820e87930f2420983430a5136ee1aa80471b753c2656d8c0a9e0f0f2c4298828888f0adc0378d0c842b085422346d791fa1fbc1f886e30dae1e4a782c0c512962d1449c460d97f61832781c7cb066e2372391cc11184a284439148298f8e20a2780c6c708e93bfe4e88c4888a7114c71e4c8d9832) (ReplayFast.packedGroup 6 0x323c270862d1822091c33d8a110cfa397453d8b6b188a3aa4544872308a636b4670802519de259c1ce898f067e0d2c18d4099810a035442c8c6a809f23f447f802d122e23dc0ac836302ae22d447b802d02ae338447f83631caa0d841af8a1b16b60c246368917015a3174105813f171210fc3b58d1f168a2be45ac862d0cf63ba4754854f188a02641a08083009e0d5a04cc7d7066e1ed404c84771d9922d668e88e482b323dc01681590b9623fc3f3c91711ee262468e8e5884f30f9c157415991ee286c5ad88fd19a20c2463680ad18ba04fc5c4802d087e328c68f83c303de2d1457c8b590c5a19ec7748ea90a9e311445a81590c6e36bc6478ce107c62a2447e8ea709c20564647834119a219f413c8bf31c2a3bdc3f348b598da02b462e830911ee286c5ad843f168a2d6468f8af90c5a19ec7748b891d52153c622802d19a223fc48b8c110e46114c54786930f6a11dc0ab898909391f9e2298dad004a33bc4b3839d1c151a4e5088c25191e19f46d68bf30d261f9a44ec085041604fc3b5805303123752404cc1111ee286c6478b5b061231b431688cf1cba19ec7748ea914b62024622872e90130e7c4048e148f5f38543d7483f8d8e37d468e849c901319f45f947d7991e30946088a110cfa389c5f98e6301f910de47e852d19da214423e8466815b202401688ff015a10fc21d88f3122e1d1405ac89b128a176462f40ad901204fc042802d11fe1d1444d8c9f128a231c4608ca311e602b46da8ec911fa0d8c3fe80b51d5a2f544e08d37107d02d63638917113610dc35987d710ca127438a84bb13a225f2056c13f101202141058ca3005a327c3b588ff11e6226c44e804706aa22d41b180b51caa1e3c47b88b900e201744ad80cf0136042405648b587ca04fc64f889b17aa270469b8637107f09ac42983e9107e23da44ec89d08b623fc3a2880911e621d648b87c70e9621d244ec80911e623fc09f80851946226c64f88f7191632ec440c6c70fba37da056c0ad1b0d21d6684894c90cf2194251848f197a2fb242cc34b019d20fe6458f129017276c4e88b7e9013347c724843f0afb1f1c3a2827e869315f45448e91069200923abc5d90eae22221b2c3631a8500967208a95004903f61848c6d1586114c6d68a471d2203f20d9cc2503660d923f6c5d915b91cbe5448a9308a605046d6872f1d0103f66388d9b0dee0ab42f840258bbe009407e47e799c21bda3d7cef70cc50ae615c82bd1d7632f22f8ca15152e05042f88772801b0a04390800c8f5322bc48846f7942a2a5c0a08a5f0be300442ef85f10dee32aa397c72f00211d0e432898e8e5f39042ef46f79b3e3342313c6350c4d1b2e49c86268d3f24a431346358c6a24a2306c60d12511a6e64c8d408b472d1412344378fae26c21b2ca1102b50c5e3588dfe8623168c622839f18fa31fc18883171c2d0b46554843684670d9416882328d273854749461f8c3e20fc2ad457793ce25b42bb45458a8a139470b8b888afb0c242be466388a636b21f3c1ad07cd08ee090823a82af05840c281568c6b3ae4758813a8c1b27bc7768d3e8be333e4404402599ee00922efccf7101116f660d8a5c828333fc0a045b399fe29322d1c92d1505056e0ad8a7e8b07056c540457d94fa2a022bccc39142515ce1b183b681d703ac47b438d871a23ca2aacd3d14a5089e15682268a9f29c471a45158efe38d20bdcb1f164205ec4e944e589ca04ea0f2c7a903ca128214fc355008e097c14f438d879a0e340a544cd9d6a39b224cc7ef1b65114e63683091819107644c8c411289106647b85431dce1a943318c84882f1d1444d88891b7e133a203c6f716c90d4e47f854311661f9c1a98d8e81d70d540758736834b22640d243e784320d4e2e58352871323dc2e588b30a2a33321b6cc6d0612314a1a9c5430ce618321a4c2d51b590c66204841885cb2ac448942d5861231da169c8ff107239ba10ac3e304290ab621f88f883db0f9409f81ec84fb0c1c17242478cf62a7a11dc1830bbe31ea0f6c09b12c5031e47b867311fe150c4698485018d07962de8e8e83c32c344798af90b62307a0afc86519d5057629c8e0e82b30adc21d8aca82af23fc35788ff0f1a23fc4328496827b150c43284910ce6234a09dceb915fd04e647d8063060e0ba2095c06106ad03f60088e8081c712b4229405391f2061c702402d8d8e03f41b180e311f200b44798125086a34141ae836906d6014c47b88ff11fa272c2518029027a229409587dd0e86059c56f8e9e825723e478a862a80a70da41b5805281fb23e421a86c7005a03f447988f903e2160c47b80e3024a172c47f87c70256388470e89c10ed623f4429820912661da4769412b81c600b4479874511f207c42c188f70b961f1c47f81250fba26b40b38dc1048e23cc47c81f10b060494085c3cd1c4903f647c88f3024a03f2029c05311f1038e36380e281fb153c456876b02b218da071c0fd06c623fc47d82bb11f200b447981f1024a10d4682835d06d20dac67088fd199e3af44e58eaf1b82270c0f0818d032a38843b487dd01c6059c647833704fa252401c815f1c5a15ca07ec8f9086a23fc47d82bb11f200b447981f1024a26fc2c188f70276057404584f11166172c267810b06a603f447e88990402375471089c1084e04e40f68405078e08242048bf712ea)) (q (ReplayFast.packedGroup 6 0x67c0ce8ea70b9604fc46088c7022a0cdc049806f042a0adc3ed89631a2a07bc49783df1c1a13841d886b51c0e104421283a1120221c41d14115805a069447e805100ba34b40c381ed0fba1b1c0cf819d1166172c09f84170972084401681a511fa014402e8d2d030e07b43ee86c7027e080c2f084170c22172c45482ef09920f0c35a86af1cda23cc0f883cd19be025400c808f13961f2c5138cbd022a2b4a1e1c1ed1a690bbe4598dea84231e3c64587db011e32f469a88151cca14dc00c87ce837305646e3823b15c6395c10887fd1a120f0c5148a91012601bc10a844705de1f6c68a8c6b07d20c140dc8e88882f0f9c440427180a211bc01681a511fa04fc1f2873f04e210fc14243ed827e34b40c38db0850b34b44b181870312026a028c60300a109c63a8856104761ff46b6405191ee014413c812b805a069447e83cb068204fc1f2825f156609841b28a2702563952041c8f70b961f9a028cb450d8e23dc01681a511fa0e2409f8051149e020c6f241c191ee19cc699405180a210ec64788f7005a069466883090b9610fc0ac8c5d18da30445ad8041150e3bb450d88cf1712397453b84e511c62d1c7548a5b188a2a243638bf31c2a27ac77184531b5a0a7c6cd8c7105a238f4453808315f5014647b85ed04f200b40d288fd079a07c475388b30b9604fc1f2841715b62f8c2678df31bf63954138828d05160a140f689cb197a3abc4548cdf1cd635ec028820d05f62b4418384e107da1dbc1ba81c08bc31f7445985cb0bc117b613c802d11ee069447e813f07ca258c369808311e5178644d87c70e9632e43c787ff1bd1164654385e91ddd155647988f70b96262468e86731cda150c3c68d330d2239542f585ed190a11f445e454f950e273c6e98554893300b444c875108ee38c476743a38e3e197472a8c8b1b461e3425b878886970d04513812b158d0a7e67085f081c730943658939191e0c246368c1114223ae472e8a7b1ad631145b58a891d52038a0acc74517b9038e01287230cc502b66778cf10746210c0714047834a27b4668802480830214105802d11fe01044798d1f054a10fc023856102b2061c0c480ad092235a20acc437008d02b604d8d4a808f010457d8b45010a23cc47f80471c9204fc01681f1198602b462e8b890b2200b447f8041010a082c47982a5008e0a7c363813f1bca07c400c87cf02b212645ae8c7918da02b462e830915f618b45a28247171219ec724867d16d63aa42a78c4500e2219468f842d08621f742488d3502ce2fb4711845108360d2c670816b115a1f5a2c8c8fd0fde22643c784d191fa06945ae88990fde31b4184862d048e19ec33e8b6b1d52153c62286c710ca1f74248898f02ce34e42288bd308b5126663c8071030e21940cf8867124220920acc13f008223cc0f880ad18ba2bec5a28b89008e392401680851a3e10fc66188ff128a225424c802d11fe01044798d1f027e02140f880191bca1f3c363829f00e2082c1528187033e219c0ac449996ba31b4184862d048e19ec33e8b6b1d52153c62286c710ca1f7424887a9131e24ec38c861d0db6116e67087d6853f23fc023827991ee22cc43283891bfa39f2023c0850416010447982a507ca011c0218dbb06aa09e40388c9b007a13446164279810a082c6dd804111e60f9472481f115f623fc0568c5d027e2e2401688f7034a23f466880191bca09e424f824b168a0a7c6708808808323fc020845b08dd11de44c8498819f289c067445b88b6010447f8917005a1d44458805d06f21f6423b85610a2b1ff46848a2888ef021409f802d087e38c4029889d03da0d8c750445b808210de30188fe83eb138417440cf80a636c2020c8ff019e21940168041034a23dc03888990fde14b448b80850cb621443638aab086e1b1c47f8865005a069447b88990fde04fc21f89af118e38c4651888913b622e44e8899f0b2216240fa4437886e214409f85d91986116c6f04437928a1e3c14784371106123c23b899f0f4a1b8c69c881288b72fd46e244378d8e196c4328917128a1e5c3c7828f110622bc247847708f6267c3cf88e70e36274432c89dc86f310ec22d40cf91fe00b402081a511ee1fbc48b80cf005a226409f8157087e38c46518d1f0cba10da0abc8990a5a347442888830fda342a067c20b010a011c47f802d0082069447b807106aa033c02e80ad027e055c1bc836106fa289c04d85ad1b55055e47f802d0082069447b87f10a29010647f891711fa01041f287f115b6055c02e85e112be0d8404d80b306ad17860ab80410fe223fc28ac917113a10fc1ab439d810a0a940c38c0a86af347444188650d8e1f74248883f12761ff4357868f041f1b7c38b4159887e22cc2e58c7b1b2a178426485ef1bd5055e47f86c70105026623e8a388107219447b8917071234744c4849107ce1e2424e804f8d5e38a2020c8fd11fe00b448b80ad18ba013c02e8157144e33840418041013210ec21f815881332d14038820f11fa3a9c668830918da082c09f8b891946347c22d8af9191e3ae433e867b16d614547548c450e462a242298dad004a33bc678839b074202620abc02d015a317447f804f02ae10ec21f831b922e056636387dd1d6a20fa0abcb4500ba083c4328c2511fa3a9c668830918da021409f8b891946347c02986c708b60f0c0f78af91b62) (ReplayFast.packedGroup 6 0x390c7548a5b188a2a2467080251b5a114c1cf80a5031a33d41ff8b4517e638545b88e37032e066401f8ee0814b2e245438eed15f617a44718e431d520e7c65782a5033e2a6c52780a5021d067e53b8544833730943ee86c7142229ec0b381ed14ee31142728a8911c6390c754872308a636b454a814109223a043c980110e32177c6c18c671b3631c47488cb31c2a101c0ab8afa821f05a4087815282af23f43f7815682cb23f43f788f302af245c0ab404780a200c447e87ef113204fc21f8e31008e024c21487f10f561ec43ed88f302ce197436a897f10a22654110404780a210fc01889af0406011c62e8be70f8e23cc66f80b189e22532023cc8f00822a1c7768051168a19ec016803111fa12641848c6d1386397c66780230b462e246088e5d016201045438eed00a210fc6968b450cf6061c016803111fa126402e830918da270c72f8ccf0046168c5c48c111cba2d74101813f07ca2f9404d83b91cfe3b040238cdf1cf60f4c04789cb197a09346708301036e32447548a5b188a2a240128dad08a60e7c70a8bf314ee1392058cc250fba1b1c50881ed14f629dc62284e51512390c0cd40479dda2d1433d830918da333c2d18e5d16ba2be42f48ce11c862fcc7548a5b188a2a240128dad08a60e7c4f08a77114d00c6028813f005a011c018843b012638bc3ed8053193e062455e815912c60f8c1ef8165016100c602386c7022a31740168041182200c4363804701ce0c246368df5184a2a1c77680230b462e2472e8a1114f61f740b38b5d188a2d1433d88651d6a11447368c9115f6051e754845a82570d8429441158e8a3a6a023cc11006230940208a871dda008c2d18b891cba284453d87dd0d8e059c7538b5d00a204fc016843f1182231c7188d2d030e06245a2867b022a024c2148abd0fb623cc57c896303de17a449783e307be390c5f9845119c20c547548e151c4e32cc5618583008e114c22382b709c20d1c6358967083604ac363889910a234644058d751a6104ae6688a8f004a0db47488c5d0e9634d473686b515ae2e0208ac051087e38c446388c1135e1b1c3ee8203027e045462e87c70e9626b44a6809519be342432e88f30a4217e43b18d6e822b0454018846e822b0c246368c8f00822a1c776843f168a19ec01688c7118230440188c250046168c5c48e5d142229ec3ee86c702ce2d7462288651d6a34d44c784510d5227446488ea90e46114c6d68a47022a2bec7368ce106ce37dc4a38cc10a4e14e42ad802510723342023c13f00a234b40c48187157a258c1f180930fb60f7c3ee802d0d66027414e8047016307bc55e80931d4e111c15b84e1068e34c463580b1082233546c341158e46114c6478dad148e0c246368c110d25011e45887410b9a1e32018c73f00a200c421f804700ba044456d8187001e08ac1b08ae10a5e23cc25381150eb220fa08ac6c71bea1f74514893b09e213b439d8df10cba1bb437788bc81cf363427687511b1a13a40a340478e7e0144018843f027e017456d809b1b16272c0228d0711e6245c1ab403993d62aa407e403187ca04fc1424023822a04ac3ee802d0d8e067c108843b1bea06e43ac8023094e220c3a9848d1df5008e0168041033e09c408a812b0fba084421d81b90eb229dc3638df5191e2a1c77681a511fa172c0ac8b450cf631741e5805100ba22cc50d8b890ece008c6d68453082e12e40188ea7153a2a6c18780df01ce3804208822707620d92018c4e516d63aa477b8e150d5639b457d402380a209c402e81150ece0c240958c25005a00545088a7b18da172c0cf815918ba31140d28cd1042210ec6478a890fba1b1c0b388fd027e008c1af8a2719c2272c01c804680470144138805d022a1d9c016819f02561f74108843b037231e41848c25002a284453d8c6d0b96056462e8c45034a33446478a890d8e059c47e83cb047e04fc1dd8ce1008e00c471d8721004639147088d8684230454028805d005a069447e8ea71166172c09f8d2d07da061c1b1835f0ece395472989cb12c620746bf87db07c607bc270419f822a1b1c01681a511fa0f2c11f834100a2017445985cb087e26bc69683ed030e0d7c1a58767001b272c015800c822b2d140168041022a10ec21f819f0fba06e43ac86c702ce37d45088c250b96056462e8c8f182209c41848c6d034a334447e8a871dda04fc5c4867b048e397453d8c45151239b44798afb03e217a400c8b6b1d521c8c2298ce11b5a011a0f6cdf908ea1e242cd8792837322cc6e3823b0a29067e01681a511fa01440cf875b0eb206e41b08187024639b447941b9805a1d6c028805d034a23f404d8d8b0946011401d88830f1a1574479419f822a10fc21d802d1166371c3fe823b1a123b7a0cec29b052a249208ac05104e200b40d288fd1d4e04fc696819d033e1b1c08a8c790372024c03782150fb6258c0f7892f07be38342708bed0d6a123441241b9805a04543a28c5d18f201040d288fd00a209c402e8d2d030e07b43ee86c702ce2d140cf819d19a22a1c5c48c8f14ee105c10b84b9128e06e406f83031cca34d20dcc30918223bb41238e5d184a284453d8c6d188a2a2433d84e516d6066e754872308a636b46708024822b00b40d288fd00a234b436387dd033e22cc2e5813f037200b40d288fd00a209c402e8d2d030e07b436387dd0336))))) (q (q (q (ReplayFast.packedGroup 6 0x28446128c11161a189c72e8a7b18ba12446b48c6d11f60c2462287dd0d8e059c31a813b191e04f40238e4306ce3aa44a38040804b00b421f8c5d11f6334447e8c11191e00345868199001a23f421f802d00a623cc47f88b119c230445c48af90c5a38647728e5d02ca238c7218ea914b62d742d889af18ba2c346e68e17073e27ac47e805315f200345868dcd11e62e2447d8c5d1822323c1848d5915b601747888d45004a23f447d8adb00ba35143ec800d00a623cc2d88c11191e256436388650d66377c2488cb70e32360c01381870ed608241028ceb0f12275c67d402791fa23ec56d805d1a8a35645c48c5d19a2362c4e5809b004e27b41a48b451d6e2aa2012c025030e1dac1028b4519663344544800d161a317447d80a5032e0b546d686f7107a0b92012ccb319a22a2447e88fb15b601746a28d5900a623cc5c48c5d1b16272c04d8027168a065c16a8dad004a1bdc05689ed1cce0b920cccc6d0612356447f8b8900a633844798af90b6218b470c88e31dca39746e685791d520664006813c8333385c52d8b5d13d6008c6228cef19e221141d282ab01fa2aa45a280ac832f28447484165887e00b447f88fb11fa2b6c02e8d4502ca07c46fd878282cb003404cc13d11e5014e0f8813117c637ec3ed835f139500b6029802d10f221f446388c1135e23fc00688fd1c3a23cc00ac8f70aba172c1c4898907ce070406380151cda26e430786150a9221742c3858f0d22242c2508511013100b60298b89118e23044d7843f0059014e13c88fe80831c8c397402d99c223fc47b85cb18ba23ec66888fd001a180c27b83e7038201cc30b802d079a2f8c267805111522d1402088f711fe172c0e085490c2a262433988b3122e39b400a80c713721a442b8857510ba163c287897480832bec4048cef055e0dcc1ba8063060e02042d68998805b23dc47f85cb0382152430a83e7131219cc45988f3122e39b44dc87fd0d22155400a80c7198225d44b5884d0b1e143a00ac917137223dc2e586731cda070432b8edc801b00b409f801511f6226c0b2843b0126327c0cd8165008223dc214801511f623cc21d813f0126065c0298e2f03122af40cc851317de0ce421d8ae906fa00320cdc7451da1066602088f702ca10a4479819710a210ec09f8093193e080c0f1801511f6226c46088c70f62202a0cbc01511f61d140b2843b008223dc09f8093085223cc64f801511f6226c3d087ab0f620e1c0b2843b008223dc09f809300a638bc0c48abd11fa258c49781970852080c0f1865d11e6005447d88ff0e96226c23a8527072e39b20cbc165008223dc21488f3002a23ec39f8a6b11fa0d8c5f74025951200920b2c8ff002a23ec016874502ca10fc0954165802a23ec02088ff11ee080c3a286c70f8e26b466f88f30e961f1c3a28157929a13a4736412b82b203d62eb80b4808300b402080cf834a23fa04ac8fb0e8a261c4dc8468808300b400a88fb113623f404a804108760144574409591fa010439f802d0b96005447d889b00a2025436384291ab63b6447f8209125e1f742e3409591e600b400a88fb1136172c65d873f0d8e1f1c049843b027e23fc0ac88b30f56059c04a8c4b19161f6a04ac6c70f8e0bac0b38389098e23ba028c36303d1010647f802d002a23ec3a285e0802b005447f403f9a921ba43a98759127500c647e88511bce3474685402398da31141cf872e802b014409f80310682005421d8093085209942898c9f0fb623cc40e81f303de008c717818904ca024c21d8341027e08fc1e58963019e24bc0158cc70d8e0a043908a98804723f45f383f1113234641208d75042a0adc0fa4015805a00c400a802316ba01441018041150e3bb409f8b89191e00fc47e8ccf1cbe226424c87ef138631b418480f5184a1f743638a11155629ec0b381ed14ee13944718e431d5204ac0f8810f012a37d408a875318ba1494622816f168a2a2441b8ce117e600946c187ae825700fc07a87dd006223cc24886d6812b10fc4d78094821f23f444c86f1158a0fc470f40f580a200fc47e849900ba00b43f78899006204fc130810f03e22adc07a8cc5085a055c6b88bc3115a332c29780a10f9e05bc0de8cbd1076093411883011d0e0b5c778410f80622874028803f11fa12644e1802d0fde226472f8ccf002a008c5ae8041150e3bb45c488f315f22f9c4bf88510bd231747608c0911c6390c41d8ea9054212b42f4830918da323c5c48ce1168a2fcc70a8a79188a2a240128dad08a63a5453b82690b7900fe018834100a204fc11f83cb00ba00fc3ee86c7021e00d4095876705021c843c98493198e361c51382b91aa636f435a8e44821f01440188341047e003402e803f0d8e37d402388f2814b2a1c7598a770d0217042e1854f1c79011e36387dd099900fe09f83e515660984513400d879604fc21f8d2d030e06243638db10ece0d7c0068a268063014409f803111fa22643f7803f0876024c21484470fb6327c479865d0daa2144363895508cd00fe023802d006223f43f7803f18ba245201fcc8f008e014401888fd09320c2463689c3005a397c6678041150e3bb401185a31712304472e8b5d0336323c0238051006223f424c830918da270c01687ef1132397c6678041150e3bb401185a31712304472e8b5d040604fc1f2816503e2055c57d85e911c6) (q (ReplayFast.packedGroup 6 0x1244432894d0f261b6436f8812815b00e44798095055a02b447d87c7135e38ac05840ad91fe33846088025007202545c4800d161a0ab44798e2b010a2a1c4f7869f1cba183406281a51c863aa452d8b5d13862bec75984f1135e0c246478b4517e636440ad81ad0432360c0bd8b89061231b402980ad036631743eb419b8fba11820adcc111c5613c41848c8f02b605ee66780230335056e02981df1cf903166088025007202545c4800d161a0ab44798e2b010a2a1c4f7869f1cba18345a28b6b1d52296c21382bb031604c473a83190ed628446ac8ccf083e21e44e187ef15f63acc27888c7118226bc1848c6d191e338402c8df907ce2d745f98d9113d6056c5448a93018a081c58f8b210e560fec0bd85b90f9e135c48c8c5b130a188c45086b506760fdc6878504818b03140cdcc5d02cb1f1c4a6405980b211640cd405998222c344f7869f1cba18345b58ea914b6333c4e187ef15f63acc44c830918da323c6dc8ae71d82398434d89eb02b62a2454980c518ba1f1c499805902c9066e2638e7c82cb1b4c1da40c5861231b46088c8f073e114c6d68e410bbe16cc52f8a2319e632ac6cd8c7105a229dc4914095804a23dc067803902ca009404a88fb11e604c4156819b018a06e20cdc2ad11e604c445286a1033621f45f440c586ba03120cdc35d021723cc08541998d72066422c83631b4a23fa0ccca8511fd059647b819b004a025447d86a10f8e229401c88f302620ab436389af1a8e0ebc06240e391f61f1c3e886a1114a06643fc8c30812b23dc0128095019d0316787807e812b009443e8879012a23dc47f82d3082d025621b803911e604c415686b91cea23fc72f802511fe270c67088f7001a3a941848c6d007223cc09882ad0d72333c6088b0d14362d6c0628b891cba21e443e85cb1132231c46081f115f6323c22c8201012a00e44798131055a23fc35c887d004a226410084591386338447b800d1d4a0aec1848c6d199e30445868a1b16b603145c48e5d10f2231c4608afb191e064c23286c7032a0ff404d8597168a243c6e78939092e20d477486b508323aa452d89eb02b62a2454980e311ee1f1c499835281c731741cf84531b5a39042ef85b314be288c6798cab1b3631c41688e3d1b9a0a644e782fd06063a3204ac92b150e0f9c7608197038227bc3068eb30e6639842a48b471d0a3aa470a8a5b13d6056c5448a93012a31741cf84531b5a39042ef85b314be288c6798cab1b3631c41688a770e4d02563508b7f186226e201cc095037200e4012809501c623fc44c89af0b56085c0e188510a5a1fbc29c88b10d622b7c2ad816511121d5c6f085e717ea11ec2104039812a06e40cf88ff004a02540718165118e23042d58c6f042e070c29682ad191e30ec3f7853915be187c36e855b18ba18640de8c11171200345868f051cba2d7463685b100a61a9457c8ce1168a18b46e6893903c238642bc87e91c2e38f452d8311007106f636388c30e85067e0cf88fa8373397c47f419f801a12443638d1d004a226446388c1135e038c04a88510a5a0ab43e386a1015a2dfc4a684950e3613a455d8c730892212432c867919b6234c5fa87071acd059644c88c1135e2144296800d10fa21fc6ac878511f61d1c4c189b90f8e31cc5bf867508922124423846d093a359c33c84910e0e234a071c095004a23dc2d58c3b11fd02961b38e6c812b23fc01289af012a0d9c3b88e6c812b009405280e30e8e0252071c0e311fd055e52d802281c702940128899118e23044d7816510a214b400687ef1a5e324c604847d0b5e090434b88351066055c0cf8833106a16bc23e891700ba231c460852d055a21fc0c582bb083e23b40718d451cda121455f8d09010a023c3b58a390e7a082439a84050a12196416c82c8833f34742428abf1bc228e444487351036205c33c88d2814b00940b280a511fe2264428852d055a1fbc45886b11d4639a423e85af01c6055c04284f100a615fc3ec8e6d0266132c3b5820919f902960128851037223fc6088b89001a2c340cf8f051cba2d740b2805d061235646368733004a226446388c110a214b42d882ad191e1fbc751847d02ae2b6c0298ce11a8a121457c8ced168a3734316865d127233a42bc87e91c2e1f6c52d89eb010a13c4047815b014a326c554876b01fa082462e87c718e624cc3d38bce837320a447d419f82ca35640cdc025019d05960b2802511ee14b42e58613019e21e449b82dd1911066647d874713061f1c350877482cb00940b288fe832f23dc3398cb482cb226447b88510a5a1fbc751803111ee22cc2a187ef10a21b1c3c0880512c900c64c4803082af1b1c3c48df70f361bfa071c8510a5a2914676857f026625a2056c7c71c561b1c056402781ba0202012c0250f8e009c21f86c7015a038c01287c7135e23fc3a5815681c738ac47940ad8e8a26b2020c89b097a0d9c3a74027887e009447e802711fe23dc44d8279005b38740288be2804f23fc01288f31182231c48b88f70b961f1c65c81c11cda26e434a8ec2804b00b401288ff142230946088b89001a2c343138e5d14f618d409d87dd09221b1c62e88fb19a223f46b4886502ce31b422883091ab23114670802715f601045ae8e431d522d143eb404199a212443ee86c70f261c640b38d6918ba23ec58683e7128e39845a280e2804f) (ReplayFast.packedGroup 6 0x1aa43c34025826210d4011808b0951008e21a84b0802f005c47d87450f8e009413f4017802e009447f80e7002e009421a80230072008c0c5801711fe009447980271daa23f201cce2b09e23632013cd1d062d008e21b80179712016466888ff061231b40128c11191e0034586809d002e309450886c710ca3ae43ee8635022a37d40b38a9f18ba011c228813b1cba2bec53d8dcd188a2a245a28b6b1d521c8c2298dad053e366c6388e911966385434d8bf317b2105c5ae4017813a2e2402c8cd111fa23fc013805d061200946088c8f001a2c3456d8d45002e04840d084a7122e1ffc631809b1b16272c4798afb18ba3b1c0148043164a00ec5a281f1079a24a46a78a870efe2dac7598ea914b6338401187cf18f20672011c23b16ba2fcc6c886c70046344c02d89d4802f016447e8adb004e017405a80ad004a23fc054800d161a2e2404e80c700b223f401380b501fa2bec7598c1113de1a7c72e8eed03e2017456d8d4519a20c24647874518f21d6c3ac888318ba26e468484a30916362c5138c9b045603fc5f8804b19c22da43e7803901ea22e4623801701d63aa44ea80c502ad02a6363886509221f746fa893b145213b436380a9093903f647f80251a3a220c3638865092220fc49d86af0d1e1b7c71440b5818e02745c4805919a223f447f8027061200946088c8f001a2c344798af90b62196c68e862d1ad6220c34f8dc7016a397445c88b3115e22ac62e8b5d188e3aa452d80fd150e0214102807106aa00f45a28ce112b62fcc1258ca91c2a008c4ff89ed091211f42d7871f0a1d03f602c8cd1191e0c2401288ff001a347444180b518ba31b46088b0d0c5a16c46b5869f1cba311c7548a5b188a2a245ae80271d66385c1cf84531b5a0a7c6cd8c7105a22d1434040c780b223f456d802700ba031c68e88f3015a016447e80c71a3a23cc0f8802700ba2b6c6a284a31b1603fc5b483631936012c3e78ce117e2043447f87fd1a12009408e8d2515f6122c36689b501fa00e66088b890a1631740128ef9013a016466888fd11fe009c64780f510ca1f7451f8f0314c229dc48380a7007208141524039801a2c344f7869f1cba18b46238ea914b62d74759830908ba210401c8d91004503d60d481a712a1031e47f87fd1a120094058c8831dbd02b65438205073902a63ee8df10d5e083a04ec05911fa35640134059813a30440068b0d11fe01640d28f05171239745ae802700ba0c24636802501062bec0568c5d016202a40428205054a2d140c389391e12309450886c710ca19f43ee8a7b044a390c6228451028d02a601288ff00b202b462e800d01062bec04e8c11161a06947828b891cba2d741848c6d191e2a1c4f7860d1d66390c7548a5b188a03d4058802511fe01640568083013a04c40f887ef1132009c02e8adb0152009447f8059018e13b407ec7dd1521031e44c87ef07fe175c06340a981fa22e46958dc71cd2175c44184a30936289c11580ff17e2012c0d18b690f9e0a9405380a9120d03f60588027013a2b6c01288ff00b202b404183cd026207c43f7805d1de203f456d83cd026207c444c84a70bae362c4e5888700522c9465f838d1a9e127c1c584be81fb031c2518c9b0936289c11580ff00962da44dd87370f9e092c6bd823d07060a1c12c40f5984a28447138a77007236446598ce101f9031e44c8883128a2aac6f040b1804a23fc02c80ad18ba020c57d809d17121fbc44c802700ba02c40428205054a2d140c681871cd234ac1ff84d11aae093460540c596ba364453b80388163009447f8059015a3174608800d161a23fc02c81a51e0a2e2472e8a870c1a27bc7218ea914b600940418afb1d66397c667809d16ba270c1848c8f14ee16446c88ce1004502b63b0874501e9027647f8059004a23cc041c52d10a2245c68e87ef1132220c4a2888f0bb2378428f86971ac9016647f80271ab2397c006809d1b4e2a1c09882bb086a1fbc0c5841f113200945c48e2b0ed639d42788209080a2d1450880590a5a21444bf8d1d08fe245c60480a501060884660881710363a3a02ccce10336016204ec8ff11e6009c6ac889910a214b46498697004a025648b883e810737846af4027804e23fa01cc59117b23a12013cb89007210c447b8095034a23f475385cb004a056462e8cd1010607041f384f715f6185c039802719c22d144044039971223dc1f38095004a020c57d82790b96056462e81a519a223f4459803902622f842678ce11bb6308c5a28809055e0dcc031827c804f33bc678839b055e0e840318307004e020406d8908812b00e404a88f70b9610d40f88131010a13ec47580731256064c0ca83fd0e1209e204ac00d11ee22cc01c843504f2133c01285cb02621ae447e889911220f9c1c486730a8639d422c8ae7090a1b1c43289a31d8a167c69d82510f3e1bfa01cc8ff001a005647988f71166150c48b85cb0cb634740cb88830f1a031c4318014804b23fc05680250d620274156803911e604c40128899012a1fbc05688b11cd21dac1048e2b0116023c042846f1d5613c446388c110fe39d422c87d901620d9c4e482db0916149422b40b18fde22c47698a6719fa1dec4c2409d88ee02746f0402780c60c4c01340ad807202b401288f3012a23fc295821b042e070c1568839135e22643f78ed71c56014c27886c70fba))) (q (q (ReplayFast.packedGroup 6 0x1f6c0f988ff0046009c0378e2b11e61fc447d8be712c607bc32e88fb122e010468e83e107ba2f9c3a2889b069a01bc3a58293006234246f084bb0ac60b3c2278073061a3c1c17c82f50ae608a2018c74b1cd9009e00b809308761f6c32e8e2b11e600c4363800d10ca196c48b80170876024c1bc8447004e30f44aa80470f52199438e87190e3627442ec8367094219dc072403191f61f1c3a2889b0d8e219468e80470fba08942074025802e23dc47f843b012638ac47980250fe223ec44d874517ce00e404f4025801a04cc00b88f70876024c71588f311fe00c447d874b10ca15dc0124039828a129425d8d45144e08da018c6c7001a219400b843b0126111c3f285771d6a00960528e7c8047005c01188f70876024c71588f311fe245c68e802500571fc447d40258f6600ea011c46f11fd005e00b80250046012c0158031005600946ac803911fd00c647f8031057610d412f834107960d7411983b71b8635144e2808b00c20b1c17882ec806323f444c88f311ee151c018403991fa2264015818b004623cc00b80250a8e10d4025834105760174027876b007e07f4103885307a20f141e784e1048201441f980530e7a28cc251803880a70dac47c83a90755014647e80170fde23cc21a825f00a9013e0a28143052e351201fc8fd0fde10d400b825f077224bc029402b91fe00ac0068023013100ae01188ff0096009402888fd002e23dc01588f3122e12443ee86c710ca20fc01f804e80570ab41e5823f04be0d0402e8adb005638e2028c8ff0fde012c01188f3004a005c02880590796020c463809c80b323dc02e87ef002e097c1a08083118e027411f8adb144e00ae059802b1d96331a028c025004623cc02588ff11ee014400b87ef04be017412d8d451b5e01566e880538f520272028c2ad0105012e01188f311fe005c43289170922200c18d8d09135e1f7477940398cba23f42968db7038a23f444c86990eca378468c40278fba124475a8d350d52342401c4023804a012c01182ad1c3610c4216802700a607540e6801707aa00d4278805104be033c0988bc911fe01544cc88f703e20d0402c8063060e289420e88550bae17644e589c700fa028408781b11a8624143a981b500ea0f743f28ca080b3005c01a81f10262332c12f8bc909e20d041538e09021e2372029c017004e0094029805880a3005c12f813107aa00d40f8834111fa0144704801d00c60b8406d8d9880b30d0402bc1f1006a0f540988ccb145a097c69080ba80a700940f8801707aa008c1568e1b004e04c40258431085a097c0298055810623fa029c035068223f40288e09003a018c17080db0185014647e823f1c120a9c080815502e603dc1c782a2804f008c1568027092213c400b88ff10ca1f7436d88dc804f1b1c01182ad11fe386c01387ef004a003400b8341006a069447b805d00a2219402a87dd131e00fc37586e318610146432813107aa00d40f886d304ce098c3b38c9b094e38cc152820909221f7456a898f10061aa4684878700720574516402791fe1f74006849111fa04c400b83d5006a07c4012834110ca0154133826315aa1aa40138c9b00ba0a943b3822b04121a9c4e3402790ca23dc2e5867300a1008e0258131002e0f5401280571132009c4e08ab900a623fc011801702622f2449787a903e20164050809d1ae10166098801707aa097c5e4803503e20d044e584ab046204646c482a900fe332c09c82a6804f016404287dd001a124404784f100ae04c400b83d5006a07c401288ff0fde21943d4805b11fe016404284f100ae04c400b81a5004e39d4398405b91ee016c1db8e7501520824332876b031a1e5c3638a61067902a600b8341006a219404280550fba124427889c90fba397c780409d87e21a5c371807f913214b4052897f07e2196c0b78ed719821bcc55f8e4e80b71244369826315aa326c35481e700fe082401c89cc80b3015c01188fe80af04c400b83d5006a00941a088fd00b2097c4e08ab900a637ec704835f1d5e0a2402b8d8680b323f4098801707aa00d40f88025068200340ef84910fba0154369898f0e16117c02d808509e201644e380ff02aa23fc1338491027a01fc47b405b801a124447e81df0fba005c0128341006a0154369870b131e117c09883d503e238ac66f862b041223fc028c8f71166150c5e5813d03ca28b2025c05100961d1447f802309e20592013c8ff10ca1fbc33988b305a6009a011c017004638ac0d288f680971d1444d8017004a23f40258e1d11fe014c156812a80971d140258051855a15f2025c8fd006a0d040ef805511fa04c401a81f106821b4c0288361009628bc3e389ac80a700b402988f680ab38243638721131d012e47e823f07aa018416f8def0ecd009600b88fb009623cc0f8803507aa04c451689990a5e009402d82ad1182231c02a8bc911fe23ec44d875f0e8a2d8445d898316da3b5c42586eb0df211c408b407f90ca1b4c13187931936079c104815d0f0d015647983d5006a266409889c706fe042c02c8e2a80a3098c01a876700aa3aba012c04b11e604c400b88fb113623f44e3802500b60ab402c8e2b11ee014431b807e80b715f447d40598116023c77a402586ba0092025c8fb0e8a23fc43a403b9db6127201cc79302be1e1a011c435026239d4011402789221f743698ad5131e) (ReplayFast.packedGroup 6 0xf7c270425b844e096a10cc8991121079e2e9865302c903e603e80f90431079633381e4829f199c0f3410391e6053c08140658eba019417342a589ea220a12ac8b311090016002849e836b19ac12a40d9834606d406c42a389d6159c2468b84853b1f7427787b6816b13bc05a41f3848207cc45f41ef8a9607ba0afcbd702bd02762a58bd70aae027461741d58a96155c0ea8b92834f152c0d3413b8a9604ea044c54b011106a62a58bd70aae06a20e6c54b0aae07320f0c5570a962f5c0f08c50826f155c2a581368537155c2a581d5171906f62a58557037906e62a58557037106d62a585570369068e2a58557034507162a58557038a2d9a14cc05514d10a5e47d823f066a0adc17140bf817e247405e429591f60adc3e789068527155c2a581b910d108564818a57123608520f9c6c50d921272051c65311e901562a581f305262c34560805501450a4e0d380a2842b354431c405582760222029c05500a613fa0b4c16904290a1e276848b0a31017e033805e850b03dc24f427d882611120d1ca77034509ce0318acc84e323cc0928cac84d314e441684550b4909162a98543048a169202dc05b08e6242a133c02f093d049e2b488f280bf017c5184045808a049a128c57b04a21602131c259093d098623c851884bb194c078425b8dca1b7c40842578ca608a43274191893a08ec28c418f8322063c55e42558ca6094e2af864e843b103410e424d8ade04c432142478c86262c324423b8ada15ac24e42378ade0eda119c6610ce22462118c9c90a060b1456f42298ace159424e40eb8aca03aa071c8f70a76038a113c7c50f922462111c13f025223cc32985690c99088620f84231109087620a8886843323fc45988f6842b04040a842138cc2194432441fb83e207ec3244149829224d40a54211840607c409281ea83db139c25a41e98fee1ab445f41e78abe194c32541e58ada13d4321415f82be29520f1cb77172506f60de8b3a826f04dc58841e1835207b461f41a9813a07a4615409d83c206a44f9809d17bd07860f38c16835307840d481e5174907860ea81e3171d07560e681e116f107360e281d516c507160e281cd169907160de81c5167906f60dc81bd164d06e609b81b9162504de0da81371601083e2b6866b09d6190a067c56b0fe6129c29f8525019d041e22081068347145c54581a313ed06d628b81b512b9082662c8c6883672e640d941f5973606ca051c0a3166507ce0518b308113022458d41a781122c62051c08901462c7209dc1a7160502260f9813b011107ce0d38b0683df069c58241ed984e07a660981e7813a079c0f48bdb0ab22faa0f4ca0d17f1079e5028c0683672eac0d941ad975206b20d5cba70355057e5d181a8813b079404e81e71742057c5d841e789aa2efa0f2cb8b03c72dd40f0cb5f03ab2d240e6cb39038b2c8c0decb0f037304dc57e41b59542068a09bc9f90c7604dc57741b38d861fd40af8bb8835b1b04392815f176d06ae35f86b702be2ed20d4c6bd0cfe057c5d941a78c7a04dc57941a38c5204dc578419f806e23c20cec7f90a4a175c515415b8cd6056a0ccc8cd02b5055e44c815681d7129c07540db89be036a08dc8990fee221a052c4a70149011e47e811b008e0e4a05cc0b911f9065e2fd88f4831b136443740bd817a23c205fc0bf11e106061ca88fc82930524479417b89ba23520b9c20503d50596322898d0c9104b609681350b25058e47b8071042627ea0afcbaf0cde2eb20aec66b0c85056e277864282af23f444d889f11f608fc1c8415587ca04a41e0414d91e60f1c0c0814c828f23d42fd89810bed050e3dd89ab0f6d028e0a180a3026e2bda0a1cb0b161213e42a68ac90d0e1aec09dcaf5026f2bac09b8aeb0ad22bb209bc8f3026e2bb209cc8f70a86199c304413391ee150c33380b28257142c03985ff0355047e15a82b3093d045e27781158cd613fa089c439089a167a087c8fd079a0d7c1c8410b8f7e25ec3e0410584e60eea07ec8cd0eb613cc3db40f58cd2177432440f38fba1f0a078c55f0c9903ae291851a81cf1a8447e40e5915e22ac48540e38c22182a06dc8c9115e19c446c40cf8b9e146a063c71512e21c4a062c6fd134a1bea061c5e50bc6127205cc393129e0e5205ac66b0c8d02ce47b85dd11661802056c30508360bda054c8f50e361c742f985fb112a224c485861b0f29029629f87ff0a35027e03080b8813b15445e6409991d20412005c4ef119a193a004c00b11c2002203fc00b11be002203dc00b11b6002203bc86d0015000e346800280eb1a2c001406f8d12000a02dc68500150166341800a80ab12cc0014053895e000a028c0090896002a027c3eb0011012e1ac8008800b095c002404784aa0012020c253000900061118000807f0874004403b823e001201cc113000900c60798000804703c4000402180f6001200bc0770009001e0028021000d003647a88f911e2005c21d80310fe223ec00681310072008c70e88fd114a1a840cc4023801a00c400b87f111f623fc011843b0b9622cc26787451b5100e600681310062005c3f888fb11fe008c21d85cb1166133c3a2889b1112097470e88fd01c639d422c4031804623fc0068131002e10ec01886110a8622cc0b140318046009e20b88fe801b008c479800d004b04f447f4023802e024c21d88f7004a)) (q (ReplayFast.packedGroup 6 0x23d210aca4b042911760398071022d0f7e09483df1ae506ae0e681aa88b72d740af421594b2085472388d114bd09562ee825487b31774442404d9262353c026435391620d4a13ec3d904f90c6e3c6831a88af1ffc515440b8e8a102a074c0e906b5115663581ea889f174c46687fa889b174c5ee444b8a0e25dc280422389de088a172c5cf05c9088e2e28669044505561ea8154889314d428e43ed968a2d3c1f688f4888f2dec0d644138476104a222cae511ed108e36388f70b8a108a220c8cd182910f6297899888730e3c45b443789220b5a1e1c6e707850a6e33586c709de1f744c784910535103e0148d8083c71acc3f08d348357078c20781aa867b19ac2b5823b062e0cf2214c6c70f8e109646680f288471f7433485b681e713bc079420b810a082a210c84b1066204218ac66b06291076333856d0916154a20cc23b1841105e46587df1b91102e44b839087e317145fd85f887db2a8c0ea42458476127424786670aa506e633588ff11ee04cc2a182451166130c0dc42ad912e0ab2081c103100d06fe0df8e708487090c250420b83e2049410543a3834629421c8c7ef055906fe5ae88f7037e0fb46f6436f87e22c7a139c8fb068209ca03cc8f100f223ea0fac1f5140d06ce0d98a06869307d453941a7834e0e8a044c089074506b65cb81ac83c32cac0f0412f810a04ba0f9c6c7081505fe4be839082c7058c47b40e782fe23ca062c3d510a60f3407380c4834313bc1a44185830a06840f942a386c60dba018c6c90545008e018802281d7176c3f9854101d502662978098853727243c4412f83e204ba104cc1d154a08220afc29b02bd105633385c50c9d104e33385c50c850e1e5bd81e283ab104c1c341ab83aa06aa1d5ca7f18ea2a246438dad19c223fc47e8ccf13860eaa1d2c3a515450c56245859c82e70c540f0412f825e05ca209c40f16f50fb61d28d9681bf2a7454d83ed01bd082e10581ea881f286c5ae42c191fe1aa4160882e837f2d745bd8ded081e360a0ddcb7116e6360c0df81bb142d103e65383a4861700a44784017924a005c185440b8fba342418842c188d60b02203cb9503590ff659481e087e3286459043ed897214321f5ca51074908260f1820887d30e945a843dd874a2a921e8c0e511210f3e6388d9a878b2e440d54269874a3a0a0dcc26903710eae5498cd917fe0eaa1e1c317093a123428c4391947617d432e839087830c5c1ddc66b02ba264432342eb91360baa102c20511ed0ec653f8a88826f2c3409b83a51a3600721d7c919101d085e47e81c3042e14ac69742c188c625ba121c2430582168217ac06b05e90e46297815081c713240714209989a26dc104401d8722282400e42938722282414943ab936e2ff204ec39114122e7404e41d594120e440ea41cd94120e440e64137941204da14dca0907220a6a0deca09072206f20d1ca0903450e961c889a8838b0e4450481c485330e4414c4055872201545a143a387222d020f0c391167d06a61c88c4d141206a4556895903c108564db8a5904290e76297816e86170c2c24f4261890209820f1c1e30355042e3ee810a873722641754397911626cc6ed4395847619ac3274393881a22a410e89b511150e4659a8319166d0136026849e871f2a9c0af438d86ba10cc5744163883e058a16ac2d514110e1e5a88b651bd90816038820486ff19b44318a2081a723c4069835886fb174c0b243798356384a1b9c19f0e0500861718021146506ae5ce81aa82bf2e740af41ad973a06b20facb9d03e906ce5ce81b283532e740d441e1973a078211cc8fb093e1f3c11c82e886cf35d425a85d911e908b611686210c2206c2116c4a10c42184c0d840cb849208b201cc0cb00720542173c533145611342d4427394660b9c11c827286cb1024205816a82ff00bc0bf8d8086b323c40178ab486af14f40ce42fd8ad6056a00bc2fd002e0bca169c883094e362a104cc19186627c453a8c550412319453f8c751512321c5498dad05a62ff21a9c8cd0ea22212170c6d105c10d2e248866b08790cd62af8335046d042e3e386c70215053e2e28667029e25ec12e4349919a174c0da433d899613fa19cc3d502622702102c20513f50cd61ea88f2855b2334156417d919a05f218dc54114550c3e038835105e502261878c4f01122cb204fc8f10936024404f407980c602dc03c82e88633175447a431789ce13ac24e431595f60bb46e5431389e2220c3db43118f8e1d143e142a987c60aa2119c233046106ae0d589fc834f069c596430f81122cba186c30d19023252186c927199109a613488fe85f322a46bb40f98ba6046a011c02301f105a60b488f283d31d540f442f18ba623d2177c5cf0a42159451541ed8ba2130425b81ec85db07bc54642eb8ba6221a172c521100d0b8624789d885bf149451541b999c6128200ec1b9037a3672003c007003a037c47842db87aa0b6a16ec2bb11f50b6e2b783ba85af1f7427f40d991e229dc2788a6301b102fe05f88f085ab23c453b80d885a71a8c60042cf919a127406184f30c8505f62778d8c812f1d14691406d812e01b20bcc17902fa2422036c06d14610b266438cf7192e339c5018cd882f71954427817a857313d4279849c856713d415942b58d9e0a72159c161023a194c1148644855b17744598890855701cc03881328553) (ReplayFast.packedGroup 6 0x2c46684f10f76016604988f08017025c47e8d67119a1fbc0eb81cf09e21f143e489a711e2024c0428a2901fa08ec33580db037204ac48c8a671392122c0618883001614fc02c85a4825719ac4c2890d117214fc095849d1a0206420a1c09711fa1fbc0ee81db09e2374443186d304da09ac07e88cd1ace1eec3e488f1010a272c253866b03221274377821f139230a4533881082232d141f681ac80470894278802311f61b1c46681428047008c1128209012e23f40ee81db09e223345148bd50d8e09ac47889cb11fe129c614831311ea23f43f788f70bba22cc334820112ea0f441304023844a082404b88fd1ace30a447a81dd03b6008c22c81d703ba233447f809711fa1fbc2e9828f09e228a43ad81db10f62f543638111063e1eec11d837f082a2b3c3e287c90ca214bc1d7411183ae077446681cf17aa1b1c18f84a702c60444189822d13f5008e46688ff012e23f43f785d3051e0a1472a81d703ba233447f809711fa073c5ea86c7063e033c011831313f60814116422f8ca2105a116c07302290896535820991fe1b1c69a41c5868e0d6a0b6c8cd14dd05a63ec866b03c610dc24886d10d9e132c19e82f3093903be478809302f900ce019816d145900ee077803b02a10486296858481f7214c57340a991e60f6c05488f2812f025c1af8361139623c2054c16915a21f3c0198930812f025c1968380812f0e0436988cd053a0bc447a81d70eb21d6c466820911fe0e0436981db039e13c40e484210f8a1e6447880971aea029c07d84670eb21d6c3298257006219844fa878d038a048405441c5845e1484177879310e619dc0cb850b090e216c11640fb91e60f340a584290a5e1d643ad89f50f1a071204bc2bf08421f2c3cc88f1010a025c65881dd11f61d643ad88cd041223fc1c086d303b613c44838303085227d43c684a7139603ec60187911846089442983cd11e6194c114852105de2d2c224825110422d5a112c7590eb61314112844b0ca608a42908b4b08e508b6160822c88e711245ab444b8896115e25c829a8897127c073853f0cd615ac24885a903bd10a6090848d0f261b9c0c8442189e2233446e4097919a0e0436984f1012d082647a830f03ba076c5f041ad835a0822202c40d0576107c202438183ba33741c042e5834223d2117c2e511e9032e11780ca882f1984005433584be0cd2121c34b04850fde33584ef086d0fc65908b1f16e22dcc72586251431049e1df812707690fae24f8acd005e36021e8c7590eb608ea139c27314590c46296831082c723dc088816287830d4c47f42658da6099414e42b580de0ad20a4c8f30e5a1c144298148866728f419989e4870b1fbc1cd40db90c6036a0c6c7390b76063219dc8f7084619a45e5429591f60cdc14a432b95760e6a193c78d06a508d62698acc821f23f411a810e8643159c5c2431f81360c6e02e88f0862323cc114857a85e7124443287ea8167249417d88f700e619a4059429390c20a4a156c8cd053a0bf444142938fc6036a13ec883044104de16a8136803b0a4c00e88f284ef0fdc19d844a84eb28c452188f70a8219a4507426f8e8a10a20c8c49d091606420d3c1a7163e022409d8940835706ac47a41c5824209f20dec1bd0389099e090831a843b1d1415641f987e223d20f9c5e308ad055612f8154830b19c420b412f884223f2052c56b014901a6031806881a307e4068404584de011208bc037145d027e478866b09de09b43ee8491022e233436987dd09de0c4447d827704ea027c64d832b11e2017447a812f061d045e4e48d3b022e1b4c04f8321063e0c9c196818503e20e020c2c8f5034223cc46687dd09de0c4447d8491178e077c73e870d09721ad43bd815b8f9e2492054c8f50a423784054409f91fe23340ad87fd05e2027c3ad8306813f13bc466815b0ffa0bc40b2865d0fde23f43ff836304ee09d418f832711ea079c47888f3079a027c0ad88cd0ffa1ffc0f9409f91f632c41c98bc5013e00842b783c0813f23c407f810104ce027a010c181004205420adc4ef02b60bc43ac876d11f61b4c58b88fd0d5e06144668277064e059410e80a311e60f34478838508e637bc55e415b919a056c3ad830705e1056e27788cd07d6030c0b2815b131a1e7447a83270642233411082f30ca21954466826d0da61f743e180c70f8a1c741e8415b919a0fac061815a85e71ad435982f287d72334090856d078223d21e8c67707a10e1658b876d030a23f447d8a2705e20874239438191ea0c3e0d088f285e70bcc18780730cd610da0a4c14911e5063642e818c85c722a41714137826e0faa08ac48b09d60452142c5d311322232010c049050900161c281010702247c010800488e723ec19b806105c511c632389910c8501b6030806c88df1f941a68a2888db039447f444591ee303c2e2844487d72c344798af90b620faa22bc56508ad02962f180a48433174c10c446988d223d2235c3030496343a234c435086623442e986c7053a1d6422f44678ce21e72139cad104e5119647e83cd1bdd118e35a86ad12b51186297852d02a1117e3ee8d49060d10663e987ba8687174c24e8abb0a4a106219fc6510cbe1922183c23b02b509f629f841883ab1b1c18840d1868609f205bc8f100c60cfc06e80b680d30c1c03480d10101071616a81ef162a0ff45a881c503aa)))) (q (q (q (ReplayFast.packedGroup 6 0x72c49f842d086210fc09588ff02fa071c0cf846f14521f543ef822103a6129c47888f50ba60e141c989450042003c21f88f50ba613bc0da4021912a23cc5f883cd01fe043401b810502a2008405c850b0f7201ac031804f017a00fc06e8909083606bc1d0895b04aa22cc35a87fd121a064442e84c9181e37aa110c36103a5067e47a81d30ba61d643ad84ef094e220c0da819e83a716d4478419f894e26e447983cd01fe052c11d819f050d071e17a800f086a05f405284ef03b224fc21f812b049608f418188f5038e068447981d30eb61d6411d88f100ba16d45f88a2705a600dc082828683a7174c56d88ff072611bc1c28925057a126c5138464838f003c2e984ef087e0f340da88f2814b23d4007843f014a0bd40adc4ef1dbd029647f800f087e23c425188830eb21d6c2e984ef03420e5405288f302b614bc1e68998801f04ac47f88f5001e0c640c381890316071c0e9809b035a233447d8d8b0946358427781a111e60f34267835312c62f8c110875b0eb2220c1ca80a502b610f44784221834213bc466812b044211bc47888f31a0e00a465f82910512353c1ba837b12b61f3c0358262801f13bc13e836305ca0bd400788fb0e8a233447a81b50ba2173c62f42e597c623ca13ec8f5001e23ec22781a111e604c435c400f89de0c6c47a85d305da2b6c09588ff1a8a003c04d849b1ac20b9447983cd099e0d4c73d8cdd12c60f8413e81f111e109f60f581fd04fa029417d88f084fb23cc25185d3119a04ac441827d11e211bc65f80d11a0e04041ba837b09c20a44144825905dd0bee2978cbe801f23d40d0800f15b6351475588f285eb0bcc3f888f085e723ec13742ef85ea127a176c18b03710b9e2b5835683df2af466e41e183de0ff40f0894301dd09ae5a288f506f209ac50d8b5d07b90b7e1fe8ac10345006e1a6801b0496008a16ac7d50f8a1f0a160c67701ca223215fc56d06290a3e4798851051d0a662b683ba851f11ec0d940f58866029a03fc4ef01e901ee27785dd0c850026464807f090601ec00480e50229068e0d183fd03c2250c1d1408d811a1cf20b8c245162a07840b88afb0745058e14c816280b30164478426b96fa0f120d3c1a716a901560d38054811302245a9426781122d52130c08900a9007600e8aa284bf00745524253803a2d420f7c2d505d906f616a81ee8347068c1764125824a0faa0c8c317032106ae0de81aa814f0adc053417b914605ea036c2bd00d9033633780cc8487272412140f38d8e1f1c27180f284a313844a841b391e6194c18841639296058c0d94245834607ba0c1c5c5030615942908266845b194c2e284ef011d08262b58208844b15ac0ae42098cd60bca0e6c1cd041102f647883450179087e461890b10b61c5210ec55f0ade2f8447942098872116a0a4cc49029108164328244814f0cdc05341db918626f438a41d791fa0b7c292881b101d073e1b1821d11fd0726325897b0c99057e1c7815f132506fe47b85c50cd21da20dcc4691b2506c627484c9086d06b622789b5088105ce454840d0f1a3952061c0c3060d05c658685b101b5058e5b5840682b7194c18588f2828722e41fc8884826f04dc552412b8fba0002019c03311e5049e3e7824b05f504663ac8394822b1fbc10c4111892221942b58ddd047503f617e849110ca0c1c6ee40f190ca1e2a077c2d514a103b60b885a881c306fc1e240db962a0ff206cc92f024d029e04f8bba811f199c129408b89221f8c435870c80f31b1c212405989c21f3c0fb80e106b1012633580f08017211c424890a8003016417882e5012e23f447888ff0fde0214466800b03ba076c27881b1145201bc63c875b01b613c4466807914521d6c005806f182206c406c81ef011201540b98b55129633fc04b88fd01de23c447f87ef19c20214045808f14ee07740ed81d7039e072439e800109e2233404b88fd11fe056c08c40018092090400081ad139604ac40c84a7102226e43a986f50321012669384f1119a28a43a288fb061231743ad8c7900de2bec47988fd0fde270c5438c8f0d6a31b46678c290f1e22e44598823103223dc5ae8e4302de0c041a4852f0092214c1e983c7074e03f45f281b7014e0c0c06f801d0221029e4a8807311ea04541a1404991f600ec024814b0f9e029c17440db88b203b44668a2900de23fc06d866b02c60466052852511e903b6076824113d2272c25389b90ea61bbc0c840ed91fa30a44084079836223cc47888ff0116023c466809711fa07740ed84f10392050c6b888ad006a0f5412f833901da1cf40508761139623ec08c80011b1201e415341b1919a13c40d8856d0ad6220c51441b191e2021433584f1086e34ec17f88ff10ca124400586af012e23f43f788cd1452237436384750eb630dc17383c2835b023c045812b0e7a22320cecc7905760e5a0adc7cb0f7a24143ad87528257025c6bc4023856e056a005c8ff001623c4049802306c6025c0eb81cf10ca23f446680db0cd613c46b381ad1ace2334514875b0476036c33588b311ee04ac40d8163033a23d2095c82b025614fc4dc41ad930a209c29f816394521d6c3a988830f92122c5e74143868223ec3e587450f7903f647e8a290d3a21cc408403b807600e40d84023810a23c2005c00b11fe2194248870c801723fc01181db03ba270442981430d8e) (ReplayFast.packedGroup 6 0x37941e6821103e2049409d84c5030e00645a284d3047a0c0c5e282610112114467082e908220e4c4a58d750eb601dc4798211079a0f2409f8049013e0d3c1a380cb02d6103c64d4077991e07840478cff16d6111c03b8a49182101de668834914b6389c49683b100ed02a647f80a911fa0014023800f052610ec23487dd119a174c32d86c7145200c46fa875911061e3412b852103e61e5c33088c30b3230d2054c1bd04c223c4002804708d2174c0d688fb00ba0c2462e88fd001e10ec6478d27085a10c40ec81cb0fba23346128cd1027e31b44798afb003237941e6812303c21f3c3638a111e062a440b38267120e37d46588d1103762d144a58d7504e2253c2088b6b09a63384047844703ea33fc53d892d14fe2a2403b8e27182222b401a876702d60ac4140408f83c22d145a788a9079a001409f8b6516ba19a450f8bfb02e618cc0bf848d10ca150c076404789de2334023865311ee174c047407799a223f450889d50169011e47f88fd000a04fc47888f303e200646f28047119a13bc13788fb11ee174c33481bf199a01dc2e988f71166011c11f800511fa04fc47888f3079a09bc0828dd711ee001446680a918f20a72054c13f1bca23ec47981f100321f3c146828b0a8602ca03bc6c70fba37d47818789152234443c9848d02e5011e137800511e223ec47e813f1bca23cc0f88019052a018419b8ce508221f3c15b8cb1195a10ec06883cd1db20f8c0f78bf101fe02ac0a88047038a05aa032cbf708a9012615b809f1a19001627780050ca6174c024404584760572002c8ff0ba62334277821300ee22643f7817b04de23ec03282930fba1b1c002807711fe2aac46688f30ba61b1c022845e800b059c0468491000a1e4c12d88dc811b1b1c3ee829302f61fbc44c88cd0ba60e140a2879711861e4c24688830a4a05bc41988171032076a002c899000a23c42348491014e1e4c38d87190e3a230c4e882331dae039413b84da808b22642e988ff0fde233413788fb07fe02a44788337008a11a4046406580ee174c47f88cd11e209bc002806501530e1403fc75b00fd01de47888ff11fa09bc2e988cd000a1b1c03b80a90eb603f2054c8f111fe23f413785d3119a001436384ef0fba01dc14980650426251416a8895112619dc461885b186d01de3ee84ef119a01dc14e8d4900ff1d64183407791f623cc0948de5066e0adc00d8cb1195a19ac0fd406591f623cc1e684ef119a04a4234835d0576103406086c71af63c0c06b8ad90cba24740fb818f077a0a74154887700ca040a019c8d108d20a12002c8f7000a194c05e40058066001403b88fb057623fc0c18033047213bc479812911e20f5447b88cd059202dc13983e307e618da002c8ff119a001203bc8ff11ee01dc01988ff09de233400287450fba04d203bc40b11f900ce13788f711e6174c47f8183116623c427788cd00fe08fc19f82c90caa00cc46684ef11f623cc09485d311e20f347018019077a258c3e7836306ba1b4c7298c231a22247c3e5833704820dec3dd8ef90292052c3ef82c100ee3a62019c8fd022a091a002c8f7050a23f41e586691166174c4788199182a055c111807f11f623cc32e800518f2394c1328363047e0b6a002c8f71166305447d80a911e600d46b883cb00660d0417c8eeb000a22344a284d305421ffc44189750da209563ee8166830723dc46888ff0ba619a4234807f030631e44a282548307174c47f88f7116608fc468846900fe19a40c183631caa09562f58d328307174c47b88ff116623442348c1500fe19a40cc898b11e60a1447e88f10446197400c8de509de1ddc3698183048f1d6c3ac8412847f24bc1f2833a830723ec5718d131a21055e0c18653050a23f445985d3182a0acc47d8883068208fc12a894515c631ec601836302ae13cc6ba83670a5e0af4123410b859a1d2408542d38dbe1b9440640d791e604a400c80d684732584479417b918a05ea05bc7dd11e223ec1a088f302520f5415d803509de171416480331ae209cc6a78a2d0a5e22a41b280b70472127c6ba84d30d8e17d45fd89e318ad0b262e2866903f50afe47e88510aca159c68542bd8bfa065a148cb6504a6374c1f4427391f623cc01a8272845f174c11742898b32122c1a142859166051213ecccf18da0c241d540eb81d6074a131c6310c5e1f0a0bdc7c902f5090e1208d54824304ac10840018002084206ec65310a20482046c26d01ba02344b94227844e05ec48c41a9895a06a2048c337012209b44b9422191fa128444c8da4842b070c72d41e9962a0b7a009c5d3035a23ec466801311fa0e1462041d3910622641c841c78ba6233429840dd84da03720dac3e90749063e219835d031e067a0d7c74d0899063e4ab818f0809067e1ae8cd6816b2a4c74a80b482e314ac0b741458fde0a1209ac38d0d8e1eda035c6c500d502d663a82c90429028e0a2856f0146233405a40a3826a23cc051416d86c60f02086c4ef077503761f283be81af23cc47d83cd1c06215a05ec8cd00fd029612f83dd000e0dba035c69703d1013e248824301ad00fe5868170804313bc0b6400f91fe003c21f8435002623ec3a2844d11e9004e1788021001e0eb405282f503b224fc21f812b11ea0f940e98013125e13bc0da88f3021a142c15f82d31dbd008605282f509de003c21a81d903a2)) (q (ReplayFast.packedGroup 6 0x2ae0668250815331b418483ce814f027c47b40a1950e068c148409d8876029a000c543000210741a1409b8bbe0042019c1a70065023604681a6813306d4135409791ee1724071408f8356073460d809c811b00fc12281e880330064509408987d2284a040c89b05c501de08b88f0803f058400f407191a2050a018c8cd0061012e33381b10095019e44289b3111501961f8838e80c7174c47b86671999017e27e84f680ab218c0c2404191fa0f5c51b818100820e6424f4007800e0072025c209040900c63ac811a80433be46074005800a23f400080210ba600c2010c1a111e6001447e8001009604a41e683e5020a282c010404b8d8e23fc0f18000808f320c186403b80aa29b2019c055129500c61ae816c803f0474147401b803e006a00ec01d0033078412940138e3e011a002c8ff038e000617981a1006223cc2e988ff00020d8c002813f119a06b447881f10096017400c88fd11320514009834107aa22b401a8d7119962b4429780a101321d9c08383710546362442a806302de0a9c08f8819102e1b1c4b7401391fe233401880050002174c0d688f10096006447e83850eb21d6c2778033000a000446688ff0ba600c40d688f10096006447e8c11050a2d741b1889907fe34ac02e820318ba349c57d813b04c223cc09f83e502561fc46478cff00be0014478804b006223fc00988cd0002174c0d6801911fa0e143ac875b06c622641ff8d2b050a080c47981f1027e07641d4803b024a092c181846b05ee0a2422e405f84222f945a281870112329404d894b02120f7c1dc8e7f1c5a355c18083d3042e2a1c0db8ec1034632445a7834916ca111c52d892d04fa0e7c1c38a7704bd006602e88f303e213bc09f895f1bca00645138cbf0fba3c0c1bb8a911a21012e00288f311e207c447f85d3006206b4466800106c604fc47b8e55050a22cc45488fd1ca635ec4af8de5003232b43e78d1100c6247c1bd8999197e02bc51380670102185c09c403180020d7447e840306d20dac20083f308d223cc002813f11e2272c10881f111ee073c01883d504e500c62e9800500020da41b589cb080611a410888ff11ee19a4666835d11fa22641c8875b037e22cc09f81f103d6124420083f309de0d8c0bd804b194a017c163806104ea0b2c0188073019a074c4dc87df0faa11e422282c510963572025c7dd0d8e1e4c38c87890f0e369c0df404791fa2b7c0b88788806323f456f8ae702de03ec4cd8461046a0882000c1a1000223fa00bc10b05b9000600288f30062005c3ee8047000200c40028189030e207a023c03111e6005c0aa87dd000a04fc1ea84c5119a174c36384ef008e23dc142840b0cd222cc24888fb199a06743c9870b0d521e1c02588f0802f23342e988f309de005c0238071070a1d6c3ac803300ca0014018813f00ee06240c38dd480e301940188005031601c2000c00111e101de0328005006201c609088f080cb174c01886c7000a005c09f88f7037e22cc11f83bd00e200c42e988f7116608fc002813f008e005c27783bd078e0ed4363806511ee124445980a9008e233447b8285000a06540c980310c090196466840b11f606741428491037e085444c83910cd21fbc095845904023b4c47881f104163bf43f881eb041a07fc27080650f3213fc6a6878700e6093c4a8870107de090a032c8fb041a07fc27087bb04f61f941208d5507de1024687872900ca345c14180e9019901c642982551da5012e0f8820b07ea09ca018c8ff000a011c21a88990ba610fc00b8145070a1fbc3ad8759006214b442882bf03ae0a9424e89b9064211ec2c480dc8063001421a85d3008e10fc1c287590eb6005c2778033006223ca019c08d0ca20e52018c005086a011c277843b087e0e143ac875b0ba60e540678651006226e477c4031800a10d4023803311ee174c0d688fb11e2017421f838518f2051445787ef02f622640ee80170582089c097816f048214bc4f48ae11949005e17988cd11fe011c002809705da0e140a2875b0eb200c41148005012e003c023852d0d8e1fbc44c85d302f621440258229008e14b43298005012e22bc00b88990ba6003c09f83cd09de13144ee849113a20c84055871080970a3c0d98dd909222084411881b0e221b844094031800a025c17685d3002e1b1c0238145115e22ac44c87ef07fe33d400788f1027e23cc6f283cd09de07c4262801902f61f3c2488c9d00e601c416b87dd0cc2023a00bc8ff000a025c176843f008e0e1444c85d319ea10b421881d9039623c400b800508760bb421f83850eb61d64114852d001e1b1c0bd8145115e22ac2e984ef04ae1f743308ef9006202ac10f401798f2017409f88f31bca00641e684ef02461f3c03b849f047a38041c1838b082232fc0a8849b02d6092400b804b04b102ae4118dd8812f23fc0598047113223dc1c88d7d0eb602ac0028097016604fc1e684c511ee1714459833a8167011c44c88f707221d6c3ac80ab008e226447b87ef000a395404b813f0d7102ae479828f01d502a647b85c50fba19a40b389750e321e4a04bc00511ee011c21a843f050a23fa047c8c31869011e277804711fd01de3ee81d511f63c0c5488cb0808f068447888cd11fa0014023800f0fba075447d8f03152232c41768d2700ba0c2462e80a90d8e059c61285d3012e04fc63688f315f6) (ReplayFast.packedGroup 6 0x27461488f5010e0d4402483370002006405180291a0e032405d401991f622a447e88f1066e021c0698ce50202043c466803300c22f0451381a1003100ce47e88a911e223ec19b808701a63394080842b085e0adc65883cd010234c414b8a2f017e090418280d502ea010447f83b3144e0eb462184a50ede079c48b89b90e421e8c1b94009826623fa001c8f1000623d2000c26d00661b4c47888cd013e23dc33385dd0026181c4f288f50a7a004c000800313c60794441888b0bd60df432580090f5a1634387403384da001401988ff0fba1b4c1048eb5040a029a019c4c9014d001600288f48063233403f402f91ea00b600088f0804f218c3d4401991e623f41e68101188603dc05c401783ca004c00b88f311fa04041b183cd11fe02e43fe87ff01ee0b3c2b78c42802f2aec3ad8066802b2a3c1b68026802722cc47f400795f6001c47940098b1616540e44003919a000400188f70012004c47e835d0cce11a410e807a8027000400188f711fe17140f280cf0fde22cc44182188013000400188ff10ca23dc3338013012e108a001c5d304de0004001800906ba19ac234821d03310026670800111fa23fc067801711f60aec0bd802f0cd613bc12e88f300062a1c23488cd0332226472f87ef053209341098a77110604540048391002a00641b4836b012228a43ea80e51232212c0c6812f1b723b5c34b81ed0185006662e88fb061231b40008b87000a2c34046803f15f60e8c00c8407006607d453c8c4516ba23f44e182bb083e3bc466788f3066a08045a28c111d8200741cf82d108a60db46388a8f152a39042ef85b3004a288c6798cab0152011c6478aaf003605dc0d4401791fa233429888fe800709bc001400b89de0a6417e80f28007000c47d800b063206e2005c00311f6000436384ef0cd6097447988cd053209340c782ac800709bc2e988fd005e001424883f70fba1b1c277866b00060d8c47f803b1d6a21943c982310696110c11d82d300a60b641318146800723ec000802f0cd613bc12e88f3084e23f401888cd0cd613bc12e88f311fa05ec1fb8073033612443ee86c708e2084c0018017083e12443ee8433013e036411b8e7d0e1a0f1c25c86b51c1a256c17b8051064a0162001c29d11ba00b4029830700de000c04580c705a6002c3c4403182f619ac277819b1a760fdc3ee86c70056132c3bc877d0ef6022c06385d311321c6c4e88789006214ac4ee865100b6002c450403180d60c1a017c26f119a00bc2b5856d110623ec07a815a805f000433585d3033100b636387c50831009e54981411c82026c012ca5f11a21dca00ac001000a2c3457d8a87074600fc4798b87002900862b682e0802b2d7400a401382220432000c021002623fc002813d004a04c40008667004e2194248861101e218fc2a1859f022612e472f83cd005a18cc07381971aea0a52013c013004d00b610d81c309220d2c089863303f1009600988f3000a0092015c6c710be1c744c740138026008617987f10001004e47b8021061e000421d81310026027c0cf401391fe008447b830f1b4e062c0f880010876024c09881eb0cde23f43f788990922219427787dd1392004c3638c36804300843a2889b0ba623347684021800200ac17985d311ee000421d8093000a0cdc0108049056e02743f2834f068e19ac24888ff10ca082438686b50d5e1aa418b804f177a157c320856d047602b40d78053128a0e1445488fd005a339422b4021800223dc002809d004223fa000c26f000200bc09588fb068206844798056805f001447f88cd006100862778168803f35d403b400f8ff22002003c379000e003c1bc401d96ba008447b8b0d00ca057a007c099005e0072000c00111f61d143e388cd04fd00060be88cd000a000447f801f11fa003c018c8650d8e13bc248820911ba37d44c788030dce064200fc8ff119a001401c87ef019e0e6c441801f03e204c43f7839b019e220c2b686cd0eb6051445785d300620ae40bd8899010619ac24581911df208bc2d3803701ca24642df8931073a054a01cc8ff00020bb401c8da71cbe00ec47f8005019e000401c81a109de0bb472f8427026207c421a87ef0316107c44c805d119a04ac0f5820703fa02c433582bb09461b342b6828709161cf42d3803704022ad40a6850d015500ee432829a807323fc479800105da2264428852d19261a5c4668094802b00540704019811200641fd8bd9149d00be6fc836e805b23cc01781f102623a9c0bc89308003000447f4021961a0e8c09b8df9014900560508bd904d1000647b85cb002a00145868a1b16b600ec1848c6d119a30446478543116600040d2815919a23174016866700c608b409c83330e662bec30b813b00d20dbc06d81a7168e0d2402588cd002a00b40008355008623dc0d288fd15b6172c45981390c2e01a4155822d09de02141e6813103e2262402f8021152207640e8806d045600f4605803900fa049c4dd404b984a03bc53d8269188a111c544872308a636b414f8d9b18e23a446598387168a0f72016c8f7119a00141c483e7009500860d288fd1166172c267802d07b217ac08c4001886a23dc45985cb002a04c446681c104f2262435c84cf11fa2264448875909de015400082e702f621744dc802080971b1c432804b0fba12443c482b50e2d005647f80050029))) (q (q (ReplayFast.packedGroup 4 0x16f474a8453151e2a4c0a080250022177c720836d05a23a44608808f006a013454d400b808a26e43c68e590d220b545ae801d01be21042de808f1d2a3a442298014800300041b18003119a13bc014802b0d8e01e416a87c911ea00bc2e9821308da371a000c005001e19ac277819b0fba077c01084911a76000c4668029001201cc00088f111ea00bc2e983bb00161c3403c829b03f623ec35a87cb0972044c221801711ea174c19582d91911005e47e83cd046e0cbc1918bc7002e0114231807500e1005e26584c9004623da009c5e30449003e47a800f0876004c46685d30015003e1a88001001e23c4043802906621f2c03c400f91ea000c00988cd065200a41758001001e23f41e68363025a0eda007c003002623d4466802905d60d8c47887c7113600bc194831d010e000435080f9001e0ae415b812d06fa1f341db865d003e0312009c8f1000223ec19b801308660b0c5dd401391f60adc01480190bba2334009806711fa222c45483d90cce23c447d833700022eec5e28831087600c424f88f5029e005a018c8f1010e02f432e80d28033233401488f711ea174c00c8ed080530bc4017803080130fdc001802f11ea174c00488cd1da2174c01840098012006444d88f4803323c446688fb013a0bc400c865d09de059200cc8f111f6) (ReplayFast.packedGroup 2 0x93447f8ce1089a0e1447e8cd1079a001c2658326800f2e1c01f8b0d011a2dac203816315f60e8c53b837d128a17ac5b9800714f20704013821311261a9447d833718ba0a64636801b056e0c246588c4502ee002c0bb803f161a02345b5840702c62bec1d1800714f231b41848c451a5213241578b5d003a)) (q (ReplayFast.packedGroup 1 0xb446685d3041d000e47984ef119a079c01640018002000c4668005001e19ac2778a870052002447888f5168a00bc2e9829903420df432a801303f6) (ReplayFast.packedGroup 0 0x191ea00b400286c70ba6000c00082ac800b))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 6, ReplayFast.get4 done.1 0] = [0x804000800a000040080009000000000000840008000000010000000000000, 0x804000800a000080080009000000000000840008000000010000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x804000800a000040080009000000000000840008000000010000000000000, 0x804000800a000080080009000000000000840008000000010000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 6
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000040080009000000000000840008000000010000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x804000800a000040080009000000000000840008000000010000000000000 (by simp)
  refine peel_all [52, 87, 102, 107, 156, 159, 175, 186, 205, 207, 219, 234, 243] 0x804000800a000040080009000000000000840008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000080080009000000000000840008000000010000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x804000800a000080080009000000000000840008000000010000000000000 (by simp)
  refine peel_all [52, 87, 102, 107, 156, 159, 175, 187, 205, 207, 219, 234, 243] 0x804000800a000080080009000000000000840008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
