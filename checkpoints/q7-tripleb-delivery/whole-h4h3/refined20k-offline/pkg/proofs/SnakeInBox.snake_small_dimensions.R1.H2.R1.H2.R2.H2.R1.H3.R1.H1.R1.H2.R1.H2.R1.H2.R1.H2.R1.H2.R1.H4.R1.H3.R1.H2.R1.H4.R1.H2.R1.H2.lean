import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23a472869)) (.fork (leaf 0xf61cc3583b) (leaf 0x145683286))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdedb624c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e440879)) (.fork (leaf 0x1be2844f81f) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x110e1a432)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023e478881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf8dea25a)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc2d7e23c)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d653278)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744888d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1298a2)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xb1d5c2b6)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11de34270)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x150870))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x105e04406)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xd1d9c244)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x139e6c280)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(prev h 0 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 39 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe3dc024e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1da3ac568ab)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1368bc)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xff5f73ec)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xc9d8c240)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13466127c)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14224447889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xf0dda256)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb9d6c236)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x125643484)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744a81d) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1338b6)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xd8daa248)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x13f677282)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2022043f87d) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe0dba372)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3545a895)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x5602c)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xfbdf03de)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x13165b27a)) (leaf 0x2023846e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11318d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xecdd2254)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xb5d64234)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x121e3c272)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10960b414)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13be704de)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 36 7 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5388)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c668cb)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1378be)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14620c11803)) (.fork (leaf 0x1722644a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x102dfe260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xcdd94242)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x13766727e)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1a22c448889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11d88a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12964b276)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xb215c2a853)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10e615266)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b124a)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14267d284)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de3b47586b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x146685286))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdfdb836e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3345688d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x111e1c436)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x160eba572))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xfadee25c)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12f65727a)) (leaf 0x1be36c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744680d) (leaf 0x1478de))) (.fork (.fork (leaf 0xae15429843) (leaf 0xeadce252)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x11a804)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11fe38270)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x132834)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x123816)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13ae6e4da)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 16 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19224444809) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x128820)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba354668c5)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x117e2826c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1308b0)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcbd9031e)) (leaf 0x1101b1)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13f84e)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16224446889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12c828)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xbcd722e2)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13b846)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xde19c27847)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10d613266)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x12589a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14167b284)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1f63ac718ab)) (.fork (leaf 0x12622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe2dbe24e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f636c5d89b)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x114e22442)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x6604c)) (.fork (leaf 0x16e27c4c897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc7d8830e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13365f27c)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3945a875)) (.fork (leaf 0x19e27c4888f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xeedd63aa)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb7d68236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13a844)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xde19c17827)) (.fork (leaf 0x17a2744d895) (leaf 0x153876))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10a60d418)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x124818)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13de74282)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a2444688b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe75c738c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c728e3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11be3026e)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x15222414809)) (.fork (leaf 0x1b22e44c889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x131832)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x122814)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x13866927e)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1a625449883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12d8aa)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xc0d7a2f2)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13c8c8)) (leaf 0x1141dd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4d897) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10fe18268)) (leaf 0x1b235469855))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdd5b324a)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1438d6)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 35 1 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3983b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdf5b736c)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be27c4d897) (leaf 0x2b7))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11161b434)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x5)) (.fork (leaf 0x16a2744c895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12e82c)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc357f2fc)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13d84a)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19a2b44888d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xb2d5e2ba)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11ee36270)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x106e06262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd259d338)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13a66d4d8)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 13 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13224444809) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe45c124e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11762726c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2402803004003004)) (.fork (leaf 0x16e27c4b817) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1005f93f0)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0xcad8e240)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x134e6227c)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf1ddc256)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xbbd702de)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x126645274)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xba15426845)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10ce12266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xd9dac248)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1428d4)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x2022043f861) (leaf 0x148689510))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x12789e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee35c5b897)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x114621440)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x5a034)) (.fork (leaf 0x117195) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xfcdf225c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc758723e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13e8cc)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2444788b) (leaf 0x148860))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeddd4254)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb6d66234)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x122e3e272)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x109e0c416)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xd5da4346)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1418d2)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13623c45883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe6dc638a)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63ac6d8cb)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11ae2e26e)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x12222408809)) (.fork (leaf 0x1722844c889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xced96242)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x137e6827e)) (leaf 0x10f1e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63cc758db)) (.fork (leaf 0x12e25449883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf5de4258)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbfd782ee)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12a64d276)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x134838)) (leaf 0x1141d3))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x142e7e284)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 15 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 38 6 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63b47586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144858))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe05b9370)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11361f26a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x4e01c)) (.fork (leaf 0x16a2744a815) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xfb5ef3dc)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13065927a)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12a824)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xb4d62234)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1398c2)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x108e0a264)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd45a1246)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe5dc4250)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3946a8c5)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x118e2a26c)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644b889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1025fd260)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x121892)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x108a0f) (leaf 0x136e6627e)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16228448889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf3de0258)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbdd742e6)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x128649276)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10de14266)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xdbdb024a)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x141e7c284)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x18622c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe35bf24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x115623444)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x72064)) (.fork (leaf 0x16e27c4b893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfedf63ea)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x120810)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x133e6027c)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e27c4780f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12b8a6)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb8d6a236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x124e42274)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2844e895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10ae0e41a)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xd7da8248)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13e675282)) (leaf 0x1d239c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2744688b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe7dc838e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb0d5a2b2)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x138840)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xba1340e80d)) (.fork (leaf 0x13e2744d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x140850)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2644a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf7de825a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11e80c)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12c651278)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4b81f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x10218428821) (leaf 0x110619430)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12681c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x144e82286)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x145683504))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdf5b724c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023f44087d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11161b268)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023c460881)) (.fork (leaf 0x16a25449815) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf95eb25a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc357f23c)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x12de54278)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2744888d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xb255d2b8)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11e635270)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xba1540e815)) (.fork (leaf 0x13e2744d81b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x106605262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13a66d280)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18628c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe3dc037e)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x116e2626c)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xffdf83ee)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xca58d240)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1346614c0)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16224447889) (leaf 0x149862))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf15db256)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba56d236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x125e44274)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x20230440841)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10c611266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xd95ab248)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x142854)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63bc758ab)) (.fork (leaf 0x2022043f879) (leaf 0x148689288))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12781e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e2dc4f897)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11462126a)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x5702e)) (.fork (leaf 0x114195) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc6d8623e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x10716d) (leaf 0x13e84c)) (leaf 0x2023846e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11718d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xed5d3254)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb6565234)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12263d272)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x109e0c264)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd5da4246)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x141852)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(pinD h 37 0 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe6dc6250)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c678cb)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11a62d26e)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644a889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xce595242)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1376674cc)) (leaf 0x3c43c8730e41c630851062))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe3ec758db)) (.fork (leaf 0x340580a012223846010) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf55e3258)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbf57723a)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x129e4c276)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10e615428)) (leaf 0x3a43c86b0d41a630849052))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xdc5b1360)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x14267d4f8)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 38 5 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 26 7 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1021f43a83d) (leaf 0x146685508))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe05b924c)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1358ba)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x87)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xfb5ef25c)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc4d82302)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12fe5827a)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xeb5cf252)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xb4561234)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x139842)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62744d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1328b4)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x123896)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13b66f280)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1288a0)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da394668c5)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x11862926c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644b889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x101dfc260)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x121812)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13666527e)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1a224446889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c8a8)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbd5732e4)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13b8c6)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x10d613424)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14167b4f4)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14622c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xe2dbe37a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17a2d4568a5)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11562326a)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc8589310)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13365f4bc)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3545a875)) (.fork (leaf 0x19e27c4788b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12b826)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb8569236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13a8c4)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ba2744d895) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10ae0e264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x124898)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13de744e6)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 40 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x114a27)) (.fork (leaf 0x15a2744688b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe7dc8250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63cc758e3)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11c63126e)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x122894)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1386694d0)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x110a1f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf75e725a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xc157b2f4)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12be50278)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4d88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x110619268)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdd5b3364)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x144681286)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63bc768eb)) (.fork (leaf 0xf61ac2d83b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdfdb824c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x2b9))) (.fork (.fork (leaf 0xce19431823) (leaf 0x111e1c268)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x85)) (.fork (leaf 0x1aa2744c895) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12e8ac)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xc3d802fe)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13d8ca)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14785e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb355f2bc)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11f637270)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62744d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x107607262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd2d9e33a)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13ae6e280)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15224444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe45c1380)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a2334648c5)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x11762744c)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x640a813024043084)) (.fork (leaf 0x13225c4a889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x130830)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xcb58f240)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x134e624c2)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14224446889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf25dd256)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbc5712e0)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x126e46274)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xda19426845)) (.fork (leaf 0x13a2544681d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10ce12422)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x12581a)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x140e7a284)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 7 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x2022043f841) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xe25bd24e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14227c4e89b)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x5b036)) (.fork (leaf 0x16e2644b893) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x12f8ae)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc758730c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x132e5e27c)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee5d53a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11b806)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12363f272)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x14227c1081f)) (.fork (leaf 0x1422744d895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10a60d264)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xd65a5348)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13d673282)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 37 3 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe75c7250)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63cc6d8d3)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11b62f26e)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1322240c809)) (.fork (leaf 0x1b22844c889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x103e003fe)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x137e684ce)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16625449883) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12d82a)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc05792f0)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13c848)) (leaf 0x3b83f0700dd1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x20238440861)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1348b8)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xdcdb2362)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x142e7e4fa)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe0dba24c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x63e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x113e2026a)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x4f01e)) (.fork (leaf 0x1aa2d44a815) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11f88e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x130e5a27a)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x10f18d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12a8a4)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb5563234)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12163b272)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10960b264)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13be70280)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 36 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da394668ad)) (.fork (leaf 0x1922a444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe65c5250)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de39c678c7)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13783e)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x12620c09803)) (.fork (leaf 0x1422644a889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1025fd3f8)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x136e664ca)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1a228448889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf45e1258)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11d80a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x128e4a276)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15687c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10de14426)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb035e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x141e7c4f6)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xe35bf37c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c5b8a7)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13683c)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x79072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xff5f725e)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x120890)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x133e604be)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb956b236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x125643274)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ba2844e895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x133836)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xd85a9248)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13ee76282)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023c4688b1)) (.fork (leaf 0x19a2b44688b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x129822)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xb155b2b4)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1388c0)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x105e04262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x1408d0)) (leaf 0x1d239462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023f478881)) (.fork (leaf 0x16a2744a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf85e925a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11e88c)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x12ce52278)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c440871)) (.fork (leaf 0x17e2844f81f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x110e1a268)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x12689c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x144e82502)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x952226c6c10d8622aa215c42b113110d6446819305ca17ec219c4ed122e13aa218c5f3112906060c0824c885f224444c85890d26070c20b44138826226a216c34d11d60d3a215c661085318643484427911a1da426484ec884b07f40fb824880e701cc247889a88470cb4199805b06b2094a1f8c20707e110862cb859d0821107e13485470ae615020ccc19911be064a0a9c153112510762f0859f0c0d106e2f785f51155106635a892f0d71105e36286bf04a904ee20081750276063a1e9c30307a51056278888c88231c9420842658ec21d64455426384c60994124441383da1c44208c72904a9102e27a888c87e308041244077912e0fc403b817c87fb03bc078825287f7216c42583ce87d70fd41e343e18dc61b9412643db878e08ee12f825d049107b644d870d03da1c4211cc2390476094a1ebccff1a1d0b7616e8b5687870b745aa43bb85ba2d4a1dbc2dd16a10ece16e8b4e850b0a1453a43b1850a29ca1d7c28514e10eb61428a6e87370a1453642a98552299a1c9c2a914c90e461548a62870b0aa4530437f8552297a156c2ad14950df61568a4886f70ab45234345855a29121a1c2ad14850d060058a3a867f0b344f1433d859a278219dc2cd13bd0ce616689dc866f0aac4e042bd857a26c219ac2bd135d0afe15f89a285ab0afc4d042a593260b541528984862f0b544c0431591161922041c88901050bf617a80e085f7099c24086eb08f50b96072888e85bb2d2c0008b4c85a729342aa8a4e829f053c44942c5937226ec157c48d112902062528081112d0ab651f826914810aa652d8a5d0243048444942a394ee29e4143c13711250a16534826f14d5036e5158a2913fa23544ff40d99426036450a400b801628945098a150506002c16582cd144a036c4e989e313ea002c16682ab144a036c5138a0b141a27f44ff89f113c20b744e8428393ce234c4f440db942a284c4e488c91395002e17280db059a279416589d7058a271c15e89b7050e0a1415182a9055a0a0c0058d0d1a16251a005c00b12a90a0e1418962855b0ab44b642a9855225ea151c2a313150a16142899a850f0abc4d440db859a0b2c15582bd057e27e44fd89e713d2278c4e989d51392272c4e189b11346036c1528287130626144bf897301aa25c206dc993131a263c06d82d285cb0b3416582ab141e28444fe89ff05b227d44f189d505bb27044dc88c513750b664ff89fd13ce23444f442d585aa25bc12d897085ab0a1c4b942d38a06223a166c9d904d6276a165c2ab058a2712155c2cb059a0aac1528287132a265c4c78983130a25fc4b980c712e10b3615f89a485970af44d942c5858a0afc15789a6858b0af44da42bf933a000c4cf42bd9356099c4d642af850a0aac4cc428585460a144c442a385520a8c4bc42a9855a0aa44b542ad855a0abc6858d0912890abe0058952855b0a0c4b042ab850a0a944c3428585460a144bb42a385520a8c4b442a985520aac6848d0712850aae005895085530a0c4af42a5850a0a1c4ba428585460a144b342a385460a946838d0512810a96005894e85470a0c4ae4287850a259414382a31a06340449e42a38016252a143c28312b10a1614282871a0a340c49f428780162532142c95b050722244ab400b910a2522004c009120a002a13dc0091206002a13cc0091202002a139c00911fe002a138c00911ee002a003c00911c6002a002c0051176001a137c0051172001a135c005116e001a001c005116a001a000c0011166000a134c0011162000a133c001115e000a12dc001115a000a12ac88b110e229a129c889110a2292126c8871116228a124c88511122282123c00b1106002211ec00b1102002211ac00b10fe0022119c00b10fa0022114c8690015084e41f800a84231e6400541fb8f2e002a0f9c795001507c63c7800a83df196c00341ed8cae001a0efc655000d0776328800683af193c00341d58c9a001a0e9c611000507463078002839f183400141cb8c16000a0e4c609000507162b68006838715ac00341c18ace001a0dfc565000d06f62b080068377157c00341ab8aba001a0d2c53f0005060629e800282ff12e4003416b896e001a0b4c4b5000d0596259800682c712c40034161895e001a0aec4ad000d056e254800682af129c003415588ee000a0a8c475000505162388006826311bc003412d88da001a095c46b000d04a62348006824f119c003412588ca001a091c463000d04462308006821f117c003410d886a000a06ac4330005031e2188002817b001c21780048127001c21680048123001c2158004811f001c2138004811b001c21280048117000c21180008113000c2108000810f000c20f800080f7000c20e800080e3000c20d800080df000c20c800080d7002420b800a80d3002420a800a80cf0024209800a80cb0024208800a80c7102c004406183e6001202fc1f1000901760e1800080b704a40024059824e001202bc1250009012e08880008087043c000403f821a0002019c08f000900c60468004805f0224002402d80ce0002015c05f000900a602e8004804f00ac000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801d000d005e002801b000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1ac435d845908ea095436588aa88eb1b2423a44879066208440f4483839a071a23cc5bf112911de2a985be86df325c1b78c9888eb1b3c12a4471904a207a235c4bf087610da121c2430d8e22621b1c30306ba0d2a0decc9706c632620d5c895037a06ac2dd415d911e05740b5850c88d316dc44a4467848a08fc1294453981a303c0e5874111350f361e6889e88a307a41a3444f8f4a1e9c126442f8b1a22421dcc88f0a1e056c1c7c51904a90dd6279888c864319d433d824c80ab0154449431f86b20d6c12940a18142028c12441bb86420c7c124415b911e143c0ad850a83671c3444d41598e7a1d0c12a415392321d5a0a8c38f1056226201dc3bd0772063a01cc1e106b200de1a888d9069500ae125847680531dec3c288aa804f16842ce88aa803321e400c40258cd20932011ccd119a611ac426889a803300940138037007600e444c8891004600a400c815301d221d444f8475111a113c41487690056000c12d889308ca05640d9842f0376114c24682b1112e0dd40a841558f5a1eac1264151849a05540a885d284c3098412c84c104a1056644688990ed205621f9caad157d09f630c871281d303a44474153804a009c01b815300720064014802b0076000c011825b07e609f44468899112220a422784530376225c449876908a211d42328603091a0dd4126849d02aa174a230c71511350dd644f83ef0856226c12580838606020a13ec88d1122113c44c8769105209f426084ef0cda145c3498691124e095213ec4511125056644c888d0cc6130434984ef0a2e105a0a9c89100722264414815282af0dd4454415387e600ac0138029004a008c01b803b0032224c01c845102a6055c0d9846482af223444881570be622520abc88d11321da44498897112206ec2298465034e119c0ab889910ba2184332869310de11320abc5d10b5e22520a9c023004e00ac44981570366056446c815282af00a40128023006e223401d80190072224c228889102ae17cc44a4157911a22643b4843311321e3413e876905de1184260815688cf146c2cb860688cb224c0ac88d902a5118e226869288c3226420b86650d25114e243889088a3223c0d780ea82af055c0b08510886333041398cc284fb1da413e442791ba06421f9c02b004e008c449811f03520562158c1a908690a6618483d084a3198c3ab41cb981a0ac460741a3992e32643fb87f904a9060612a861f0e290206260888e80ff01fc040888e82f72f845fa40df98aa09c462b40dd99ba037a00cc0dd113e101400c40e5911e06bc0724019804a00dc4468039113200643b4889101ba224c014802b0076009c011800304b60604217817b089e0a640d781b3111e02043c384c109de058444b8891113220a42338665113e109c0dd8179091a068c2e985cb02aa09340e5842b0eae226c1f9825106060f1a217c899112220a444687690cca1a4c35f85ed092209540b084c909dd109e44c84170cc61a4a14cc023004e00ac449815911b2054a145c313078d09b647983ce83a7174c44b41a391321a4c35f8169085d060644c889108ea109c0d7888e81bb008c013802b01ba224c0d9815911b2054a06ec025004600a400c81a30f0e224401c8899105200dc44680250046009c01d802b0052006444981a30102037423087690cca1a4c35386a30862124c13681d3082e0604252417b912606a40ac817b031d09f62608663126e1d5a136c88d02c2130427741d3913206ec23484170cc61aea06ec0250046009c01580290032224c0d180dd02b223640a941a39126223c0d780e48033224401c8899105200620d0c46519cd037e2328ce4803300640d088930056009c01180df0366118a0d0c405113d037e44984710f1a11e406f80810072226401b888d005600ec01380230906124c231849f0cca1a4c20b81bb030306a42284085898213ba041c3dd07a1018e0e98180803311c43c48037111a00e444c8769112200ec41484a9000600940118027007600ac01c8037111a114c238847911320a2c3b4801901be224444c88291126020433286930d7e127c12a84a5035206cc24981bb08a1006644f8891105209f414c889301be020400b800d04da129c12a8491089e12ac0d381a9036606ec04180850032068c0bc8191079a018c0d044ab912600ac013802302b223640a944a98cda1a420bcc89702f2125444a4491912217b424844a7890a2252228c451038210ba252c89302b223640a9449f890a225224ac5d70ba509b6311861f11360f74136449389b2137428844918aea06fe448858d037e162a234c4691131123644885730a86162a243c1c303821622241c4db09be14420ddc1bb112111d623a888c88f311c44488039006e00ec44c888d0ed2113c219447787ba0f2a23ac769089e10ca238c8c7111d11be49d881e88db325c1ae8c9888d733441f18cd288d31a7c354869288cf226434889310d1d1196670827919c510c601b803b00722264448888d0ed210c42194427884e2232230c461111d06ee0d581bb0b11118e449815911b2054a229c453111e00dc44682af112200e444c803b0ed2113c21944618a16245c28644338866223222fc4c509d9114e01580270046224c0d7889302a623640ac443582da063a213c769086a17b4213415982b2224a228c8970ba624942e5444f8be622520b4c1690382)) (q (ReplayFast.packedGroup 6 0x2f5c2aecbc1096f2eac25ac4ad172d0ebe5b383ae875b2d941d6439196c60e42259cb5f070912b61d984b3096a2d742568b6c896b12d45bd44b389662e2216ecb2d05b90d16595834486732ca419c4451964a0cd21d9c551076612dc5918451166512de25b8b408aa32c342a5caf90a932b8c2a0cacd09df2af425ccaab07372a641bfc2a315110d0e51782d4854712bc151839b06fe2944516834285470a8c53d44af942e10c64f58a00858b25fc16243d792fa0b1219fc3d7067e12bc67a433f867e33f21ebc3d7086212bc6794431867e33ea1efc431197e0f7c65b44318862331a254c4a9197a0f7c65a44a9886233121e1c3c30962314a1e1c0df18c10eee1dd84b118a10eee06f8c5e876f0edc2588c4c876f037c62d43af875e0edc2568b74876f12d45c143af89662e421d6c3ad075e12b45b943af896a2e021d6c4b3171d0e461c883ad095a2dc21d6c4b516fd0e462598b8c870b0e141c884ad16dd0e4625a8b7c870b12cc5c542dd85ba0e142288b3a870b12dc5a4434587860d142288b38868b12dc5a3433987760ce42288b36867312dc5a24335876e0cd42288b34866b12dc5a14317862e0ebc04f8a5507210c5e1518a7e85ab0b541d68385068a294a16ac2a314f90b1619c84a9058a0cd416a83170971112622480411119124661c8c37092230dc16d8c3889231d9444d42f98f1a0be4447446b8baa17642ed85d7091a18fc12a84590d6a11d424843db913e0fbc1ed433d981a303c229833c87a3000433986430c2508c61f782308533227c1ee82988057227c12583dd0056237c1e8426984b611aa0e3c001039a0c140e3411384d204bc08e811282f305b40bc42a1854e231c150440b911a13bc487840a8a7f064446d81948a7b22542e089110b7d0f2e44f83d111be0f2a04ac26b01290f3e1e7889e878f0f1c44f453987a2227a29bc5d1112d14ce2e688968a6316f444a452f8b762252296c5c1112914a62e788968a4f172c44b4515800e181a289c5931121144600086128a1f09cc420427984f221b2206c0050cbd09ee13d840c819f033c44644ed89da2232275c4eb11191436277888c897709ac25d450b8e26226a27cc70f113513d600081c689e71c4444d4473800611ca278c2710f3513a634c889889cf1a5c44c44e584d2044a17fc27105fd099e137857080db099c03640c981922232069c0d31119032e065888c819b033444640d181a2223201ac25b0069089e113889883eb00140fa43b584e60ed2271c2690a8108be1178898845708ac44c44e18b1e224226fc589112113762c8889089b7162c44844d38d22226223dc6951131112e2dc889481c7038c44740e181c2223a1e4c3c9113d103e133847a86f7142c44743658a26223a1afc50d111d0cee287888e8013002420742bf86be0d944544041808222642258890813f0dec04f8a33146a28ac51480db0676027c51980db145228ac51a851f111e285450c8a03057e279c05a89e88677223407b888f1426286450182bf0507279c26889e8813f134c19d8a1514260a0c19d8a1309b6134c04f82bf140a27ac19c84a9058a0cd416a84b9062e25f445f897e89b70cec50984d3111a27fc501809f057d0a0e4fe8a0305060afa04fc9e7013e27a2105c20b041e092226cc7870cc61ae2186c30d04910ffe00483ff081d039e073888e89af1ce439f88aa897312e44c8433b86762872011c02319ad13560118cd489a70cec50f42c5858a26f2254c4a9139905f644b807d037205f225fc89509120e8a25ec69311310e8e44a85d90b790e5e1d183971151127e57a85dd15ed123e44a85d70a9a170222ecc0d0e56303a228cb31035a2cba21bcb03160a2bd457b8ae911c22b821a0cbbd0d8e2efa19ec73b11550cde2e4889685b3223406588cd019108c60f48350845b226411888bd0459015602a845d111d0b3620b849f04a90b2e393872311550ab6245848f111a034c45e80ce836f15cc2bb824c835b06b40db88970c06223a155c17702ea0922154c3a708a10a1612d843681d722542e0891d0b79036644b85590bae173206bc6eb0dce093205dc88f05ca231c075400b897a12fc14282a9057a2964156833d066e002c15582cb059a28ec5148a3d13ce0b6406b89e913ce28ac51489b9137602ec26b888c81af27044ea80d913d2279c5158a291392272c06b84f9111d03664f189d113c227dc50580d914410cde19b89f10682036c503433d8682036c19e8a0b1446002c51e44bf85462a0a25eca8515290df61518a80857b0df425e833b14460af419e8a0c897b28e419d8a1d1426285451b8a2b11ae28a219dc2bd1412281c16c82bf854a27b215ec2a5066e27ca152c33b097a12fc15e82bf09720a9225fc2c5137d12f625489ce897312e4447898d08ba263a25cc98d00aa263a25bcb3d000e2cfa25acb77000a2de2259cb850d022e1a258c4b1111e312417c8c468963311c3c68c4887bf32c40a88cb28047008c66983df19a1008e011889e895f33bc13d8cf0867f33dc0048cf8867b0cdc4fb833f09520b2c4e94337867a12bc1628336895f12a44e842c5937222544dd82c500e62232256cb6b03d62da20bec17d112d12ae2a985b88953272403f89ca894f28a4515853b0a6a0952252c25504d6094a24fc61f0d31124e2ec85d7082d120e00081ff0905124636988aa891b) (q (ReplayFast.packedGroup 6 0x112a025c89f07de012a38ac80510060952171c2e3058d1c4e51580f714511c460268787111d1c3e0f482eb054d1a3e26684cf0499183644d868f1131156e12681550ab6107a1bdc891049a06dc2a3864c81ab0354063837a8887223428c84430c1a2434286470d8a361474455460d8c1a22321dcc48b03650116447825508b20ee200cc019008a00d2385c39d07011bf60a6814b069d186e25e81df09a5070622581c10a61148e44a85f30c350b6e291877505b62262291c773113504c6098812b09d51486291852111551bee0d7888e8d17226420b868a8c43226420b82550c4213a2273c4e709d10e0e1c188a88b7f32442df86310df311b464f46f58c2a14421efc3df08c91bce6458c9a82cf2a9c0b38aa88dcb04641ad842c8dbf2a5c25a46dd912a176424482a48db722542f785d50a791b6620f824c85ab2fb46008c16854b2254297891b0a61036e15280db05a91b4e29280cc8d0b1a1444a46d1973a2ec22cdcaa70b362aa215dcc0d0576303a367c62f06650d2e1a588e9069d041e44a8891033e041c2a681c309b91abe5658ad28c531b1431446ad835e064a2a1c1b70a851a1e475834c82ff226c20b82550d0e1aea0accc0d02b2303a0b1c17f02c613ca355c8950a9a17bc23c46a988c205940d946a783ce0d1a352c6190a210ea61d4889287d30fa41ab834a8d47083410482488d3b116435a46998a8e093234bc8950bae041a34acc8708da16ec6478c9f0c61076e5ac81db16b50b7e61b82df187107665ac81d916b518be1ab862e8d27189c3e64691833a066c45445438a86138a32ac5d50ca91a3e30f84e903de1182345c255059a187c273c90909cd1a1e30f81dd08c1042e44b85d702151a162a9889088ef22440cf847711291a0e039848b0195041e44a819f08f215344484101945628a4080810704a5197e0f380368caf195c447465d8362196e1d280088cb30954208863d0e41195e0d780e08cab176c4554653980a306a328cc1b185d192e0d78135031d137e448864b09bd193e20b82550c7a1aea326c4db02521372325c91b085d192663f8639991e327a31ac647106e1aea319ccb9075232ea318c56f0ada068426a831701ba0cfa317c355115118b62ec82548c5706c445444e195a62ba226fc4df09c2067c14381988c532264222882908f712f4494847a8c471204207461b8a9a112a30bc35507320d3a302c88d1132110c25e8605026224341ba4145888a12f40a2842e8c27226441186118c4e183e269812b09d1060644d8413082212240c0460d888614641ba460b911a1dbc2238609911a122c2f984ec8c0f066c0d3819887ef225c1fb811f02f90f8e42d83e311351816098812b0a19180e225816308f117e636a86d1115517c64468517090a10522e9c5d3112d042e2ac85368213042c08488a88bdb10f4142451582d605fc28a45e9887e0a12183c307060a0922117c7b1063a227a115c22b11ce08ba24ac8970ab212522f0c255082e18fc35d42cd859a22622efc89b091214c40bf84f28ba712642ec85d183a6247c29445cf8c320f42186c79f061917363f487eb04a90abe157888c861b18741e8430b86160c32041c1e709e9012e041889e8087012c02183c686370c6c18c82488b9702cc17782c68b9300f409c803485bf0b7c3b8889a8b8b190428845c38b861d9416d889a8b871dac44c41d983b218a444c45c1983630740e5856b98022f8c5f6456991361d7c0d9435186ae0fa41a8456798f232321dbcc69187a0eda2b2cc13184d158e2528c028ac32fa4601455f97d22ff22aecbc317b10cd619a8bac8aa32e645d644b397322eca228c4510965152e57d8b0e8a932bec58a4541959e2b92277cacf15d50dfe1bf8abe85470a8c55044b995162a8225bc2a3153512d65458a9a896312bc2b58c88895f12c4257856918d512c62588c7a895f12bc1db8567187d12be2578565185112be2568563182912b6252856117fd1296252855f17d512961d9855d17b50ece1c284b717890e1619a84b5175d0cd62528335070a0ecc5b044a5895a2e6a19ac4a5066a154459344a58862152c5884431883a152457e441d87361504573439b873613bc568439b86fe12e4560437f86fe0e6c557437f85460dfc54e42a386860a8c54643df8bde001c20e4245848a1b3436b823f09490df643d864a854b0a941be42d5854a286416a84af14610d0e15283430862286a011c3df004515c61ef85708adf15bc2b845bf992a32922decc95194516ee6498ca28b7331c464245b798e2320a2dacc33078516ce6058c208b5f302461045a99816307a2d3cc09183d16765f08bf68b2b2ee45e7459397762f3a2c8cbbb17a1163e1d78ba485bb2c6c16e458d963a0b722c5caf3160d16265788b0687632bcc5844393958e2b6a005c00b156d0df650c8342854b0df415289ee86fb27ac502433f99d20cfa18bcce919d9027e04f8aa28017027c0058aa4857b0c5c547409f8b120df41d88393013e0af452b4589862e2a4a2bac31715210cfe675833e8343337c0d04023999e008a2b8cccd0045135666584d487bf32bc1ef456f995a0f7a254ccab095115b665484a88ad731dc258c56918cd0f0e62283c28777310c1dd40df9882037c2588c4e81bf037c62e45698ace15a461d84b1189515a606f8c588acf30942b2cc110ac72fec2b0cbe70abf) (ReplayFast.packedGroup 6 0xe8c0e0404f80aa013c35b43398a560ce2228c52b08a10d1629583448b1b14ac2c642dd8a560b721c2c52b07090cd62958334876714ac1d9477780aa1ada16fc2df04a50c2e447809b01ee039a153c30b053f0e241c040b18162013401a405783d208c402b8346849f093c376889a80630a9c018829e8ecb11745fc46af960610dc24f86ae884f2254249853c87d7223c02980ba8327064c21383ea86db0aec0ac8003063d0b3644c8417059a1114182436b86d60db412945a3954e168c55446d7977a1b5c5df475396022b242a041c58c9a071426e45138a26242426e4735865a15562aa88948667001412a405b80b60cca396c12109c51cae17087348e2f224442b871685cb223c178804f006a02fc17245338bb614ca295cb210bbe2c7a04fc09f152e2a7a292cbd517a6093c376889a85f717cc22542d1898a0bea164c5250a560952163c2c705a20b24454471d9156176c428853086930aa41d381e911f20d22272c2ab0ee61392213c42703251a1e44d876509e507060e082548d0b186406b85108a5306b40d485288b73305c60c845d17f2157a2dbc24f0dd2226a134c07b04d1162e0b0877684d306dc134431d87de0c7415443b18b160ec457a8af715da2b844708ade8a1b10040dd83c687871dcc1ee83ca82c314340b084ec875f0f0c1d74391878616da19cc3390721027e04f8ab4875f1cac2dc43ad8e56320206fc0df182630b20ecc3ad03b20ebc5d34661875a2e8a2fbc3ad1741037e06f872c877730c41dd40b7816e1de2261c0b50986223a268c0b509a2223a2efc8910bee22522e7c0890ea517262ef88948ab7198438e419f833e1a1426d414d8296053434386fc89f31b9c2e74497840e172223ec08b0ab50da636684670dae0b7a0decc97193206f41b4447b89f2226a207c5ad08fa125c207430588f6226212bc30504ae079c241430d8dce0c322cfc59f155112e62ba84b88bff06b42ff8198866f0cdc44b467d8cfe19f412644cb9052186a0a9c1bb09e902a63ab81530326132c054888c8efb30bc1dd477b8266014602880348ef302e412447778c360952067c88d014e033a3bac27b0d9d03462ad824c8193034446780c88ee70c3c1888248820b2254082844a8e2f22542fb8553020a1c5a3b8c2f1058d156e04380710b56156a3b6c0ab015e0922074c88f01ce230407445b58b6a16da069c04101a51d2e5ca8b9c84871d2c12188a88ed7305c3b3c72d1856037a072c88f00a603921bac88d082a241c1ba475d85f2039a0e2c1c504a9007e00f801d145628a408080fb111a147c4474651980a19441dd4243977a090c5df4753889e1874288474b977e2ef41208749868222622b2cbbd11de2efa1dbc565076d1d1e376824b1135009633780248e8b227c1e488f5079d14d607b853511190f8e1f18894820b248c23440ff8c5e03fc082831e8bf7224422385fb09b51a5644b8adf093e2ba457f46339122111c319434d873a0d3447586948b7f22344ff85be8c9315b439586488e7f1e1c44743b98772226a378c8950be6123a377c8950bae0a921c3c6ef0de2093209ec13d001a081c01e836e857f03cc07a82bf07f90e0e1c38382886f2c1421b8adf15d1065e0cb88cf031d0dbe12480a100690da61b488a882af325c64c836f02ad179657a85e515ed15562aa889080db01e40364097812e0264124473585ae22a2399cc1b193e30bc64783bb0e631cac63f4695873a0d3a071c0e1119a038a157c54d04a901ce03982ae8a2f000c15b8252892304741a3427d91361d7c13e43eb835a14da017c2e5005e03820f7cba9178e2f241a08b950aa105be274860f03de0952065c49102de225a019c0cb006603321c7c89f02da0faa1b2c517071d0cee447833b12260d92318c0f301ea22a22dfc0db06861c4c50944b188b617a216fc26f04a90b1616285be85b70b1434a42d3858a18c20edc2db05be076c0ec82d3096116d616d85b4876f0b7c16d83b6895f0b4c16f82db03b607642578c8c81bf0b6c06f457585a615d2228c1d908a10e460ec839088630b4c0ed843116290eb60ec83ac8b1f07642c742bd85a60af2151c1db05a60a8a04fc2d3013d12960ed81d905a612945fe438585a607640ed8384866b076c16981d90669107616981db083912b60ed81d905a612b21d9c1db05a607641d98bd8896f076c16984b68e5f076c1698431161d0dfe16981db06fd0d0e16981db0685036e16981db01b50e6e16981db07362baa1c9c00b0725158e16981d903b6158a2b7c2c50add008e16280228ae30b142b844a9858a12a22b6c2c50ad916e616f85b88b6f0b7c2db43bb85b60eea1e1c2db186a0f0a396c2df18d91cae16f8c6e8e4b04bc09982488bcf10dc5648ad28bcb179c2f282548e3b190c35244f989f224a42794667977a09145df43b98ec60ee2115c899007a08aa039c073112907fe0ff82050491147e515851f14510b5644d8be503960b52319c5f309b5170e0ed82d3152e0dfa2d8c5c3059e1d5a22ac45508720a122cfcaa70b3e224219bc52712460cda266c6610cce0932248c5b111290f5e332881e80170b4c54284cd00150b7e631822f18c90b4e44882d311290b16319889283b72244162844907ad07660ec889b03b50b6e61c8c3705b6124416f889885b70b6c44644cd857a027a24ec4cd093a103a38bc19f0d0a)))) (q (q (ReplayFast.packedGroup 6 0x303c15c80068d5302340ac469595a61a520bec09b02f916ae24c81d28a8b16ec5f682d3180e1cca297c8950bae16ac2a2852e82df1aa40b784608777305c1dd42d585aa0eea04ec09d0ee11ebe3308bb48f5b30641dd406d847601b216cc221043a0b623c5c91503a505f6268817c8e7f13043e8417d8e7e1d5a0b8c89707ea05c40be47538c5a14f2277c4ef08610cfe0e184108343068419f47378d2a18e2164ca2b059228a21e4c8fd079117163d285c48daf036c25a4685976a19a65e586e28aa309642a8435f911e0b24316845906bd04265158109145115461f783c68a171fdc3db86d70aa217942df4173972605ca272cc07183512460f580368847217c13c417389660d043fb407782e601da1d1c0ef01e603c421142e58ebe1e2c106c9110a1501de44b81b900ed004e009800f09210296052820d05c907ee00a801309c9044e0ba8013022507ce39b81f30e7207ec1d1458d8cd2022c342413d8022003c09e41d98b1a076216ec2dd03b1163e2c6858e862f0b742c741a183420c5a2cec7ad0b391cd63d68bf28dc71eb45f8409f813e1ec21a2cb1906891b2e55987ae81f307b407c466f8e6a226a2e5c4030b9509863b4826087870f0c44f450d8a1a227a205c40b1119171637185c4887b10f4446426980de09a22e7c07b0b9d17b611787b2893b1bac24e43738cde17b216ac6cb05a90dc61b8837307f9178e16585e30fe609e2397c7c519311146397845086ef0ddc64b443190021d4a19cc431067118d63c0863490571314263824c904717f413243f387e613ba3c1c7830d1e208649a8756903b27fc1c240078f8e001c19e47b797921eda232c05508c914963988524884703d41818795084520064008afe862b07ac18a477f87f61dfa2d6ca2b145216b408041b387c60f740d9416987c60f740b4481790ce218c408471d8e3a2252408c89f04b21e32401c1930bbe14c2400c49f15c11ffe0cb819901460aaa03ec07d111d1fbe44f816d08061e323ddc3ad191d1c365de8bbf0dae1eea2b2c459067513b63f7870c824f049c27641ef8f6e15940f747fd97621fda3ecc7d9111d0ad66068c0f056a0ae44544103820603fa3fdcb1706890dae64b836b19311fe655887ae893b120424e47f7978e1eda2d6c26f059112762d6849c82fb046c0be437786ee3262133c5d704cd1fd61f98ad48f230fcc2a042df981a303c15d82de8abb1e442ae454b8a9611443f8c55108e6157216fc74305bd1fb65e387b717d91fae600876a8c732c4c19c41e383c613d21bcc5bb0e6218e4169437786ee0de412947e989521f9e2b38c9a8d972fbc60085b90d96305a074c07501d1125e0268099092d156e3d5855a81c7153429e407d80fa038a3f2c85510a222aa3f1c5510ab9172e12c82cf0b9507560ee81d508c117262d585ad0499148e31287cc8957038c44742b3912a215c255418595ea061457b412d825a13aa07cc8950be6148c2e48254812b01d407c82b301291f765de85f9177d102e2208519081518ee31d86f4837f22442238829037d1f5e3eb88948fb318c405d47d790ae1f562a981048fa719dc3e8c7870ead049e09384148f970aac1e345c58c3a17123e4c2bb04a60ade60682b7181d145e6068c0f0576145c0ac426b84d609520b1c1ed02c6095219ac3350ab909863c382608f8f303415a8c0e8223044427547c58fe21fd4455443d898e10f427647c38f5613e23e0c53b04a91c465f78c0081031c4402680810ead1ef630e83b88f771b3412a47b98dc21e043ab43e5913e0f541f285388d97072c5f144d58bb2175c32a86cb04a9037626a80dc8f3724d43b186e10a551e561ea83d91151170e1f18857065914ae26087830ead0b6e3cd83ad05b50b163cd82c4816b1e5405a85c28a4b1e6c16d42d38f360b4a0edc795016a149429581da895f14943ca80b50a5612ba2aec5250ab910c605a879508611676292859c82f714940bd42a3816a0a8a252c525016a1e5429584a4866b02d43ca8334883b02d43ca841c895b14943ca80b50a5612b225bc0b5096d1cbe05a87950e5d0dfe05a879506fd036e05a80da87e71e541f9439b8f2a02d41cd43938f2a0e4a005c79500162b1c56e45638a4a1e5405a852b0ac506863cd81a081bb1e6c06e47b78a4a2f723d8c79515891ebe3ca8ac28f5b14945ef43b388b61ac2075c0eb07650f9e44f83d507ce14e239ac131082209540ef850a82d307b40b4462d8bae18b21d9c5310a7a0f8c39a43858f2a149405a83850aba1e7c1d94007800e22a22a4c54906710a9e1f882a685e70bcc00447a9864e0d4a3d0c44504a91e7e2b28ba88f3733641fc8cda886f2bbc21b41858bba061444b479988761a620b4c44b02d214c23cbc89b0dc21d8c27947959572032c55d45e7912e2b8457685e68f1b227c3c683c68f271cc464746798ce619e412647918aa216fe2a584508893112444843878c7e1ada0c1caf503062bda1a1c24d070e1442141c0b5068616fa05ac9e713d20a0c05a888e8ea72b5457487528f1f17dc5da46718efa1922335c66b0ce209323c6c8fb07990d0e1a180db0a3e28523c5c89b0ebe11823c4c4a30e411e1649a881e89230c6c0f4849082270c6c08942df856e1cf416f45ed898e17b23bfc5550209119e5de8467177d1de619c8aff162511ce5de8369177d0e8e23982548383) (ReplayFast.packedGroup 6 0x2d42a04283816a2b52123c283097108d6141857481b7036c25c4233846a08cc1238899089a198c273408b81161792034c301084101960328068885319e433a442581161332203c4250d490ffe203889483ef10a444c41e383ee078a1e9c24b07a506d60da83fe80a307f4028437f81160dfa064c0c91119040e24d84ba810f021c081400f825e003a19cc4450d1a1a240c042dd86722c2c2288ad905ba1fec56485e68cf71fec16e43178672002c5648ad707621ca418b42698cf609a2102c03d026602c610280b08e5321dc58546c981b615d2134c45b04d1142e44b8adf093e142a286c23b0a1911460058ad90761107620e84508ca3223444a85f3091618243cc844a89ab135444c452597522ec40f7451398ea16a42da86510a49141628988908223043c08844518d921142257c5050a061ac20edc4af03b632722dcc5610b711c862cd85a30d1500a622680290d751a0634082030ead1b7e02084da8d2b1f2c44f43cd97ca226c2b083cc824b049435844bb8912176439484ba8cff225424487d683df07bc3fb45b78e8e16dc44f44c989a213240c744718f3a11c2322c8650f1109463c38250881310240d04593945628a400f853508e50eae606873b181d05060a08a97154e132a18cc2f90f0e12aa179c3ab05e5005600a8011113e0c641ed43438c8a0d0a063c0c70fa116462c885930f3e2ed231cc3ed0fb117963c386430cf21ac225ac2830969078615f834d006e04640f040ed81de01d4076458b96161a5431c44cb953e1fe2100c20109e9021644683650109118644d86e108c112ce44c84470995004e1d380128057227c1f783030055045644c866d112222644148114837f12cc0df45498ec61ee2285caed16050cb6414832c89ef2ea41a087fc837f1c84285404b913e092c0254115911a22643b48447037e04542c5406b8b4601aa136c763091613da127c89f0aa209b41f7889b078e1d8c127882085170a2c44f426d913e0fbc136406180c20122092c1250d75053e449811d074e053a277c0550752053a214c76f08510f4e1ee83d288430e2438543258b0a22420e1c083064a197a0c2c0b51592150414186df09de22542a481c3030a1794002815e837310840dc42858cfe0a1215fc2bf06c20d9c318423f8d8e08fc44c47d180de01c433c87810d611e2e35c841909211c863cf87f68d8b2ec42a1c7f70a862efa0c1c18503051a963b982490476078e0e681e287a70fbc1e9428b87de0a2a1afc1d306be149a0c1c49f0bca225c001818304a5099e2a682668d3b122425d439789361ca43904051814600f4028426b836e05543c2406b8b3609ac0af406980d601a41cb82f2864320dc190881e86e30dc4318469582da2254564869484f7067413d4675849a19041a145c5906620e432a4047808e02ea11cc203047116ce1f188450a71163644f82ab05d90ffe17b83fe8aaf0e541cf88a88a9f1b1434e44578e4a0ac221cc43908ae0a12266c4cd0d49007600e866685a72fb460385b30b6a16ec3e882d28a871fdc28586cd17790f360e58c16879319d42e242ed913e0f241e6400985da0022049c09301221c4c164888e8737153c40287cc8673027c54282bc822f045c44841818302226a0e1c1c306710dfe043854283870dfc1cd4051802201420a2c1c3112104560a288908207022c081400f801e04522a8c551113d05f6053817c83f7003c0fd426d913e09b41e341c783ee071a29bc8970f1614da284c1ad0a11044e0078112804301ec2c6401d804200740af452598ea14920f0c1e107f90b96172889a87f31134014841882e705cc44c435f81960fe442383c6820722440db88290aad03fe2eb835e81fb03fc08180fd063d155e2a386328a87155c2a141e585561db4325415382a609220e3c1e5038d1f5644f82590fdd1f4664f8c8f0e621df40e58c1a85670acc44a4443911a1da422147c5911e03d417380e68f6f30643b347b38f9a07ac1ae8036812f223c04b8249009a02ea3d8c8990cc60b32397c89f07de0c6c1e546af84921094028c72500a1179e56985e715de1aba393c8950be61f5220ac88d09161d8c20a44318f0219dc32386b080630bac0f4803087370a0c2ba8a9f0ff22b541cd84311129001e0038c0c81d3223c07780e888a32b8422846f38e5e325a26acb9309a919ae3a386e907de14e20b3c89509021f5a0afcaa71552224c0b3815e8a1301fc28480e08af719ac2e7824c8af315ec2bc84d288c722343b7844709d50cb6223842e80b7016c1964099913219942314035813200d2315c36506e918460bd85a6856712041594511834e18aa0a2c145113110360f5840c8823184444c41178e4e045a0e1c8950a9a13740e1853c880f122c1594239826a101c1c0415f82be094a08bc723082211143d84115822a045c0fd423783d61442024c2530472012411b433f8a7a1374326833e841b321c23686f283030604208820c89cf139c44c41b98b320b2a02bc3ef00ad01f64478053037201f23d8c027085d115622a824c85e70fb417946df89721b7c365401387de004a1a5c11906b60d2a03ec88f05ea01f2277cac915a613bc44a434595fe0d12342c5f70d0917462e888968ee32f2c2ce473397c6157a364c5bf093e2252350c34117290116260804489d3226433186a109d113565d483410fc50ae636484d4800f)) (q (ReplayFast.packedGroup 6 0x1b92074c88f035e026c39281e70cbe051c27b40b1897602c40c140c78ee219d4058c3410e95003643b888f013606bc0068199032e06740ba817707de0bdc058825d04760f0414440b1942a21dc4478a85013606bc5648713001a10d456f8673032e032c44881990bbe0ffc4ff80b51616036c5698737112e127c2df8b9f0a4a059c42b86c90842179c3fd855317521ebc16e858f0cfe1a5c386877100562f8c5f6819d0c0e011c1f782f701d2060c4128ca70cee02c442b84771122177c0b388250aa60f240db819f028a0cfc312863d08c21d643b085c50f0a031c22740b197f20adc2a18c010d9a02c42bb8573036e035c2e781eb032902c6643864d0dbe05641dd83af0b760d0c0d080dd0ada327c3dd876b184602c42014289812e013415f8037051e0a2432b4195860601de1e58329006d003643b888f0ce6026c0d7812f054e05dc03b81950e2e01cc00642a7826604bc392831b04761cbc1f7865f065106d61cf81b481eb223c04d82e901ea03920dec76b0045052624b82a681d3223c0de80e906d5051e0a38149068d0bde17b865a82af055c1bb80e985ce03a2339c8790ce5151606d8ad3112e2b7c39b849f016a1512339c89b10ea012a011cc75004519c64ff888f0e2628545f78ac90799178e3f285e3115501b60aa806c840b08142014649874e223c2b582f501d20c7a301cc750a86157c2da87b70045141606e81a0841b2a1406d41bf98fa08f410681a109520372011cc7d004506e62d386530b6a06fa08bc891022e15340dc85048bf30d0c3be81a10c9203722dec1a10ca619c406e456f859a1a2c4048124804731d42b786f90ada03740d080230b5f11b42b8459598fa15ba2c7cba90b2a1a84228406380c6112a06fcc1701bd0eb61d685bc8b130eb464845718e6216f22b7c7311921152e6038c1c8a8730142d743b1980a3072005c00b0b110e4e1c9858886f3002c1d84343999215ba11eccc90ae1037666480dc80db0d0c12640438086227a006c00d00d9083e339820e84670de444b408b8e4e227a037c07100dd022611e823280cf0224045406580ce0192212c0890849014600680508a6717e4113432d865a2242180c301073a1c2a289c83707ad0d166648897093e2b7c00585890842142c2c7859502f6144c334878f068a2b2456940ad912e2194056443f887e03421b3c75f06ce1c9a151c2a30ff10d8644c8b930d8905163268603028a0952107c7810c821af2084c10906c2040209cc89710be14ca01ac0530272083c01a411f8eb6139a03bc897023e01da1e6cba9172a0f3444c44f7857e02ea1e6c6930b36152a1a2c89715be127c1a242c598ea332444f8bef180e306c3be8731058a31f43b383cd00962f8a169c34117521e3c3b88c8708da31d46648b9d09ee060c169845d0a86012c5f142398d6624cc35b4203840608e4171855681db0bd402980ec85fb01e417e470b871208e2366c89910521b32330c8990cca1b8c1b3c2cd07c61b7207dc1350742083c3304075911e01d407d80e6821304041b381088d0b2e4c44c8ba906821a12366c8990ebe1ec2362cb9d09ed0a6644f824b053117ae1db87e68b830bf444745ab80a2101a199c59b0b460cca15bcbf90b82060c602424997f216bc2d38c0503962f8c2174183897609242a0405f972a22645d48c0d181e0adc02f873d177a060a1c3c417070e0952162c4050589100e44f840304b20c0c38545758caa0a9219acba90a960d0419a450997521ebc284430782661c9418386a68ad70c0c11845458b7e07be5cf8bb103dd119e350833480370234047870c802f005c00d84668a1319a4350842e86670ccc0af42db99922fe416d8767182e012c2b540ad815a142406c454382f610bc2d485b50a8908fe4ff888d0fee150c5de8bbf0f2208fc36685ad096d0de62ec85aa837f1df4664837882172244542859b0bd503862df81be8087010c08940ad912e2194085402d911e0bc435180ad005a0382091cb95024510be5ce857482470074362859b0f2100765ca889917621b143fb801d0f21043e091810f085d0fce3fa83f28e4f0fbc18185388aeb126c2ba42d391362f94169470b87de095c34a46e99992144c0258be30ae91b8e44f83ef062614e22a5c0b50b7e2e5444c87e3003a0e1202fcc0d181e0aec02f87430e7a152a0c1c1830ab91b2e3218124886320dc2184039860600e2356c01f02bd1a962858acb0bcd14d64468535090a13aa349c4b50f2216fc5d487e30b260e12346c1350e15081e103813900d119ee1f880688b731bb437483c6879b16e41e6467981361ab2233c4670e9119d63b88249099917ae36b87908aeb19a42ba82498f3e2ec20fbc051049106462ef85eb0321009644c802503ee0932331c89f07ea1f52330c40106120e022fbc6e90b6e0a2a023c88f01e2011a123c2470d962a5c25a45cd952e1b5a2a5c1830a95148e12a85cd0a45179654280da8b3b2a1405a43b3905e1a4a037c06f0cf20eca17ec05305f90ae615c862c897b225424588570e4d0cc644c84470ed212f2197c33111ce0cba1a2cae90689036e06d86cb152e1b5a141ca850505164600584210762142c33d42a38d920a8a2bacbcd0dc515065e68734899b2f342ce44bb97961cd225cc6610b21126e3308bb688a317dc2c8409f813e2b5a210c09f15b1002e04f800a816b) (q (ReplayFast.packedGroup 6 0x16841c3402793fe151405a80b10b7e2e7c2a182b70b6a1df444788770cee003441b88911052207c4398871161606bc542867301362b24002819702ea329c0cc85df0196037c50a80db15a610d439b817705ba1b2421085e70ff6163c5d487af018e225c56f809510ea0aac00080c517f203a461180470e26008c3f081251122114c16f83ab021e009c11c812b09bd04963b58c0101c627fc2a28bed17c60f7404540e7972a2e741248bb10b6a060c0b3808a80db035c33b88370c8e21943c086350052049432c82550942077c03640e3905220dc33b80c30176015411c86b106e6105c3a6874f081e09aa06fc677106e11c4159830d036d0016002812f026608ec43a83ef0f1902b63d78b9d04922ec42da87f70b760adc2fc405d82ae223a002c00d10ee04d44478891026e20dc04d812f026608ec33b847118ea329c0d78047142a2a1406d82dd16161b242108ac90bce1fec2c78ba90ce61c4c065858b02da1ebc063889715be127c002889917260d841a08829016211bc438887300ba023c2cd854d05be1b6c31985a913fe02d42df84d517de13941c880ad10ca18d436086c30bc502b65fc8c010776008c06f8a970949017644c882906cd00a63238781072d001643b8133055600040b68897142a223c54280db05ba2c2c3648421013606bc56485e70ff6163c5d4858b0f5e031c0bb80cb001a04d44488137106e04bc33b847118ea329c02386730e26073443a80ad17f203a46118005011e025416f85f30b4e27fc2da85450162194c3be8023032a1daa002c877111e04bc0bb80e918462c2c0d78891150a19cc564800d026604d46538137106e08ec33b84710196285406d858b02da0b7436484210bce1fec2c78ba90f5e031c1558001039a21d40568bf9112e127c3b98adf18ea1c4c00285f313fe151405a80b10b7e150c5cf85b5056e1df4011808301ce21dc0998135194e04bc11d800d111e224409b88370cee11c443a8b0b035e2a143398ac90196285406d858b02da05dc16e86c90842179c3fd858f17521ebc06382ab000207340568bf901d2308c38980050be627fc2a28c750162150c2da8897093e2b7c05a85bf173e0adc3be808303121dcc2f785f50052329c43a883708e2008c0e68ba900ba20a43f0881e80bb2e543f08785090e0544439833d0ed6038c600402990e60b6401480730e9a1aec36086c309261f941524029839a06bc04d805d05b2087c10e822100e6033401583ef05ee1cbc1d182a107c609cc23d87410051039e5ca805f18022fbc07387e3042e2ef20cacc0117da00ac5f1405f8ed61edc0e5805f0e65039e5d480e2810705dc3b982ab039a020a071cbed17de2f8c3f183dd00b6199a002c8770266003409a888f112204dc41b809b025e08ec33b81770ee621d41f382ab039a05b444b847d0312032c0d78673032a20a4002887110e61d4406b874d01c610e42f486bb0bc20ae402a8489097e03ac2d9838d071618e2002c891111e21d441b809b0cee11c40e680010ebe20a4438887301c6039c447821f043a088434180eb0bb2124c35b8055021e02ec12a80050c3e0ff40d9805a81cf13d40778489097e176429683e301d6155429c838d07160cbc1f680e6832b21dc447812f02ee03a46118b0b035e2244542867301362b240068133026a329c09b8837047619dc23880cb142a036c2c5816d05ba1b2421085e70ff6163c5d487af018e0aac00081cd10ea02b45fc8adf112e31d40238b95173a09245d885b50306059c045418397522ec45fc8a851122303460782bb03960b7c3a1833317c6006c33487f7056e2fb43be8c010c06017c3c88a970dad059e1f183dd097e2f8c38686690fee194c0a3cbed02771df460081bc821b20dc3f0881e81cf0a5414e837101cd03be4488829106e105c35d86b70e9e0154087831904aa01fc30f8623087e1a6a074c1ff0b95038e44881eb0c7e13d410f821d04421a0c07585db0baa18b4222810f09be16841fc40ad911e2b7c44b809b0cee191c43286e10f0210c431a839700aa02ec0778369018a09bc05683fd052e09fc1ac81f4818b191c447878110ca1b841cb809b0862015405d80ef066611cc41b823b0cee049422e849f142a036c36484210bce1fec5d487af18ea1c4c32c864f00fe12845ca84ab01a22e74177829b021a2ec461183c3152e15243fb854117c627fc33885a9095a13942b185b50f5a037c01140958bae038a006c87510ee223c0d7809b001a04ec09a864b062606640bb819d012a0efc17b825d03c2025a04ac877111e06bc04d800d026a10d444b81990bbe192c0bb80cb073a04ec33988910dc60f8c25f869702921b32006c877111e06bc04d830307de0bdc006825d04be1c940cc8197033a05d414482aa801b285443b888f150a036c16e8b0b0d92108404d81af1592179c3fd858f001a012c5f1817b07de0bdc236830318ea329c6438ad3175219cc4488713071e022c3c68043112e2b7c39b83e307b2032c0bb849f0f5e142436e80e90c0e066434b8147111e06bc04d80470916030c06282a5012e177432f831f012a18ba0a3c9ff016a16fc5cf852517da051c0258be30a1205ec2368c75190e11742d484e50d9a0e442dd8343034203742b68c9f0f261df41028c22828f2fe415b854318020e442dd8343034203742b68c9f0f260eec28b82b50732) (ReplayFast.packedGroup 6 0x441d0820b06120e0401a838304760f9a008c877111e22443398027000a01f444b803b013622643af866d035e014c0cc85df032e032c04a8011113220a42a988570f3a184c33f852280232e4c5858a15150a036c5648ad30e6e2e7424f8adf0e260fac06189ff016a16fc0b986c90842142c3fd849b0022308c2c884510cea03b4023887501ee329c01181030d99008e5fc8249056e1df41d78023074e0c0c18f81e907de00ac1a98be302322fb43e487ea80a721dc447800500fa00ec04d81af005a009c33988990cda21d42e0807900fe04d409b81330ee6224444c88290a2608ec44c88970fbe0f6c06580d906cd00ee4478005035e026c2e0807900a200ec029814f080d00ee0978406805b04bc0ba8196804f001444781af0136011c324401d8fc60b12008c175111e014c0d7809b05e20294131802d01ca030404e4005880a0012006caa71552167c2d2871c800b2ea43398a150d9221dc4478a8501b6108444881af01361c4c58582dd1592179c56987fb0b1e003402380050c0e066421a81970bbe067444b8adf0e6e032c0ba8177093e1ebc0638095002222645c983610ebe2e7400e866d007631d402d8bf904920adc1c88027078a23d412c825d049606d4611809717c601743be80c317da15c44ff8c01016a16fc26a855f0f6e31f436685890df2023411e82df08120edc3f480dc80b7191c43286e10f0200a42b7403b913219fc41784110c41009e43b888f112219cc0088899003a06bc0028197013610d43af81990bbe225c0658095105221d4330401d90ee2c2c50a888f150a036c04d81af15922b4c00284350e6e1b2421085e70ff62ea43d7801106c202c433988990ebe224400681990bbe225c0cb80cb012a0b742c780c702ea011c653847d0cda20a4166808d0cfe1b7416f8c75109616a400e8259049608ec6118be304b616d45f6806d09ca2fe409d401d9132225c3af866d10520b3436e83e31096022a008c877111e2244339809b035e00140cc85df086a225c0cb80cb012a285454280db05ba2c2c36484211592179c3fd858f17522b4c39b87af018e127c0bb817515be011c006871301d2308c00883c500760974125823b0782025c5f1825b092e013401e80c30a12329c06f836f13fe11f463a8545016a01b45f685bf17f22e7c2a18c01056e16d43be80230ed6017c3e48219043e016a008c027002221dc44781af000a065c0bb8497037600340ba83f1106e079404d8199033a05240e68875072a0e7c0a983e70fb218c434881eb00aa0b9c3e282d704720a0400e40278022223c43b81af000a065c0ba849703ca05dc0068837013606640ce86070cee21d4447849703760fc41c48149039a0f9c1ca839f02a608b42ab87d903d609043bb401d8d8e0bfa008c877111e06bc002819702ea05dc0748c23112219cc04d81990bbe10d444b80cb012a285454280db05ba2c2c36484211592179c3fd858f17522b4c39b87af018e127c56f800d0e26329c43a847d01be31d4013857701ae01b454b8bf9003a0044026803d012e0dbc06189ff0a8a02d405885bf0a862e7c2da82b70efa008c073875f0ab6086410f80d109020c0c062401d942a21dc4478a851122009c54b86d70ce600340d7809b000a10d444b81990bbe065c065809508fa15dc0368bf901ae037c63a867710ea329c0ba817701d2308c06d82dd16161b242108ac90bce1fec2c78ba915a61cdc3d780c7093e2b7c38982ab0002034400e8877111e06bc002819702ea05dc0748c230ce6003404d8435112e22440cc85df0196025423e80270aee01b45858713150a2ea4564867701ae285454b86d705560004068875f00ea036c36484210bce1fec56987370f5e127c56f80e313fe02d42df8b9f056e1df424080df039a1dcc43a8ca705ba163c0638083043e031200ecb95173a092400e85b5056e1df401180e713fe1d8c06184c505a21d5c03f875c81cf02d41e6871100bd038e22384c505a21d5c136807f05f20c2a062c0eb01b61b242108ac90bce1fec5d487af01622fe404a849f0e26022c1f183dd17c6058c5f685a318020cd43014075912e127c50a80db15a61cdc56f854503de27fc2df8447098a1e443ab840f04da0be403a8332804f21dc44788910ce6026c0d7800d000a06642ef81970196037c63a8435112e11f443a8ca702ea05dc0748c23012a285454280db05ba2c2c36484211592179c3fd858f17522b4c39b87af018e127c56f8713004e096c008804d007a025c1b780c313fe151405a85bf173e0314448889708fa035c33b8837012a1d7c414855b0432087c181826b090203ac2ec810d01dd03165ca806d17f20adc12483910efa008c0ca805e804f21dc44788910ce6026c0d7800d000a06642ef81970196037c63a8875194e05d40bb80e9184610d444b8095142a2a1406d82dd16161b242108ac90bce1fec2c78ba915a61cdc3d780c715be011c1558001018a2fe407388771616223c0d78891150a19cc04d8ac9001a00140cb8175194e06642ef80cb01be285406d8ad3086a1cdc0bb82dd0d9210842f387fb0b1e2ea43d780c7112e2b7c04a8875055600040628bf90ee631d40748c23093e1c4c013889110e621c441485df039a000433b80950bf6043c071855503d6170c10f84f4821f12fc41b88910916030c19682a50176176c2ea805507f2))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c090823301da128c3cd842901e605b40658233112e127412687870cee128c29b84290c8205e432a87030e0e11d427887d309f61ae2079c61501e60b8402340ef84b2308c46f80d3173a17942c540ed973a2ea43c7846d18ea321c5fc80ad0dd20aec23940d384ee0a4460680d281b319dc43b816d112e0014060849d000605dc0ba88df01960fbc05f8135026606343928307194e121c11d872f08060004090813f07c6308c20f8a97154e093434780270996116c2c5828510e221cc5ce804101121b8404b80d397f21ba2044c7870cee1f4c2d887590d0615d203bc82901b221dc46f80c507de032c0bb8003060605b444b800501821274414867700f203bc33c875f16162b2405f809f0a161fec24f8adf072607642c7804b17c605ec63a80ed035a06c40c580f500ee0fbc0658303018221dc0b68897000a127433b807901ea03143af8177105203bc076818b034e06c446f867914262c2c56480bf013e142c3fd849f15be0e4c0ec858f00962f8c0bd8ba902ea00441eb88710bca162c3d7808907c60f64079408990ee237c1f780cb02ee000c181816d112e0014060849d105219dc03c80ef0cf2284c0ba8011152e17942c58ca701ea1d7c07680390dca040424f8ac915be2c2c045825904ba08ec1308c23007a27fc25b807d0b7e2e7c0448011194e069c0d8802103d619041a38bf902961ba41b787c7043e086410e8774811309342a3837f09c60db409086e901ee0d1a03bc68500ee0f8c1ec86dd01fa1b3404a837f0dde17cc126807301a610aa03bc3ef01960c0c0b68897093a19dc03c80f5142605dc41480ef11be012c5f18787011619ac12c8c2310e221cc106858b06c22fb408780750ebe19dc010861903d60b9404484e700ee0d1c360869f024205740c986cd04520432087c24d0a8e0dfc27186db06da1b3409085a909ca1b741a385b50efa21440f5829105b6113465388150d75043620d809481ef0a445fc40f5806e0d3c0f5812100421b62079c62f01fa09c415685c5054903b646f80cb07de06643ff817d0d4e03b406b40ef826a1c941eb800103ce0ea4126834701db151c39640c590ee2c2c0b68ac9017e027c28587fb112e127c56f839303b2163c00188df00962f8c0bd80050f0e19dc5d480c108da0c0c63a817702ea032c1f78c870bbe06740cd88cf0312061c04a8a8501da20a406c867700f21d7c4148a85019605b444b809511be012c5f1849d08da0c0c0bb8175190e1b9428b80c507c62144488808b0cd609641308c2313fe091c2c585090b5216d42dd807f0d9a176429e8547049a1864215827d011215fc06340c58cee01e441480cb02da225c04a849d060605dc0ba88df07de1b7420b86cd00221e1407786e701ae0dec2a384e304aa112c06281210c3e1bdc1ae840d068d03be20b867700f21d7c41480c3049a0dec2a384e304aa04840ea84ef09b103b644c8b9500221e3c653800907520e641d282b501c609641de805901cf199c33480e58b52037a02cc7870cee0d6c01b832f03d6016423286b081c70ad446f804b17c611b4181817702ea0fbc643853907ca1e5412182d70cd216a406f81ff05c5002618188df02ee05d444c8011194e2e540258be3175211b41f78c870dca145c33386690b52037c12c8403059e095c0ff82e3001200f4115836f0c5e091402a878a81bf237c61185b50b760d0c0d080dd0ada327c3c9877d0ca613945fc8bed0f361fdc4ff8bb1048e162c5ce40d987520e741eb40c78e7221c443984d7011a145203fcc23105211b40088ca70686068406e856d193e1e4c3be865317f20ce403f84db04fa1a62061c75f004218640ea87a10d35030643a80a480ef226415c811f0ca9000e0b68897000a000c2bb80770f46113c24e80a480ef000c2b98577104a154c0b6889707de001403b849d10ae035c0db867d0c3a173c18187b280ef21d4052400382da225c0ba88df01960fbc002800300ee127442b86dd018208bc3d287a30f4e113c013825b0e2a08ec06340c18606032c0b6889700ee215c36e8005093a20941f786770186154c001807702da225c002849d0cee20941f7835d0f7e0314060803681872264366862700f20e6c1bf803701ae030a063c65f0d29030e0f5857a81831b9c11b407790ea0292001c8750182215c43b816d112e001424e855302ea237c1f78003045e113c12d823b0d2a079c03b4003819605b444b86dd097a20940bb817511be0fbc1d987cd113200e4312861d018603141ad832906aa0d5c045825d0476028439287ff04b600f4126837f04aa000c129803305ae0b8428840c58606237c06583ef0cbe0aac12d8207049a1e1401184e28187177c0a240c190ea226c46f804a817f2a1415e40b1950a091a052c89b11be012a04ecca70ad9025e60781590dee1bba013c67d004d024e23e867d036e009a046c5fd0c0222aa041c5b5058901fe448882910e221cc08b405f8952017a02dc5df0d2e016a03ec7910d5a167203cc4cf096101d644c86650c51017e11e850480bb15fc287405b84aa05940e040538b6a04ea023c5ff019a1a0c07f82a4807727fc00fcadf03de15142df801f01260ccc3c840358b9209340d281d2804f1a3c22a402382420ea41a74011873a0fc414f4005880a21dc4478005013621d40d785c100f20fac07980f505e600b40298199017e) (ReplayFast.packedGroup 6 0x15e430784e709a6075c2be8752803305b444b80050182127400385730cfa06dc49080cb008a21d400c404591321d7c30c85790856139c2be84268033000c181887711be05dc003828702ea0044653816d112e0014060849d036e00043c38b0b159202fc04f850b0ff6127c56f839303b2163c5d480a10c0e15cc33e8c7500962f8c0bd8019172a1e3c02c83e3077a0f6403b87ff036201141cc8a8501c5011643b80bf000e237c1438005000631d4060816d112e12742b9867d02ea06dc00080a10f0e2c2c564809f0a161fec24f8adf072607642c7804b17c605ec00c8ba9172a1e3c02c83e3077a0f6403b8679142617942c587ff036217fc1ea830302ee004465382ab007a181c2bb80d701960fbc02281210296050c1b781ff00d60b5c10a821b0e5618bc1da4077972a0c0c46f817702ea00446538ba90c0e05b444b80cb030e1a5c542800907320e94071405990ee2c2c0b68ac9017e027c28587fb175200645ca878f112e127c56f839303b2163c00188df00962f8c0bd830302ee001c14381750022329c00280c1093a06dc00082ab007a1e1c05086070ae619f42bb80d708da31d406583ef190e022c12c807710ee237c001808b04b22c2c0b68ac9017e027c28587fb175200645ca878f112e127c56f839303b2163c0258be302f60c0c0bb8007050e05d40088ca7000a1e1c060849d036e000405086070ae619f42368c7501960fbc64385df033a061c04a8a8500120ea41cc83a500b20ad407340778cf21ffc2ff8a1303621794077858b006e14241ab83550e5601ac090834701ee0e3415a8243150a0392035cc23112e08cc07684a30f36190429b80cd0dea03fa00cc877161605b456480bf013e142c3fd8897093e2b7c1c981d90b1e000c46f804b17c605ec1818177000e0a1c0ba8011194e00143c380c1093a06dc00080a10c0e0aac2b9867d0aee035c54b892107de00e463a80cb004207ac31b8641006e01ac5fc84cb0b1614242a1801907c60f6436e80770d2e030c0d887fe8187008430c81eb0ad200dc07e82ac803311b41f78c870116096461188130b6a153c2dd8343034203742b68c9f0f261df43298c0d0f8e0b7c13a80190cba087c10e827b0c5d01de20b80c2800f05b444b80050182127418180cb07de001c1548121083e19f40238899105222643af8079049a008430c84e8808f05dc0ba85aa800f21d433b8877161605b456480bf013e142c3fd8897093e2b7c1c981d90b1e2ea400280c1093a000c181817511be032c1f7804b17c605ec062807711322e5402383a907320e941ce88d9103e329c2438151104e21cc06c839d194e0e941cc8877161605b456480bf013e142c3fd8897093e2b7c1c981d90b1e000c46f804b17c605ec5d4846d060631d40bb817501960fbc6438005026606343928141150a08ec39784030cbe162c1f183d906b603f42848007055a16a406f86ef0ccd036633c8a1301ee0f8c1de83d9000e043461180d909a2028400081e70cbe0d8c1ad80270a8e0dfc36d86670bca0d145fc87b905961d6413286550845036643b8b0b02da2b2405f809f0a161fec3c7800318ea00143038a8501c5011e43b8b0b02da2b2405f809f0a161fec5d48077172a1e3c44c80c5112e127c56f839303b2163c46f804b17c605ec060830302ea032c1f780d901e60f8c1ea83d9008e151c2718121085a185c35380a105561ffc01e81b10a2203f416b82ad05f60332023c0cb10ee05b444b80c101e60f8c36e800307b20ef433b830311be05dc03b889902ea2c2c56480bf013e142c3fd849f15be0e4c0ec858f00962f8c0bd80c5172a2ea43c780d90022121c653867907de00143c3849d008e284c3c3816d112e0c0c46f80cb07de01ec12d84cf08b61a5420182850d4e308c439820d0242162c07684a30dc204e43c1882301a9011e06b824d0002028415587ff0c0e17fc01e81b1008a04840a5814306de2a9c54b81ff0996308c2c580ed09461e6c2148537066e185438d804701fe0ab43434027904e1e1c33b824d004e116c14286b50b0e0c9415c8478821b0ef40bb817511be029c16781ff0c0e0b8c3ca40f791be19e4509839d194e23641d2839917521e3c33b846d060631d40ba83ef190e022c335825904ba08ec0778c23014200f401b83e90c0e17942c5872b04f603f412180cd015a1d8c29540458dba1e1c21683470c5e03f40f582d7055a1bd406686ef008903ce001830310ee237c0bb8077113205d4585816d159202fc04f850b0ff6225c24f8adf072607642c7804b17c605ec0628b9517521e3c06c8011194e19e450980cb07de022c07783470242107c43b816d112e000c18183ef000a02fc5858ac9013e142c3fd849f15be0e4c0ec858f11be012c5f1817b00ee2e545d4878f018a226406c8679142605dc0ba8011194e022c07783470242097405085ff0196096461182330ffe2a5c0a18aa70996162c07685370baa128c0bc813910e608ec12d80c10cee1e1c24e824d01e6209c3208807091903ce43b816d112e0014060849d02ea237c001808b0476096c12680c516162b2405f809f0a161fec24f8adf072607642c7804b17c605ec03b8899172a2ea43c780d904ba1ffc0d880a10bfe181c01e825918460c0c335867702ee00442438ca70cf2284c3c380cb07de1e1443888730bca162c5ce80d3006e)) (q (ReplayFast.packedGroup 6 0x5dc643800504b2097461187251036329c00f8679142608342c5802185a602b200fc16d112e032c2ef8095150a0564072401990ea0292004c875000e206443b8b0b02da2b2405f809f0a161fec5d4801f172a1e3c44b849f15be0e4c0ec858f0006237c0258be302f6001400c849d0f0e19dc00383ef060631d40bb81750196002400f8b9510ee2c2c0b68ac9017e027c28587fb112e127c56f839303b2163c00188df00962f8c0bd800500321274003830302ee05d406583ef026a04cc0c4818d0e4a329c542823b0e5e100c000865f039a0f8c61183230dba008437080ed0b16091c4ff848b0be609a40314021819605b444b86dd18462e5446f804b17c612745d4846d18ea321c01087870cee133c22d85b1050a21c4439880f0082022435a86d5044d008612681a50a8e1b6c01987630ec227fc123858b0a1203b4251845d10e60082004c011194e00241f183bd07aa0f6436e80350cf201645098c2300d6134405080010cbe07344388873101e0d74191805b0dba1e1c33b807108b610e403785ed050a1ad43da804103ae0ae41be8255062a1aac370871f0e3216c413c853280b709340d285470db601dc5098877161605b456480bf013e142c3fd8897093e2b7c1c981d90b1e237c0258be302f6032c00284a302721f7402d407781da17942c5406b91be19e4509830302ee05d40088ca70c0e06640d8824300b72ea43c788df00962f8c3348c2308da31d464385e50b1603b422e85a9150a037a022c4b70f2100d646780768013000c181887711be05dc0ba8011194e2c2c0b68ac9017e027c28587fb1752007c5ca878f112e127c56f839303b2163c0258be302f6001400c846d18ea0fbc643808b04b2097411d8c23014200f4303803510ee237c001808b04b20c0c0bb81750022329c585816d159202fc04f850b0ff62ea400f8b950f1e225c24f8adf072607642c7804b17c605ec00c846d18ea032c64380050bbe002404a8a850aaa0cbc1ad836d01cd00d633c87ff142606c407785e5006e162c1ad835706aa1cac01a8c231752024433380ad0f361b4c081403581da1e6c06680fd071a09ea004c87702ea0974050860704b22c2c0b68ac9017e027c28587fb17522e543c78897093e2b7c1c981d90b1e000c46f804b17c605ec00287870cee11b463a80cb190e177c0ce8187012a14f454285d900121c341cc83a50cd20ad407240339846237c0258be30cee2ea42368c7502da225c0658c870e7e21c443989ff048e162c28480ed09461174010c1390b521f7406f401f800e206400c875f10ee2c2c0b68ac9017e027c28587fb112e127c56f839303b2163c00188df00962f8c0bd8677000e11b41818c7502ee05d41f78c87000a01e40108011194e007c01980010dce07440e780a105ca00d443b82ab007a237c3ff817501421d7c00287870cee05b444b8177019609641288873101e1aec25786b10d86124c360852900aa08a41b7841b043e086410e868301d500d629c83d903660c0c43b817702ea0fbc0cc81b1055a03f432f86fd055600f4341821d06dd00ce43b88df000a19dc03c8021190e2c2c0b68ac9017e027c28587fb000631d4181846d000e00640258897093e2b7c1c981d90b1e2f8c0bd817702ea0044653801f0cf2284c3af849d0f0e0fbc065824d006a0f8c36e80330dc22fe402c8c23008a023c04b85a70b6a08342dd858b068614242de40458f0e19dc236830311be105c2f2858b0a12150c2da85bb0686068406e856d193e1e4c3be865302b20db402d403387b20f8c0d2887711be012c181816d112e0fbc002817d0bfe06640d8803304a2203c2a7817f0a5e05e41568045095d00d6065801910ee05b444b8005093a19dc03c824d0a8e1b6c6438b0b159202fc04f850b0ff6000c63a830308da001c46f804b093e2b7c1c981d90b1e2f8c0bd802102ee05d40088ca7003e1d7c3c3808b0cd6096411d817d015200f430385ff036200d442885db054a1a0c16b82e1044a088c367403582da225c24e824d034a032c11986770f0e1d7c46f808b101e153c4398871060619ac12c8251089a1ad4281803502f218b430f804b0f0e19dc181866b05ca21c4439880f03ba123202dc4590f15016605380330331011607e8490806706c4181817702ea100c12b81ff021a00f41b783550299007e3c3867702da225c46f80cb07de177c04a801f0dce07440e782e50066032c0b688970bbe02540c3875f0f0e19dc12c825110e6203c2a786bb0d621b0c35f86c1082e015428384fb00b60f7c3f240338a720f8c36e8417101e1aea00fca85019605b444b85df012a19dc03c882917c612745d4849f159205dc0ba88df161609341bd8547010e056426d89ff0d12091c54b858b096a14242d4803317f2194c1c885bb0686068406e856d193e1e4c3be83bb184630040748bed1426007a019c75f0dc20602010c877161605b456480bf013e142c3fd8897093e2b7c1c981d90b1e000c46f804b17c605ec0028019093a2ea41f78039060631d40bb8175019604d40998189031a1c946538a8504761cbc20180010cbe070c1f18c23049a0d6c10e8221010e040434189ff00660334377824702be0c7c07885170b16284c2848545152e16a419a8082803321d4052400782da225c06580050182127400389210ae606dc33e8019008e22643af80210c32) (q (ReplayFast.packedGroup 6 0xe43a800310ee101400481a9005a065c099823b003100260018405002a24d40158be300120fbc43b80bf000a2c2c44b8adf093e0044117881b10160fec1e38551079e16e4653825f18461c940cb81af0362069c509801f18ea00e41ec8ac9150a027c06d850b0b222b4c3fd8737097205ec00e8013074e0c740fb834b0ad6050c44c8b9302020d545538a970ebe10bc5ce82b50dae18342d487910b6a0384019401d80562f8c43b8b0b017e10140028009112e00441f78003045e0f1c2a883cf0b72005412f8725032e06bc00f8ac9013e142c3fd8a13150a036c2c88ad30e6e12e40bd83d50362069c1ec824308da31d4611881b194e206424f8adf126a321c5d48509003a2e545c980790ebe09840be819100462ea42e68020804700dc1aa832701fa1cac15a85a90b6a16ec0898003002a0fbc1e3825f0e4a00242dc855107f6001424e802b190e08ec01e80c900e604142a6807e803f1274227825b0476044c195401190ee02fc56f8897093e002c0018405002a00ac5f183ef000a2c2c00c825f04b21c946118197035e06c40d38a13003e31d4181803915920f3c04f83d90a161fec0ec8a8501b62b4c39b84b902f6004400983a703ee0d241a5856b047622645c9814302020d54191842f173a2a9c54b82b501f61b5c2d48ca70f2216d42df8173006500462028897003e00641f7800306060f3c0088113007e2a14193834d004500460158be310ee2c2c05f8ac9013e142c3fd8adf112e127c00581d90b1e05ec1f7800306060f3c1ec803908da31d400a825f0e4a065c0d78a13034e06c412c8c2300121bb4002849d190e08ec12d8a8501b62b4c39b850900460e7400886e511320d84080826117da27fc05a85bf09aa15842a5877d0f26327c01a8355056a16a43b585b5075a06fa01ac03701ea07ac21285c88067098440e82c4803b21dc58580bf1592027c28587fb0f1e0fbc01c846d060631d412c8c23112e127c56f8c87000a036c5698737173a02b45d880d30f3611743fb803713fe16a408480b50b6a16fc00e402390ee2c2c05f8ac9013e142c3fd802b17c6000c00a825f0e4a065c0d78a1301b62b4c39b850915be225c24f800b03b2163c0bd8ba907de0c0c1e783d90362069c1ea824308da31d412c8c230012321c0028ca7152e1b5c010803706aa0ad42d485b50b760d0c0d080dd0ada327c3c9877d0ca613945fc8bed0f3600ea010c7af07de00e42368c7504b2308c643829101a602b45cf8b950b7e09844ff807c803f006412f80090dda000c2028015126a00ac42b8825003e004c1d381f711320c0c3af862704620e6c0b7401f800a1e1c00488570aa621dc0018405002a006412f87250dda127449a887310e20fbc18183cf06560ca40898037014208ec0f5853f0322096c2e7867f0b92093423b86970db6107c2ed802309190066001840507de1e32004c30310ea000c44d824b07de10141e3400788b60a12001c87510ee001405f80030012011c46f88990cda0c0c052801f0ebe20a41d3856b06ba0fbc1548121000e05b444b80cb00320f8c42a8851122219ac0be8873101e181c01088990ebe20a41ae816d112e237c06585df033a061c04a80650d9a18bc2ec823304e214b42fe808d0132113402e40218bfe08cc366854d012a099c36d85810131006643b80030012011c18180a500ea07a41d383510ad60d5405f88df113219b400f8021184605b4564809f0a16225c24f8adf07262c2c3fd81d9172611440258be302f60d741f7803900ae04041548121000e032c36e86cd012a1a5c2f98679152e27fc5098a85030a2e7424d881b003100860bb817511be0fbc053825905d61a8c303865d058d007e0b68ac9013e142c44b849f15be0e4c58587fb03b22e4c22888df00962f8c0bd83a70ad60d7418183ef055204840bb8175019604d40998725027e08ec39781c3152e2a9c1f182090996308c2c58b9d0936006636e8ca711321d7c41486cd0bae025435586ef04ce17d42c0830509a61c1460788730dd211342118bf8801321d4004889900321d7c5c980050cee21dc585816d159202fc04f850b0ff6225c24f8adf072607642c7800707de000c01c830311be032c00f853907c61b743668721017a175c04a86970d5616b42f985f513fe008443b816d112e000c18188df07de007c29c83e30196002400c86dd0d9a1bbc03980950be61a5c1ec8b0b159202fc04f850b0ff6012c5f1868511321d7c002849d17522e4c3c7849f15be0e4c0ec858f06821dc44148677000e11b463a8177190e04d409b8725194e01e454280010cbe070c126835d034a099c2c084d30e0a303c2d480df0582033c161865d01f9008633c8a130546162c010887711be012c5f189ff000a0fbc01c80bd0b5a0c0c29c83e302da225c06586970cf2284c151858b06c22fb41ec8b0b159202fc04f850b0ff61a145d48b930f1e127c56f839303b2163c44c83410ee211b463a8c87014e181c0cc81b11036329c5098873006616a427283910b760d0c0d080dd0ada327c3c983bb0ac200d426a40219846008440d8ca680432ea43c783410ee211b463a8c87004100d62df8a97008900ce15a82730679007e0048877161605b456480bf013e142c3fd800311be012c5f186851132006403a8ba917261e3c44b849f15be0e4c0ec858f06821dc4003846d18ea) (ReplayFast.packedGroup 6 0xb60d78725031d009644688910be622642238769004e122c21e88991122021c2238829004900a644881b70229009e446847f08bd006e12a848508650016056801b17c6226c5fc80ad085e0012010c3650fe60082011c9fd14261672010c4ed06c9002e54289fd111a042c005401f8a32159200ec8990cda20a41984019911e06bc05582fc802f027c1bc400f950e003a009c1ef17d900462c9841c801f2ea423383848017129c05a40098ed61edc15d87f10abd000e0018875113d001e3708010800722442028877000606a40b68197026600b411d83f510ea1e32001c8750005001600b82df0371000e2028007112e002c00280030012004c44c8051001d00464328028801f0fbc1d381e906060f6c089811d0f520f3a005c0090006001402380131131001e43b80bf112e127c56f800b000611f4004800516162ea441b802b17c6003c09a840106122b2404f850b0ff607642c7817b093a21cc33b8787002622645ca83890f1e004400c81970e8a06bc0d881a707b20f5450982430cd2007461180070dce1eac321830d0d96019c1e8863b18ea015454b813d0bca2b4c39b8b9d17621fdc5f6802102fa21c43ac87630dfe27fc60786450b5213945fc85b50efa30043b58c7d0b121be400f8091034615c402f8c9b0ace0edc2af810b0ab9007e43b830911320e242008135032e069c3a283d907aa007461181b104862e545858ac9017e06bc50985e515a61cdc5ce8bb10fee2fb4600876b013e142c3fd878f0cd213943be8c7518fa162437c8897093e2b7c00180050592007c2f7859d0de616fc2b887e3004500860158be310ee003c2008135000a000c44b847d106e002424e80131132004400c8197034e06c4184874507b20f541218ba9172a2c2c56480bf035e284c3c38677000e2a5c2f28ad30e6e2e745d887f717da019c02a813d0dce1eac1e8830d18ea190c31d86cb07120074611809f0a161fec3c7866907c6127c56f800b03b2163c0bd8191150a007c048859b0a9a042c0d181050b7e122c38487050fc627fc3e98c0f0c8a158427d85a909ca2fe41dd876b145616d42b88c7d0b121be4010402380be157c2f5402183b6017a00fc62d061210043a283e304aa1224234855502260f6a003c877001e0c2400280030012225c0098899080204d423e8837093a004400c81970e8a06bc1f181ad0f0e19dc439868f012606dc068800708b601bc06a841902b60cec0f5863f04aa08443168871101a007c050830907de0e74089811d0f51007e2a680050f0e21dc20081350a7e064426e81c5020e04142cb82130b8e22ac13c80690bee1c04340401d8802029c12c82cf040500660ba817707e20062008c787061220dc000825d039a0074100400f880a000c00287870cee008454b80090dce1eac1e886430002008c611801f112e004c5ca8317093a004463a8ca700562f8c5d48adf10ee02fc5858ac9013e142c3fd858f02f6003c2cd84cb07de2b4c3c6873704be14245ce87251762065c0d78a13004e05f43b186ff047e303c3228bed0b5213945fc8052804f21dc00f80210002000c44b87ab1592003c1f7878d04be1c940cb81af1426069c0d880050012004c5ca8b0b017e19dc54b859b09962b4c39b8b9d013e142c3fd802b17c614242a683170b1e05ec373863b07a2008c611849d0022329c5d4849f15be14fc0c8819d021616fc0708bed18ea0c0c3a283fb07aa041412187050fc6303c16285a909ca0e42007c02b17c600140018009112e004c44c8b95062e21dc58580bf013e142c3fd858f02f62ea43c788370cee00843d587870d961b9c31d8a97000201ec0118c23003e12740088c75194e11f424f8adf02b201b41648bf90b4e16d4013809b014205f4509800f0ec6179433389ff15a619a425b87370b3a2e742df81230fc60b12013cc75172a0c5c43b8b0b017e027c28587fb0b1e05ec2d385b517522b7c54283ef0f1a097c392818f035e284c2f286d715a61cdc2848b9d0ca6048c0a34021800600143c38837112e002424e80d100de1f8444b883710e619dc3c3887108d61274068806f0c7e06dc003809308fa0c8424385870b0a160c01082550ab21f6c1334023803e0fbc408402190e21264244810510a21484063869c803f00143c386770012225c24e8003106e11f4065817502ee007c01186ed04ba08ec050872504b6055412686430d96019c1e8863b004218b412a80950bbe17fc2e884af0fa61c2438382a48047225c0bb8175019600140018009093a1e1c33b8873106e11f401180a309a202843b98001012606dc068800700de18fc1f783cb07c61b740138255103e156404a87cf0b02099a011c897003e05dc0658005000600243c38677106e008c00086e70f56190c36583d10c761c9431683ef060620dc44b83cb07c61b7415282550e12156434b87d30bfe12bc1af4023912e05dc06580050006002424e87870cee20dc04981b701a2001c12d806f0ee618fc1f783cb07c61b7412a8559012a161c2c0881f0f9e099a010c8970dba174c38385070fa5007e0bb8175000a000c004801311321e1c24e883708fa09640ff801900020c3c241801d81a207ac037401982ee05d4155872504b600f4126836f00aa019a009c49d0f8619dc0db807901a1001e23e80d10d1e001a008c677106e0c340db8470801321d4202804b1135)))) (q (q (ReplayFast.packedGroup 6 0x227c00c8033002205d43b686ae802300c4016400d801a1e045fc400d911a226c245876311220dd4002801d112e11f401280d7005e20840f88c2310e621e44fe8b0b152e02c43058b950be6049c43a849f001e2854010887117c600a40658023159212f40068159150a0042014c89111360074002889708fa22343b1802501ae122c1ba85f3024e21e44498021035e21d444f8031031e04bc099823b005100ce187825d03c500c644f80af01561dcc3a283e303da041401984f2805f21e444d80051122007444b847d111a1d8c01280d7091617cc093837510ea227c12c8028803b00bc0108891112622342f9889b09160072017c875113d00761fa816d10ea21e400e8171025e0c4408d877f03f500761fa816d0f1a097c12e876d08ad003e4488021111a226c3b1848b000a1304007802506ea140427e84ff003a21d401c889708fa127406b8405005e055433e88210c7600d431684950ab200c4293403982da0fd433188210dda21e43c64035911a13043154021803a226c448888d0be6223c26087630be2122c1ba851b0a3a00940078871000a0084447889b111a13043b1887502da0fd433188790f1a16dc3e94021912e11f424e887301ae00bc0aa867d0c760954010854d0ab2099c2cc87e50209007643a889e802700d43b2803880132f8c0098c0107621df4004801c805f001423e888d0ec620ac01280d0802331d44fe823508420de425a802f0ff6007c30885b51752006c1f987790a121b44329877d003a1dac600801300221fb201dc88f003200b2004c03b01220022009cba90025007663a801c80772f8c44d876b0d5200265d480088063032c40b401d8b2a16bc01d81a101ba11b401e400f911a17cc2054005801e225c002888f003a2234260887502da1e1c1818405049d003e43a800f005500a61f7878d0116032c0b4400f91362234002888f00521e6c3aa8005111e226c44a888d00521e6c4488893003a096400d800f03f2226c01f888d038e00c41f1858d01721dec3b180408063226c002888f111a17cc205848b020a15342a38763004a00c2020c4490c1100c61f0841280530074181800f112600fc002888f003622341f784c10ec61e1c448802910420964018403f880a0072018c3a705d607a41f7823100ae0e9c0fc870f00620182007c041007e007400783ef0531010600e8401001d00fe44d801d001e0014447801b111a224c01f800f1126006c180403f8f0e13043b1803f026a20842db83ef0516010c0bb867a807f100400e403d993e027201dcca7068500e62668542806b13342d4402f8fea10da011c0951129003e43a800e803f07642c7400f9126007444a800f004600bc065817702ea00ac00e8303111a001444784c10f0e007c33b801b11361d8c2a488770dc2122c1f7825904ae0f2c39280b707c6104c0d587970bae1c6c401402f800a22344478023003a0c0c3c384c1049d008e202801c801f00bc44a849f003a0c0c2368c75111a001444784c10f0e007c4fe82351426147c1068421152e0a0c21b8893194e2ea41bc8c8717f221dc1f7802b00722c2c44d8be30ff6101424581d90b1e093c0bd8ac9019605b42c58adf0f5e142401185430b7e2e7c0f782b717da0e4460085bb0686068406e856d193e1e4c1dd82d5057605640af86f1001d00be015888d113612f4448400590ea0014025840500390096012888c8053223444a85f30ec6122c37686e70dd616e42d980cb0081005e44d88570dce1ef2002c01d080a223444d8895091600d400e887507de22443b185f30606224c43b80150196001437686e70dd616cc020400593fa08d4564809f112a007401a8029113622342458875112217cc25e889310ee00540b6850b002e2c2c3fd81d90196123c0ba83ef035e00e4181846d18ea006c33b876317f22f8c643803b07c614e412e825904761db4611873f040e020465380bb150a091c2c584b902f600bc5d48509000a06e45ca81590a76118a01dc88d1136225424585f30196123c33b8763077221c427981ed020a03e429885470882049c088803b0262021427584d1105607cc29d80010392171405d804f055500be1d382f503d20d2c0fe802f009100560d7830307de22541fd80150f1a041412f85550e4a044c3b6818e8053226c370889310ea00d444d801d111a22443b186770052011c0658175007e0f8c01e4047911a226c43b8029112606bc00e830310ea063c099812f07b501161c483f10d1900f6045825904760a34149879b007900fe446889b112a122c2f9848f0ec604143cb8871082614c42a38723022204c409385c5007d010608286510a8e20aa01fc20f105500f60408656807704a40964035912e00740b683f7112500a605984c30cee1522002cc8718ea11b400240279056009621d8608803b21d444f401b804a00ec44a816d112e237c065888d10ea22442f9801b012a012c44d401b912222644148665112a22342f98447004a00ec3b48027003a006c0148035082e223c00084c30a6a0aac449804d035e02ea01dc875113d00a644a8899111a021c44885f3105600a2012c02510ea227a00dc899111a130422187690cda006a01bc4c10df6132200fc01f111d00d630d81610c0a0952012c875004900ce0b582ae804b2254012889b080a00ca00dc899111a111c2f984b3003500ce1ee824b05d9) (ReplayFast.packedGroup 3 0x64498021035e223444885f311361d8c4fe82350162108424580050036003c50a801d112e2b7c352849f10ea11f444f800d09861314263882b02aa19f406b8001002e18ec43c87550e9e308c003801907d600ec065817500461abc22484eb0a6a1f02003cb0b13fa02c456484e10ef231d4002889b111a131c26281550c76227c3fd8763046a10841bc889317c6006c5d4801f106e13e43218b950d761e3c21786d1002616d40038ac9152e002a003c5bf00122fe4003866f091e032c00a400d800a224400e889708fa226c43a800f1126008444685f30ec6122c00d8609004a0dd4093844901ae21e40178821001a)) (q (ReplayFast.packedGroup 2 0x122c0938415000a11f443a80090061002e000889310ee003443a800a801b000444984010612006c006817702ea0112006c00108020c24447888d09821e1c43a824e8017100409a8897056206a41fa8171015e001c2864009911a1d8c373802701ad000644a88770001001e0bb80ab031d000600088750055) (q (ReplayFast.packedGroup 1 0x400d889310ee100409a800d035e001c00281750cf500164498877001a000420088910c96002c1e9888d000204d42008037112a22342f9889b0ec6) (ReplayFast.packedGroup 0 0x112a000400188928003000443a889e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000800080080000000400000000000000000a0008000000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000800080080000000400000000000000000a0008000000810100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000800080080000000400000000000000000a0008000000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 87, 101, 103, 174, 207, 219, 235, 251] 0x8000800080080000000400000000000000000a0008000000810100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
