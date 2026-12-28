import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea35462895)) (.fork (leaf 0xbe15c2781f) (leaf 0x105603262))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3345686d)) (.fork (leaf 0xfa1d439855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd1d9c244)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21a432829) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e27c4788b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xeadce252)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f636c6985b)) (.fork (leaf 0x1ca1d436865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2f4568a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdedb624c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ce38c638a7)) (.fork (leaf 0xe21bc35867) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x14620c11803)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12e8ac)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a859)) (.fork (leaf 0xe619431843) (leaf 0x133836))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63cc718d3)) (.fork (leaf 0xfe1dc39867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd8daa248)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x125643274))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb9d6c236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x5602c)) (.fork (leaf 0x13625c49883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf25dd256)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1922a444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe45c1380)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021c436831) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc9d8c240)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xffdf825e)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be35c69897)) (.fork (leaf 0xd619c32863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de39c5786f)) (.fork (leaf 0xfa1d432835) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xde1ac3182b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5d64234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f478881)) (.fork (leaf 0x12223c46889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee5d53a8)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1bc34867) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14624c41803) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe25bd24e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc3582f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc658523e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfcdf23e2)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be3746d85b)) (.fork (leaf 0x101163) (leaf 0x10de14426))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdc5b124a)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1da1b435865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11d88a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2102202402803004)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe75c738c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xcdd94242)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x102dfe260)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c69857)) (.fork (leaf 0x1021842e851) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x123816)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e6394718a3)) (.fork (leaf 0xde1b43584b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11a804)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xecdd2254)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f636c5d89b)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x20220438841) (leaf 0x146685286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe05b924c)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de39c53867)) (.fork (leaf 0xde1ac3384f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc4581300)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x15222414809)) (.fork (leaf 0x1b22644a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfbdf025c)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f23646b899)) (.fork (leaf 0xd619c31823) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12589a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xe21b43582d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbcd722e2)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x6704e)) (.fork (leaf 0x16a2644a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe65c5250)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcbd9031e)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1308b0)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe61ac32863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xbe15c27847)) (.fork (leaf 0x1722c454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ea1d432835) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x124818)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3b472865)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12363f272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb7d68236)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x85)) (.fork (leaf 0x16224446889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf05d9256)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ce1dc34867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc7d8830e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfedf625e)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be36c6985b)) (.fork (leaf 0xea1a432825) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023e440879)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x102a03) (leaf 0x1438d6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdd5b324a)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1b43282d) (leaf 0x13c848))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc0d7a2f2)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xf85e925a)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6789f)) (.fork (leaf 0xe21a433849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728e3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2444788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1298a2)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1da394668ad)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x103e00260)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1be17c2b81f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23bc738af)) (.fork (leaf 0xea1cc32855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd259d338)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce39471863)) (.fork (leaf 0x1d21a432829) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023f47a8bd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12a824)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ca1b432845) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee35c5b897)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043e841) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdf5b736c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ce38c53867)) (.fork (leaf 0xe21bc3582f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc357f2fc)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12222408809)) (.fork (leaf 0x114197) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe61ac33863) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e638c59873)) (.fork (leaf 0xee1cc33857) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd9dac248)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xe21b435865) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xbbd702de)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x5b036)) (.fork (leaf 0x1a62cc49883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12c8a8)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ce19c31827) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ba354668c5)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13623445883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1288a0)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcad8e240)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c629c51883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1005f93f0)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xce19431843) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xba15426845)) (.fork (leaf 0x1722a453889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x114a27)) (.fork (leaf 0xea1942a835) (leaf 0x141852))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd5da4346)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xd618c2582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb6d66234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023c460881)) (.fork (leaf 0x16224447889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12b826)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17a2ec568ab)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe2dbe37a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc758723e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12f8ae)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f63746d85b)) (.fork (leaf 0xca18c22825) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2b4558a5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e43b859) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbfd782ee)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2402803004003004)) (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf75e725a)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be35c6789f)) (.fork (leaf 0xd219c32829) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44888d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe7dc838e)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xced96242)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x151872))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1035ff260)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3646b897)) (.fork (leaf 0x10218428821) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de39c678af)) (.fork (leaf 0xf21d432855) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd45a1246)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e639c718c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x139842))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb4d62234)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023fc78881)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xeddd4254)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13583a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17e2dc578a7)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe0dba24c)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ce31c53867)) (.fork (leaf 0x1de1bc35867) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11f80e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfc5f13e0)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b235464859)) (.fork (leaf 0xe61ac31823) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdbdb024a)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c718a7)) (.fork (leaf 0xda1ac3284d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbdd742e6)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x7506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf55e3258)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de39c678c7)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x112a23)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe6dc6250)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61cc31833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x121892)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1025fd260)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd619431823) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22e454889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xf21dc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd7da8248)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea39462865)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb8d6a236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x87)) (.fork (leaf 0x1a22c448889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf15db256)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ce1a433847) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15226444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea15429845) (leaf 0xe3dc037e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c43786d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x120810)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13e25c0f817)) (.fork (leaf 0x11219b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xff5f725e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xea1b432845) (leaf 0x110619268))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12681c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d239c63867)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x102145) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf95eb25a)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21a432849) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb0d5a2b2)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x19e27c4888f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe9dcc252)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1da3945686d)) (.fork (leaf 0xf21d439855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x131832)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea35462855)) (.fork (leaf 0xfe17c2b81f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfa1d439835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d21a432849) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19e27c4788b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xeb5cf252)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xda19422825) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043f841) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdf5b724c)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce38c63867)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x111197) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfadee25c)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23646b899)) (.fork (leaf 0xe619431823) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc69873)) (.fork (leaf 0xfe1dc39857) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643484))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba56d236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x5702e)) (.fork (leaf 0x1a625c49883) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12c828)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc5d8b3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x11e23445883) (leaf 0x1458da))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x128820)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c428831) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xca58d240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xba16c0e81b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xffdf83ee)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe619c32863) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20230440841)) (.fork (leaf 0x1622a453889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de33c5786f)) (.fork (leaf 0xfa1d42a835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4246)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xde1ac2582b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xb6565234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023e478881)) (.fork (leaf 0x14224447889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1a433847) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1622bc568ab)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe2dbe24e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc6d8623e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12f82e)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea19431845) (leaf 0x10e615266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5582b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdc5b1360)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de3a473867)) (.fork (leaf 0xfa1b43584d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2644b893) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12d8aa)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xd219c32849) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x19a2344580d) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe7dc8250)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xce595242)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xea1941a825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x102dfe3fa)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c63897)) (.fork (leaf 0x1021842c821) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ea1d439835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x123896)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e639471863)) (.fork (leaf 0xda1ac3184b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb4561234)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x148860))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da394568a5)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x12622c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe05b9370)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c63867)) (.fork (leaf 0xde1ac3382f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc4d82302)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x19222424809)) (.fork (leaf 0x17627c4d893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfbdf03de)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b235c4c859)) (.fork (leaf 0xe61ac31843) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762b45588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1dc33857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdb5af24a)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c718c7)) (.fork (leaf 0xfa1b435865) (leaf 0x13b846))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbd5732e4)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x72064)) (.fork (leaf 0x1aa2644a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf4de2258)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be35c678c7)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19623c45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe65c5388)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1e61cc31853) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x121812)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x101dfc260)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd619431843) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf21dc39857) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x124898)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea394628a5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13a844))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb8569236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7)) (.fork (leaf 0x1a224446889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf0dda256)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xd219c23827) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe3dc024e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc8589310)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbe15c0f817)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfedf63ea)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f637c6d85b)) (.fork (leaf 0xd219422825) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2c45688d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239c638a7)) (.fork (leaf 0xda1942682d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc157b2f4)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf8dea25a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21a433849) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc738e3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x19e2444788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe95cb252)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da3946686d)) (.fork (leaf 0xf21d439865) (leaf 0x13866927e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x122894)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x103e003fe)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c69897)) (.fork (leaf 0x1021842f821) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23bc678af)) (.fork (leaf 0xea1cc32835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1b435863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2ec4f89b)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x2022043c841) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdfdb824c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1bc35867) (leaf 0x13d84a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfb5ef3dc)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b235c64859)) (.fork (leaf 0xd619c31843) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xba16c2a853)) (.fork (leaf 0x15e2b45582b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e634c59873)) (.fork (leaf 0xee1cc33837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12581a)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xe21b43584d) (leaf 0x126645274))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbc5712e0)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x5d03a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1bc33827) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da394668c5)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13623c45883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe5dc4250)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61d439863) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xcb58f240)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x130830)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xce19431823) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ea1d432855) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd65a5348)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b806)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5)) (.fork (leaf 0x1a224447889) (leaf 0x149862))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12b8a6)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1a433827) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17e2ec578ab)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13224444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe35bf24e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xde19c2782f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc758730c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfe5f525e)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xda1a432845) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f4568ab) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021e43a869) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdcdb2362)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xda1ac2682d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc05792f0)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf7de825a)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21a433865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c728e3)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x19a2b44680d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x129822)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1035ff3fc)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c4b857)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de39c6786f)) (.fork (leaf 0xfa1d432855) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd4da2246)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e639c718a3)) (.fork (leaf 0xde1ac3184b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb5563234)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023fc60881)) (.fork (leaf 0x11318f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xee5d5254)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c578a7)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x18622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12789e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11f88e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfcdf225c)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23646a859)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x20238440861)) (.fork (leaf 0x1762bc558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee19c2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdbdb035e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c71867)) (.fork (leaf 0xda1ac3282d) (leaf 0x128649276))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11d80a)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x79072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ce19c23827) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1a233c668cb)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19a2444688b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe75c7250)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c54869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xcd593242)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xda19416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1025fd3f8)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1c61ac32863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xda1ac2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf21dc2b837) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd85a9248)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb956b236)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x4e01c)) (.fork (leaf 0x13625449883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf1ddc256)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ce1bc33863) (leaf 0x115623444))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x17e2ec5b8b3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe45c124e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021c437831) (leaf 0x133e604be))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x120890)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xee15c1b817)) (.fork (leaf 0x13e25c4781f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xff5f73ec)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0xea1b432825) (leaf 0x110619430))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2b45288d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12689c)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de39c71867)) (.fork (leaf 0x10216d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11e88c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12e82c)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21a432849) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb155b2b4)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea5cd252)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21d439835) (leaf 0x140850))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd159b244)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1318b2)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27a619983cc93bb1d2c4a188a0939709544d3425184a2269a31bc6370c7a1d5a4e4c71d0de9271e4d2869912c61aea4e2c7f50a95270e4d4831514360c4218ac315135117ee34c89ae827704ec2fd89aa9383107c3c289ae85cb104424e42df85ca0b7c2a449bf934a259435d49bd8aaa1a442f685e6936f252449549b5934a050c11549b39346182432c49b187460e7c2a6499b8c4225ca4ccc1b7134525de4bb894111fe261a4cbc59312fa24244ad898a932b1ea453687ac932726bc4988a75125926464cf807d04c203a24c7c88d111e152a4c6c7b90f66153a4c4c961135d2616429884d137525ce304888f0bcd25c64d18663149e19724b7c10d021e1532445c41f111626aa3d5c7ab135125761a0833d0a91249618d83210a9924867198e428c23184464c48cd8c22325a465c6111929231e3088c92917b184464845958b2a2eba457c595175922762ca8baa913716545d448998b2a2e9a2d0c5a1174121ee2d08b9e906f16845ce482f8b422e6a416c5a11731168e2d18b829027168c5c0480f8b462dfa404c5a316f91ff62d18b7a8ff31cb459147e98e5a2c823d1c72d163d1e863968b1c8f3f185c580461d8c3a2bc23cdc61d15dd1a3e3478ae28e631a3c57045df95a61cc42ef8ac48f2b1cc456042bb932e0aea3c2c9610ebe233a3b2c091080203fa3b0c7df0fd20fdc1e247579346198c52186608e93174c4c186fc8e870d342a446938c061982313c9a909920b2c186461b8aa616b43f085a68c3332ac65682cd8ec20b344d44611991a155c647460f8366268a2f2c0ff00b204122e3caf900fe2bea2d1cb770aaa2de22d0cb95172e054630789a302a218444d2459b970a27c45c3417f97622ecc0bac17502fe268431389a28b2b2e8c2af8ba481e703cc5a740f781ee2d7c5a7859b01ee1cac3968b5f0b2a2c4c5918b3501ee2d8459f8b488b372c9c4f48b288b2b2d3c58489dd161503de3a180f70e5a2c943958b170d262c1c30e8af70b4616842e385e50c32166c2ca8e411c7e2a1a2cac5951529166e2cd8aa28c33186455645e58bca2aea2e3c5c7159516862d08ada8b47186c57440f78e5a1cac30b861d0d1e2ce459d8b2716522c8c5898b1516122c0c5788ae301ee177c2d18ac3158a2afc5598365156103de56980f715991d0e59f8b4c8e631cc4557855115611cc62d18ab28e5b2c642ae8b1a8e57185c3498b048c2f1cac39686170bbe168c56a8ad7159e2b0c5628abf15660b74558472d8d1e2b92395c61d15e51a4e349868f0c362b9a349c61d15e91a3e56e855915bd1876575855315d9186e2d0861715b116862e385a11591171e2f285c71571179630c85e51555186630c861b1c7e38f4542461b8b2a2a4a30cc59b1541185e2d085df158d16862e385a1156d171e2f285c7155117962f286171c7a38ec54146178b2a2a422f2c59b153d177e2d085a3156916862e385a1154d171e2e385df1c7638e454045df8b2a2a3a2e3c59b1539168e2d08aa50b46171c71b8e3514f9171e2ca8a8a8b47166c54c45a18b42168c71c8e3714fd168e2ca8a8c8b432a6c2cdc99b152d16564cb8a888b27002451e800a8b1b002451d800a8ad3002451c800a8acf002451b800a8acb0024517800a8ac70024509800a8ac300144e580068abf00144e480068abb00144e380068ab300144e280068aaf00044e180028aab00044e080028aa700044df80028aa300044de80028a9f26744cc89b68a9b266c4cb89b48a9726644ce89b28a93265c4cd89b08a8f002c4ca80088a8b002c4c980088a87002c4c880088a6f002c4c780088a6b002c4c680088a3b262400544e5930a002a271c973001513864b8800a897325bc005448d90f6002a23ec765000d118e398800288c31cac005445f8c3a001a22ec61b000d116630c8006887f185c00344178bca000a206c5c7000d102e2d18002880f168400143b78b36001a1d7c595000d0ea62b4800286cf159c00143658aca000a16ec56300050b6e003856100090b66003855f00090b5e003855900090b56003855700090b4e001855500010b3e001855300010a96001855100010a8e001854f00010a86001854d00010a7e001854b00010a76004854900150a66004854700150a56004854500150a46004854300150a3e29a8008848f138c004423d881a002210bc2dd000906a616d800482c70b64002416185ae00120afc2d500090576169800482b70b3c0024159854a00020abc2a300010556150800082a70a7c000414f853a0002091c299000104860b18004823f0584002411d82be001208dc15d000904660ad8004822f056400240d382ae0012068c1550009033e0a98004819b048c00040c982420002063c11f0001030608e8000814f046c00040a382320002050c1170001027605380048137028c00240998142001204ac09d0009020e04d800481030264002406b812a0012033c06700090196032800480c7018c002406180c2001202fc05f0009017602e800480b7016c002405980b20012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x88c4d2422984522692187c30f1351128625089ac969322944d54b47914e26aa324c6491341190e32189a08c97192c4d046458c8a2682454c8a91355261e2c68986862f0c5c4d44b43861a26a2496c92d135d24c649889ae967b164c4c54929925226ba37cc6f9134d227e44f89aa926724cc4d7492f925e26ba567c92b135d203e12b89a684b309644d346fb8aa6169a37ac6fb134d1a3e37a89a688f71bc44d3447988f211ec4dc4577807e15dc4d040b3901e02cc5b68b6516c604544cf40b3959e267c59f8b430d1e2c9c0598b289677076c59cc27d04b52cde4d386f314ae1bda599c19313412cc617682f50a912cb64d789630d3229ca591c0c3017e1522590c3df10a20f2258ac9a302f605243074b11850a012c07f4b0f97ce19b45f44b0d866626c41c049dd93ba26aa585c41d0a912c262c985408adb15443b985850ad91a4e4d186650d252b4624f89ac959b2b3456847f98ff2381a57ec7f91c092b3e5678b588b8f171c57e4b0196162c3257fc9a501220a14110465b8cb6268a4f9c20913e6083257cccff0646340257bc55306822c1a51ecc370da230e24f5c9ad095e028c208849e904335344108d4e93c719cc0ec854f0ac215324a0cc73050631c2487cc45188e30dc61c8c2b141e308a3d1ccff0f76340235dc6bb13491cb61e289e3079d1cae4cf80e513c2038a390c71d0de118b62e986f089ab1c0c37940a389aa243c4d440a1814602843074617931a2bdc2a741bb8376268a26bc2830e2e268c26b80510c1d168e4a0893b1375168619983ca851b15c43c4428385060a3439089a285070a0c4d3459b9346183456445958272081a189c313135104ee2a8856c827304e409d89a082af03340ab854882ff28f44d241098fc21f742a540f78206276c08440f387420e744dc40f199fe0cc468040cb8b3627ac2ca85a10c3a2e4c2d1862d02fe03dc30b872b0e5a2dcc5b18b75164e2cfc0788b2716c62be4065899e81e32c0458a80f3164e2d8c0788b0881e72c8c5888b21166e2d240798b5a82ff05fc59887a28c5b2cfc3168b4916ba03dc5ba49eb82f22ef22cdcbd1179e27ac5df859b178127ae30e8b8f10f622bc409c1791775187640989eb159e2d7430e862d169527ae5b88acf16ae2d3c5b78b6513d62d8a567c61d0f472cfc5a3468f8bbe2cb230ec5df02fe2cca2efc7a3159e2bfc30e868f159a177a57fc5c715fd2b3e5858b0e959b2b340298ace966b31fc2b18c80964b32e42b08cba963f331c58f8cc705e6332258fc9a90eea3322589cd81080a35fa53eca7d1356376447d8dd694fb375c2588dd88ff31fe470189471c011fe653e89aa8fd3388c2c68e248f3f38ac2c98e2c8c5b05fc59b87f916161cac589417f8fd205fc2e3879e82ff2c2c5884179976205e45d8817f134e18b45d9417993422ecc0bc89ac844308844d24b1d934a183438b86c2963726bc51589c512512c2e584809316152c6667c8d0d1a1e33fc6808cf3144633a258bc9a50c1a1c5c4e34b0780ea01ba582c9af126224cc3fa8a2a836f268c0d980d1036d2c0e16382ed054d2bee4d787df15d12bde3a2879095eb269456d8af381121532539c9af125229cc498474386921d0a115c22b13492bc64a389aa95df0e3c0ae83948c8f191c4d04aed93521004026830c82eb05d431689a6928f251c4d74aeb83ba077c2a44ae9928621fc499426b8e1609ac4d04ae793ae082a572c23102620832571c96f0a9a00e40774ae183be01ba02ac23103ba049c106405380aa014c4d14adf88e611d42a647d5895212d44dc47cb8f961f542a748a1914226aa56ec23104512b6e110822701a62b66119854c95af01f40724ad584c209bc3794ad39b7e23946e04207840e274c10544b1896226b2565c13308952b2632c89a2958f26b424f8a2109311626430886d1375015602a85891351222e4458498958b15844b74ac391162a5a4e2c7f713892b064d386290d421bca55dc7770a952ae670485331c152ade4d387190d321bda55ac51506ed2ace4fa81b88db71b6c4dd4ab18eaa2a1c474c8e711d226ea018c031133d21c618889a88e5321c43944aaf97da300a556cc37046e30e2555c86f10952aa64d386230df52a9e4888a98954b1d7c48687a69547269439285b90d3e28da550c253134d2a7e4d289630c0a1aec36185b908be2a724fbc9a3037a27dc4cc4a9d92c6263c536c8d314da235a54dc6290e9b17bc2f347298e521d3254cc9ad092e28c424d4a97892e26b254acdeb0ace37b2505ca0b04a52a4e6a683a51a9d2a464ec8102951f24b45318932944f0f2451383c4951b348c69a4a8b9b1615946c64a079c1a281a544c6c5134929d653a8e16940f29d470a497d8c4218244de474d92fa262a12ac9a704aa281c12842b985721d344d54a8791a229ec46a4a37946e2692542c6890bcd2a0e54089ac942f0dec50b837c8ccf188c38886670cc12a064d184d3133129fe333866b137511de6df84771b8129f670085171c05290e3d78a430f5929be3c48a6f0f0d29d670885691c25294e30688ce947b1c9451b4a3b8d461a842a54a39931e24a251bc9630c1a1aea517c6f514c61bea515c69f0d3a152a50dca2b078d06f60de89a294271964529865a941b1ed43db89ba8897112c50b844c8f4f26a43d38a6f0f490b9647c890105ca26aa4f8c4591319) (ReplayFast.packedGroup 6 0x268c559899897cb145c5674be385ce02dc5e147418e8216aa585c41b16152f864cf826715ad2f6e3898701145d2f6601980b702d62d6a5ebc99f04ce01c45ae4bd185620a9a5e7c1c1038a26c20b7c16902de11ea139c26304e61bda5e6c9a1097604dc4fcc19113f22cca5e5c1c1038a15325e4c07d06ed2f1e0628add87ee0f424a3c08f00e22b7228bc9470a2e26aa5e2c9a104ce04ac5994bc3806a06045ad4bbd8b961bea5ddc2f705f215225dcc99f0aee215c56b4bb7910e22242a546d3941a1b4c4c64bb5910e1d645b84bb39526356a5c5c9a70c461c0c37c4977934e18c42eb847a8e1b0914101458d90aa163438689769713267c07689d501cd231e6cd8d77118d2e0e6948d42970334a469e4b7f9a0a346a5bec61919dd2dae66c8cee963f336467a494192822c7a5b4cc3d18a12d9e61e8c5696ab22646134b539822309a5a8cc11185920b64168c0296832f145ef4b3582f22f62592cbc517b12afe55f8b8b1ac92afe45e8b891aa922f645e8b831a7d22f645e8b811a5522f64178b7f1a3920be3cd8b351a0d1e6e30c8b2519e1186630c879b105e22f465146198c32336a3cdcabd0f362df46344abd95362da46294a9b950a2d9c61f4a8591322d44614489991322d046094899905a2afc602482d89aa22645f744d582f220b45ed41798ffa05e45e342df82fa269c0b6818309aa2682017c00f001a154402682df005d0b9617289ac93c719bc0eb89e29243269c318871d0b9e1bc2398c62f1106155430485f1150914e62aa88890d422a6a25fc539097d0af629c82bc8bbf177c5a98731157a2daa3fec5df0ffa24845aa47f996021fe25d8cb130ff12ebe6dd8dca975b36f46e44bab9b7637225d4cda11b612e9e6d08dae974b35bc4664ba39a9635825d0cd491ac12e7e6a58d5e973b35246af4b9b9a4634da5ccccfb1a212e5e67e8d10972b33f46894b93913a3392308cc5d0c212e4662f8610971f30d46244b4598663122597cc3518952cae6058c1c8197032c5fd48af81962fe22efc8af0bbe2cba457cb2b16891e7e70d879e90f738643cf48139c32387a059c0b317c51e560598be0819702cc0658be48c3b1e545e440b3971e204c457887b016618745c84b8f8f2a2f325c6c79517951e7e70e879e94eb383c53a47f99bfa1fe257ecdf915f92c066ea8b009627374c5804acd9ba22b32466cd7d1199232e6bd88ca951735e45458b131b092a2e5458d90971735445c4cd3b1707349c5c0cd1916ff340c59acced164b186466b489d9952227244dcca7113520de6528836963f32844174619917a2c7c5928c9f0c3232ba592cb2519792c7e58f8cca8c2331bc308480998da20223d0cc6b0f412506633879a917b2df445e8b3518ca250463a4b35966a320a5becc4f16d330ec5b3cc2516a3303c5a0cc01157f2fac44ccbd7105b05e45e147fd96d21cc20bccabd02f222644168b8916ce1ff20bcc17917692af65a8892196562d022e3cabf0b8d1fa655e85c68f3f24843cf87e91c511e7e3cf8e30924324845be87e91c4d2df63cf8e2e96032c046f48a7d1bbd2c0654a8df2959b2b346f38a7d1bb92b3654a8df0919b23345898d88919b2a2c6ca48cb91962c4c6c348cb9516364a463c8c71626360a463ca8b1b1d227644e88c70c3232da463cb251989227658f8cd29137226c44e8619196922765928cc291372c7c6684837906e226c30c8cb291372c946604837963e333a417c82f106e18646584837964a32fa417cb1f19991846308882f128231f2417cb35191520264668809128231ea404cb3519111e8646587a1128231e23d0cb35190d1e6e463879b128231da3cdcb3519091e563ca889d01662e3441b479582f22ee2398c731113620bc4048b8a8e6305e45db45c78f422c042e3879b0e621e5456648858aee267a20fc41f110a26aa5bdcde10146378a56dcadb13492b862a9808b15c104962aa817b029204922d5c5570ef61d6c39a45a78aa616ac2d34b798aa601c40374b77934e1c743164b038aae2c0a583c5530156022c0374ae7846204c45738ae495d303140f8827d030a096a3a6c5550e992b762a98ae0959726ac23a8aca954b2ba44d74a1d934a050c56e49ed8aa601cc19c806e8e53164c39449db954a26a24e0c411138125ce2aa8972933715544cd461b872a28741cb4541817a154c046833903ce2c1a1fcc5d50d16186a1c9c4cf0b260fe42a041978732276c1c94195934206544f6819695232a44083497d911e25f2521ca431351199e33389a2945f28bc4d340a98aba02a232ec65d1345198e33189a28d871b0c4d24b758d7e26925b9c6c113491af635e89a48cbf197c4d146618cc2268a326c64d13412dc62ab87349233159c48c48a3914626aa3b6c5610ed91e963d289a88a77163429d4b6f81d2267a37bc6f7134d1bce37989a6932f21b44cb42a78aae0a9a4cac99513511ebe3d789a88f531ea44d44b6d888e26aa5b0c55502492d7e2a9806e81c7038c4cf40ed81da267a5aec0e5133d039e073899e81d703ac4cf4b5b8aa200ba0dcc1b913452d6622789aa889311244d5444d889a26aa0b2c55f02c906d60da89a28337066c4d04b57832a2682034c55900d106460c889a0969b065c4d04b4b8332268224cc4991359127624e89ac8937126c4d645e78aaa179a112c2251349089e11389a48447))) (q (q (ReplayFast.packedGroup 6 0x412677c9a7017233ba6c9c333017236461f98d0483af2f9c5f481d703b215326c7c4011b1b02441c74d8b9666045c5ab4119840a04641044d658222044c4dc4217842e153268ec08f13d928e64d7896314711ff65b187fc9a37173c3158583187532ae655837499eb01f46b28515195728941bb43b595220ed469b49c98ba62722647cbb71825322e15c8d1d16e12e1e5bd8cab170e343c6908d09191d315e5bd8c8a974b32ac5d248c7970e32ac4634a8b99562a2a5c6cb851719250664d89408c332e1464d85c70c3233d241bcc9b106d2a6e5c285c71536315a44dcc9b11352e4e64d8b928f2b2e143ca4c51970a1872059cb8501651e6e5c28c9b0b8e1e6a5bec5c7170a326c5be4b55970a171c5aa4a85970a171c54248bd8b8e326c5c288bc905f171c5c28c9b105e346a59ac5c7170a2cd255ecb850b8e2af2616c5c7170a2a6c628482d970a171c41644d5970a171c26a47fd970a171c3fe45df970a171c2ef4899970a171c44c8c2c9657032c5954bb196f62ec23fccb7b0ff135c65bd8acc97532e1c5d44ba7970e2e9a465ccab119523366558d71119936265c38d9c9b0f2e1c6cf414d829a2d8202fcb3300be2d2a390c721134d36160ba89a102e626b26c1c185030e15226c0caad188935fe07589cd16dd07ce3ad81f29afb1f943f3854a9af7132c0a5860e9af3258c66dc94319b535de05881049aeb05842a64d73934219345258646836b06d44ff81bc979b268401e8267179935be19989b1142d359e4d684d303022a5a1d5c9a90b0e24343d243a7874e0eac4dc4d6580fa14541ba4d61935e1a644b289289abf1a644d245a187b216826acc9a512c618343614d5587b2285a665cd251526332a378c9a70d32269c55b871914aa1bc26a8c87f17de2d1a6a5c9a704fa02bc4074d498b8e2e1426a8aaf105a2c3c5ea4d43893228d424d4d3f84ce2d7269ec77d1a77219c4254d37933e039c4e980ea9a6b04dc69a4cb58a2a32d269ac03d09760672695c9a70d1e1be42e78a3a9a5333ac4d48d0d1a1e349e57c8cf319aa33724f4c3d913d1348e6848d0b15f233545b5479f94ea2bf4503879e998f1c6434b8cc69a3b1dbc3b9854a9a330b9c688c3db1437286c1e448af80fa267a065cb85115e34645e98d131a22032a68cc7950195344e0e48bbe970f26b46cb841f1b312e165c28139170d2dee5bd89ac8b8f171c4cf4cab9956267a3cfce210f3d344630e80b28ba317442c08c3a9a0f268401984af008704dc5994031808600c45ad43e187c20f9c4dc43eb87d60f425b2ccc118d61532162c2c5073e065a5b1cb65022a2d8a23ec47d11ad34161ec83d08b9b17342e8854a8adf15bc4d24d03809a33f60198b5a808300c40208b5a99f7269c0be8cf184fe0952258c8fb096226aa509ca13134511f623e88ce99df269c1318173139533b61778ce587e61cb208fc11f0a9919964d186650c021d5a652c98d1949323e68f8d331a8a323a66cccd91349336e43f892c99b3258c6394ca399461e42194c3290a99335e0398b0699a712944dc4c95934e09ec64a4cd18cca153a65ac07d196907565f381d517d1333e61b86d9187133365878bd51649332e6968cc99a82355a663c5b90d75177e59f85de8fd315dc5ae45c78fd215dc2e34cc5931a2992661ccdd19e519e65f3867917d101765b7805d16b9330603c83a3142d07265f381c917d131b64d0854d179600dc6364cbf9346180c46b845d0cc132f64d085f30cf2192a65dcda71b6932e603b8ade994f268c2cd860d194d32de6068c14996b04dc1024cb3820e2bbc4b74cb1986e1b7461c4caf826e11320f9c73b16e107c60f881f30a9132b60f281e70a91327604280a89937326c15c8c9c995735cc1f48d74995325bc0734ca7875e1982647cba317662e946b58ba71196323a64cc6c9193132962a786170e8a328e51f878e98e726943658c729943179c2a54c9f84fe03fa64cc6cf1375325e6a28d5a95e326b41778af0992b05f41284753935226342a787530f5d324e1ec83c6992305942a64c8f9756367c6458dab191b36dc6e24c8b97622b3453a8afd1913204c503887a990f1b342a74c85982a30aa532c78b14ca1e32641c5710a9515be36685b716e5117e2b7813a887f117c21f86c2876f1e241db8790990326b40b98c7f935a12bc5634af1935a05f42698a968a3314645784c7d818a09f407f4c119822269263dc703155131e605a80b70a9131de05184d30f49089e11289f5044d31d62a58c4f027514c6298892898e718143614c718e0631be31186fc98db26845ab89ef033531ae15a839f06fd31a63518c3d187628ea36bc185030e1d0a369c98d0dae1b4a633c63302e611ea632c47b14aa1bda62fc9a3121a166a62ec26b04be1bda629c9a50462050c5f54c4f8c6218bc2a54c4b82e21522624c3f701620f4261fc27b04b530f631586290a9530ee2b8813a928f0d3405a8946986b04ac0b38b60986726941198089044930a65918adc984f18a43a64c258a9e26343aa87ae983b2204441854a98271cf45b84c118b6a1b34528ca8914a22dca3a0c8810e81145e28b892e981f09b44dc4c0580be018c0754c038a6624a2600c1cb03a226c25fdc2610172076c12d4bf98a922bac0924bef91c2238c2a74bed8b62169a01dc9a1038a00ec0ca4beb934a08a44ef822a9567) (ReplayFast.packedGroup 6 0xe3a61fc25f187d3abe17784d315312c6667c8b18936f26bc3ef89b69d5b014464f4eab935e260c3f689289043208469c4cb7988a243c51e8cb692bf26bc34c897f12be24ba30bc98d0c2e15d45324ea98a2a0812753c519128a081220fc41f1359394e4d1857f1ca53a965f3867f17d13a8e5568c409d431df42c287a498f71a044d387171b3e292463d4e9f9b7e37044778dec81e333fc68080f106513a76331866100a6028c5a14a3f947e192a74dc13910fe2772334c7010e1226ea32ec57f0cd2197274cc07701dd2b6603b8ad893a322243a6423593063852117c235045e26e2189c9a9062e27441894e9799fe1f2c6804d178c16179a631c34f125131865f5823115e92fd604883f7071d2ea6631826f18c102ce5d480b314062f72059c0b317e9280e5f38be917aa280c5e94d159a2e0d3c68a4ded9b7e37b46e04e95976e3282749c25f018a05cc59d4e918a32250c1bd4e8f8a3224c20a6c1dd08520532746c07d04ce0814745ca0504053a264d0857704ce066a5dcc78d17721e42743c85110ae38940b0837688bf1de422f4e8582ee340a741c99f07ca00f439548a39356228c5338b46812b172c2e7854a80d7025404d806b01513a060be825a9cff0fdc2f24d8986660fcc6c44e7d97822d044d08bf117e607245e98b249cf7269c05c82631417269c50589ca9b130b846c44e79934e097c6568aa09cef1cec0848b709c3326944b1868718e6321c3614c3f83b630fa6d6c9a704c202e45504d8987aa0f3a6c3c053036d275e05c8d18841b082c4eb820c971f1f7c5c74d6d934e074e0628cfa839b07340e989b09ad30df44eb837e9aa7144c29d4ce7934e2a844f28258971f250c5304b2f8e3211ea507cb8f165e30dc61c8c2f1846283c6104c9b935625144504bf790a21f7c4254ba78022005c3a182c707e60e3a530c9af159e29844994abf99fe1f4c68048cd919a2afa41bc8cd174d1e863d088368f2b1e545fa4ba981662fda55fcd8717512a2e6c38dac918f2a2c6a98d68913b231c64d85c7170a2afa44dc89b193622746734ce39136338a670c89b19c12a2e5458d88919735b4465426f84de267a4e1c9c31c31309661289a8991f0b3c6474e75935e07ac6cb4e73966215245858e389af310746bc89aa9aa335444d54e7184c202e40be8c3e9abf14545e44d3f84fe357a2e8c6250ba134d61338d349a0702b46814573933e15c42b98d3f134107ce3b781f29cdf0fcc17083cc9af705ec6bd4cdb99b626ba5edcd79135d2f4634689ae976b1fc45da4bc397b6269a495c9af128621fc49542e985d22f0a20ac41505922f424ecc7f513b138de2b88e369bdb12146f64e6d88360cd41588b02836b06d44d14e6b8d0a16a42d986fa998f331c4d24e6998ca269a3a0c7dd0e812d065c68b409ccf09f44d24e6592c224ca731c949125d39864b2892e9cbf109c21485489cbb250c4d74e5b895a12626b5cd6b119539662c38ac89caf02e40774e5588fa153a729c6690cbd39361fd83d0817702ec4cf49cf820a273c0834ba5974a2e9a195c32b1c9a26e2040c4d5105a2abc0e48bd280d701ac040820885770ae415d42279ca211ea04ec2271349026e04c809d0411025604a809b041133463348cd09ca31a5c34a854a95b3008400f8019137e2b624a7c94f130d09ae4d3826b1c9f1a3c52f86f29c9b33fc1978d008657340467f832b1c971e8c4d44a2399fe288c680432f8f760cbc4d44e49934e188c38b86f89c8f1de455d4e45935221bc2c387a89c5b268c0be8e2c9c8709f408247759afe267a179c2f30eea26a2720c9a5184228f471fcc2b188134a628a807d041d1ff64cf8b3f0ff92c6658c8d28993b00dc0e2819c95b325bc64e49bf84622b6234fc9a50b7a1a7c4df4e3d8fd61fbc2a54e3b8fde16f437d4cd3934e260c2a58a3b0baa11ea23cc111022611e44b74c478956334a487cc47121e30846154a1993520c4c50c88709c730b1c19a8bd0999f25845524cb1999e32c42a74e378c4a15b205ec0bd16bd38d61378261139327244d34e339342098c5ab4b5f811a2d7a718c0ab015a15226f6c4830a9a23b46f64dab9b0e36aa717c9a102e2384a716c4d30c1d38ae03e8e24942b28541bd4e298bae17542a54e27856a27524f0c0ff13c20402712c85710a20dea711c9a70bae385a710c139113d27561bf89d506f1385e151829f1c2e269a525ca4b1355387e16682cb149f236452788d29c3b011c5484e1b9356250c43f8a4a9c27268425b8e1292ef25dc4d34e1990e20c5405182cd119d385e3818c3d0de5292e4518a4b1151385634c89631269384e01e8b329c23049c11882069c1f011c0834e0d8c4626826f9c09301222c5a6f5c4011bd537c609782049bdb15642a74deb9b1e0e3c6f4c093162d379e3ae8b709bc7251449a4de189a626a24ecc8871bad08a64d2822913b208926efc9a30372273c0dd4ddd8256376613382049baf1ddc6094dd5934e1a343818b369ba709bc1024dbd85061c5c6de89a481c71c2c0718039133d357e4d38283050a357c6324dd1921a1e126e5c6231391372642b885106ed30162ec8c049b3f367c4d34dbd812208826ddc2830d8525de38b89769b6321fc6d7c96112693686087899e9b3f1c5c5c54d9d8bae27126cdcd950bca2bbc2a64d9993521e8c6844d9792c624a26cac10d010e)) (q (ReplayFast.packedGroup 6 0x9bc074462d8c5a269a128c68d04a127de4fb89ae9c6738cc4d04ea19d4226a2738ceaf13590e6e1d1852f06660fcc04482cb07352e3e5c789ae99170b3c1698c8a991f0a8c6474d7b83b639c268dc41f17c910be20f842e805f02b40174c7b98f6269a3b9c7731a3531f66bd89a2882b1a54441860b184d0cd619a841495372a6c7764b69806e043c0e2804500d125065b48940967703fc63e8b3a9eab214469d4d779aca35da70ec10f1c393d4e0388b069ea325bc0814f4f84de098c379408b811603fa570c07515c130fe0b48c3e9817302c4a04f4980f602a279bcf371b7d399e4b38e669dab0a0c13e847a95373d2476a47a195361e82793cdb31356368c5698f269e9b2abc5a84b6996aa2ab45b44cc99992232a73eceb113612d365a589cd1699347e73e8c069a17342c68f4f4b92de273a7a4cf49188127be4d58b5913de1122597c095165d3d2651e8c229e833d044a04f4781220a144f04f4587ee3b3a316c7190c593d0e5458db69e832d4c5b441b18362327a1d5c75b075536666db88cb1b55288e68f8a231b313cfe6798d089e7b09d4656825a9e7702ec05c847a9d473bb47514cb990de17345fb4b878c222e4c5c34479933e11d423c8cb898b331644044f3997e2301a684cd091a3d34464df8b0d8a9a01dc10145b3850a1d92170c2e11a21169e2d985a6940b01f45864223940a088a57fc9a503ba052457f4f379e4a370279acaaf182d066e095819a9e670274798caef137d396638e8e5896a72abc5a94abf99fe340455f87cf13753cbe66f8cf29e5b2d4c7714d239a12347c69642118422084c1c74cb19a46347a62aceff0ac232c25c3cd39185e32dc62c880919c230ac6208b9719ee315468687a11a4233745cd8cf3170d3bb660b8c211c8230ac7764af387320e541618af2974b31543d0479f9a8a2e8c5d98ba51ad62eac6d58db71b8a35c43cf4e55858e0a9a55ecabd128132fe65f8e549e5702fc04680fe9e5320dc4658f27975636ac6468ba89e4b120c242854c99e3269c0628cf09e47268c38b8664997334dc4cf803719721dd26dec2830e2e36f44d28a050122088a68cc0b11a31197632e89a29e4334bc6a08f1f9526355a78ec087139d0ba602580ad05d13c6e04a854b0b0604ea017c035005d2dfe04889e096770a0c23d4ae382322b8a2bcc0af04c22cea22fc57908bd2df65be879b16fe3c6657c8cd49e2f0f7429d4f1596d62dfa789c73b1bcd30b661689aa9e0726147814e678e3e2cf2128c9a703c61a1c73382509e23269c34c8e489e1f314c57a495792ae24ca73ac1db1cea2692786c69d1e17181c2f34efd84663bf2784c8e912313c1e0f186991542097c4d34f058b0a04ea691cceb1352337c6798d229e0716244254f018a662a920a6c12b02993bfe61b8bfd18713bf6042822a9df704ac5b04ef98aba153a616c13718593bde305874c9a932df45bf4d1591da153a3dfc6cd0d9632643df854e98af05445364afd95fa281a616c5190d37250c5b640818d362c9c040489d9a2a2c9c34d889c970f345455c8b86983f1a6c5938d4897532ae462b4b7f9a2a2dfa30cc69b164e2ea430c4a9b964e1a6c54d4b9b9a2a2e6a546cd1515192df6593869b16f92d56593869b16a92a16593869b150922f668a869b164e2ea445e4b35964e2cd255ecb270d362af2605cb270d3630b2416cb270d3620b22efcb270bbd2abe34d8aae91331a6c593889896571a6c59540cb8d36032c6058c1e9deb2ae453a4a079572281a68fcd151a3d302634d8c08980f1a6c6034d219a2a3482643c6cb190d20be09f8b608ff32c8c1e2479b8d363454593879b16fe3824417479f95721fe43cf4ef3955a3082778c5191ddf01f46554eed988630345a94ea780fa3a9a5b3cb670f413bae0978ea893ef24bc53c8c6280b3016403189f69cc726bc3ef8e629c1704dc7544e0999d2288c6754ab9957238244b58e0a95732ae44d24c019862243a0e6cc01039a03ca5ffc9af0a322f9453d892e97fb0914120854c8d372ff40f18bfe83d726946118c2f1b01078e0f589a70d36078c4d24ee987b63b7276fc9a90eaa3b7a695c71d1a553b9e71b8a3a9dcb36ac6db477b8ef61df42a54ee187ca3b82625c17718953b8e5b489409dc300e41814edf8b0a1eaa470c9ab11c2292a4efc39713be0e6271fcc0d155a305471f4ecb87ca3b2a76ec3fb01620f3226acb27169e2d8c26a4edb8962126a76cc12f02493b5e4d484d305de2d0a594c9bf04551ff63fe8b27964e02ec5944ed5982e30ac7514ed399c233da768cd65152132be4d584af195d3b3e05883ca9d9b1a24345854a8ba31de42e84eb3945628ec75989a49d970adc67a4ec98aee00f43c74eb1933e043c7584d8d8a5e3632763c2cb0a5e363a762c9a70d1a2cda761c09114493b063d08c4118a93afe19a8548944b0e3c51283909d7b22143c74eb99d7224a275dc9b1058a0e54043854c86ff04b45b640838106153204cc37701320dfa3d0cba90f4122765d4889c92832ea44a04809975220225c8cba9172118465d486108f372ea43cd4b7d97522df2417cba9105d32a64cf8d8b19513ae652e893286fb15344d882b306f93ade28c893285830b041534eb581a2033c5a54eb3934e09ec12840c38186012c5ad4e33806e07647194e438122390a758c99f006e2e22041c3990106) (ReplayFast.packedGroup 6 0x10de4cf89af13060b961af8ce485c326bc34c808302a6107c5968983133e08464d78fa919ca2f6c1a689ab035b3f2473841ab87e6134c63c8ce505c2286c1a6874307be3f240278b5b05ca189c4428a6e813b3e8c4958f0103c602720cfc9af0d1a25247d2406b937e01ac2a640839f9e020c590899e810726bc041819f16323f644cf8fcf135e020c346814f03c639847ea83f309a6251c0d68049009e152415589bf042206aa0d6c14f09a6057c5a1812318f23f242a4849d0062110c21e81ac8423110c21e8206835b26fc10341ab893a06b40d58bea833f26bc04181e31cc23f3c7ea82b91356386c667887f11f223944ee813916323f64780899f024a0fcc2698947033e2d0c0918fb4833f0fcc024804f0e86152450e8f331f66048c4fa821103460224648408389a63edc7e780831af6267a041cfcf0c7a053c4cf894701060abc3cf40839f9e398458c8a47133e09bc31e84d31dd212844d78fa51292251c28c83f3086e110c5868851135e020c0cf8ed89dd3267c7e789471dd134460af8fcd036e15240188d109db325845394b0d888610dc428894707e6300c0cfc4d31586194c7da8049033e06ac15589bf02ca2c320a7c1dd1db1020e3298fb51ce201240cf81ab0246053c15589bf02ca020a774cfbf19c936060c0874281bf037c1014b19935e27467d4899e924315245758ed8916f251c3cfcbe30a9118f67308fcf1faa308c6fa89af057226ac70d8943199e24ac43f89311a721f7c3f2834f116e27446be8af11356386c45b89d1012a22e46d98d6312b6237c569887f1286368c6268a4717863eac49087090c7a30344cf8bd517d22ab459587fd0f2a2d145c68c1917ba30bc7e28d811c7e31645d2889b19c63ba466a8773157e33746758b97163233cc6e6879e9fab26bc596888f111a2bc404a86f09f9f134c7db8fce8b97172c3784f17935e250c78b4fcf9faa134c4d28e611f4626ac4d78b2d0d322234447840100a2057c578899f016227a47e68e291a7e39a479587171f9d27a620089e89fab26bc4d286991cc22cb4447888d15e22cba730c9af09a6260c6b38a9702f61d0c672899e843726bc34c8e60842b086c10a8206839f073c2a6485b90b63f527ecc7731f4e28ea7ebce8b1ba50dae1af836b056231e41e64ccf935e1f6c6674fd592f224fc4c34fd38ef20a327e8c11b04053f3e7e48fbc9f9b0ae409182af1f8d3f2e2a6892500920c627e3c8511f8d3f260c08fae9f8f2d0c18c87710f76328a329c2b909a612847da84b10793048c1e4424382a2194c307423f848608fc2a64fc5999a344c79c4b2180a20a147dc4a5f9b9a35c23e9c7d3137512f635e8b7514be26921e4cb4306321dc43dd8790865f0f2459083dd14de1e1c25e832f10e13f0e027860e80d701dc0354b5d84de2d727e0c7031d9a1bca7dfc14f1f6933365a08f39199a2fca7d9c0231f653ef60db8f5082bf056c0af83189f5b08c47d64fbb82b6057c1894fb988022dfa7dbc175152d3ed62698d671f5e2a5a31ec63d0c72228250eca1d15ea3ece0b08af29f6301241908a18811706040bd85491646022a3fcc3fb0ff13ebe0bd85489f5b04d41034be3809e2f8a0e5c1cb03a215327d5c68d0e06291a7d4c7df069e33927d3c88d03e53e964978a7b159d291e3798a470df13e8e4d7887f1659310662088088bfb08e40b245eb8bfa17ac74a4fa18126294652889a49f3f1c3c3614f7793521dc44d286811eed3e766568e809f3726bc7ccc9831cc53e5e05189ac89ab267c59f84d49f2b006c00c801d18d93e4e6868b9a9f23368c66a8d331f16316c7908d4517462ecc7934f8f8e961e227c4c87f1f113db67b689a89c2726841338e129f1b210c420847a887f1aec21f86c285d70bac72a4f8b935233a43d18f149f1326944b189a30c1a28dc6ac8ca7087f103421f47bf8f7a1efa3cfcb9b0f3d3e1e2de881695f326a46758af91e7d3e161fb85a084ab0a0c12a4c2d928630b2021c2670085235e19983d91e891e7e684879e887f235c23e843f0a9d39e64d089a704c605cc6838e789f070bdc20d84989f03269c12f8cad19cd3c5e5db8a608a23144478b4f7f810e041a1f5c3d307d53db64c68f6c975320dc6a08bab17513df617984989ef731343cd4f79859a1d7c5fa4f7790de1c646088f769557174c5554f7793522634612857d13293dd66ab88ca9ee723c446e88a89ee304ac0924e4d8162393273dc9a702e639ea7b7cce319ed3db62bf87aa9ecf3d9c4d14f6b82e23bea7b4cc1d1bae152a793c8371e4d05360b8814c99532bbc6544f67989e152c2c287170b353d963408c870d653486690887a9ec7180c4684f61934e1a0438b86f49e4f232c7934e419c822e927afc5df16493d766868c089b330a0c1104ba99752355c6cc8dc49eb721fc11a4ea3808e01a23cfcc5b0f3d2d466068c1516a23a8a7accd471ab53bb61fb8eec9eaf38a47aa4eed8122273a73bcb23162134ce58f8d091a161e8c6758b6a981730345428ee31de6302a5c8c77705a639da44dcb9111351846308889a97272e445c94d318c222e4a690cef510252e6e6908b9a98b734846994c099a4234c23cac795181102ce0598c089013316c4044bf397e6301a759c96b0a662692502c3d9140932e63b88cb898c331844d24e9d8eae3a72597cb2f134d3abe0f18eb281d3)))) (q (q (ReplayFast.packedGroup 6 0x26621d81330872275404c82169b2f0a0c6774d8984c23e720ddc1bb00b6183a6c0c68f14b611ea03dc07b1af30e8c1bd4d4b87b23b72688c07301792ca659489a499b7269c4c1868d1c463f02666c9af13061fb410d8a791ac122de4a188b6996f0d3c3ef8d689937172c4d2437d87ca00e41be499b8bde266a648c4b1093131860b98633134d2c6658c8203023a034c0da4c158e7a379a5fcc9af0d0e258c4c943ef82260fbc0824be390fe26aa4b9c6a112e52f6e4d3868d17152e3e13788af04092d363468de29633033c08b81b4961b38c42a4804b01ed0c964d1854d1796034c6ef422f864a08ba577c5f919352a6e4c7854b138a16aa0d5cb3103552a164d584af06ff0dfc4d54a61821a3dfa518c0730ee9287663d89a48eb30b343ac8a24942b05b463389a293d325144ebc7ed1b61274e4d386ff0e1e1bda4e8c71b132d26de4d38c4f16ed26164cf8267006e1caa472c28311c923de13389bf00d604c4103443191ee10c24a7c77117ed037e4d184d300a2037a490c7710c2d1a0e3418f0a86f328541bc4907982a07ac6188cb691cb05443068220849309bc0f182490de517362a585cd187502a61d18087021a02a245cc9a1095e04dc5e5816d0f4117ae15085ea91331ff45c68bdd1e72305c44c8a9b048d22de4d789830fbe2b3a42dc3d91c9905364a3814d17751fe61998f448fa7251c31e47cf821a3c723d0cb4d13411e7e2a48bbb01851c365a78b6316691b564d5841115be32ba31ecb0b1241173e36a86d287bf33547c5430f93520c3c51083148117268453f8623011619a451f408b9342188c53f808a83af0f7c4cf41d58eb6304a0e7cbe717d2075c4d08b0f134607540e745cb935e1a646cb457992c63acc4d2809115dd144634c8928897f26bc4b08eaa8087010c4d0449d8f6e241c3d5443d934e09840ed8d4a886f267c03e82671d0510d659f899f169e2d8c6054433981a26946118aad1e5910c6429894e848f1ff45c68bdd1e722c945578b51181a2a143d08ef316cd08466c1857880630bbc01840c991f23e3a041ca3b180500c64cf80c9135e08440418d3f07f60144795803116422694596841f048e3ed2217c17d0935020e4cf80c9085e107c59689a50106251c20d8fc91462134c24d442f81923f544d28031048e251c7da44298f9e1f4a1e6cfad00d50866255826d0a21084604180c90422106c10c80bb0ba6267c4f443a7826e3762108c0bb074e01442d989af01922694596888f111a267c71486990062091c10843a7874e39c404143a7933e00c41d38247128e3f221d3c0c91faa26921c9c12f040d0cbe09a8b6d0892120462342eb931e345a15ec5f31ec9090e09a82410405068e1418242819b01dc38640839356020c064899f16423e8c4d2409d94762b3a041c083083e267c4d580cd01920f6c17589a503462bec759809d058e2bfc45b409d935e020c20f89ab0192068c3ef80cd133e0f6c175809c834703344cf8d18813b26ac4d7894301922b3c0f189a507e60334269874b11f23f644ee8e1b1f623b5c15e813911ca26fc04e80891f96314c0a181a285d72e3c1974083935603344cf89af00622f8c1c989a5128e020a123c34905d5020e4d5887f11f2091c4ee83490105091e4d588f9048d0e4e1ed89af01920cbc2e98af10de10cbe4d789d7065e1bc41a780bb1cdd0af618d82bc86d72a345ce42e18e320b82066c0cd133d0cbe4d786f10b96173c78b42479356395474d8bf883573a142a440cd935623e406688510e963f4c06489af1f5226bc4d5874b15f624ac70d887f116a2e4451d40cd935623e43a580c909a633944d7834f06920d344a18fc9019a107c5308933134a3acc1238ce5069210a40d540cd99ca0332172c70910b50b8634b8e68857b0b0c18b41598506278206fc285162903264cf80c901be26bc4c18a6302b239c420e8d8085771ff4666415982b2107c4d7834f05de134c4d5894319b62f6c47c874b134a292c1a68eb311723f24123c49b15fe05641a68fc907e60bbc2698c790e8622dc217804f16b62f642188885097e0cba0dfc26f1fad037e06482ef019b134c6b38a9702f61d0a064c99f135e260c676408b8cd21932041c13917f100c617784d300621004028815f0106054c045808302a626bc4c180df1b120ae44d7808302a600c420089d114c6260c269805102be0aec15e8431133e26bc59089a51af206ac217408b843226ac7d1840100a2134c4d28091050a16cc080808b16460324066822b037e018c4df421980a2107c20e8b23165a16cc4d240df883a39c46c087f881b326bc3468983136d00c64cf808305ca10d4219841d086e0fcc17089a502a6107c4d782b909a635ec4a388b718f22c2c7e48551009e00c45ad815f137e037c0cf820703c6300c1b585d31f8e39a416682830e3a2e4454183931a22183c0db826f04ca274c13680d90432153456080a919720e9c1238a1886d70fcc20e836a81bf1f7c3f387e5069e30f41e68fab01c2037a172c99f0106107c15c89af1356250c525843707e60b844d2815309a635ec4a38fc911be239446e82e50fbe2bec7d28f0112b622d40f186a10d4610f445b80c9014e12742e987df0b561dec61e8aab1786261224ecfb1093a0bec24d449d9866269418b8a1902b615344df81a318c110f642888f91fa63da20d1c1a302c9) (q (ReplayFast.packedGroup 6 0x275e1fa8b0892e7099c65a490f934204cc0e087a091ff0b3444682508103307c04089a09157152c2c08c748f2b1e545f380b318a22f045df8a0117d10cbe19789aa913302e46c445cd9c8e173212ec25d1e7920b6416889885d70a84175479f9f921e7a436c2d71ed9173e4338d508a6f14dc2e741d5910207523ecc88118291e163818b8e885f10bc4d646af9f6226a22bccf73135514ce7c189ac89cb242c73344e18fb23c4a25ccd81134d127654789ae883b18bc4b940a980f202a2172c8ff05c9053e20e814e892b393c4d3448b948e269a230c7e51f4d077e0ef8f52889b0bd4742425185462e42116ce65135d087600e8019039d07c6011801f039d010e4d6804313460f0c17b82f903e226bc17c82f715d608720f8c9a703e2325210ec2f905ee010c4d1825100261134128821d0fda010c4d182ef05e6267c1e183bf07720ef411689a1079a052461a841f12c22a3a226c63d13550f3628c894500fa3772116c7ed0aaa268c4d484331c52260c4cf817b029208b4170c9830d1a27a2116cd7b00fa08b47578c690ee6014c7a3422d9cd2275c141851914f23a447088c03071226c411086f11db1087610e89450d1a09442aa804313460bbc4d484331c5205244c1822d05c21c0c2fc88f91c2e18ac2b88e930c890b864d08c35083e2fe4498853315fd08b63468555130627147d2421d8122010c4d182ef135209442198149077a0efc1e1822d181a2cac12880130086268c17b82f90c7a34e417789a905ce10cc17983c3077e0ef41e68a931a4a05ec0a485550f4633546748bd5077214bc6fa887f05c2020c3b989a11782072461a8c3f18a21e542478c4d17ba30646e68f39141e241c6988c59173233845468cf7173a34346048d451bc634246798cdd174a38fc611821d03763acc2268e291306118438c869916363a3c3b9807b134212542a642e190fe3acc226814913060a1476c84610d323a3c03d854d1c22267a116c22d04a2155471483bf077a010c4d182ef0292260c245854b138a28ec4cf8d7b00fa0b8424e89a0845b0a1476c822c893b30d468d8ddc85c30b846cc8e6889170e544d1817b029226a43b989a1186a04ac5e7848b0f42267a041c983138a020a24acc5d15cd11361cf844c88c3314c59489b1089b35a40ad8396879b0524009855513061f7c4288aab01220a1476c863d13560f34780822d9e6208b2219c75b13b10f363a587df13062ed47ab425187862eec0478af682af26c44ef4043933e26b417b8043029b251c1084043935e304c4d389ad05de26a4021888d111e055c3fb89c5189e05320abcc13134e010c4468157135a0bbc17c82f7077a0ee41df83c305e6094208fc44d023e2d2a128c9a713062cdc137887f14f6223c446841f13522434575892f09ca1abc128893919722fdc430886d01220f34311870114fe19a459d8a0d11e612744558918879b024428c89ab134212bc09b8caf185a082c0b189bf00be39fc1418c6684a309bc4d5851518d609444d386231cde38dc51d8b3704de22bc1e64251934222bc70541578d46055a021c9ad05de26a41dc83bf05e6010c3fa81d51f4e1d6c64589ab1abe267a021c9ad05de26a44868c13134e260c17c82f7077a0efc1e182f300861fb43fb8839189e055c7c68b37136e0a0c38b871f0e223b640488b3b0f4e26541668f7913be3634759839f126213945068aeb09c2315c59440438086267a0abcc4f135a0bbc4d48a3b029b15b471b8157133d010e4d682ef1352243460989a713060be417b83bd077e0f0c179804304a228ec59b8c030866154c5dd890f14aa295c4d089971ef22bac0a68f711ed6054409f88d50f0a233c25c84950f6a1edc23084e51f4911864dd84610af2196c4b780530b0e2a42487c9ad0866154c5dd82a5134e260c1288a3b18060bbc4d4890d077a0efc1e18cd316ee0a0c5bf80911dd2014c3d388671b3604fc6de44959c8a1eac0298091196510ce7798251935a0bbc4d48c13134e18c42b68e3702af26842bb83b907862f82021cc13134e260c4d682ef13520efc24a848b00860b343af8bf518061a8c51d8c4f0ada38dc2bb8947178a2eea021c9ad0916125417789a9121a304c4d389831b9a313417387a319aa33a41de83b9077e0f0c0ab86310ada38dc7508b3f0aee26845e0886710de1ff46288d39169e347c0598b630102306c0658c17141e30c44878d3118b22e646708cf71a1a2e6c65482510d322d44219814d00862e9466f8df51f2132a604889a118063d3c65441579826269c4c189ad05f228ec59b826f1de6154c5dd8b0b02ae029c4d58ea701393bce4d6854b1de5304e4d389ad05de26a41df89830bae210c2ea898f1dd2267c1dc82f31e2e3e9c6458c131abe26aa78bc9a7135a267c7148ef38aaa251c5dd4ee98eb6020c7bc4b3b80a6161451d8b3a9dbb1f5c7aa4ed9812239fa755c9af12c62c6a74dc9ad152e27ec25049f993f22682191c32312313a0e43f8e649bc7368c6f14e6f934e1c0c5e886f28a2314444d74e619f82269a6f3ccd10ead326e5758c9a813b02744d74de39a722ecc6658f269bb33e944d74db180fa0ddc1bd811902c201aa695cd2b134d0f364cf805d0799354e25a8d528cff19fc3234d51880a3b3a4f7c2b513dd2ce62fa8d5088771a344a28930823f017c08f4439855a0dda10bc1f11671) (ReplayFast.packedGroup 6 0x3da349c9a3121a1974349854e8edb15d43b6854e9c4f0e7c7134eb784063abe12086c29b93328c4fc478d8f1a1e2c15c8dc89d53268c4868f668ff30f643fc4ea782c62db2752c9a9141a16243d74e99850609ec7344e938ba6260c5004d298df2292437a4cfb895e05b45684af9826a26fc6944a31934e02bc67d4a23933e31e4518423395f2288c684408984660e8c0444c5580fa3aa257acd091a1638245b54a55843a3a9462a46b783c60a0c35b8af480eb01d455a464994aa192253dc9ab0bde292c39e854a8a6f26a44c68995121a15fc61243d7934a14dc7cf8a0c84d3144c13483d70a7515e64d589430af103664d780d914f63e6a742c98f135d0cd617b83349cdf2684151829f11f215c45234e678176031423d4beb99d626a436d8b991e323382193c10f008e042a117c9a517d626fc193822e9ccb271451c4e5b80fa3966087803701dd393e6568b789c8b048c5fa4e3f84fe22621a4c3f706920f12716c10d1d310cee19d839f13bd33de19d83a3072d26de4d38a3b136d0bb64d482c705d9065e1cb819701263acc35d42ed85da2d0a5cbc9a317a62c3c7104b95920e3162592ce591345130626084c713711ede3f6834f1d8d1b6e5ca8b971c1233da369c7fd164914de3db87b50a6e1b6c36943ab875626a2710cbdd1e71372e6e589a69c1b01f41048eb69c1721fc25f4de38a2a3eb23fcc7f900863122637c71718dd36f64a28d9b90fe35ba336c66d134136662c68a0c988b09dc6bb424b8176099c706824a9553269c38e8aa8985f30bc6224d97935233a43d18f3e9af335e44d54d8d80a60c526c4c9431de127de1a789f68cf33a9433c41578666055a429cc0d155a2af2426c853109a29fa4cdc5d11476266c4e24d818d3224c25e4c519179135e609c8e2114f22d226b7ceb312611b1e2a78c870b6e1b1a60fc54b1c8e307a5b3cb55155a2d9a4dac2311369354e09b805e9aa326c41bc4d1f911a1d6c6454c6b8e0622bc7754a5d866631aa160c98f14b90aae15582c0905f396c4d6423f80fa3bac739423b825220ba11cc23f047608fc11c8afe84772bfc11d854c9a3701e46bc4cb9934212dc0e0819494ab2954321492b8fbe24aa65ac3e71aa527e64d08ec90f2212c44fc4cb38e3a0a0c38b87651349089e38b822699531b0c20686ba993f26b40be8e70992b0f643f44c75995a36b2064c5710191086e14f8e47043523be4778f6298cf26947bb871918e531764d68b31152d19e633c8ef9039d315e4d0816d1c2530fe1ec8d6e987709f45bf4c3185061c5c4e54c2d8ade263260fce3d0fb130564c784be98272b2c4f74b39808a03da577c8f915dd2bfe26284d1137106760e081330339088e59c854e8443088c1104aef95de26aa52ec961045a2974494478382a21834716409995fe1e0c42489ad01322e3c4d28b910132074e4d389ad03a52e464d185851c6e317c4d08d97133d2e3e4d389ad012209f45c780c50efa38dc61d89a300a6160c1fb8c9e971f2684677899e95ff2bfc1d488670efa02645a8c9ad134e0fdc062875f0f4a0bbc4cf8b3b8666341257fc09915ef26b44d3890d1346074a3c1c0990fda219c3c18ac3935a1df442580bb06ce267c57b890d15852bde433875f0f4a0bbc6c989a68f0726b404c89a7133e02e4433878307830bbc1e08ac399f6268a3c1c0990ae7269c42b8782878316144ed40998efa1fb42a889830bae34f476e8857133e0f042868573135a02644c187ed0bae34f44cf80b110ae15dc2b88be1134102662b689a301321e0c13f82f711311e0e1998bc68ae70ccc3be89830fda175c69e899f1dba0f043c189ab00fa143442b85511aaa357c1588c9b071301f4151829f054202c42b9856d1e36268c1c4828304fe34fc25c897313410e261fb838913c11e0e3be89830bae3b743f68d3d078214344cf8961135a21fc5a6807d15861df44c185d71dba1fb469e899f10fe25845a6807d10ae154449481e30d32269411689850f052b0e4d087731c6e268c0588d3f01ee2b0c573c99f01621a644d2809107ee03fa561cbe515aa318c3d8ce870a1f2c644b743c1933e260c3f685d71a7a215c3be875f10ce25842a882a3053e313c61e83a9134626844d6816d18ee1ec44d689610fda0f0c05a83c115862a6454b89ab125208b40f18519079a01f428785488f632b9c4cf841f0f62107c4cf8be1006e24a420f8b4d03c61a644d2878312651ec64d587b112512b9e56884af135621fc5f08267031e247464d8a8f85ee3a6a48ecea712651ec60f1868d12e51e0e1338519079a25746d8450f82a60dda286c77d0bae014c4c187ed1a7a1d7c433813b0f0626543d8890d00a2268a10dc62b187502664c187ed0bae34f43be8edd10ae268c43f841f013218ac61d89830fda175c69e899f0b0602c41d4877d1dba215c4d1887f135626b42a882a319b634fc07b821b0162268c4c18d3f01ee043c43f89ab0a2a01f44d6891d15aa2c646b7421b8a2a267c03e8dd90436078c4d28fad029e25bc4ae8e868133267c4d589ad0aa22684257816d15a2243c26884c501622a3c04c850f0a1902664d5810f12de0ad45ac8b6d06fe257404c4a8f933e01f43ba450d8a1a3592044c0891e9127be4d5854d15be27ba523c9a1187a1912517c9a30b0e24344d9424b84de092c5174a0190de253a4f4c9c5135d))) (q (q (ReplayFast.packedGroup 6 0x398c6b184831bea37045c34e638d1a258c4a4823d111a3cb438187df10a2388c714898f1cd239842d683f90b4e0af435a89210c6b18d43594d978666398c5498d391a4a31345a78f311782177c4ef8c2f18b233544d081c909aa3cd472089411a8a33744d28a3d1842266c5a28d31174a2a345ce84351b4a37d44cf8a931a4a36cc4d7868d135a0b5c2418d971b9a2ea2731c9a5133e26bc4b188d7135e1a347314f399f2e134c6334f29886a26ac4b1868d1cc63b2a6e0cb3f0e1a2ed26dfc851124119e659f870c890b19e4771448387ee02c43e789a51b7e370479b8e9f0906121450186cd1d2e0a0c7d04f239c823c8666e8d96866b1a0438c827280b3011419a80589cef02441fb8e76975334e46968bb31751344e67489a91ede344a74bc0b11e450166022805901ed08ce66f8cf3046535263d18d489c1b0ccc1fb8eba9bc7008c01080f09b3f0b6416d8e969a4f006400d80f09a271e8c7ae4cf9935a132c2088ef2886b26bc4b1843499c310545bf4b359e6a020459a8bc11b3e2f52658ce991341216e4d286810b6e1b340d142d785de216a15ec2d705b60af263ec1cd1aa9316e1778a2695eb2bd46964c4397ba3d8a60dc9a512d231ca607cf9709a61eba5dac0811a263cd25bfc9c5128a3d6a5becf3519c12bb66848c1a805b3dbc016494199ba2502548c46908da183a50ecf351e99250660c8f788fb326bc6be819e866b31f419a8b228c33263c596443b85ce0f545e34435935e21fc21d43b59d663c3a144c76f176909de43f8cf8847b3c0449a4213934a308c5568f40805b3d746938c42805326845878c4d177e250450e8434804b061c4d38c611f2226bc4c1802502ee26840c089a31e2227244cf89a50df20a0c014802b87ee2dfa012c181134605dc0c389a7135e31847c8802b005200b42a881e314761a3401283b5110e1fd44d089a713063c444d289c90eee276416684330fb21d94048840115da09dc1448a91062a130c512899f047a3acc109851f181e38321dac187134e26bc2a88025135210cc51d4025933e0f640bb89a1030e269c4d789830302268c6308f9113923c444d281e30aa228ec34689ab133e0094014802b0eee0ed47cd8401021a368479b8c4d17a62efc5a78f5f161e31445cb8f35181a3dc45568c2316a63b8c66f8b63167e18646d289df03d6316462d86db18323ce46fa802d111a37346f1846109c233ac6588d3916fa306c79086271a8a36cc5d18bb31e51378e6f1896f1f3b0ad467a4f9b9356061c4d389af130606044d18f91133e36840bb89a10aa226a478889a50d1a28ec0f184610a2a0f646f18d0e9f23267c0158025115e0f645ae44bf883e12fa6f4ca911bd2041a7c5c703037d3d2e4d084af121d2e3666e8b8c9283267c5b18b3f169e31344d08b0f177e10d44a08c7b18452ade4c18ab69e470fdc7a54ebf8c463c8a58fccdf163d294e4b18a5286730ce475f4e4b82423f425dac73d176931860ba8183134231844d1403b934205b425b803a81e303c47254f399f263ce45cd4f7f8ffa2e5c5e04ec3859614bc2008ec2972b2f4c5ca46798cf22d4a7bccf5d18863ce67048cf29aa70fec70e4d159d663c4a5f9c9a104be354a2f2c0910bc92ce66c9899e828f051c23844bd8492080a0d1cb73034612f2501c10f167123be46888ef1a291ff63fe8f3917e6280c3694f738d02367a64ac07d192919fe2ba867e9ee33d345b3cec116ce338e5568ce29edb268c028827f036d3d961ec8d5e9ec73ce468985de9eaf0fcc00e82c302ad218e4318e15909e212a687c33316c933e64a18f011c29135e73489a0892b1c0c734849502ea135a3dfc7bf190d1fbe43387ef102d338e6108b52956f269c2e98ab699c326946118aad185631022efc5df1e722fcc5018f5e972b3cc45ee8bf3172e2f047af4b2b96562e5262dc99b13be283c0f586109887343c6044c1b9a1e316a5cdcd0f17351b6e67186da9833338c67c4ba599c21b6a5c6cce119f12026621880896cf310c5d247958f2a30625a0c7951835032e3ca80ca816702cc60c49df8166306a4cdc0b3019502060408c168ffb1ff45a0482d8ffa2e322efc5df1681151e3fa899a832f277c0cb4543905a2d9a29ac5430a6a151c50687711945288e00a8a2285830b044d74a7b94f6228a60acc15135d089e11389a69157025445545eb8d3a17aa380c6230e221c0437e4ef99df2269a6e8c88f1ba13bce67d89ac99ef1fb467b4d9385de364a19dc7ed06753a0e74189ae9c17382c4d747f986661fe245bc8b7135d26d64da89a498d709bc635443b887626ba5e4c94317912bbe57789aa996b09b465a421b8542086a495c92b135d21b619c8d1085d71a7417542d585aa21b205fc0bf1de53ae675c89ae9e9316e434b8bbc9e7f1ddc3f587d89a771dc469d4f3d90fe2fe25caca0f1729184662c8610972b2e543084f33934a308c5568b449e63177c5c64c2f934a308451e8c2e9e5b1a0415286290bda0baa793c9830e061a04637897d1b3a260c34c89631c5222344944f1792de03ba324c64913413c4e28c849c9e031f7c2d0c3f7133e02c42d04a2f934618bc5174ef98c5e1c82517c9a30e3a28ba779c34115c13bc64cf83e916dd3ba64d1890d1ca537463048dd09367268c4d986090cc20ebc65f4ed98c4618cc63f89a08a73182429c4ec792de) (ReplayFast.packedGroup 6 0x2872763c87f135d23be30688ee9d7f3b9460c4e1595a636926a1c7951a85366e5a08d4296cf310c5a04a1d943a2d9a693cde31a4e3bfa4dacb831b523852434c9a5028626d411081e31b35139643484e491df1b34643875511dd366667489a91e5e36625cdcb1f15e9208675f8821173508ce67482329b8f11dc6d98cba9b331e8c5764cdf98c205f466f4809943a20223a6ce510e99337e4d389831b311a764d782a10d39294e15182cf14a5310e5ca8f311885297e6e38a5e9833371452f4bb199be30625d0cdcd17612e6e5cd8ba09d7f2e6c5cf4c019e6a3002697cd091a5d3af620f84989d5b09bc13086f28fd31fa44cf4bc584de14ea5dcc99f19463af45dc84b11789130626089ac9b9337244cf4619804618624abc957135d226644c89a69a53003c69445eb854a17aa3a6c74d0a9525664d7893712b224ca45ec8bd15262eb274fc711137539de69c8a93192d39967cb84d31f111d36303874c94f326bc53c89289c2b2a4c7ba4d499a9226ba041c2a5053e020a513c0c5144d29e653c892e9beb39944d74dc1935e251479e4cc9908a20ec29b45e39a722a4c664417f8bc605fa6d4ca931eb130ce3a38d7893eb00644d28021186627d4787428789a20a1a03dc3330a2a01ec52e854c9b331a64316433b85860cea671c98307f6316a34ec2a50d3a28e24abc93912ad2b6e51282c315b520266208ce3101108ce1198d2c94e73acc5394255934615fc4d3860d1dd2354c6c282549aa7268c486860d142512561fa84949a9321fc2e5443b866610ea3eacda91b3113063ea84c115a132f66748d491351294e3ad898f121a294a03ac34100e92da64b2890d0ebe18344c788da93a720b47bf49c78da236ea45fc07d00b9216e1908ee08f070fdc3e742338466274a160c40101220c9a0cfc5770f110166160805911ae1f5c4d78983033d19fe0588d528583235c02c82c1097e2f42160c2c1134222fc4d5867f135a05b425784d315a119fe45f89ab11ae0b044d089a90ee226b40b68f4b095e01643af8867135e260c3f6868d17fe0f645688c0f0f762da468742c1935a0b0433f8703135e1a3446b8983091622fc375ce7113550b0602c89af12c2235c33f87ed130622fc4d589a907b21d7c04c82c10b761fbc1998db88cff370459088d700b226bc45f89ab12c2370402889ad09a626947938cbd02fa031413f878310b63db437589c700a205f4793827f1502016434684bf0e06320456384b10cfd32f64d788d700b2260c45f89ab0d1a37044d68e231bea2e1a4e3c5611d8d1bae3758401138e024c756467f997a19fa6fac7ed130617541604dc18ff20ccc46b8059135e1a344d2896513521fb44c188bf13561d7c04c82c10baa38ec2de87ef00fe0e946aa4db980fa0e9450b4d87975e365c23b8db29aaf369c6c3448b82fa05d4245467f8cfe153a5d6cd57118d2a2e5458bac9b332a2c6dc4d979b562eb26c3cdab1b712e866a28ba09a87032c5074bb19bea2ec257ecdf515f92be64c189ae8c33006c57c44c78c3226ba143c52d050d125626384949a53004473b467f8cfe26822a2c0231ead14d62a285349447004c51145eb85a617aa689cebf1345338669489a6844308844d24c959a8626b2616cf73134d09a625a82688437175c10d42eb854a0baa016c02d1a252ade1308c9490bf217c70a4a91951a2e7a4ebc1d707b603224e9ccd51e4122fe3fc88bf11ad23164d28969183630b2461c41f152d22fe4d28059199922662e987191cd10d2617b8348892b14ac584405980b2120e4d6899f07b20ccc13f8bc705ee0be444c4287850e275a02cc05908eb1fe44cf447181963cca02cc9af134a120c3818ab7135e2694241899f11ae016421ac68d1306388c67040598906267c46b89af0b1a10d44d689ab0822269463d89830d1a388c26589631e5a271424a8059028a11d423882cd05960b244d4877113a2376451c85cb1276154c2ea88bf118a0f5c7e48d3f1b0e1eaa02cc483135e267c46b89830d1a388c4d28f2d138a31ec21a89ab135a28e42ea82df1a7e016224ac483135e267c46b89830d1a388c4d28f2d138a31ec4d68435099611b42988dd91472223445f88c31276175466d8e6905be274c69f84951f6e1c6c54889a905e6014c6cc87aa80b301647064b7f80fa30fa241c9af134a120c4d5887f128a2dfa241c9a119f210d64d789a5090610d45d4c703156f2adc2d04435933e235c5d489a5135a26844d7868d0906258c4cf85d313063ce419a8435135e260c4d689a102da1a344cf84af121e3e54568841f18c63a3c5fcc3d916c910d64d58434975326bc4cf89a511ae258c3468f98890726bc4d2899f135a120c68c89831e51120e24189ab135e21fc4a289a516ff267c46b8bf88907267c4d78483166b260c46b4483866626944d78d971e5a267c24188d70d1a388c5bf8da512c6271428b8c4d147a30845a78f3113362d1466a8d311ee62f545ee8f6313be30bc62c8ba51a4a2a3469c8a93173a2d8c6d98e271bea28e46e685d51cd637044d48ce90f460f647698cc11eba3a7c0e78d45167e2ea459a8f229b8326944d7868d1b2e267c46b8f2d1c46271451c85d5135a2e1e16f8e7089072d3c79889a51b2e3dcc5ea8bdd1ec6277c66a8a3d1842266c5a2899f16c636cc4d7868d189a26b401882771b9a26a46748da50f46)) (q (ReplayFast.packedGroup 6 0x1216691848508d122666898dbe849f093c4d7468392de011c6f4445f935e1fdc3518928868326941308ae8849f258c6c040d3935e1a644b187df130629e2067c0d3019e0832107c99f135a2dbc4c1869912c6093c107899f00fa05941308be30231083e127845f083e26b44c1811713461a641078699130625dc38b8c7b1cd23c4445785d504de2edc1a0420f934221fc09889ab133e145403e8511041e0484657424f88be260c08b89a30e2e1a643418633049e11ec4bb86b18baa263a341c45f083e26b408b89a30e2e1a644b18ac7133e01f420f898317c62234447887f1c5226ac08e8135095e3b644d0847b18e2076c46145cd976e1fdc53c451184de099c530445f933e260c4b186991d1e26b408b89a30e2e157c03e85cd1132098408c851103b6079412781e70fea1fdc5988c4f0d0627146ce85511ce626ac22f86b11cca183458e8edb195209042a78bef1866080a44cc1171346173403e898312c61a6474788990c46268413381311d1a230e10182411639226634c8983022e268c4bb85cd00fa258c747871719c209bc28889c50c0e3c3409c8203037e3aba358ce5f18b91a0e4b1860717fe3c322e6c9830d32258c0b28eb912ee24c43fa87f7138a1ac4627868285d7034c0678202822f016408b89ac80b301644cf4117933e173403e82eb1306045c34c896317c6134c02884011e8e0c944d08d3f13c237cc58c81b702ea3ab22e6c2eb13061a642ea85d70b990c96011801f0036099c098816d0406090458e83248b9b210c51c42eb87f60bac05d89ad18b50bae17589ac868326ac28a811885d70bac1fd80510d32008c00f896309a60bbc513899f1a960d3c1a0833d14f23f244d588b91cd234fc38b81b685d726b4671816f8162267a08bc99f022e0bbc4d641178d32016403e8bd70e32260c2e9811d12c62f8c5f988c3022e2684098816f040609046ac89a10046007c00d89ad09a60c9208bc6990e32260c2e9811d17e6045c08c89631132093c73a824d0fea1fdc61e85cd05d6182c5ff45cd9d5617342e8805315052ffe09c8eb6918726b42698cdf11852f8e28a8be31d1d2fce11882090406076c098819b13412f5e4d68b6f866633b208ec26f04c21bda08bc11702392ade6568c54956332b46f8854890db02bc4364a619c9226822fecc75134d072e011801f039617f252fc3d9195525ce0b28f6512e60ac46564a3185623d9203dc0b904c20f6403d44958502125208ec11d040513061d0839d098127ee4c18a3092bf079477548bf85f20bdc6568bbb0e8601c405e4809981a3cc40598b95120e2f4c4d189a1177e2c3c7af880880830be40c080408337269c4c1889880c7099c17b803717ae34dc5dd8c4b00c6066a03dc8bf00f51c9e2bb89a104ce1c9c7444191934212dc01e819080ef01dc0868b6e925b02c41ec8b6e901f0a0c38b880e8a2701f41368513041101660b28059134d23be60c8dc714bd21660168e091eb91f662eb8e368f7f02c473f472793f60642377c9a7135e1a344c18e23182a17546ea44e593021392368cba11c2a3482015c053005511ae0b289a700b2268c02680ad196511a67978b9b1e32348a0ecc0b9156d01a60ec806882cb26b46c989af135a3a8c0b989b502ca367c4d180b904c630c434387f919b105964d78d9f134626d434380b9135a3a8c13181730f7e12bc29989c105f2085c179843b12c630c43068ca90a6e05fc6ac86d1125a0fdc4d4890d08d211ac3938165129226d44d68ea302e6367c4d180b904c630c43438d590d92258c3068ca91352243450982e512fa3b8431185851afa2164349895f156105963778ca718be198470c88ef00a638cc2b08a610a9a278c0998eb502c91c9e4d687bf13823a8c0b984af0a660be47c046ef8dde18bc31887d888d7367c4d189b51d4626b40b980b904c630c43df83f713820bcc17c84af0a66085c34389630c1a32a429b817f07b2235c39389c70e2a20e46648bff1252297420f811f02662fca234c687146e024c4d684af08222b442358469144927061fb80b9167524b64da89630d0e26b475181730f7e12bc2998d9f134626a4486860d0172098c618875f138212647be82f905aa085c3638d59146e32a434f88c51dbe1b243a98b69131e2194439881111ce168c496443b887626b23dfc9ab0e4f26d446b8dc08e2b26a44d18d530afe2434306868712c61c9c2c68e191952356466c87550d921b3c3df87149d4726844da8d9f134626bc7518f2711ad3a8e05c83f7135a3a8c59d82f705f231d2751c3d9135a06144c88541177520be4d682e7105d264e4968993069e324a4dac7f91349264636b8bc68613349469189b4860f130c2678309060e3b421f7c09107dd21b64368ee88f7f23cc7524715934a1b3c36489a91346354c2bf854f0f7e1d543d788610e2a29fc78442c1815e09f41604321821e00e41908ea28c3309840ed89910c3225ba609c10f021a304a0cbce7d032d271e4d280a9138e3652774cd83154131764d684c918b93b864d28d9f1bc7268c30680af1862354c6398ca90afe32926cfc9ad02fa016467840998132263a67bc04313492fce5f9807a95b72694048840115b512166f18d9f1a4e1212043c08719ed1c9e39389968e2b2184343858919321c546ac4e1598322bf2394c95b0e5132ee60c8a5f1c2a32ea52acec114aa) (ReplayFast.packedGroup 6 0x116c03189a1135608640598d7b029e010c4a38287134e1a644c18e99033634a405883f701221d0c31e8b0b1dda0fbc03f8099055625bc28a8135065e085472240b3935602cc19981ca816726bc22d8063134202c44fd83f71a7e02cc1308e8103ca0e72059c33300b230340318bbf18a202cc5a785df120e313462c8b2b184232144d08d6d08b626bc4fd86991cd21c5c5ea8f5f14aa1b6c0588d3f140626ac3c18f371b4a026469c811705ce08761ed8c48822f33545c683a51a4a3d9410e83d90a2a2a4c42c836b056a2d4c6878c971dfe045c41b8ee319d20f7c7978af517062e042f18bad08f1072e4d789fb10de26bc22d806313421bc405c8495039600340468e4e839726bc02c845b03960be45dd812f129e2ada0e5c495017201641308219135e116c1f5894f1eca0f6403e851516760ad4660837b15620fd41d080410a9a04d41758e4b0406072c11c8c47085d12564d7845b1462253a242c79f161911e66cb8d570da10e964d086991cd21dc4387871b12c61f7c5fb885105ca24bc43089391376200c29a409988b626bc4fd8d6d13561fb46b0851510ce1fb44b18d3b1c560e943af8f870131116e22d89ae88c7379c4d1445b87560f643fc89a50d32269c0f18dad030a1b5c45f8c4888af28ec4d743ab936a0eac229c963135d0e4e0ee839288a309842884417895a26bc445892887572124421892900c6105c4248843125226bc228807d1092210c53c89ab04c2257c1d54451934e17542eb898e882f26bc4d08ea31c46269c35843ab81760fdc1cec8bf16750a7666184848533043c707425587ee2cea031c29d00c6269c4cf81731b5a07940f38bbb135e39ec4d2896301723c1c6778283073a35b44d1860d04aa018c4d3899f02e636b40f281e7177626bc73d89a512c602e47838cef053109564d584af0a662a9c73c8ebd035610fc12a89a8873b018c4d3899f02e636b40f281e717760e7214ec063134e267c0b98dad03ca079c5dd829d073b0d3c192c3d918910a7603189a7133e05cc6d681e503ce2eec4d78e7b134a258c05c8f0719de325425789ab053301f453c88c30bfa33f4019826107b203d472b40d58d423be203fc29d05323112031c333133e0f640318c4880ef0a0c38e85e480c726bc03f89a300c6010c58b406380c626bc34c8cf680c70bbc179807f1346267c02189a50e2e018c0b289af1306356466c86cd0a6e20e441e8dd90d4a3b12031c07f1346010c4d2871705de26a44868063135e154c5dd82f71896102c167829f054a267c133807f1346010c4d2860d0e2e0bbc4d483c307720efc17382f3130635644e889631a92376458d851909c6107c54282b901aa26944b18851127e01da06ace5b01a9018e03189af04bb35645298963081a3aa4627888f136501de1eb8bb880c70bbc4d483c307720efc179807f1346267c02189a50e2e26bc4b1869904ba173c2db8815148626343008d130d86018c133807708b21d5c627828908a1097603f89a3064a313c04983bf077a186c02189a5133e26bc34c896313061c5c1e182f705f20e7453c88431f1a28547278cb504ba125472f84c0873b01fc4d18325189e010c4d2899f135e1a6438b83bf05f226ac1ce87df12e63e321cec9ab082212bc03f89a3064a313c02189a5133e26bc34c896313061c5c04982ef07860ee41df83bd05e6172c4978519075611ec670839d178a0b341c7852b082d11464d585150da9105e23c8cae875726ac20882f705f232b445f83ab1356104417b82f9195a22fc65784571ed50eae6578f6b08b60e3a1cec9a3134a1c5c4d4883d1c52290c20b86c3195227c43ab432581260efc1de8043134a26bc34c8963130601fc4d187170fea0c9441e8a1514f2172c49789ab083e14642578ad1073a1144657439d92c629e44978519071e114c657432580862694192809305de0f0c1dc82f7077a0bcc4cf89830fea1a644d483ab110e0e721d5c69912c626ac25784110a2e304c2e5810708c6014c3d289eb1446312a192c2ef00fe0c944d4886f05e6268c51783ab1d5233da1cecc8f0a621d62192c5b919ed01fe03f89ae808302dc020426983c6376203fc07f033b267c4da407f933e01fc34c896313060ccc5f1805904ce01f41ec80b11cb209a41bd83a1073a26c40988e4b05d6072c7468aff0649035603e82670b9624bc53c841f0a3226ac6578e4b16c901fe34c896313061f7c53c89ab0b96107c03f8ef31d26378203fc3f7133e02c43ef89830b96107c34c8963125e146453c89ab095e016409b8b6d057205b41338c9d195e2dbc3c1854d179622e40ce8e4b1a6a00c434e888d00fe03544d48e29139e21443b88bf7012637243cc86fb0436131a4fac9af130627d44d7406b8032007c010806a96df26ac25781371d4e32ba135c26104d52ca603e83e508720ba46564b05815e280a032c06100ca03ba55bc26114622ada574c99f01721d82567c9a503b62ca2485ce9102c22f22394c90b0e51298653089ae95072edc5824a6183c6076c5308a78926f24dc4d74a6192c6269210ec1f1043a2dfa51cc7ed135d27de4d78be313ee0dea4fac7ed1d0523864d5887f11c11e7e06d879e926726bc4998acf03c63acc4b189f4944f2c3c4d14485981a1212461c99f1306269c00b8011115f02bc1ec895d15b901761bd805d013635d2455cc831155))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c2ea8226807726840b6899f00fa00f465c803b1aa101a6023832100d219b220bce1d137d0c8e1f980951b961c2431185d3082e08fc4d682ef16ee0aac0a686a500621c7421483f3012a372c384823f135a174c177862316ee0aac0a686a500621c742e88e470c7a3a1443182510b96255c3348a7f120a23cc4b88e9d00a622ec1918314885317444288e470c7a3a14431873b0b96255c53f8ca312e210a46c64225934a089468a839291c301344f048c39b4a26ac6ab8d8711de1b5214ecc0d143a0a72460cd27157909ae513826a917339740a343a792822a42087c13704ce3a2c1d34069806e043c034402993462f4c01448af9b4635ac41b86199b6626ac6d18ad30c3122b64d185870e3a25c20cec99f11ae067444cc0631359221e0318d628e8705944d3805913461cc43418e28833b26844438165134e01644d186230e061d0c0ce48878176267c7c2886d935a116c4cf48619a4a2a4c54846d3977e1b4a378c0590de2268a42cc27f1609210e19e8a30886319a42188e9f0d1d20f66c981ca818f26c42a684e31265028630780a1018e081210ac9a905c6085219dc2c30676300c512482f9342099c0958e2e901f26343c6480387b23e72400c26f04c22aa230ccbab1d7e1b5202ec05d06ed0a56130886c852318644cf407f852a0a4403f4083859e020c4d746ef82ca1bba06ccbd101b11b5636a8ba08fff24744d742239356088c4d7474d8c461d323fdc453150626ba1dac45307691fe603e890b135d03564d380d5135d1fa65f189ae8f6f24b44cf479f91063bda36bcdbd135d0d0e1a186d688bf2be422f446b88d6267a3ccc16512bd1db617089ae8eb32bbc4d7474982ca2f6c4d7474382ca3d82394c1651c4511a60b28dd5135d08ce23482328de3059461646ed82ca31ea36bc2b90ff635a236acafd1a4105960b2899e823b04744d74095812a26ba1bac375135d0aee15d89ae8da323844d7420f841e26ba2e6c5cd135d072e0e589ae8d63066c4d746a58e5226ba043c087135d0cee19d89ae85130a244d745398a7226ba351cdd1135d1a0e21989ae8af315e44d7463d936e26ba31dcd79135d18de6c489ae8497092c4d7461b8f6e26ba2fecbc9135d17ae68f89ae8bcb28044d745cb91fe26ba1e6c3cd135d107620e89ae8a6b2a6c4d745319be626ba295c2e5135d145e2f589ae8a2311844d744e39d2226ba26bcbf7135d131e6ce89ae8983386c4d7449593b226ba242cd3f135d11e666989ae885f31a44d74417978626ba1facb17135d0fbe56089ae87d725f44d743ab8fea26ba1d2c887135d0e8644689ae873b1d244d7434d927226ba1a4c7f7135d0d0649f89ae85d7246c4d742ab8d4626ba11fc7df135d079e49e89ae829b1a844d74147935e1a8c3f38dd8823b28ec2a889a30b0202543118a631a5609bc4d6871d12e218e434c89a50d1a04744d581e3133e251c11f411d8d3226944cf868d128e21fc0f189ad047e047204ec4c905962b7c0a34095935a0e941a68095013a174c500409d83ce076c1d0809d018a267c0b2827d07ee14547218fad12de2fec0a686d708360aaa0f3c095133e079c04a899f0362269404a8699069a2cb444683a1013a2ba434e8e29083e258c4cf82eb07b6264441742eb933e269438b860d195231bc175824d9b2626a20f3c9a3036300c406bc099135102561d0809d15d203141a6899f0682376404a80c5133e035c4a383490421035e59c89a9068202741d0834d133e269406b8aa30ee6131a06bcb170126031450d83f70e5a1b5c54c81b107ee26944b187170c1a32a431180c50d26158406b4095934605f40188d7b135226944b18b2d0d3a105c54c841f111a132c6488a1b03ae079c38c8773012a152c54f8cc717da3d244c688ad118220043ff876d14dd079e130827f1d02079c0f28bbb04990d064cf8699134a35ec4d18b39135211841ce409d8742267c1a0809d074b26a459c434181720f6450d409d93560d343ef887f128609dc1d0899f06821d0404e8551115d0e8606282f3069a267c13082ef05ee0b9c17c89a9195a38fc23089a30c460e741d089a908c2267c150829f1d5226940a643a1829a269458b89630c1a131c203880f1a2631bc3ab8637195218ec662439d8dda3b9a1a6c99f1669093650d83490909035e13081651be60d241a68211134a356462f80531bd2278408780d7049a2ff44f94375803a006c058868283530a0c38c83fb016201447a8415f9c623c5a0aec15f07b20dd40d4815d06310cbe1d5806309ad0bae4d187170c6e226202ec11900b90aee38f899684d70aec5e98c4d0da62872123c5851e0a18ec4b84239977e2f4c59f8246842b249450c41cb934e1a6438b847a823b26ac47c89dc822f078c7054099936a02644d789ad13f6267a04cc11d134e26bc08b8cdf1b5a02644b183d91d8e29843ef883f10660d3c0f281e71776078c05c80631342264c7478d8916520ae447c81d90f1104764d781170132258c22d806313421a644c18719033629e408e80b9107e1fd43fb83d900fa30f43f484151e35045e02c8063135e35b434c89a108b627ec69f80b1140602644b1814f05e60be417b83b91c7e01f4734871701a629e43fa87f7187a09ac3f48116829f02c412a41178fea1fdc61e869912c610544fb8be3138a26c409d80b380a62c6204cc9af00b2) (q (ReplayFast.packedGroup 6 0x1d419e81ac807726b401d805500c6268406a803b13ea267c05089a5135a00ec02a8d7b00b2018c4d0811700fa174c51c804115f21464063899f0a3200ec4d68063134200c41ec82ef09a602844d2811700b201f4020821b00a602644df87f907760572063c0c7133e0f6419987f8818f26fc104826f07de031c1558c1e81ab26a4144877308ae382a063c0f514f102664cf82090b2a09bc7374055933e02844d289ad1642035a021c99f0ba626b426980590142269408789a115f2050c09a8fad040606fc0f18aeb1002122c1428fc28077267c05089a5135a02644d4803b00a203ea01dc99f135a02644d480a1134a1514028899f014226940208059137e26b404c89a900c62684018833307b201f41f984d3050e251c0218d7b08b600ec57c8a191dae0bb41668055133e26b404c89a907e63b5c1668063134200c419983d900fa134c05089a5050e116c3118ab3027e267c314862b13d2188c03e80410142269457c8ec7092a031c22b80d4827f26ac10c8c7c80ab04ec4d58ec711f2125409f899f134a2c8402c814300aa267c4d2826d04920a14117405580aa15242a884570e42035209fc9b10a9a031c1a184e30aba20cc41f83b70da2088a09dc99f07b201f428a8d0f026a12f47d640d59d3206da020c0f913520fcc4cf813b135a018c4d080f913520bbc05089a50cfe35ec22d804909a6010457c8ed710e20b34033849515661c7431185d101aa11e209dc0f91352012405089a5135a03ee4cf89a909a6251c1f987848083267c4d68099133e02844d289ad135626a473680410fa502864cf80b3135a03e44d4803100fa083c05089ab187e267c07d813b003a03e44d489ad041e17ec57c81a9065d03e64cf80f8827721644cf40fb933e26b406b80b30bf61ac40508c9f135502864cf80b30bf6114c57c8a7906920eac61e834f007623e403e89ad0fd21e7c26389e91c8e3ab42428551043615c43c680a1133e02cc2fd845315f229e41a483ab187a1e7c4f489ad0d621dcc12640a181ae267c029805909a610043ce82ed13c202342988fc901421522059c9ad010b018c4d0403b933e02144d285fb08a62be407d89ab14f20eac1a48059069e034c4d687e9007630f420a84c71d5a3b1c755807d07ca346c242872b06fa083c4d4877b133e0f9468d807d0aee0df409d8f05016503ee4cf89ad179a1c240d84085933e0f9404280f9813226b207ac99f00b223dc65883b481d32be42f240e38bae175429a40df847e0e840f9406985060a143478247134500964cf89a9004a26b403484ad05c6145442d8a0480d717ec34e822712ee37d2034c99f010a26a44d18899134210f442689ab1d8e01ac034823f116e333c55280951d66037a034c99f135202144d18025113201ac49289a1087a26ac29c862300fa03a44f48809073e26c44b780e300d215c46b940e9935202144d1802500d603d44d540df933e02442008623109a01f451282c312de153407480de81eb267c03e8ec7087a22644d08623109a10040488cab0c6e2f944fa849d1d662894161896f0a9a03a416080df86423014071868e80d7267c1d18ad8804b009415b89aa804b267c4d489ad004a10f442680f501be28e43b68e830a320ab40358e11015101ae4cf8ec7135a10f44d4802501ea037c4268a391d0601f415982ad0eda1464035899f12de26244d48085134626b401282e3087a2134200809101520224417854d124a188c1908c05008e038c18789c30d1e0e3447240f5855a2baa06fc99f012226a42008085134626b4012843d109a037c03e82b3055a25bc0548089105e153431182c10642301402380e31392056434740e9933e0a0c35b871d008e3ee206fcec7135226b401282b7133e26a404289a3135a10f410782ad0462024420082b905c62134054882f027e049c3118759045608a4103820d0a260a0c06f899f00fa08c421e884d050609f407c80f501d234742a48555105e04fc09387490c4608a4103868f1d661464263849c81bf147c1ae83631c6a092c06f8307072d037e17e8a18804b267c012802e8153267c2a4833919ad02164cf89a900a20a1404289ad05d210f417184d31f76100435782ed137e2bac05480fb042902164d6899f064626a421e80850062052419180df0109052667a89aa81f7083c629406b933e098406281db00d62b8a06fc99f13520ba442680fb04de098419c899f087a037c31189c9164103ee4cf843d069e21346a4807d05d20a1402c83390292077402a8efd1352134c0288214810b267c4d484d305c60a1402889a118ae20bc25b803d04ce04c4181807d063624944b7815f010a38b4200815501f60402191c99f03be22b4191899f115a21346af88211356114c2fd8ec70bfa24c2410c99f050a26a44d68d5f1ad20b8c26989ab0bfa02443578821136122b621e899e909b267c57c843c8647267c4d4840100a226b417484d300620bb44178548823b26b40188623012a08fc5bb86a5029a0aac19188ad0ef62aac08e884d0742255a434c9a90ebe267c433802b0f49208643489ae8a8f151c4d74809996e26ba07ecdeb135d03ee07d80fd16851e161768fc88e133b2c4cf467990422182336c679133d19264d086491ae604e43c24669981a2e6c4608d228c7b3d0c5d78cbb0da910a66068bd31a8634e4404889b17d62a4c1b54227853e) (ReplayFast.packedGroup 6 0x1922013c99f0062268c01289ab17a222644d08b0f00562d8c2fd89a5155a2d3c11c8bd3181a1e540f58c23177e31445cb8c851882368c4d6873d092a1a0c79f8027135233ac692802d085239dc41b86190bc6364c02082328057267c01889a311322684311814d0556078c01289ab15f2174c71a8e471156174447c83ab074a1cf424a88630d4a00ac17588b514f500ae3ff849d027218ec49b81e711ba022a013c02513562be457d88b5098100964d680630076010c22b855103c600ac01289a915f200c44d189a10c46009c04a823f00d6269443689ad1cda02a4635868f0506267c7dc80530435010e4cf802b004a26a42008031134614c44d08027012a188c57c823f00d626b443682ef134a145476a8b371f7223840238055097e010c4cf4055933e269476a805514e6107c0214055934a2b6c5d38aea808701f471c8f8b15d604bc054403b933e00ac01d80311346268401380950c462be411f806b004a26a44d2886d05a60b3c15180430a62100402e81e300b23acc01289a90086100401889a30a62009c02a405d9daa3ee44708047133e213428a809108023a142a5855715d60cec05489bf072501664cf802b004a26a402184010062268c1d0803b1342009c04a862315f208fc03589a51e263eb42e5837502ad010e1d080270eba0942015c025135200c44d189a1004e2be408e4025933e016401889a3121a268401380950c462be411f806b134a21b4012811d1f72014c2888771085e00ac59b841d0c1218e432f402b933e009c57c8031134626843118095047e01ac4d2802510da047402c8fb90a2214ac02982bb121a010c217815100560d346ec4043933e26b4436802715f200c44d189a10c46025411f806b134a009408e80590432024420082bb044214b428f851100860aac0a3870106820d3478185671aed010e71b854a804b009c43680e9133e00c44d18af91342188c0138095047e01ac4d280430a5e36cc28f852d007630345e98795177e31445878e21120e313462c826b00822ec459586db19d23cbc6cc867900b202445b1890d155a308c0128da5135a2d3c10c80b107ee01fc3df832b1b2a3cdc0348d2f1b5220dc5d586d518323b9402e877110d101a604a8c4d167e32f202ecd2f0bc5010e01889a31342009c04a862315f208fc0358059134a024415d890d10da010c1108341069a05443b8802b933e00c433389a30c462c9411f8af91e0619ac32f802a80b32be401889a31342188c0138095047e01ac4d2886d00b21df4034405995f200c44d189a10c46009c04a823f00d626944368ed501be115a021c02715f208fc6ec80430062268c4d0886d1c6d010e2888456804b00c44d189a1004e2be457d8eb3199e14e445c892b10da21443a58e4709ae1014021853100b2267c57c802715f63acc4d48ccf0062268c2988ba70076034c4d28947047e39741348ec7135a154406489d716161524012823b018208c4112405988ae01562e58a24808700c44d187d90a6901064d08b0f181a31343698212807703640134029933e00c44d18af9135a221c22d84691341009e4cf80291352009c4d2820f0062268c38b85fb15f226b403d832e804f267c0138029135210044d68e6d016600c44d18af900762f44376872908d21d2437783eb01761754141846b098e38747428aeb18062b6a01dc031004e268c05980291352188c57c886d133e100428a83d90162297433f8417027500a60148041133e00c44d180b315f200a437886230e2e17ec22884530a2a01f43db8b1d07ea1834121840d158a118a014c99f0a2a01f44d28029033a043a014c99f00622f4c0138b4f1886366c7658cd516ce268c0598b0f0cda30045c98b7d174a308c4d28b3f15262d8c6928af9135a2efc2a18941074e00ec4cf8ecb19aa2a4c0188bd3004e2d3c621866d134602cc5878b6718022df46cd8b93174a349459f89a516c6308c5df8543074e25040b7805507b23e741488c4d00522e6c58f80430dde3032021c99f1b520f647ce89a5155a308c76587a319aa00c44d180b3161e009c5b18b4f1a4a2f4c4d6879b06122e0c4668043133e10442978b63169e349445e8ce9073619fc04e854c8087230c0218e0a80ab267c23b8ecb19aa2a4c0188bd3004e2d3c621866d134602cc5878b6718022df46cd8b93174a349459f89a516c6308c2a183a712822ab40b787a31a7239dc7618ce9033a330c60688530cd20f7c6a085e3170223345d68a8b0daa30641ec87d5100622741488c4c807736cc01d899f02de02cc01889a30fb2188c57c8a3907b21a8c3778f9d19ea0a4415c85eb01c611e41fb8054807739dc01d845b08d100ee4cf8d39134a2d8c6118543155a349460688531736178c6a088cd0c7a2eb401d8f7b1701015603b89bf0275010e01889a30fb20a2422b4041933e00c44d180b30c462be44d6845b039600ee4cf80bf10860842013c99f0a2a01f452f899f15f200c44d189ad00c626843118e350ba611a41ec871d0a2a01f4158803b066601744cf833315f200c44d1871d0ba626b403189a108d2188c01d83d903c639a41ce8cad0f322d740138c288077267c63c8f3b03c63baa018c9ad00c6268401d89ab01f226a40188059056a267c4d6805500c6268407c89a9006200ec4d580590562145403e80a1134a01044df8043187d01664cf83d91abe))) (q (q (ReplayFast.packedGroup 6 0x187a109c563052d083e4d588f90a1622820a4cd4d0292353a0d8c1b11c0d08360d88e04807f1e443c788f9134200fc4cf41f38126023c35d41f18996079a0f5c0c504b5079e24f8a1f092d079640e881913750776269816d0945076e4d382631541073e0fe81fb0a91072e0b98aa08327268409c8267032506ce4d286050d961afa0d8ce030a163802064c9ab082203220d6c045133106a636686cb1319067e3de87c30a9d06764d588a514d2229a0ccc9a30e4a181c5644197894e12cc4dc4191934205b44d08131038206620b2c9ab095e106c223415f885a10ac2a4415d84a6096c50886fc82b3141420c84f882af1c2c4cf83e515ad055619b837b0a11035629480d481a319f433d89ba8083268c4d480f509a62a0418681b3008203442a6414d8d2e1a5455d41499056209c2a741478e7a1cfc4d58ab4828716d4360413f8c162a7209dc9ad084a04d62658a96823b106427b411b866e13ca08bc74b1355043e1a583c481fb28a427a40fb883213c207cc7550a9d03d64d484d3062103c646f88dd137503a627b8a0909dd039636586c481c725fc4ad8723131502263aa8089150d037e28480d983c213ca06bc4191355021e28484f280ef01dc04340d583c213e2069c8291375033e3bb87f50e6e1cd2066c7f30fe2152a043c0870a9d03264d58447089e046c239854c818f132c2668658818319d433d80a4817f269c13081e904ad02ce20984f8814b206c05240a986aa0d5c2a440a5903e153a050c52909dd027e1a983510a91027603980e481330d1c1a28548812f26742c540958d921b2c36686cf0a9e1f343e889ba811701cc037400b922e002a003c76b000d02263b48006810f1d9c00340858ec6001a001c7330005020e397800280ff1854003407b8c26001a03bc5c9000d01d62d2800280db167c001406b8b3a001a034c599000d01962cb800680c71644003405d8ad6000a002c0070ab60012004c53f0011016629e800880af137c004405589ba0022021c40900110106168800480030a6c000403b85260022018c0a5000900b604f80048057025c002402980da0002013c057000900964cf8027015e1504012899f135a2eec12a4025933e26b40578f85004a005c0f28294804f267c058899f134e3e14012caf9006200944d58027005211d44d2845314f20d241d5802b05423aa2015c99f004a26ac0138af908ea26942298a79069200c44d183ab189e00ac03e834f08a21c5c01489ad0ff617344f485190e9a145c7858607134204e444b86c319521d5c06689e30e4e06443b8880e805700a401289ab0e862be401889a3135a11a404240299352009c01289ab00622f4c4d18af91c163b1c20085310076269419d802d144a1b5c6018083181a0eac0438c4f0f2a073c0f580410076009c57c89a5004a26ac4d48e0b080200c44d18531005a289436b8bd3181a1e540f58ec70676300c04381cf0756020c6278d6f03ce24dc4368ed5005611ec4e980290e221c7c55f4041808203c406289d3005100b64cf803b134a009c57c8025135626a44d682cd058e1254021802d08b63b52016c02513560b3424a89a9004e382c163804302de01040f88031134614c47638af9080200ec4d2833b17a600ac5bb89d30eca2d040f5830519fe00a2015c99f003626940b2826103b6033c5674029804e2be401289ab005a24ac6928e0b152634e4675803117a600ec238802b19aa2e4c5cc836b184626a46d189ad189a31647698f5d1cee22bc41b8887005218644d086d3053a178a021c99f004a26ac76380270062268c57c89ad0c4618bc3188c4f134227a42a9844d0356376464d83cc8083267c01289ab004e382c01889a30a623b1c57c89a9080200ec4d2833b12de02242a683270532174c76a403b933e00944d580271d8e00ac4d4803113462be42298717041e3524127845f075601f462784511cce00ec1618e1f12de225444988911de21074723819f171100ee4cf89a9004e00c44d1871715f200944d58d4907563b1c229845f189e399c228807d18c6083c7058531080226b407e839700760a3c4d881cb008e0c9c187827505020cb41f08064805b267c4d48027004a26ac01889a315f226b401684530e2e083c53c8349075610041658c4f1cce20f401dc99f15f200c44d18027004a26ac2298a79199a11441d58349069e1c5c2eb8e290b9a1d343038197134100b64d48027004a26ac4d28e0b1d8500ae436899f00fa00944d580271d8e0f944d4803113462be421b89a10c4614e4756872b060218dc6ec824f0a8e27a44d2821b1daa014c7dc40279132268401289ab0062268c01588991342009c01289ab1d8e23e4155814d1c8e00c44d186230bf626940f18af90c363b0c60f822d12b213942eb85710a32079c42f803a805726a434187d908ad009e01289ab1132268447c82ab029a391c01889a30c462be476380271c52115c2b8802b047e135c428874b15f6255c04a85790a3a1e4c24684308057267c57c802b029a009c7148031134622644d084571c6e26a42008ceb0556391c21780530ae200944d58ec711f22f4c2fd847117a230343ca81eb134a2ab46118bbf18a22e5c6428c4111362c3c5b18b4f04721b6c31181e31a4a00b443080411472217c116895909ca14640f3803a8083267c4d28da31cee30ec41b80410c3208cc2f1403b94fe) (ReplayFast.packedGroup 6 0x85630288e30bee1b2c10a423196462d7a106c33313622bca02bcdb5140e370c118820c80ab015402b8b4a88ef329c65f43018602268a23acaaf182e30aa239c091162111c628d84ff09e50d464d584bb08610aae5d58dab191a0aaa1a6c3510699112e225854888d7254c4a689ba88d31c743908a5b0d1d10c621889aa88c704bc5b043118ea20c4210ec34b0439117e062842e81430d2c050445b9aca03da22cc1cf09dd115e0f68efa86030c0c58e847d06021aea229c87716790d5e4d1866f06ad11461a580e8852f0cfc14b44418882153a227c5b901c9112e04f8b02846708cc50344478a161a6a222c34b19d90aae55c82aa82f32c9c0bc444193521d546128a410f5510f627d851b09ed0f3e1e389e7079d10c609b850716d910be1fb810e8853142c7774317888211141bb42cb931a1f2c4d484c905de0b2c1f9831680cf019c4d4441b83d20e7216cc33f01f50ade20d84ee810b14a420e400585b200145f788ed135612b415b4007810a001c52742b78a0a0adc20c8b5884fb09f40b98263015e096a213c4190a0e32ba211c9ad0832022a08dc529023510861ec8ece81bf14a419b80de883b10641a582fc883728cc279441788320e72208c9ad08323202207c4b7093510260bb81710151072e4d3825f134e07a40e543ff866e3aea1facb0b095a128a1f8c9a703d2098467343ef8a0214ea0a6c779029900f64d0803d063d0d4e0f78353011a2de21f5c9cb141636ea1ddccff0f8a340218ec9ad0c460eec135406980d20c7432543e3919e29dc46843e18c9a28fa1eec5610a9d0f364d684b702e62b1a1ddc4b713410ede1418717017d0ed619f8c92876326ac2fc874b075b227c53b88a087570f441ee83d3137102764cf854918f2027204cc099052d0e9e718800c874b024c166881508020e3a1d1c9a900a20fec5a141c7838e070c4dc40d39046034a1d0c07d04090e76283820a8737252c113439382be13ba175c26103d2096a0aec15d0de50a4626c89a912260baa09ac1351359051e39d814684d70a444d642498492269a134c88104d1022e4d682e704d50036006808a815b012c056438d8d1217b431485e686fb1a2c2d885a9177905ae342816a865b0a0c13e832d1349040608389e502010dd60af84f0809f013c5ad43458d0e0d121b5c421084615220b5c5ad1c7502b6056816b19f90c7622e854e841713c451684f4805b0814016820a805300a42a44197863a065a1b1c33f06bb142427c43579346180c486865b14ae197a144c99f07b2267c05b828886ab01ac2a74159866e14a40ac434d884e094219dcc37067630e21a4c98f1b5d086e38288f5130d065e25381971aca0f8c1f8821a868b259449a40f58e321aea033c05101e9012604883948083268c02089a913460124269887100ce2a0201cc5d91b4200e2075c5d91b4235fa020c051008100e64cf803907ca03aa0e8c54b131e1d743bb8b70835b269c6328b370506268c0e881ac868721fc1a141bd966e1bdc14181bc819f1d3c06740e7933e1c0c38389a1006e039a015c103005603fa1a1c961019a24d20a0c12702822d8207dc50501f5093e1a1842d049e057a1a1c50909ea13dc0f68098849f026412743418a120dda19ecb8517aa268c4d08bc1039218745ee8bf085572dec155423196f608c20bcc5c7170a05e211ccb7b047106c65bd81b086771b8c370854e8673153c5f7875511a90c7e4d0826302e62cca06cc52901b10c7618e831f13710cbe4cf803d07ca2f82196c6bd14b21aea115c0b904c208aa195cb0f17810c9e39b875116e101b603683650a950c8e4d68173064312bc24c431b931a153c3a3879085931ee416443118e722dc20a1c9a5131a06a40a1430d9a9a0eb46a743098dba153a183c0930d750c16409887a8607268c4d286010d8611643304301881a153a17ec50709f101fe5b9807f0d750bae26d89a285a30b244d084af13561d2c47d83b6859f26a43d48a6b0f550b262ba890114c90b0e2f6854a858317a42f3406b80d6019433142bb809e2f62034c64500d2192a159c3fb0e590ab61d8854c855708e45668a7504663222152c6210c4a152a12bc25713590a862d686fa853b16bc402429b934a180436586c2853307a414bc50909e10a1e4d58bef050d07de0fc81f71775090e0fa8242826b05b409a42958a5203a2149c1ef03da2eea053c94715d6152405382048523095c4d1863309310a260198be081cb269430280e4850f26ac4548b470e8e17dc2a74281909e2154078426d82fa05b44d0870302ea1bd2135c4ad04ad090e05c824284d31cf42d54257893227fc2504255979e2f2c03c8a1684a70ab4153425185920a9a127c50903de13ca126c7191349092e0fc81f70a91092638986ff0ded091e28284f8848709ec131816904b5000e0018083119d05e60bc8bde8117154c0098099011504fe15282a1027d08fe48a858e847725b42e141b1960206c211ccb13047106c66ff81b0847337f40d8420d9bf60832119cdf9041908c66e782311bca29f46ed4231952a37ba117c8890be21a442f3422d934e05cc0ed411d87fe20c41e5408f8a0a0472037c553011e01ba067c557019d038e2c980e283cf079c4d6422b934e2a844fe82568453112c4d542278ad225d2112c093133a1702111c56510f908863d689a88437159420742158abe)) (q (ReplayFast.packedGroup 6 0x7fc38b82011f120d64004860d051e102c35d896b04e226b2147c14100be07fc100835900120a3c1ac89ad19da267a147c9a31222269438b8f890b3626b44d48585183a09441474201801226b40ff814100be26840ed89ad134618c43178d7d06b2269438b860d0402102c35d828f92d609c607480bd891e10ac05e4201935a268c318862f1afa0d644888c4f0107155c04184b303d7123c05ec42d092900f620c8c7e801326b401e80091346269402f891103fe05043f087dd0fbe1f8c4d08f67017a313c4d2841f0922345c09c8e13133d02f624f8350807b26a400489a51346017c48881ff0e2e05043f087dd189e3e344d087e30fbe268c4d2860d0e2e1f843ee8c4f194e07a41e6841f060225ac279803d027208042718551017a057a01ec9a1096e00f44cf4009801205040ff805f03d628844d289a312221c5c3f087dd189e166c3068ca70fbe29c43f189a102e610444d5874b04e2107c60e8ac700ba0b7426b4271860225ac0748259885610b426f899e83d7268c4d287170fc21f746278f8c80ab106463f839d160607bc625400980be268c4d281410fc207fc3ee8c4f0e2e3e344d18911134a1f843ee8c4f13521c5c2cd85850c1a329c3ef87e3134205cc12f81e908e2002420f8c1d04b1002618084e312d604e4074805507ee03140f5848f001209d41d5899e84b3106c4d54251934626943068ca7087d08ee3b887970f2108c652486f883330b9c10e405f80be05041ac852501d228d44d640c79776117a02fc141134626940ff871705221f7c3ed89270fce1f94491891f189e26b42648a351352017c23d8199133e02ec3b080c71342054414980ab0461031e26489a9018e1b0c35d8585081a08942ed823b0bb908c67b58bba80bf017c0a041999346161c0cc8b2e842726842578137063d017e4d687db018a1d84244805e83ff268412c89ac828326b40fb405f8a820fdc4d0825f02e60ccc51a849905ee0be45dd8cad0256050477d805f08ce3aea0d0c2f7034107e64c7823483ef268401981db935610640e1c4af0861037e4d080df186906864d381cf03b500ce0198193933e05a61ec84ba81db0bdc1188bba806726b4019899f01da03be24789a1015602b40af40ed898e26844d68851133e00cc0e589a5099a0d2c075c0e90a360d2c4d0826709a626a426884c502da0fdc05580ed091203aa076c0b11342099c0b684990756045c13c81c30222084c74481ff01d903ae5dd845701bf04ac0d08b4a814f02bc0b440a3866e0a62024c6050c1626342d3854a806726b405189a11346267c01980ef014e39ec02489ad133e288405bc3d9067e3932024c049135209a44aa88510e960d8443385ad07f2276c402857f0729012619f83d91892123c294833f07b20fdc624804903ee0da427c40a7935a00cc4cf89a104ce07840e5834b00fa2b9406f89a1133e099c019834b00fa26b451083f30a12131c682842b016e029a06fc9a90ee2037c4c183d90a12131c5028ddd0856123c0758c7907a210145fb40a983c210b40af80a91ea505de0fc8b0681df26b426c8032813f09c41f74099885a057c04f8b5e80b3207c14e4033934a267c4d680a3134209440e58033085610b42478491090e31e40c98491091e26a44d0842d0856137a019c251134a26844d6899f039613344d1860d014600cc0bb817109261024074896b07c60b34153854903de0262019c251134a26844d6899f039613344d1860d04ce028c03e83d9067e142414b838101d20a4c0f781ed051e01644b5849907c612a425a82cd054e31e42a480331aca03ba0c9c41f04d213ec4d187170c1a2684133855100662d6c728819316ae014c27183570cb617542d38673067113ee055815e89eb1cc42a544e593461c5c31885810b35138e6278ca089bf340c26ec0ab0a9109464d689a1146a0a2419f852506c60a4c0f781ed04a103b607687750aee0ee408b849889b7291454441cb934e02e40e5433d906e0cf226cc1e1146a149c1b1449f9346313c24f44d789621e22266c9431eb50e56052880b101a0e52263c509066e0352260c5f111450126294804884b3269c0b981cb13ca09621b0c9a90ebe219c3988360872b180c1f143619d42152a1adc35b06c20e52259c0e9052a3acc4d2860d07c5127e4d180e9052a3acc4d287170b3618346538585183a394418043d58c1a123219ec8cb067905a61318169093d0eee19f83d5079d021e19f80868413142403e82088677342468583bb16d60cec77144ad99aa34ca225c0ab089512364b4875f07c50e9e2468be6821f0fcc0874015802600541d34481934e07a46d641978966065a234c4ad134d109e23489a684fb07d413e408583c2021208bc4b7096212bc08b8a6e81d703ac4cf4353884e26aa055c0ab06a5025e029809688ff11fc240896e88430cfc21044bf83ca1b7c475822681eb182c07a407183de01c410240f5934a16fc07a44bd8a0e13c225dc34b1e8912b638b868108f50dae1b584f084b3269c12f81e904b1129e22e88d0867b36cc4d58da315a60aaa182c33d180d015e77a8da700ae0c1224fc27f04b50ade4b5896306960ada24ec1f5056d125e1668a2483b7269c05c81da871f0fdc1c744518a4a114224acb23085d09461288548891b278c5f4448598da25bc78e447d83da07bc2a44479869633921c7c08d071d) (ReplayFast.packedGroup 6 0x4760eb811c855b0ab46a6432985ce0eea054c99f135a0be417b80a915d614a41b140a9935a0be405443159a8a342418a431f935621fc4a282868633241448c43159b460c520a4c55f02910c5669c8bb319960cf2189cd83152d0c3623e8296860f14240f08db084db26ac28a89ab056209b2156cd4f061a0ab2180c16d134100ae1fd8051005500c61ec807305f61dd41bd80311ae90bee1ec807306ed0bae15884488583142419f8376857f02ec197417780e605da159c34b09390abe4d28c990d022942153c16d09350a7620c841513550a66130850903d20e820a6c1e90a120462026c6290299011e1898871008e01342a682bf0a91037615880dd16190a5603e8ddd03550a4605581aa851f099c1d0428d93462f2c2a681451bbd09e64cf8d8b04f109fe2eb85d5153509e64b78b8880f301e43ba41d18fda0742046c945176e24d200ac08d002909c67cb84c909a6233c30489a284db26ac09b8164834314a46c7409583421f1c04a4259921a0f52126c34f01620f6c0fb423b935a05b42578f82846326b4265842515a1069e179878e80ab069c02a41c787fa0fb40e3404b8096152210ec2b5179503fe04985e101fd083e1998c28840326c44ea41ff9342099c68341f78fbe0fdc1e5404985de01220d2c94903f1048e09189aa834332643e48094832f1dc47aa406786620ca2024c99f00ce134c54c8067083201240c0817b0895053644785e680cf019c4cf40ef8fbe1332033c067029a10ac21680ee829b019c02483f306960f6c1e88e55016a3ed2077c3f3069603ba061c013002e030a085c28b1611036e4b3845280cf019c4cf40c3885a3ed2033c1f7083e0fcc23c8851135623e43a5834b085610b463c819703420f4402880ab034a3f240af88470ee2030c033888501b61e1c08587cb134a10540a685a71c8d07de024834b1caa02ac7da4197935623e4428874b1fa61f7c3f08c1d032d076e63c83c6833b26ac2fa88e30339069620c89ab085a10ac7c7899f110a02ac718815f1f922d6a0cbc35913561d2c0ed40a5903a02920b5c47d0979048e4aa812282a7182c1c64123935623e41d8410b87e6014404882851646042a068c283060d029640c80a50aea0342081c17d046209b2077cc7907b60f4205ec5d502d501c62e986810e3209b2024c2ef0092267c05584010832014426980bd05d201c205ec47910a2194a027c67703c901261a582ef009203bc4cf82e909f501264cf82b901de107c4d588f9034210b40a9804900a2013c26981a51c6221440ed8401015616cc05e8549134a375c2a8818116b6105472888851c52152c2d38a6f02061e1a068c0d10c8d03be02780ef02e20502077c99f0092069402780e913560144269851b0a46100405580ef05d207dc091838b070a15244f0817b04f2065c25141f788020144269831905f61282077c4d301de0ae44288fb5079107be0f78b7883d7175c2ea8f68834b0bbc15940498092267a0d0c9ab0bea238c5a441038f962862024c4450092054c2168c7905de0d2c6c840bd859a08ec5a140498ba6013c15c834b052a26940248841034226ac20a81a50205012602782ef0ba60ae42698049073a06840f78845106a3ed42508423024612c405e87908093013c1a58295134a0bbc26989ab082a0124081c2ef0439012647c8af10ba6012441d810302810126428834b052a269438c80e91d66174c15c81eb108a05043c487911ace078c0f681ef0ae215242ab854b0b72169c663805100fe1f2c0248a1883d739a40a6884a834b23e40d241dd8a4626e20edc9ab11f206942f78415041e03644d241a594e21f840848e47051906861ce841b020505d60b6840e82e307b40f78b3082830dbc1af84f08207078c0f0824d1cd103d625b81dc810702bc04140ef91fa1282075c5ff0581013e027899e80e30abc1fa8fae809f0bbc7d48445009e269407585070832013c4d28699088a21444c182ef0572134c54b84a11ace108c0bd81750962110c1fd805101de05ec3b888471dae0b7c56a812300e21522077c791017a048c26e40eb899a26aa070c3f307a102f602883fb07461eec18c408382fa09fc175404f85de078404289ab11f201f4263841f02a613ac21684e713ba31e409c85f9040a0fcc4a383d102be03840c0804e80eb1b641ee8bfc80bf313c2344003800626b202ec9a512d203d2001c1f700ba017c4cf800300ba07dc5388359090e1f7c075405f933e12241ac83f70e5901760fb8003133e03bc02e89ff09320a4c14b405d8fbe02f44ff8499133e0a4c4ff89a104ce037c0558bba80ab0694081404385f2068201dcc0b16aa28f477140098e9610c2001c9ad1342076c00189a500be07fc0a080090d320d6434a89ad00ea00ec4d48a2107f61cb44cf403b934624447b38082800726944d1805f122207fc38b80030b36014c4d0800902821a641ac8695135a01d40f187dd14e204247b384e505ba01744d484cf0986288402a89ab03d600ec2488258807726b44d480551356100423884f109662c0c28182cd062a2b1c0b88c4b18522c8c0468f2b0086041c01d89b883d712c425b8f8e800726944d1800903fe050434c83590d2a26b403a81e300be24443068631189e04242ab800312d613bc0f541ff935a00240f189a1134e05cc12f8ce6801326844d681db1346050402f8911134a)))) (q (q (q (ReplayFast.packedGroup 6 0x11847148192821f26a4024810f166205c44d180ef0baa175c3ef81f9034a155458e87170c1a188c4d5898f0a96142c654812f0e760c441038ca30db20d5208bc85d10a212ec4cf4009817600242ea80df933e3e12004c99f078e02440fb835f0766002405d842f05260fdc1a58461134205b4055833104ce0e542aa854b06ca045c06f400988c2268434c81eb01de175c3ef81f913a21dc471489ab133e24fc49c860b026e12bc004826707ae27e21d9c9a102da0f1c05d89a90802043c02884d30ba603bc2ea85d70fbe07e417689ab06a6267c2858291083212bc487826706fe058c242435f934202441e3869903d602ec4d18b17080e0d7c34c89a30c1a1c5c6548461121a3aa46278303111e329c07c854f17de23b41a9435f9352100408780ef0bae1f7c0fc89ab06a6267c4c7850b083204dc25780ab04ce1134223816304a2155c23e8c4b005909464d489a30e2e313c714855516620d7c2cd825106b7014c31341f7933e0f1c0d280bb1f09037e06f8ad0834b17542eb81a48123024443f80d7810a26aa048c0910a5202ec06b87610fb607dc1d9835a81af078429483c701760cdc57080d501ae08d41e440d78a16250c06b84f887930be421743c7866e2694117899e85d717542eb898f13061cc46ce8b4c845f0f64117420185d626aa0f5c99f01763e144b189a5078e258448f8eb304020b344d6808503d626aa1e3c9ad017602ac1a5855507ee2eec682426b84ae12841358f97194d064625881908783049c09e842d16c10eee5c18f1e86d30da43d243b1934a1a0438c8c1086270d2c27b40d582be142406a430b86160a6403e8dd31c9103e648689a5162e35644b1860d194e103418180f911b50a962a585ed054902de18989ac802f005c007801302be092a039c2f3016e267a037c2f7177631e4039806e875b081445443ab884a0a4c156428d935a05b41184023884a0eaa00dc16d0046007c00d84cb051906963ef81a4875707a415643a38cba293472943a19d66258407e410587ee0412185c60713790b1e36c823713490ab619b82c681b72424391898101b508ae11589a68453014c18587a680131064004405b9356179c09c822915be3c9454e4027804e016c5ab420b8a162514105414982920ab21cec87f1699076e1ec81da839f0cdc2a481cf1a210d5e29283fe855326a42c3890d0c5e0d5c627401d855200721abc9a910de1d6c3bd87a484030d2c5fa405d80ba38f200ec023003a080201fc357007d0e565dd872c871b056c0b08398871731640f48c4c871303cc4ea422f81523122095c555137a08bc2f38549134204e4095438580f611745364381875a26aa1bcc3e506f1092e12580a086f3250c2144377866e14241bc417582ea26b218acd251a7233543d18cdd1a1a33cc604831482eb134c171817486bb107c0a8846511a50b1e292835c843f3acc0a8821f198d094e163825282cb15f40b2436980ca1eba03fc9a50e3216fc03f4363983a228a1b0c07d0a1210e2106c0531f2e195c30740c187e60832059c5050165013e060804e805b00b408f435f9f2e3a6a07ac2e3063a268c26980f51f6e26821acc50516c90d5e533878a854b0a9478543518bf2291a19dc7f50fee269c61e8cda81a733cc68480d31a01002e3d2800b044102ce29280b286331f443388318808301044d443078b6e207c40b42c593523044639814308810ac64b4875f11a108ae0f4822a854f11fc6b242a39152292c25882a7134108162588f9715a1053603e814c83a7149419b82c480f30f6403c40ad85f202b209dc2f30275063e258823082cb1ee44ca410f85de043a095c9ab0562059208cc8511f1d034e684833b0f8233fa04dc5b701a6205a018c119013621244d68031171e26945c8803103a5046608c83a910ce1df40188b50823300c457b409b80621fb44338ac3135a00c44d3899f0172219c1e080310ae500de17780b680630ccc3be89830fda175c69e899f1dba00c401b89ab00fa143442b85511aaa357c158847d071100de3be89830bae3b743f68d3d006214344cf8961135a21fc5a6807d006e1df44c185d71dba1fb469e899f10fe25845a689ad0062143442b855104ce026c0f182050256257434c89a5133e099c03e8985060d026e2eb8d3d133e099c03e88570a120cfc7438e250136175c0f481e108f62694141862d12ee02c428780f68137046404d89850a9900de4d087731c6e268c0588d3f01ee2b9c2848ad5067e1ec2018c99f13061fb42eb8d3d10ae1df43af886712c21544151829f189e30f41d489a3134226b40b68c77006226b41e180b5152e057a018c18f01ae107c4cf8b4d00fa2f8413380370a120cfc0af84ed023200c20c7cad1095e26ac43f8b4d17c2099c0c7820508fa2a3a102c07d040a14221a7c9ab082627ba1a3ceb30a4a0f8a17ac9ad05ea359a004c2b90011038e48480e2867b109422842e785ce05d203cc99f12de01e42a640e390f2038a0eec51b03b90cc6198842d177613b400a4339931a2652198c42d085631e427583d915b9029605289a0806300c44cf4047808e26a2197c33f09dd0bc63b882f307890136350804c83ef0d3c0fb40c3818626b20cbc7d7032d05d60ba89ac81eb0b8c07a409f87ce027a07ec0fd09dd05de1a381768577269426d86c281ff0a0c07f41d785e20aea03ac6dd00e9) (ReplayFast.packedGroup 6 0x4461fb81110842267a089c047075904464d48432820f26b420c810681ab2d8c06a8f6318b231041c58c4d1856029c5df8080821f14a4159410d83ea0562083c9ad17760c8a081c50b128a13ca064ceb30a4e2362020c0051d8900ae1fd89a9134600ac02040c1838a0704060406b9242329403580c880e7268447c807281f321fc20f845081ef089c41488250a9d033e06780f680e715c403940f7934a1c5c35d40f5934e001434c847a81d711f420b40b5816a057a06ec99b13be283c617861081ab3cc40bc406b896201aa037c33300dd03460c18102819f1a5c34a8f668013100c00440cd82f60f02064c3a3134500f601e89ac81770ccc11740b3866e02ca05bc9510435025e17389ac81233e5c114401b8036268a03ac76f03a901ce4d0870306a1019e1fb8f4680c3260c381868118de001202dcb4f16c605e2028c049060101361f089a0809726a450689bb12061eba023cf97121a33ec4d1403980fa14240f68ddc806b154c4c7875f0a9603342708c8b05f500be38782ae803b07cc5bc4005800a26b2004c28b0a462c22003c9a1135604b40b3837f043a1e82002c99f078e1a640f580bb1f0a260c2e985d50bae263c284807d07ee00e4714860b001200bc00483c70176001c7c280391c52182c1fb80ab0a1217542eb898f0ba6260c19b869903d6011c0028153082a0a7461e804d135601447138139135602ac02387cf0106155403e8509066e016c2a684ab094a012c2ca820309d209bc13286f9050607dc079838901ba0dea002c0bb000e3e142e980ab07ee011c3e783c70012274401c8e290aaa01f428485d50bae263c4c18005066e1a640f589a104ce05b4758803500c202ac2848337003a0a242a44061934205b413387710c162f2c2a6855f0262018447c819080c33a243c6898d0f6a32a437387170dca1c3c2f3801b14da22540788281130d00be4d18df30e2e243462784e30b36329c09c8053020e368401782990df209bc0df820300ea2c72028c5d30176368402289cf01a203da025c24102421b0c5ba8201009603fa023c33708e60352004c3c701763e1401c8e290aaa0fdc05589a90012014426982ed0a920a444d0829d05e9002605d8f85007238a42aa80ab13522cc41e3860b07ee01f428485d50bae263c4c18005066e1a640f589a30e2e313c2718139001213b40f481e109d201cc37c82510d762c7413786ad13420e9410186410c7e09c41228241008e1e32004c0bb1f0a175c1e380391c52182c2ea898f0d32268c2718139189e02ac2848983061626842268009051d011e033804680730fdc00380bb1f0a01f405585090baa175c4c785d3066e0f1c34c81eb05a6155c3fa8777046a0c9c01c89a907b205540a38d1b073e07445b882cd034202444d48fc900a2134c1878b43166205c41e0854d12de018469b4091934637cc38b860d163a2c5c6f58ca90d5613a411282950b8a268411f862319a225c474e8053012e2cc4083855912de2ff4093820680733e143fa807d066e16ac1ec8146806b26844d5826d03fe1522017c9a3121a175c1e385d503d60bac4d58505083218344c786991b4204440868113005e268c48684190c1a1c5c4c783370d3212bc25584a5134207741528c7b0c460e8c12380cf03ea3862017c02f0fea1d6c68f80c9119d00be7148c4f00b500262ea85d7131e0f1c34c81eb1346183417589ab0a0a00bc0f589a305d626ac25783c702be155c2a48c4b00122b1c4d4402f9c52313c0954005800e001417483e506520cdc055807d06c211f47e4854900720ddc1e089b0801317542eb898f13061a642aa8d9d04fe08d404682b90a162a12002c3290baa175c4c783c70d3207ac05d89a31be61c5c3068005135200bc0488007000a26a4171833701760f1c4d18df3005e094c19489830d3200247cb84a100fa0f9428480ab195602dc17f80ea801300144d480bb078e268c6f9802f01ea0b8c200860d0e2e0ca42ea85d7131e1a640f58035001102464d084b7012200d62638ca8805f0ca44c1869909da10b421589ed0a9206ac01a802f1342360c075c1571c9100161e389a30c1a0ca42ea85d7131e07ac4868005084a106446789ab0eb638a420a80ea800b0f1c4d1860d0e2e0ca42ea85d7131e1a640f58005121a18342ea85d7131e18bc6278633063a367413f875b03ce287c11a82b9119e1154285837916b100162638ca91346243438b869901f20c0c65380050a9d03ae15f89a0800f001c0cc899e8123268c38b89a908020b8c07a800900d73e5c25040099346183423b835b0b35001e04883c70d3207ac05d811700120b944cf80ab0662043c21787610ba603bc2ea85d703f226ac4c7850b1272001c23089d10ee238a461e860b009a03ac1eb813919460ae42238449096212ac25289210aba32a41418717134601ac0888113054e07741aa406b8aaa2c3407b834d008a04fa003c0bb021e1d841e3842f0bae17544c7899f0662045c00480910d3207ac4d484010092268c38b860d0c4632a40d280eb00e626a402489a30c46001c4d1860d0e2e09ac03582d0800f153c3a28ca30596001a0d2c0491346188c2ea85d7131e38a472388ff062206921aac4d108062c2209fcf25027d07de2688b08834b334474e410f933e02ac08b800901220f1c34c81eb01760bcc087899f015606942aa8bba834b)) (q (ReplayFast.packedGroup 6 0x3a4c03a832e80c7016c00b899f00c626a400b88510e9625543eb805917de0192031c9a9164201244d0805103e2134c029806313060304328813880cb01244d0805109a600f4177815680c726a42698053066e046c1b6820280b7267c46b8017134a03bc029833701f6048c4cf8015134205b419b81f707b202c40af8375028203f428084fd06e6000c29187751aca12a4568405580ca018c02a81750f0d01560ba81a71db5005e2d0833f133e014c02a898305b2016c29480a1002e040c21581d101c901d600b842b0381016e02a8983133e0f6419f805b1892123c14b405b933e01dc4d281ff0186015442082691076260c41a8a490ee21e8c19f899f00a6016c2c1807480b70b5c02d8bd50c9e195c2bf81e7042a39ac612405b9a4a025c66a899f067e0b5c6748b4f134a28f459f8c21105a016c7b189df185e03547698f5d014e313406e8b99151a2d8c0e482d91b4637dc6e683d915a636cc3868f351c82054c66e8cf31a1234b46a38ba3027e0f7c01d8bc111f207847e94055933e0cfc029805502b214a408180e503ee086c263405580aa2a4c6e680c30f46267c1ec833f1a4a07fc59f882d133626946108a3d168a03247cb84d319d2036c06484d1098a269434080c3133e0f6419f8053016a0ea41b3858301623124053848f091211ec04f828308b6146c27e84f8816b014c4cf81f7019226941ec833f1892005417b848f0169036e4d08bbf0e0617e420a87fd1cde277c06d8c2f169e035462481990402226c2478cd51ede25045cc820b1f262e7c0bc80e081cb26840c8832f083e05ea070cdf705b20c5206dc9a50d0215f41d887191eee319c5f785f701ca3acc15b85b902060d8a064c9a50d020154061833f133e014c03b816d03ee03241d482dd06ce160c2b680b11e9e0fdc00a8009014e057c25c8ad1050612d425481b708b63ef473e851b09fa0e344ea40c9934a267c1ec833f00a607dc624801505ee057c05ac549041615540bc829680ef0f6419f89a11892005417c82f702be3f24568807d062e064414b407580a6267c0fb89a50b0e15f41d88075002a057a03ac16d1d362b441058ef305ee12c4143831f183a0cbc2a9821f03721522039c2ef025602d4070405581861dc419f81ff133e219c3af82e100ea00dc03b8f9713fe13142688c0f0292032414f85510b06015403940c99f2e27fc3b888670ebe303c0a4812509a213147cb82e10ebe0cfc02981f70486015403a8ecd0ee2219c3af8c0f0f6a3e5c17082d9067e174c06d824901e2028420f815f0192154c081815a824b0b8416c80a1083e05ec285811a80ef049403b899f00a6019a02ac0b102ee0a140af83750742140427e83e31aca06d40e3805482b713042a540f1850202dc07841498f6a1ecc3af877110ce0da403a89a50d0225a42468c870c0a182c3a98e29016215bc387871b01a60a7c1d480731e9e057438280f1037e2832069ce3d03d501de59f882d1336267c092805b169e3d8c4ef8a0f16c602c40ff80c3006e33a417082d91b4637dc03a8dcd0f4634945698db3134a30846178a3d0d02096406a8bd511361c345cc8bb5151a01dc14f83a906ce15ec0398f4f0392025c0538eb119aa313470b81491da639045e08f5d19ba2d5401d8b9f01a60f7c0ad40779a4a030c3d1899f03fe00dc6748b3f105a049402d8b4f1ec6277c617899b141e269451e8c2101aa226c5cc8a8d16c609645ea870d176a25a434082e105b201d43af805302a6268438188f90bf210540d28e290a960b7c2de8e3b0fde068c0d986a900ee0e020adcd2d02b5054e4d28c21133e2d8c67482d91b4637dc6e6833f1a4a2b4c6d98b3f039207dc04b80a719aa31347698e411eba33746798d091a5a351c5d1813f07be00ec5e084150a9614242a98374824b267c061803705c20b6403a875f067e014c2c185870afa174c76682df00ba049476682df1566267c0fb809d085610b40e8412593423a6458a860f02a2054c71e854b0aa60df45dd8bef152e107c1ae81d502f502764cf83d9152e2b4417b818b03120634092809c80bb036c2e989a500ba1c642df89691a76319c42a884f12060aba10dc42b085a0702101c9a905de0fcc070801705da31e2061c99f067e26a417784d307b2014c1f980e105da030c63c4201967e1ff44cf8b63010239040418c4c83ff26b421282ac82f70f644d088f90bf2228403e817a83732d840c481b883ef0be45ec41f5935a07ce0288e7083e309ec13180c503ea096a0f5ce6b0a95030629480c1156506d602981510caa06d203dc07b094d049e60e896903d6049a03ac7eb00e907ae3058a6c83cf161427a41e1857204c20eaceb3020507460378bd9038331e468e815e82570bbc09541bf929603da015c9a905de00aa0d5c52107fa042a0d2c3af00c6190a0d0c945068506464d588f907b217e44a2807d070205ee15c82c082f327147ad4171928a0cec7ad416f935a10940f840eb895e106407580010861059e4d684190641056e6a3813e82af3a6c20f82a282a7220c613412182b6058409041478e3a2e2c5e087fc808301044d3413f97060eec6ae88cb106e0aaa09cc9a70ba6109a098c07d068104ae4d684d31d35049e2a58e3d0eba375a090c391145a0e5a088c9a1095e243c1ac40df933e05bc4d4811101be347c4d58461067e3d9206fc7f501bd) (ReplayFast.packedGroup 6 0x1c0c4d286810be631cc03d86e9009901b64d48617194a08141b4406799d226a43d18b9880c7032c5a2405f9bee08e202dcdf704650166167806280ab03ac4d5403d80ce269a019c1c3135500be0f680cc80571ff40404021934a25a402a401f935221d40b289a50d0225a400f400b935a02ec0054017932a08343d7400b806e26940008021002e00ac017800b0e96235c4aa87d710a201644b489a9017a065c02285d7042a30741c2402f8e9605b44d4875f12aa03e4212813b00b61e941fb8867084100ae00089a9004226944d087030bf21054737802f02d1008601b800107b226a400589a5067e173c00b875f0d0200f40b687a700de24244ca87b90f6a06a4462870f0056017c46b80f10042175c2ea8126804326a400589a5002e26543da80010ebe1e9c4848681118a1c3c015871903521ee44ed816d016225a402880f10066008407b839b0bee08540d98385100e107c4258047040a1dfc44f405f934a25a407c88c913d6063c5ba85b7050d00f600083d91352002c4d2833f0b9e005c3af868113421c0c2fc84151cde1e9c47c81a1121201bc4ca805f0f6a06a4462818103060b7c387864500561acc01e855700d901be1798771079d017e4d4875f0b9e1e9c4848f9711f217e44d28681132a1ed4462870f005601f409882b90702106418b8ad080b722cc089400b8016235a01ec9a10bf223e4322830d0f0210641c0402b92962544025400b909220ec4c18981106a21044bd8845006e2694000801712d21a044d4875f007a26543d3800b0f6a016c019805f083e29b430280450b6e00ac04d405f8002005c4d4875f18ee02b474d82f7061900f64d4875f134a25a479f868113421c0c2fc88f9082a39bc01e8f6901a616f40cc81b3063500ce0008995135226943af800b006631dc21281ab026a0a341de84a9096a26a43af89a512d21a044ca87a7012a23241eb82bb16ea15a414180931aed016e46f88b107ad01164d488670ee20ce201ec9a90f720694110403392d21a0438c85bf076201fc0cf82ae805f1d0405e854a805700bc4d24029894a1314568401f8e320b12000c4830002006e05d899e800f2684257816d066e141471383d900ea09544e68194800300ac4d2801b133e235c21a89ab003e00a400d802b133e001c46b89830d1a00044d6801f028a132c03989a518f6001419b82df07b208c46ef84ab039a01f450b4029935626b400084cb00e6006c015899f11ae260c34689a518f61c0c002833705be34fc1fb823106ae12ac25281ad037603cc2378398803f00042924007933e00ac59a8007003e00ac4d2801b135a267c68c824d0bf21a347118703000205bc0c182df01a2175404686b91d2a02ac2ab8fc8803f26b40008007084a022c4d54007935a0fdc4cf80b1003601244d4802b134a0d2c08b82f1000d006e4d6802b134a00a44d58945134200044cf88d713063d6c29283370fee1fd4002842503a6017c00d896f026a00ac4c189ad02da1a344cf83d905ee0be41e18e0d003e01140e280e7037900a64d08cf9000300ac4d280011752267c46b8029134a26b44d0802b0d1a000438c8cd912c6267c2e98983066a00cc4d689a102da267c257890f1f2a0cdc2828bf8806726ac1ce8017107220fc0378995028626a2014c02b000226844d6816d133e26944d088d71d2603bc4d4803d135500064cf89ad03322694015899f000226ac43f80291e5a2bbc39e88d71c5205c2014c00113562b4c01589451b4631344d28a3d18422d3c798899b168a3354698899f16c636cc69c89a1178207242ef89df185e31645d280291a4a2a4c46b8a8d173a260c7ad84d50fee1fd40028f3500be39045ea8cdd128235146ad883717562cfc01d84ad1996232c6d58db71b8a00cc4cf833705ae26b2019c3df1b9a00ca014c001135626944cf802b01de235a000c99f00562cd4199802b0d1a00a44d280011e5a267c46b8e23135a001416f8d3f07ee106473880df01620f64682854b14060d642a98bbb025204f40f68b6080532694000899f005626b402489a91cc60fdc058834b07960f141f482f3000f1a344b18949047a223438180051e0239a470b8e61131e16b415085a7057a1ad431a861680030ccc000802b0d1a267c4d680050a0a389c4d0816d1e960fdc05883d9090a016c0884001934a26b44d0816d095e00ac4b1868d129209dc11e841f11162b44001802b0d1a252411e841f135a267c1fb834b01621f3c4d080ad000205b47a584af06de0dc415a800701da00a474b402b933e26b419b80b107ee341417b82f9005501d64d0816d1f2a0442039c403021501464bd805080df0cdc0eb83d900e5019e0a3830480cb0cdc047402b8156057c186402185061c6c506802a803f052c236846f071e152200cc021003e00644cf80b100f1018e4ca87ab080a125a02dc2730506280a01fc577007d005e00b89ad133e015e19f83d90526312202acc1b01fe06ca028c855016d00ce6b88b810362231c02b4017935a267c029801700b600cc02889a90afa019c4cf403380b6005c4cf805300c611144d480670b0e01541a5899f006610ac216806f03b500ce0ac8123133e07dc0b6834b0a52028427c8f0106de00cc04e8ab280ab2684042812280a3134c0248051134211143a5885100a9018e02d8017133e018c029815902462684294806703ee))) (q (q (ReplayFast.packedGroup 6 0x10640328eb3163a0a6c65480150d4e012200ac003134e000466489a2801700dc0194009806e009c6d980331b4a26ac0018c4d0176269c0008bd31346269463d8681003e2d046178c5919d228f45b18b3f184200240158ec11ede00c45498063009a34e40278b4f13521e8c30683371782268438b83d9003206646248cd519862bb473b800b135614144d084af0832269c38b80f50082037c319826f189e154c00b8bba80170194759829b195237b41d3800b002a017a013c0331356106400189a70002268c05d89a518f626842578505182614941ec802701620c4c07380408067000c05d89a70002268c4d289a90e62019c019833707b2312417c824e801326a448689a7134a1c5c004805d1eed005659f803b002a3c52018c9ad006e000c4d38001134602ec4d287170d0226a43b88867118a1d7c521402793562b2c2828019069d007e5ca803d169d005e542812d003d002e41b800a802b10dc66a400b97563dd477280591832016c6904009934e0aa409c4003935a364c03b89ad00da268c004817300061b2c00a800b135a00240b98077000601b44d180b904c630c434380bb19b1002e08781670096010c15b8070800726b40048173002a00c421d89ad001205cc00a84af0a6601dc03689a30c1a02e41318c3113521a1c4b1801707ee270417982f9042e356451b8ca90352024c29b834b08320474568800b00e6000c15c81211d9209e2005c009002a012c03689a300ee1a1c05c89ad04c605cc257853313820be410b82f312c630c43068ca90a6e05fc51b809307ee235c059800b138e1c54013401780ee258c34389ad001205cc00a84af0a6601b44d189a9121a183405c826318621d7c20c84991efa0be416a82170d8e356451b8ca90d3e231476f86c90ea62da44c7886510e6204447385a311d20d144bc8042802b26b400489ab002e0fdc13e834b02e626a405c806d1346235c00a8b3b17760be402181fb00660e4a00bc9ab002e002e4d4806d134601dc343833301720fdc4d682f110fe243400488d70176002c3988066802f0fdc4d680b916760eaa004c077134201b44d4801707ee268c03787171aa6014c61d89ad069602e446b8015167601845dd82f705f210b40048459006626aa037c481135a0f641a58bc705ee01ba035c8510ee201aa03bc0bb1349011e02389ac80cf258c4d48983073a037c033407587e202ac6c1401583fa0052005c17304c626944b180af00da268c30689a9139608b461883eb065a13a421f81a9001500ae5a78b9517a6268c386802b065611d2013c33702e6098c4d584af0a0a1064713811f026625bc2a68027020101460578074806724343b88051134a183434087171d660d1c58e8ca905361d5436786c90a9e14dc2c488dd006501d6051807d03d20262039c9a500da378a038c6811639002e049800a80df061c0c281ce80db26b40be800119e1013e6748f6f009d00d672880350a9501a63ad8ea880cf1fdc7544009802607ec004404f93521e8c027405f9a5e350202ec9a50d0a113a02ccdcd00bd013e7c98b9c805300a44d6404d9136019a025c1fd03f6041a015c02b185501262088ed91ec1011e26184a5094101161638308806723c418c402d935610644d0803306a6058c25781370a0e07a40b9825f005900d608485a6806326b420b829302cd00864d1890d1f11007e15a811e802f268c306890d0b0e1c94509400b8afe0162004c50506d5001e5dd83d08003002c4d589ad000e005c00589ab135a00844d084af02da106400488d70002001c3b88e9303ea3bcc11d84991f2e0be4125801e8043002c4d588d7000e26b4004808500921064000886b134a1a0438c80710ee2108c428875f0762306c0364009935a001c00589ab0012005e4d481f2801300244d6800b01ad00264d6800b13561064000875f11ae219c00387d7134a1a044b48307001226840b68771016207d40238ef302ce1ebc04883bd00422632004c00111ae001c4d28031135a002c4d58419001205b40268166801326b446b800110ce001c00589ab08321f5c02780490e06012c4d280310ebe25a418380bd0d02011416d8c73036618142f982830432024c0268257094a12c400489a50d0225a40d9809318e61c3c38d8283016221443af886712f601bc3748903006a005c3da805d044500260cb86e700d20ac47cb834b07ee002421e8d7680bb0454082404d85ee0be41df816a808b1dc4428875f10ce01144c6806d194a0ebc2bd8ca318c2013439d82c2809f002c21189aa8097235c003804b009e26b2018c0bd0fae252401881f8809f00040cb80050679012e4d688d713060cf201ac9a1009e23cc0f2401788d612fc4dd4007802e002c4d580071359005e4d68035002e1c0c039868d11ae260c245800b0dd500d6000807311ae005c2e9868d1306002c4d589a90062017401a8249021900d6000800b11ae01cc4d480170ba61fb44c18d3b109e16343b880310ebe21ac1ec80e312c21a344d5804b12760d2419f85bb1b721fba00bc07311ae260c00589ab0d1a005c4d68005170d005e05d8073134a001403989ad11ae000400589ab130614144d488670ee202c41ec868d1a7e0b7c19f80df0ebe00c47968a03006a034c1ac8c491776157c09e898d002d01ce19f8325001626b44d5829305b1013e4d080a50be6013c026406f9342) (ReplayFast.packedGroup 5 0x5c4fd8d3f0162280c3c18001029e0ee403e8d6d01562eec017854d04ee0e7c0aa40019356021400489a1000e000c1158699033626ac05883f712c600340cc8001045600244d080071356005c00189831cd20a0c05883f71b2a280c05584190ee2141c1a5821909d2146c291814f05ee0ee45dd8fc9025e00bc2318029040e0d642a681511aee116c2b08093035e2dd456882c90015003620e82931675001e02b834b001a001c20b89ab0012268447c8741069608ac20a850909e2107c215842d033a31e400a855100fa026200ac417135608ac00b8009134200d40cc8014801b269428480d8800f0d2c1ec850900fa0dec02b8297010e10ac2168387070631e40068006802f000c4d383d9067e02ac62482f905ee057c002830c801300244d3800280130ccc4cf83d91892007c00b899f0032268c17789a900120efc17c801d0042005c19e4021921a02a402a80ab02be03a42598eb30eb6033a00fc0a91349007600c860d1345005e00c89a3001202a458b4009802e078c04983c3077e267c0048b790039005e4cf80090032268c05489a50e2e0bbc4d4890d01260f0c1df899f002e267c2a9801d977600e200bc01704ba268c17789a9121a0be402a81ef1776057c2aa80690965005e05489a5133e0cf434c8963130600644d1871707860efc00e8c4f000611ec7148293002d007619e82ef01bd00661998001133e0f6401c80ab1776312200bc5550c0e00745dd401591f236fa005c237008a2692001c99f135a000c00b8199002a26ac00c88f9018a00dc1da81d913521dc408c40038696000c130800b0a120f6403e814d06f605844b7892c802f00544d580190106268c00b834b018a0bbc17b89a9003e26941db802700ea1a640118020804f0be4028401f83be084200cc0031342006401c88be80330fdc062834b1a09005e6c28623090100561a581e9018a26b420c821905fa005c05f8275002a0bbc72683d3008e077200ac9ad002e072c4d080c5002a26941a581e9083212f404189a3076e26a406f8019145616146a94019802a26944d68083002e072c4d0848118c203144d183b7135219940c2834b03d2106425e8963033202ac03a88bf018e28c4035860d1951005e1a5800303d226b420c84bd002a269434c8963018a020c4d183b705fa06641fb85250c1a32a400b80371359005e4d482f1003e005c4c68537023a0064016803f0425007e00181e904c2082200cc9a3121a188c65180890d25005e4d28601058e1b0a00ac08513590006000899e80170f640984001800600044d34009935a000c4d38001134602ec4d28c7b13421c5c340860d0012260c524800b1356)) (q (ReplayFast.packedGroup 2 0x267c1ec8001001e004417c820e8003267c19f83d91892267c000807d067e0a4c076400180260cfc28481ed06ea26b44cf80370006006c4d289a9133e000446b40038326000c00489a08007000c4d1801b134a16844d386990e2e00144c18e688003001c00489a10002000c11586990335000600480071342) (ReplayFast.packedGroup 0 0x1935a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 18, ReplayFast.get4 done.1 0] = [0x4800000200000000000100000000404000008a000000020000080000000, 0x4800000200000000000100000000408000008a000000020000080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4800000200000000000100000000404000008a000000020000080000000, 0x4800000200000000000100000000408000008a000000020000080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 18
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000200000000000100000000404000008a000000020000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4800000200000000000100000000404000008a000000020000080000000 (by simp)
  refine peel_all [31, 53, 85, 87, 91, 114, 122, 156, 205, 231, 234] 0x4800000200000000000100000000404000008a000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000200000000000100000000408000008a000000020000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4800000200000000000100000000408000008a000000020000080000000 (by simp)
  refine peel_all [31, 53, 85, 87, 91, 115, 122, 156, 205, 231, 234] 0x4800000200000000000100000000408000008a000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
