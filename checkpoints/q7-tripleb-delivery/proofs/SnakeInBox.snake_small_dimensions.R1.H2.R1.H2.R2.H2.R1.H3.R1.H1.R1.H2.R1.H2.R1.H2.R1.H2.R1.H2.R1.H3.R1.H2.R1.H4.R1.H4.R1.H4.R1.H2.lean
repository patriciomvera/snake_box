import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023fc7e881)) (.fork (leaf 0x1be2844f897) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf0dda256)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb9d6c236)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13a844)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023c440871)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10ae0e264)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xd8daa248)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x13de744e6)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xba1540e815)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xff5f73ec)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc9d8c240)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13365f4bc)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba354668c5)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x114e22442)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe3dc037e)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x14968b288)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(prev h 40 4 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f899) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf95eb25a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13c8c8)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x110619268)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xdf5b724c)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x144681286)) (leaf 0x1f63cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1318b2)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x1386694d0)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0xb1d5c2b6)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xba1642a815) (leaf 0xe95cb252)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1b627c4d88b) (leaf 0x14fe9828c)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x4f01e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13b846)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622b45288d) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x10d613424)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b124a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b4f4)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b452825) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1025fd3f8)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x13666527e)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6b8d3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x117e2826c)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0xe6dc6250)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x14c691520)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 5 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844e891) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfc5f13e0)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc658523e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x15224444809) (leaf 0x12f65727a)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x63e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13583a)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12781e)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x146685508)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xee19c2b847)) (.fork (leaf 0x1722a452889) (leaf 0x152874))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1328b4)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xd55a3246)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x16224446889) (leaf 0x13b66f280)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb5d64234)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11fe38270)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xed5d3254)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1546a128e)) (leaf 0x1fa3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12c828)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xbcd722e2)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x125643484)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762bc5588b) (leaf 0x15587a))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x12589a)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x142854)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x130830)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xcbd9031e)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1346614c0)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c668cb)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1368bc)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1288a0)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x14585a)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844e899) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfb5ef25c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc4581300)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x12d653278)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2c45788f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11161b268)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe05b924c)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x145683504)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1722dc1c837)) (.fork (leaf 0x15229c52889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe619431823) (leaf 0x106605262)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x123816)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x13a66d280)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11a804)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x11de34270)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xeb5cf252)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x1b62ec4d88b) (leaf 0x1478de)) (leaf 0x3ec3f87c0f71cc3585b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(prev h 42 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 39 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x5d03a)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf75e725a)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x106a0b) (leaf 0x12964b276)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15787e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10e615428)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xdd5b324a)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x14267d4f8)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1035ff3fc)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x122814)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x1376674cc)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728e3)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1378be)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0xe7dc8250)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1b62744d81b) (leaf 0x14d693524)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 77 [78, 109, 13] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15222414809)) (.fork (leaf 0x1c629451883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfe5f525e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc7d8830e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x13165b27a)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17a2ec5a8b3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x113e2043e)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0xe2dbe37a)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x148689288)) (leaf 0x1fa3d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x153876))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x109e0c264)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x124818)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x141852)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb7d68236)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x121e3c272)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x1a23346288d)) (.fork (.fork (leaf 0x2f05009d1342504601c) (leaf 0x156ea6290)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023fc70881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf1ddc256)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x124e42274)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023f44087d)) (.fork (leaf 0x1762b45582b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x133836)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xd9dac248)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x13ee76282)) (leaf 0x1fe3bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xffdf83ee)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0xcad8e240)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x133e604be)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be35c678c7)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x115623444)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe45c1380)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x149e8c288)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 6 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x12c651278)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b5))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x110e1a268)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb824c)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82502)) (leaf 0x1e638c698b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc53827) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x105e04262)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd259d338)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1408d0)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb2d5e2ba)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x138840)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xea1642a815) (leaf 0xea5cd252)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x1b627c4d81b) (leaf 0x150e9a28c)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩,(up h 121 [113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x5a034)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf5de4258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbfd782ee)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x128649276)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10de14426)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xdcdb224a)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x141e7c4f6)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x102dfe3fa)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xced96242)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x136e664ca)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63cc6d8d3)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x118e2a26c)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0xe75c7250)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x14ce92522)) (leaf 0x1f23dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12222408809)) (.fork (leaf 0x1822844e821) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfcdf23e2)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc758723e)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13065927a)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec578ab)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x102169) (leaf 0x11361f26a)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe25bd24e)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x1448d8)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10960b264)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xd5da4346)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x13be70280)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb6d66234)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1398c2)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1ba3346584d)) (.fork (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1488e0)) (leaf 0x1fe3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x126645274)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3345688d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10ce12422)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb024a)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x140e7a284)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x101dfc260)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x121892)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x134e624c2)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be36c678cb)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0xe65c5250)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x14be9051e)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 3 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x11620c05803)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11f80e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13d84a)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2dc578a7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x111e1c268)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe0dba24c)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x117197) (leaf 0x145e84506)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xea1942a845)) (.fork (leaf 0x1722a453889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x107607262)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd45a1246)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x13ae6e280)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb4d62234)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ee36270)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12a8a4)) (leaf 0x1b633c6584b)) (.fork (.fork (leaf 0x1ba2744681d) (leaf 0x15369f28e)) (leaf 0x2023e47b8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(bitC h 10 1 5 (by decide)),(prev h 42 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨⟨(up h 78 [70, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x72064)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf85e925a)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11e80c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x12a64d276)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1348b8)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12681c)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e4fa)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x150870))) (.fork (.fork (leaf 0xce19431843) (leaf 0x103e003fe)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x137e684ce)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xb0d5a2b2)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11ae2e26e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x129822)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1b627c4d893) (leaf 0x1468dc)) (leaf 0x1fe3dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13a2340e80d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfedf63ea)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x120810)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x13623445883) (leaf 0x132e5e27c)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17e2ec5b8b3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x114621440)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe35bf37c)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x148e8a288)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10a60d264)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xd7da8248)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x13d673282)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb8d6a236)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x122e3e272)) (leaf 0x2023846f8dd))) (.fork (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12b8a6)) (leaf 0x1ba3446688d)) (.fork (.fork (leaf 0x14227c4d897) (leaf 0x157ea8290)) (leaf 0x2023fc7d8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 3 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 7 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023fc78881)) (.fork (leaf 0x1be2844f81f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf15db256)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba56d236)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13a8c4)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45582b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xd95ab248)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x13e675282)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xffdf825e)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xca58d240)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x133e6027c)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da394668c5)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11562326a)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0xe45c124e)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b514)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc357f23c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x12be50278)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x110619430)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdf5b736c)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82286)) (leaf 0x1f63cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619431823) (leaf 0x105603262)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd1d9c336)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x140850)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb255d2b8)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x11c63126e)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe9dcc252)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1b62ec4f89b) (leaf 0x15069928c)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x5602c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf55e3258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbf57723a)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13b8c6)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17a2d44e895)) (.fork (leaf 0x1da2c45688d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdc5b1360)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x141e7c284)) (leaf 0x1ea3cc718d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x102dfe260)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x136e6627e)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11862926c)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe6dc638a)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1b62744d88b) (leaf 0x14ce9228a)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x18620c21803)) (.fork (leaf 0x14227448821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf225c)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc6d8623e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x19224444809) (leaf 0x12fe5827a)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1622bc568ab)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1358ba)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12789e)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x144858)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22a452889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x108e0a264)) (leaf 0x1e636c69853))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xd5da4246)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x13b66f4dc)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb6565234)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x139842)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xeddd4254)) (leaf 0x19a32c6284d)) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148860)) (leaf 0x1fa3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12c8a8)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x125e44274)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762bc5582b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10ce12266)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1428d4)) (leaf 0x1f63dc7a8f3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1308b0)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x121812)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x134e6227c)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x116e2626c)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0xe5dc4250)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x14be9028a)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844e899) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc4d82302)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x12de54278)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11161b434)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe05b9370)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x145e84286)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x20230440841)) (.fork (leaf 0x1622a453889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x106e06262)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x123896)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x16224447889) (leaf 0x13a66d4d8)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb4561234)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11e635270)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xba15422815) (leaf 0x12a824)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x152e9e28e)) (leaf 0x1181f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 4 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x6a054)) (.fork (leaf 0x1822844f89d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf7de825a)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x102a03) (leaf 0x129e4c276)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x134838)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xdd5b3364)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x142e7e284)) (leaf 0x1ee3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x103e00260)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x122894)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x137e6827e)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3cc738e3)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x11a62d26e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0xe7dc838e)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x14685c)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19222424809)) (.fork (leaf 0x1c62ac51883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfedf625e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc8589310)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13e84c)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x11462126a)) (leaf 0x1f636c6589b))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0xe35bf24e)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x148689510)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xd219c32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1538f6))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x109e0c416)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x124898)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x13625449883) (leaf 0x1418d2)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb8569236)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12263d272)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12b826)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1576a7290)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023fc60881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf25dd256)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xbc5712e0)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x125643274)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc558a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12581a)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x13f677282)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1005f93f0)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xcb58f240)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x13466127c)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de39c678c7)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13683c)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x128820)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x149e8c516)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 7 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfadee25c)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc3d802fe)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12ce52278)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b7))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x110e1a432)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdfdb836e)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683286)) (leaf 0x1e638c69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x151872))) (.fork (.fork (leaf 0xe619431843) (leaf 0x105e04406)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x18a19422843) (leaf 0xd2d9e33a)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x139e6c280)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb355f2bc)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1388c0)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xeadce252)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1b62ec4d893) (leaf 0x14785e)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 3 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x5b036)) (.fork (leaf 0x14227c4e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xc05792f0)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x128e4a276)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10e615266)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xdcdb2362)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x14267d284)) (leaf 0x1f63dc798b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1035ff260)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x13766727e)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239c728e3)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13783e)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0xe75c738c)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x14d69328a)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [123, 125, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844e821) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12f82e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc758730c)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x19226444809) (leaf 0x130e5a27a)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x113e2026a)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0xe2dbe24e)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x147e88288)) (leaf 0x1f23d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xb215c2a853)) (.fork (leaf 0x1d22c454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10960b414)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xd65a5348)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x13be704de)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x11b806)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x12163b272)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee5d53a8)) (leaf 0x1da344668c5)) (.fork (.fork (leaf 0x3705009d1342504601c) (leaf 0x1566a5290)) (leaf 0x1fe3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 3 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf45e1258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11d80a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x126e46274)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x10d613266)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xdbdb035e)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x14167b284)) (leaf 0x1f63d4798e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1025fd260)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x13f84e)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11762744c)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0xe65c5388)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x14c69128a)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x12620c09803)) (.fork (leaf 0x1822844e891) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfbdf03de)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x11f88e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13d8ca)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2bf))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x111e1c436)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe0dba372)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x146685286)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22a453889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x132834)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xd4da2246)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x14224446889) (leaf 0x13ae6e4da)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb5563234)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x11f637270)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xecdd2254)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x153ea028e)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x73066)) (.fork (leaf 0x14227c4e821) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf8dea25a)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c848)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10fe18268)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdedb624c)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x1438d6)) (leaf 0x1f63cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x131832)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x13866927e)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0xb155b2b4)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11b62f26e)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1298a2)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x14f69728c)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xff5f725e)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x120890)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x19623445883) (leaf 0x13365f27c)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x114e2226a)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0xe3dc024e)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x148e8a512)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10a60d418)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd85a9248)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x13de74282)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb956b236)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x12363f272)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0xee1642b817) (leaf 0xf05d9256)) (leaf 0x1ba3446684d)) (.fork (.fork (leaf 0x14227c4b88f) (leaf 0x149862)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 37 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 4 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x395e08288189cab0d4431a86129ca7096c1764e518dce1bb44154e478d2e391a727c6d50d9e20aa726c1db03ba360a725c81f0fae16f43aa87389c9335a43418e478d363622722c1911b05390e01f85069c83117c387843c9c7f12f445784b69c7b02d405b8d869c7716b43a487229c7307640eb8d829c6f205c093885b024935a640d867f1ad21a0a71ac1cb038e360a719c1cf039a360a718cca11961377e6ef8afe9c5f377c57e4e2d9bbe2bea715cddf15f138a66ef8af69b5736ac50a4e279b56284a712cdab1421388e6d58a0e9c4336ac5064da79b4e281a70fcda7140938766d38a029c37369c5004e199b4e27fa6d6cdad13d1385e6d689e69c2b36b44f24e139b5a278a708cdad13c1383e6e689d89c1b36d44c14e0b9b6a2602704cdb512fd381e6da897c9c0b37044b04dbb9b762542701cdbb129d36f66de89429b6336f44a04dc79266371c6d889249c03371c4904dff901a03726fec80d004d37ee36188cd0d8d37e63df83910a2137de40f87df0b8a1cda6fac81100b237ce12780a69be3063415f4def8cce1bac3604ded897a224425d4deb83aa360a6f4c4590975379e25f84490939379621284271055378e05588109bc32c442e38b129bbf2bcc6c88af49bbb27ac22889ec9bb7149c294852b0a5a3624325864d1055331640880a7198a02b26eccd8d0cb619cc40d8dd7807a00da6eac813093a222424d4dd392b2256c6e8c3931029373e1d4805d102d36b64ee8d8f13bd369e4fd89fd1b531194233881701b6207a6dbc9eb10b227b26d9ca171b5f03f424188129b5728246cb8a0a9b730f5c04588189b9727244e38855133937164d880a3136537366e689c3136226cc6df8dcd1b8636d44e18dc512e6260c4ca8dcd1b6a37044e18dc5138a26a44d5899d132226046e589709b7f261c42989889b8b26cc4d88969109225aa6e6cdcd1b8a36d44c28dc312ee36fc4b38dbb12ae36e46d58daf1b6636dc6d48da7195e32b44734da79b4e23d26d4cda9120536de6db890c9b6736cc48d4daf9b5e24aa6d5cdab127536e66dc89489b8b36d46e18dc11b7636f44cc899b130e26244c1897312ea25a44b5896312a2250c6e28db11b5a248c492891f122634544884dc5926624b449780a51b8937366da8dc31b8226b44d7899d1b9226544c189751b9725844ac884312b537264ce8987109e26226e3cdc7121e362c4884dc79b5a244a6e2c405102136d64bc8d9512f5370e6e08dbf12c937066e08dc31b6a36c46d68935126e24bc4918925123e244c68989109b8736f44a24dc19b76254a6dfcdbf1b7a36e44a34dbf9b7625526dec93d1b2624fa6ddc94b1b1a25326dccdab1b6a24e26d5cdaf1b5624a26d7cdb31b5e24626d9cdb71b66242a6dbcdb71b7232b465588e49b73369c4794db79b5224026dacdab1b62249a6d5cdaf1b56245a6d7cdb31b5e24226d9cdb31b6a32ac65488e29b6b369c4784db39b5223fa6d8cdab1b5a24526d5cdaf1b56241a6d7cdaf1b6232a465388e09b63369c4774daf9b5223f26d6cdab120a36b46d78ca5194623726d7cda711d536b66d488f89b5736ac6d68ca7194a237a6d6cda711d936ae47d8da9901a23da6d3c80911d1369600488870015368e00488850015368600488830015367e00488810015367600488790015366e004886b00153666002883b000d365e0028839000d36560028837000d364e0028835000d364600088330005363e000883100053636000882f0005362e000882d00053626407880b104d361e406880910493616405880f1045360e404880d104136060058807001135fe0058805001135f60058803001135ee0058801001135e63fe800a9aef1fb40054d758dfe002a6b9c6fd001535c62ed80069adf17640034d6d8bae001a6b5c5d5000d35a62e980069acf17440034d658b9e001a6b1c5cd000d35862e580069abf17240034d5d8b32000a6adc597000535662ca80029aaf164c0014d558b1e002a6a9c479000d354623b80069a9f11d40034d4d88e6001a6a5c471000d352623780069a8f11b40034d4588d6001a6a1c469000d350621d80029a7f10e40014d3d8782001a69dc3bf000d34e61de80069a6f0eec0034d358772001a699c3b7000d34c61da80069a5f0ecc0034d2d8762001a695c3af000d34a61be80029a4f0dec0014d2586ee001a691c375000d34861b980069a3f0dc40034d1d86de001a68dc36d000d34661b580069a2f0cfc0014d15867a000a689c33b0005344600383390009343e00383370009343600383350009342e00383330009342600383310009341e003832f00093416001832d0001340e001832b000134060018329000133fe0018327000133f60018325000133ee0018323000133e618e800899ef095c0044cf5830a0012679c183000933c60c0800499df05640004ced82ae0022675c155001133a6077800499cf03b40024ce581d60012671c0e900093386073800499bf03940024cdd81c6001266dc0cf00013366033800499af01940024cd580c60012669c0610009334602f8004999f00d40004ccd80660002665c031000133260178000998f00b40024cc580560012661c01d00013306002801b000d32fe0028019000d32f60028017000d32ee0008015000532e60008013000532de0008011000532d6000800f000532ce000800d0005) (ReplayFast.packedGroup 6 0x27244e3896912d602841fe88109b8b260c4b88981132e26a46e289be9c17382c4c88e0f1b962692706ce0f1b9638344d489c11b9a276a6dbcfd114413f7e51a8a331fbe288c6db8a249fbf385c4fa8e1f1c4e36f67e88a1e9c2f385c6de8dbb13823f7c70689aa9b7b275c6dd89bb136226cc4ea89c910ae271a6ddcfdf134e26946e48fe19c1226327efce091c16264a704ce091fbe3f846dd8dbd1fba371a7f0cdd312bd3f7e7e3896e9fbb24b41b4892e9fb72b946cd8ae69fb32c7c6cc8b209faf2cb42f68b2e9fab3f544088be904a62f9a7eacbe70df62fa27e9cfd3103a312c3b78c489fa731241658c4a9dbb3b746398f8318e13b7676e881c9c0b32446d18c929b6732646d28c9a9c1b382c4cb8e0d1f8e370c4b94e0b9c1636cc6e98e049b673f1c4b84fd19fa236cc40c8485142d3f464098101142d37865898de1103e05fc5884fcf8242205a7e6c81d04b239ea7e5c8150f7a3f2622785069f8f25a46e7896a9f8b271c4e48433085a3622744c81708c615e47444fc3868e0fc27e0cd951b0d3efe36d83530bca183a7dec1770336056a7ddc34d093d3ee622c84b89f6f16a430b4fb58c22185c1a88d5f1b113ece36f86dd10553ec629585291cb13eb66c8818f1f593ebe31c8fa29f5b058c0ad4fab902a113c40a87bd0ada14327d4c38b0a213e9e28688149f4b113c2864fa38c7e36227d0cda91b9e145c0904d25896e3e646928d889f3f20446988d3b08153e767cb85331d553e6e28288149f3312cc6a284b69f2f14dc29d8e589f2b160c22e84b29f272a6c54e853f10293e465d98bb51e4a1aa440d4deb83a237aa7c7c127102d37c616a8df09f1b080c67882089f1705f41494f8981f6204a7c3c49910253e166d7848510313e0e3e688149f0320442068f6f1eff10646c44f7d820a20627bdc0d702413de615282a71b0d3dde03a80791b053dd613b82751b053dce324864f1b113dc640d85af0da6196c3dd8f6c9edf20442068d2d08113db633f881a9ed70bd412f82ec9ed31c8440e4f67985e1d346184f659c8e08147b1c6a50d5636227b0c0d11d393d7e40e82a701a20a0a7aec81701aa04ac0914f5b8dd21bc44154f5982ea087c1024f57886a10dc4154f5589aa134c4154e878ce23a1a7a9c5e51b093d4678187409e9b19bc7a64f4f98f20c5c63d4f4d8bca1b0a7a5c3cf0ce21b0a76ecc7118e63b743e0881a9e9339646c4859d0c293d1e25d888f09713d1640f85bb1de23d0e3a7875510553c1637a8f049e83293c5324f3f883610747814f3d8de61b3279dc8150722206a79cc0af10213cde343881a9e6b17143c08e9a9e67205c2c183a109e63b22798c3cf0ce21b2275fc7d51d7d3cbe1c08e909e5b34e469a83ee9e231b6c7884d4f9a9e204a782c58b1e093cae1ff840507e53ca662e8d9f18bd3c4e36d8f129e4f17843644f25976608645da4f23985e30c43ad875d1b113c8605888109e3f36242d486869e3b160c2c38de29e37204442280aa9b9f016c6e788109e332e1c5cd4f179ab636126cecbf31b3a2fd2787cc7d1e1d3c5629188169e270f242f086c91d6723547594f1187aa1fe42f086c49daf3b5c6434f0f9dae3212786c7470e8a20aa785c3c907e53c2623e8f0788be39d2782c7f50ffd3c0e3ec87d110553c0640984a7095a127a77fc73d103d3be677c840e9dfb204c25384ad09313bee1c28ea29df3223c2084ef582da3bd277bc81f1de21cdc3ab87d910553bd62d9881c9ddb3bb44094ef19de2207a779c81f0b7635ac778c73911b61cf26a7cd4f1a961252764cec9102d3bbe1e2837e9ddb35446a684949dd7138c21e4ee9902612fc21f849e9dcf130425d4ee5898213144154ee19b3e3b82771cc2f055230c2770c2c105420b3c1704edf902612a425784989dbb31c417d8c729db718ac44886289db3183c464860c9daf32046d08c829dab1794337859d0b353b4e23187369da3160c7644ec59d8a2042767c6db1d653b0e40883671d853b3627b84f51b093b2e72d87a89d931f8423185189d6f19b475b4ec78c661da43084ec5881222742054ec3902215f41e384089d83205c75a85191aee3afe3ee882a9d7b0f3c1f84ebb8bc23a3275cc45d1b093ade3358d849d6b205c29188bf0a353ace1e48eb18de61b12757cd391a963622756c4b3116612d2755c6310c6620aa754c3f1113a0fba753c5c7103d3a962b488149d47204c7508443089236146c485e50b3a183a750c813092e22cc24a4e9f8fa61f6c4154e9d850621b41424e9b8c4623243104e998ac23a0274bc813092a18446a78e589d2b16bc3dd87209c93392440d4e93903e396c6fb4e918ce213cc1e7837e9d1f0a64438829a9d1b199c37586ca9d17168c30a4e89902e13bc3f085189d0f19bc6c24e8584ca37da741c5a30c1d3a0636d83d507e139fe6c48e590b7218a273ec043072a206a73dc81d05020a1c67382a51b0d39160ca8e449c8700f472187bf103539e640983510986127a73bc8170fc6146273acd8f09d6110c21e4e738f7e1eaa738c45f0965399673285909cdf085c1098d869cdb1fc43dc87730ff539ae6d287f50efa1f643ff4e698f6e1f4472e4e67902a18c431985070a1e1ee43db882b1ccb14cc731c5311cb139862b1856b1055397e31288c70c5139763d888d50f59396e386870f1b09396631a862f1b11)) (q (ReplayFast.packedGroup 6 0x3b7287bcc6d1db940666359018a1eb31a480c4f29988e3ca27eacc451e513f766218fdc9c0331047004db197ca36c2701cbe31c0536765f08d9d1faa2fb26cecd9d17f143ce5db90f1974243be5c690ed96fa43ae5b38fff96a237867eb8b3c9c272c3c7094e1b961a386a70ecb0b1c393f665838e249faf38a47eb8fd9160a378458a4fd99fb22c8a7ebcfd71661377e56a8dde9c5f2b4c7174e2d95a238b27edcacd1c5538a68748e291fb62b2c7ff8ada9fb73f6c57450e9956a439e54f90e59512438e53990e194c6437e5268e11947238667e88a269c4327347e34fd19fa63f447108e1913de272c7084fd19fa228627e9c9b51c0b262c4cf4e07923e381a6d9c91d1c0d38c67188db31c0a325a6d9cdb3193d38c67188fd31c0a32527e9cdb319393ca67948c5b1fa63142794cf2918c93f767ee8c591fa6313a7eecf2918c538067008c571fa63132700cf2918c136c66d88fd517e136c66ce8bfc9c07380c7ea8bee9c0736745fd4dd39ba63f545f54dd39b3a2fda709ce131ba6378458e4dd39fb22caa709cfd71671386e70d8e131bc22c6a709cfd91651386e7eb8b369c3b387470d8de11631386e7ec8b269c3b3f5c59a4e259c4a38746f08b169c3b3f645924e259fae2cca6efcddf1c4a3ffc5714e259fb62bc2717ce2f1c4a3ffc5704e259fb62bba716ce2d1c4a3ffc56f4e259fb62bb2715ce2b1c4a3ffc56e4e259fb62baa711ce231c4a38544f98e1c9c473f4450e4fc79f8e388c70d8e1313e13f1e7e88a1a9c0f381c7e38dd31c0636c47008fdca1bb114c40a50db84de207c1328707103943666298ff118a9435e385844709d6418286ac6fb04a62042732ce591b1218546af86269b37366c73250d39b2217a42e0859aa1a303ec40c4fb9897e3ee27f6c7bd103a1f0c3df8fed050d433e40f83071fdd3ef66c88fbc9f77204c2618fbaa19b36340358053006d3f9e3de8fe6a197363402b80369ec320741538f609e0b363401e81c3006d36966d28f049dab364476a50c99b1a3bba742c2591d093a466c68e909bcf379c40950c7902e0a341478120a18b064c0cb8deea1871ef438487aa9c83363c72050c1841221c410550bf87e622541fc50bd8d86228c36550bb902a143c44b850ca173162c6d287850df21ffa78dcf1b1e713a7674e881c9e131c3c78450b79b2a01a285ac293103d42ce2908816a163147440b50af8a162052856c509102942ae28f8816a153146c40b50a79b361642852c49f1025428e0f8881aa14336442cd4d9f9b3e1e2284fc7231039427639c881ea1371d0440f50998e76207a6d0cda10fdd425e6cc85dca12b1cdc40f50938e7e207a848cda3063d423e2a88818a11b153440c508b9b2a0f0a844c6851035421e340881a9cd71bc47354dff9b5237fa842cd9102b5420e6e7880f07554206341881aa0ff364c1bc507d8502207283dc1ef103541e60f9881aa0ef07dc40d507583ea206a839cd9708f541c66c68036a0df36640c3506d850e2072835c27f103941a6141881ca0cf0a5440f5065853a207a831c299103d41866c7843ca0bf049440b505d8246205a82dc72510394166393881ca0af126c4095055893a204a829c49710254146394881ca09f154c40c504d8a0e2052825c71f103941260548810a08f029c408504582722062821c40f102141066c6837ea07f104c408503d8812204281dc40b102140e62aa8818a06f153c40c4dbf8a9620627f0cda50641405e40984c50ed2126a70ace15202e27446e589c71392274c20f8811136626dc4d08fe1130e36e44c44dbb930e0f944c45017a02e36ec4d989b11b7e36ec4d89017206e3f844d1898b1c0e3f1c6e98e031b623f74700891d107a247a6dfc99d134236fc7f05037930e01cc4c450359032153445a8550a06720541c887bf08a2141a818c6d707aa37ea817c19b033e360a816c0870106360a815c55f07220fd2814c6c111961b1a813ca49098e292a74ace951039409637985e10c51408e1318d82a0433694190501f815a204280ecd8b0bc60d941a04de9897e37a27ccce3f1f32130c6c4501b8d3e1a9c4154fdd9fba24c26ddcdbb13753b7676e8c76a0333b7463a50179b7626f26e9cdd312b93f1e7e3896ca02b2054295850aa02716bc343501196c606d45b2500f953614bc54e500d902a20ac7f4852d0a15402e5d9869d1769402636d8f4d0d86179c6c25007998a361a802c5ed033a1b0a801c4cf02223624800cd991b0d3ffe56c8dc715ad3ff65548aab15362a745478869150d3fee5b1863716c93fe66e780571fef146440b4ff58afa152a7f9c3e30a953fc63c182d9103d3fbe0be829c9fdb05ac40d4fb79cb23edc6c44feb81ae15e440b4fe98f721edc4154fe7903a1efc3e1881b02d60a027f2c6990d2a20aa7f1c81700b20c4c7e74e77902e0e9c73b4dc78b0220640a78151102e16244084e0f823e04746c14dc588c612ca6e4c81d04be0b1c1404db5852e207a7c5c2df1f15370e6c583409b83205428788ab0a15373640a87bd088e141a705c81708b614a428e4ed19da2205a706c65d0cb236126d6c8111bc6211c0584da7842a08444144dab96c606ec5b24db78d8a233c3604fdf9fbe36dc6d58da71c2e27e46d68e0d1c1637346e08dc31b6a27644e389db130e37246e2898913920fac4ad4dc592c225d46e28989130e) (ReplayFast.packedGroup 6 0x49467f88624a49f396c3d6524d836e361a925c30905d9492640984bf0892379c44690a4a07748e481d8fc6a48f0b0441452458206206281dcd2f1a7240ea921c7bf215d490625f8d88a47f130425b523d986e30e47718c1d184548ee2cf90a0a47334cc695903aa46f308c6195235902a14ac1c78fc6a46720542b18527217548c65c9922f974e2ef27e3c815215a229c8574dcb87423fda70bce171b963f1a8fdc13d23f62052916cb4316ad48ae52484d1149537e622485691bf148a6524810d1495489e5d98223176948966088c22a4472044910c059208d487e7138e149a3337142318d18a43b29242678a4aa43729c453c521982fa0c1c1064f6397663d8c5da4d359a6234ac8404d3d9a7a34d48404d379e6e34dc7b652178b46428290ac113022a360a909c625118a189a908c0f11031483e4488e7ea3ef205429491f6a41b29242668a4aa4172c0477a8b02a4132c042d88b02a3bb0a8c8ee5207887e418268ccd19097547be29391eea40b16a430b8d6d1e6d480e6c48fb70b5248064468614a3ff0d9c40851fd9f3e42028ccc8170a5246628fdc44f102547e609e881302823e9440a51f7902a050409e8fa70892204a8fad0611b0947ce6a68fa6a3e33e1440951ef8a5a20aa8f6cbab178147ae01c9070a3d3040c40c51e785aa0afa8f2ce591b1216e431551e38b56184a8f0d0531a3e41528efc8a71f0d47761508828a3b714ac6c451d9829620428ebc47d090236128eaca79151d3ed631a8d071a123b6c1af86250f0e0afc07d88130eea3ed28e9c6111182184a8e8c3892081473e1b38f34a39b14ac85551cb871e1a226a1cd4321754726224904ca38f14ac1cf90aaa38b204437b8811074e0d9c81e51c3869e18448d18d232383224c1fb51bf870a41028dec81910ba41128ddc5a31b0946e61a28dc2a36f205c22b8529216546d66a98d4921653c7e3078d210c2d392640d8e491c8e0e3c78f51b3869e10641fb51b19c8e36242d49088a35f206c2d787cb1ed946b61d19040a3571b841a983910ad20fc28d4c8190276051c82251a78ac246428d2c8110112052c8234f838f9e3e0c40d51a39a4634841f951a1a09a34d47d3519f903a0b34409844f0ee241628b2d165102d467603b807b1b053e8e7d185390a7a46727d1c5350a7a14fc29c8fa3105546763208d88a33736148c18dc2a333116c85951979b9e015481e519582fe1a4410151938aba464623f8556a2b30bd48ac518f9fe20b54310518d820a041c6f5518b8b5a412a8c4c48b01f636fa8c3c39d082e10528c2c3491b85460e24484871b09460607b8d82a0b720744158f0d0ece416a8bfc5a10b6a42828bec24500e208b28bdc77b098a12da692c6210c4a358469251798696370a8bbc81b07121f2c8bac81b0b5e44f28b9c38d082e0fd28b8cd891cb216ec315516fa0b235ac7b4516d889a42b28b5c7030e0a36128b4c5a52141459e40d838f215e34f48405165873a14ac78a88b12155458e2d190d2a2c33e0c17a87aea2bf0c2c18b87a8a2bb1d243a58d88a2b7436c12c826b103a1ef43d551599f061eaa8abc861057d408e1309022a2ab0584842515382f642128a8c1652109453e13982711b054536044824504593e0e7c182fb1039452e11e86e3103545260d081a31b05451e384870b1b09451638491438b7e42828a0cbc117863c945d38b89172544fe0b28167227b206c3698f6ca277206423f855d209d44e616382591be139b640f82a3060241926d1c6d91b4615ac7365137903e0c4c06b90b4a26b303c6125133981e30826e9cc0317be374a898cbb9179544be5c78ba8a1c32e3c5d150e996d22dfa7ebcfd716a538ae59f8b529fb32cfc5ac4fdb9fb63f62714caa1156d38965508abca1cf437c54550ed94ea2a2a877ca75152138467088a64a1e328a45204fd19fa228ea879ca29147543ae87590f3179943ae87590f1177543ae87590ef174943ae87590ed172143ae7ff90eb17013ffe6f08fff16d537867eb8de116a93f5e7eb90e71c4a38a45844fd79fae2d02873d0e71c5643a456750e7a1ca439c55c50e5a1c6439455150e3a1be438c54650dfa1be438453b50df9c22437c533512d9b22170431585f70b35384670c8e1114a138667e88e191479375e6c68cb71c66375a7e8ce211fa228aa895cd8d00ea00f408a8036a007133408790029dd7121c3828d8f08be111c7754eef8cda0e146c684ed07463bba797cd8d07323cba894c56b1b461b7c3b987c90ff53b762c683ac9c0b0c640704fd38632011a704c31b0569385e70b8e089f8f385c4db8fc71fa6273a710ce171c4238144dc4f299e523b727eacfd51db943de79490f6a24f3f5487b5125985a30f2891cc2b187944866168c3aa23f30ac61d511d9812306a88dcc09183144665eb8db0a22f2ebc5e3511597622f12889cbaf178944465c38b9ca21f2d7c5ba510d96c22dd2885cb6116ed44267098b4a9bbf2b0c6ef5107958a377a882ca991559440e54b8aaca2032a6455750ff94da2a027efcfdf14b943f67ef8a5a9c1326dc7104e179c2e38244c74e179316268a718cc8b1c6138566448e309c3f322c6474e279912323a87dd0fb148936f687d8a429fbf43ec7ef8a469c47388c51650fba1f636f47138e1f1c2a385c4fb50fb9c4628c287cce23145d38c66468e309daf31fc76b4edd98de))) (q (q (ReplayFast.packedGroup 6 0x20646df889f209d42c685588ad21613e0e7c18814a6f720440a5901ea6bf0f3c1c284dd26bd4de607a80f91b054dde45b8f9aa6eb477406480cd1ef14dce40b8a85201e4dc65478aa4a557204c1a992aaa6df1bcc408531187b24c426f7cdef11423a329b6c6cb11421b0293ac7bf24e94dae93a881aa6d311643c084b5116a12e29b3c81d08963da29b2c4bf08ae12ea9b1c8150a523f1a9b0c6650cd236129afc669074a41029aec1cd02c206246905247858a491a7fecaab1ffa2a14547535b83820c2c7b54ef99df220429acc177037e45429abc56926994a7e32d929ea2a709b48a9535586ca4d4e2408dc3868e370a9a8d0d50de633129a7c48120394d3636d835307e53dee40b83131ef54d2e0409346a6932a6c9658a9ca1bb43742288812a68f0154838534580d601b46c1531f85520abc40f8d870eb64c7a9a1d2e118294d06155874d103d4cfe1f483e71b094cd640d816926694cf6823884d20914cee3f187b4a67308244378206a66f05cc6c35335903641dc4209078a66705a46c35099903e426c4579098a6630164104532f80423c6a993c81d0f761c04993532d8abe0e441f8532ba516364c6c3532989ce1efc3da5327a13e22a4828532589de1f843da53239b26087c6c353218f7e4132744cdcf00b23a2298fcd931b114c762e190a0a6371ef43da53198dd63cd298bc709261d4c56399872aa6270f54988c6db0d854c3e2f29168a617371c2bc930b102d37de3c08df69a2b20746c291471a294c366c28e5b0b861794850530b80b23f3a74cc3531d314c2638087df0f69437606990dd10394c1e1f48e86a60b4bfc6628f8d1b0d4c0e7fd8b6ca603185c78f8d6d1b1146b61ee91ac9fbf3f7c08c8816a5ff204405a804f203d48fe2bb923ea5fb06f403e824125094bee5248a4b021e04446c352f9849e4bde02c82029eff105c7bf52f582d62072979c5e10db61b12978cda908c636d2977c0b9017620a2976c1bf02f64552975c57d23254ba602b8f049d971f8476550a386c645e283dc81b20f621dc85152e79b2e362293bc81b0f7e49da6e9c77b0c66484a88cc81907aa1fe481a4fd5878e40e286cd0d91fa94a5e94b9118a417482c94b8dd29c0343647004d9da52e367287ccdb321f13f6e9048fda9c3b482470e50e59b66381c8728abc9c37482470d5109a41244226decdb31b79388e6d98e22a1f736cc87d4de19b6648247038de09faf381c6d992091fad439e6d98e0721cd438e6d98e0721c53ffe7038db324123ffc5bf4fd19c0e36cc7e852e59c0e36cc8728ab69c2336cc7038e109c3336cc7038e189c4336cc7038e209c2f36cc7038e16a1bf36cc70390df152143fe87e90fea24f43648934f29a1b23ca287bd0d921ed3f7686c8fdca23b482c88e511ba416446a701d2971c0536c694b8bd91b614b8e9058c04a5c3482c60352df879a0f446c24ef58b623bd440d52dd861e0b4c12581531fc14b6e1ee86710d814b666c18deb02f6080a96bc81b02d608c40de90a29feb3fd440c52d584b2207a969cf8501f6204a968c81b1b0a4b142d18f6ca59f04140838d82a59b3ff45378a78a57f204c7dd834d09864afa965c53d0a723622964c81f1b1245742dd8efea58f2044127901f1bc601540118d829d4f05fc75352178b82485a843d08711824202962c6610cc63612961c81100e2407a960c813214a4afe4548f86a4eb1b5c93a52bd86ce1e0431052bb89de1f8c3d452b9902e1f8423190b2a56f272420f89c6a463206c5c58f2524614ad62be84bca5671c048ae9058a533451c94c8d84a563040c40c52af8b5a3622956c813068e4aae2b49052a55320640a5806f20894a9e7038db31c32409c7a052a581f62062951c5eb25431bac366529f8da61b0a94ec3570686370a854d0a9116e3fda94dc5df0bc636127efc4e110294a563a682ad103d4a6640e87bb0b4e3da287ecdb321fa4a6451b8ddd252a3f7a94ccdbd1fbd37769148a22a4172ffc86d8c009b6727ac6d989eb13da482c6ee8814a417034c4094db3903a43744f64e079c0e0d546d95209a412482c40d529797ba1b945ed52959c4643ea8d8d1b110354a4e1ee83a120814a461f0836122f14a3e8138a24a51b207c0be82d5216947ee0a091fb20993e2e7c5881ea5171d8c3b08d88a5130f841b08dc2a50f16742db90a0a4c349848495285846608b268ac5a51ed1349e6938d151b094a0e03f807d0d854a060be8241041949fe1ee83e11b094816902881aa38f471c40b527d8fc60c5410651b388320d3c8d9927b91260fca8e6c817073a473293cc41b083a20aa93bc81b0b6249d61c88f6ca2db49c4449916c9f0320446c4835d1f01410e4088417073a410a864c3a1219149ce2b483531d5145b640a852922d949c640a8529089a3e9a937c5c50e8549ae3b7926aa4db204c3b6844f1d4149ae165881ca4d315942b78eaa9e5705946904d678c22359c30751c187fe10148e08f2aa4cf0d4c07c8812a4cb20542b484432341352e8268d4b215d472640a8569239134860bc90849a47348c69083eea4c720441d38ec49eab3d5483f4e8f9ef23a3a930cd652129497e17782eca4bb108c210882aa3fb48e48fe525b81f6206292cc4bf08ae12f28f1ce5923c6362292bc4bf08ae37b2901ce592405495672c8d890b56185a929c8170fc24662900d2010c2d) (ReplayFast.packedGroup 6 0x3de4837547f9032139c81a547d80b251da988d3e70db64c44366808926dd51ee87d8aa5157551e60df8d82a8ef080c43b8204a8df51bc3d45231a4624e429e8ccc727a149d693a881a9c5b206c1c89470a1f743ec716520ba1f6482a7edd0fb1fb538be87d8e2ea20f43ec8834ddfa1f6377a6f0d0fb1bc13f5e87d8fd69fff43ec7ff5475902209140de805921823314737547382fa3b6aa38c81b0f7e3db2a37c8bb0f6551b61e486db0d9951ae7bd8113102d4b9e9738d86a4a30b549285469902201bc05e901ea8cf06fca32c17121094f0640a83912781518e3798d24a8c3205c2c18463073a42a2a2fc81128bb01649bd545b88ba435aa2cc231037a08b2a2bd26b0592359c1a98812a8ab1b14a29c8d50d913c4e3798f12a8a31b841a983f0a89f1efc32a87aca89b06f40e28dfa9ce7196c739544b8ff2199c3d45449878e157c2ab521b95523ff4807921aa88f489c7b18d931ef1511627787f70fba1eba94ace591f6e0d448e95341a6824a546c3544386c2500a9d4c35f275151069658814a75f17ac9d7543f9492135c525543d96c6190c5b25389954e29bc876532ba52a4caa8f0d1e1271241528e2d1c50b062042a1dc5eb06ca1882a1cc81f212a235c84e54378dde50caa1acc33186a3d9c6069132a80f30bc618875d280d36ae5b18b651b564932a19d27f1b0a179c3645431a14a223482a542f9b8e12f2a16d07d21bb437440a51b19a16343c8d8542b902a0e24276904ca8530d7c26184b69ca313042628e50a5d71fe427392eaa6574d049954cdf902e052c82f8cdf1f9d509e16a829e99cf339c8365425a7160fbc9f393e52089508e1b08dc4a843130c1a19056a83f052c7e75401897e415a680ccfd1a0211f4222845d2801507666b905ea8371fe499254198dd63c9aa0bc04d2729505627584ed1b093dce5b18f7316c9504e2248529097e41caa08d1d923794c9e993888922e5503e02c824504055036214842f1e4543ee56493e5158d447688e90fb281628fa87dd0fb14ad502e5248a4b10ca28daa04cb7b16f2071432f881aa80f30bc98f8c30a80b20543de904ca8070f448c25401a28e47d29ffc81d089e16bc82588d71ed14ff6969848b10314fce2bc858327e62062679c22d046e08bc4144cf599ea33cc83a53fb8bce46e28f3c26b23cd41669a28dd6a13f207484f88c320b14fe62748814a7ef0f6c1ef8d84a7eb20ac29687c7215d4fce0448810a7e320543df84df1f8d419e408824519893e2e40f8f8b05be05f443d9066a78320543df856909d64f02914ca2521e2204c5298a55245228dc87953ef8b46383485053ed902e1f8426f919923b642ca709c3671b894abe0e2865b103537162c18dc4a64f0e3420b83f6a56720743dd915d25664c9c22592aea4c7204437b9262a203199c37786c0a20b44148808a9b153a2a4c5438869150943ae40e87bd1ed136ce369865b0d99381e40a87bd234134ce1f98d3307e1387608b92a89be332d465d8deb02ee0904101518b8f5622fc3d94e4f903a13142608491097e393c6c4875f2315455e8ab8df1057e3fc469252e1903a3c3441587c5213d401e4088deb048a3e348035297a52e4b826d8cdb125c1446e6d8911a9c5b38b470e4dbd9b7a295a88ed0fb14b14b86970911ca4134b8460b4d9d9b3a2ee45e8520ba41648247038db321d5386e70d92091c262d329f5ce1b16914b8e70d8b469b3b36749714e0397aa380a9d6c08d27594fa66dc83cb10214f9e6dc83e510214f962b88814a75734249d5514f9972453a9acd02f1b06408c9ac52b3a566207294cd2991039459e8b38814a7af090486a824f27ae20428d6c651071246b2795c199038e3caa99dc65526753b5638685bd1da93f5640c857d1fa94a462409290a5ab1e1c3c092d5057d485e2ef9216a2db45b440a5195862a46528cfc2c7233d45163359144a2c719648b153e384ba05ec8a853e19fe20afa71dce3b1039375e6598dd6a6bb09c49ae52ed832209b497653df8cd246b298bc66f262d4d3e1a5934ea63f0ac498f53dd84c206fc0b28fbca10f421c40d53db822a02340ea90ca9f5b09740e8817b1f594f666e88809008943c687c90f09d230e1c1d28e90a7af1b5c1e486c6a7ab2044026901e9c6f38dc40b50a9a152205a7c7cda908c63e3c0a58816a7a71f7c3d953d190223ce44289048a79f1efc3d753cd8fc61eba9e5c4e70f554f268c18556a78f0d3c30a53c59eea42129e1c5af0f961a229e0c44320994efe1ea93bd8af213bc8d353bb84d6207a9dcc0fb10254ede40a83910ad23f2a9dac7df1cb94ece5e98e02a7630d9c25953aba75620728a7d14f1a414ebe1b28d24a75b023c6c153aba2ba113484f53a9898612e271bc14b1c6d4e9e0118f38a40f1154903524b822e492a99dc7bf09be4cea9d2c26704d2360a9bbc81526ee41329d1c8150ada113c9bb91faa7430924116539f811a41c29cec081010a360a9cdd29722354e667b3881ea72f38647088f41245228da9cac811203e20fc7905393977a4e469718bcf1b394e3e3699004a71b030c20f8810a7170fd444483f6a483130c92053899aa236229c3c9c9138e030c95b8810a70b40dc45e908ca7073b8c791881ea7032d8c43a8b64a26344c4905504f903211fc2bc904e9ea7179c7a9537f8de64df61b38624a07b2044379903c9b7f)) (q (ReplayFast.packedGroup 6 0x48bc7015229a4525352a6ccb6f29b1423e1e3857b211d55ce7e08aa4a2cf20546b494e71a96459a690c31302fa09046908199291955c672c937ea9333d046cc949925f555be70c8f0f939203144e350199e5238047a790191c3e3c3c718554f849e553aab6c5a90d4a521aab5c6cf0dd21b2aab4c38f0d56421aab3c5a90c5e18528b2d16523323622ab2c8991c154fd640a8391086a10dc9fa88149b57365c6d54fc1a01e2a1a791cc2f18623c8c15882af1f814cf699e88109f472a6c7d18a9ca137207c3a485bb21354b266888d0b1a1e4b22aaeca87154a4e24aae9348aac72a6c54e9349025a04ac8004ff38af63fcaab0d209184d41a6834887f20d5557e2e092bcaabb48747a0555b8ea249e268ecd1d07e14c7e3ae931ea6074c0ca6c555996ae551aa9dc2452a75555e10e8221105155560659374aaa72afc717508f89b2157c847555194a65352a46cdeb2919553e0ec953a9a4305f46f58d21291955368018a4aa9170764a45554b871254f2aa4ce39229e360aaa3cb6d29b15516369933f1bf5550e6f2915caa8343cc7a0553f8da642f2a9ec4dd252554ee02a8202a3a71b848e95539a02230c2a9bd02d268d54d67a08a7aaa673d048764e13848a384c40852e797662ed491392e6aa634064787552f968a2d5a973c6ab25cd54b65d3952b96da53645c954f18f7653c2a94c55f28fd549e6cc8fc4aa4b2e9c9c95523957643eaa90cf4114f62a3aa8fc05919bd54764ce881113624adc873551ba82a39caa8cc1772109545e0418055208d404615782b11b0d474e72c91d2a1d316bc3dd8d36a68330bc9a08c309f3b12fc22590569f2f3e5c7ce520ba416360a6f0c1d3046a01f4116533d80b24cf29fdc35927f540de6e7901e9feb15f47fa88b9206d3f5e7eb8de121d2404459d55159eb61b2aa89ce2b21d154462d1931caa1f358c6af8f369a7b20541c78d3d1f8d543626d84dd1b09542e34d9086aa134cf44085507a40a36227e4c8150f963f22a5fca9b297e2a72a82c8ad096d540e40a85692392459e8b38d88a09f2064277904eaa033e646c4888f1f71507ea0f88169fc70a247f154b9a972490285fc34d083242fa91dc5b7247553fe0e9823522f9418622e90609f3337a46c4835b1f313ffe83690691f063ffaa7ec535105553ee40984bf089242929bbc44f26ed53e640984c3069a3e1aa7bc75b212d53d637986c89a3b34741fa54f38dae0fc28a1c5a7228542ee1c890baa43f3ca480c921e9f032ecc10f8bb4a087410c7c0532397662ed491393231ec543261c390c8a9e316bc7b654ef95362a928e9d1d3069e3eda910c245244153b66ca8d88a9d71efc40a54e98dc24b42a73c4eb09da4b4292fc2ff24bd53967eb90e8a9c71d4c3ac882aa9c30d9c7ca54df87a60d241f854dd8eb63622a6dc6510dd61b2276bc52b0a5247bc31d8d88a43f3d3c787921ea41738e47de5435903e30746119434a1eb43d4787539785de0bcc4144dbb87921bbc3644dfd86d237f2a5dd4bb1b764e5aa04d4091b7652ec90552a7a97636ec95350e9a81243a2872cdbb29764392888d40922213c66a048f189faf36eca5d8fd6a1cf36eca5d90e6a1c736eca5d90e29fa336ec7e852e59b7652ec9724e119b7652ec7084e199b76386270bcdbb1c2d3d06a5d8f40a1bf52ec6dd90dea1ff52ec87f50fda97643f45368a829e9f3d3c76b4f0f9e9e3c3aa6cd4091705535ea5d8a6aa9ab52ec5344e63a8122e1285dc6e1235d37066e090ba9f3b3e747318eaaa5173dfc1fd4eaf9ad23aba8edc52923b550b60269048a17742bc85d8f8328593ffe86e904ca7ab052405f93d49bc352eca048dbb1bc243a4a618ffea6834d046ca928aa9a736a49464feb9fd64c2aa68ce6f1035533e1b38f6f1a4953368768e259c4a43ea9e5c7bd2795532e7ca94b4a99309347f054c78b5e521aa62c65b279d530e9c08b4e9e9f3d3ca61881f18f21f9c63d4f4f9e9e205aa61cc79062a31ea7feca951ff953068c1857d0aad47ce1fa888b07f1354e6a991f2a97f14bc09688169d5f413475790aea97b206c32886d7210152ee52f8fdf14c14b3640b8a8715264b32a5cc4a509564982a5bd343184d52d62f485eb1b0952766878d0b22ba1d6c40e82c7293952ce93c8567269952c640c814b273a4112a53c239294d52be40e816b1b91460607f91809c5338a47ed54ab903a05aca55512b80ae070c8954d178d92345c1f854ad9032052c9ce91bc9ca3394485254ab85ea41b2a54cd831eee38e486554a7803e0692a52c3d30bd64d52898d0e12261528e2dd8626a943082c425820ca93f35846b79098a93b0bd40b5825f20d9526e54d812b153952660968a6f153a29e49b854979032052c04491bca92b358c6b89098a92736149b090a09b7336ec40889b1256e3862710ce211b77261c4c48dbb1b722042a48ca7b151e4e229fccd5f1ad642627efcfdf27f22062a0fc059283d523e9718b5aa91b360ca45c057040538867108e17256e26caa44c3490bce1b6c30a548790361b4c79b52918bce4a4276ed3ad04825162841c2c704be0afa6bbcd2f0a2635dc84187e91dba1faaa42cef502d649d2973c21f0d4a4b9a837c365230951d6408814b28e94bde18992f6a30b0f4c8c25333a66639bc8378d86a90705f418992f8a903085c02790c0a06b20642af9034a0df) (ReplayFast.packedGroup 6 0x386a9bbc8150ad24dda8bccd8524fe45e2b12c217009e02d485b557382d607e286fce2121f228fcaa88a7b21be55cc40a562382f64bdab10c7f90cb61eaab0fc81308fe4922b0ec3530eda12827dbc2332b5135362729040a35f046c86688151ba200f48d750519ba200f48434d319a5634c48435143a28642847538deb2a753da67b490511a9a3eda9e3c635278d586e1c790ae9f83438c7e052e5950e4b92a71d4e3185d586686d825f0f59424e59d9092a2ef206c32e9176a2d317048b452fba5f6409c40956179b9e101c8234ce999d2338482e56158fc2490c40b80591f19512e3ef944aac271f841ce8524a15b20543de90acac2320640a592152379583e319877b0c4d577e7f495dea8a7514c97953ffa7fe2072b06d1ef0c8e376a81ec76d2079582e370835307dd58063dd9600ac133d4ca365607870e5142b02d43f1e45580e2be91a6ac03451c3d5524d83764932affc6d31ea642f2afec8111c7a361c024939499cf339c83e55fb848e0c1481055c98ac25722afcc701103d57de8cb8f04a36b07448da55f59e32444aaf9c3891f9157c69208f86abdf130c82b53678f7e3922980c5af0f7640f4980834b228e4d9a9ffc7cb27fd57b61c88fc8abd74ab46c255e989ce1fe473953ff903a1db49ff54c986225322af3c4e72b871efcae5542d902250b4ae14e95903a1db4222870b1d294f3627793ccabcb576c7c353cf89ce4f3aaf1c6f3296a36daaf0d19d046a08b291bc81f183e3b8c91b55df9b4220aaaeec3911d31576e93582beabb330fc7ee529da53a3612aebc81f060e4a32aa1c7450e8e550a9b8ca7926e2548aaead0f1204e554298ece5b2639505e40880b5282d574e3b882beaba32044127933cab9f0904116504394de29e48218814ab9b1c3490b55cb8f5e236c3d555c987aa4232ae3caa51c5d57168c19402ab234b8cac84e159a12113470a559987a25662ae1c0c51b0d56e671095b8ab830e9c85555bf8ff25312adecb711cc55476a8e95bb9c52403c40a50e7902a439c8078e28ab7343c4aa8503d8b5e183a764c81f0e023b22859c7130c1d34be9f2813d0722537a7fbcff71a5e42ca8dac1992a31424e5a78ffb2a253b2640b881f0fc2118c76492b91a3234be69790929daf18e476b54ff832653fa930cdc727e646f29b9ca7926e54d1e6f59346a127424c93091b51b1147fe8ff903ca6df01bc9b74e3180aa4302716c6e11c593c561ce8f149e9f3d3c718513d8b4644f2adbc30b1c720bb279ec7f91e7940e640c855f07aa40e2acad5951031484e72c9212a663074c99851cf8dee473aadac5c50dee4af27e0ce251f824392ad9c3671edd500e1b29402ab633a9c2e2940ea6630914998550b871e542aad7cf9f2472421aad6c1a12a6e452279ec3e31e79380e5de8e02ab571d943a29050ab5301c49d055a7a1aa36caad2d3eb16b536ae6d58f72ab47046c866521386be189aacfc81708ae14a4acf520b9eea482a8e5c69b2395479672c91e506be484a8fad18323e945ae8b5930f1b0956864e48f57138d4cc61859330a6df4f9c9b754f5879253d29b7d36f0d91410e87795729e7320440358f389c2b13648ed85109c4f389c70a4e1b903e118c70d516da2da410a88cc81909ce157c88c54ef88b2427281cc81909b215e481c548b8616522aaaed55d29dd567e78a889b236d56769b99522ab371324265882aab331b841a4932cab2f0da425c55959c2e26cc2af8fd4ab27385c879559196b6563e5b894d6ab1b014c83855879826308c61c8fdd1e52389cac38e14ab1749fc8e2543daa8e5364a1e8e2b269238a2931c81106ce160c93155899826308c61c8fdd1e523d3c7189587aa6238046198c351dc6302c899511196764e2279cc0551e71386e40f87e50b8a50e2727cbad17814e267ec8ffb2a8d40666199018a933365c71e54878da6521c44b9088aabb2a1c40b955d29324e22aa6d54d1491347e2498d1f1c9d416665b8cb920b14fbe2f28d0527dd340668284f11a01441e8838e1a9bbf377c70d5109a20e442270fcddf22113d3e7a78e1e9c4f3d3c7134e639cc644426a1ce631731535e7318b969b7b36f4a6b511da23a535a717cac11c5d535652a94d4a4870c5440f87e7062e205a73ec81520e23c1473e92431035540e6b495029dbb062c76e54a9a42a52a2a73c8bb29cd34f669e881aa62317849885569aad2206aab6d56d103553c6a78881aaa2f545c4084ff39fe620627facff510313e767ce8812a1d343a440d51438ca6450a837c5e720dd46c668891b0a8871224a215457858e515a975c3e325d5387670e8818a75734349d552c3842e0c4c0de824100a205f4107514f996a453a7edd3e50285423e8478818aa971974aa550bba176206a8c2c5e72309519e0ae9466a40f11f49034f2b84ba3caa9f1c1bf27c555deabb8fdaa0d341a440e52ef90224bbc961532f902202dc99751b986b246e26a3cd471a85538ea718c30ab0b05bc842558380a6411a972d2e51fb554e6a9c8c2ea85b20449c6942cab0315e426c8556a1f72a9471253d5a7aa2042ab9d5732921439687290faaaff0f3c1e98d84a9fb18d41af862c9f272a6c54e8f9329f955f66a8909caaf73d0487755799032052c08b91bcaaef29bc972521f9fba380490f55759fba406277cc3a31df142a640b87e5074e160c23190a8a45f)))) (q (q (q (ReplayFast.packedGroup 6 0x57c28bccf5322f13f067e08814a85b107ca1650e5a1ca384670890dea60338449804d2f8da634ba909cd09242538566888e14a63b340c98e534799664d1ab0ac7df2c29590eb218812a86b1fe494f51698e0645a2b01c3c72c055726ae48818a8071224a0155abab562072a85d50b103538b6716881aa6df01f49b75589ab1250d2a88c6532a2137663d888d30f5542c68588816ab47073cad14e41890e39028f5c06b23d558960209624a52719c49494fbd83ae3ef2b0bcdc72c2d4e169c28818ab9b1984ae653ef99fe4fbaaead5d5245132fe65f8cbd25f559a61898204ace3015cb389070acdf19c48df56738bda59cc3fc966f0de615f4a2184f5090e512440a54438ff2510cb34566face61fe40d181a12cde48540ce8227045208ac2f6881100b2052c8d2937b1d5e0da46ec933f1d323a6c75392f72b8a59ccb3788151b6615749dc4db38452089c0ce8811267e59bc02c91a506d23a6474d92f71bb218d4b3981a303424854115881509ce36cc1f483e70d621ae46c28d8f229256b49748e7d1ba2390c27f91669b6759cc40a84e71d32376431986312cde20440a580590ff2068c0d092150bda36cc40d912b22924de46c788132c3e11fc9a791931cb25604743857f0ae659247bd8fe9103a52c440f55c58db60f543668db30cce19c440d94a12b8a39bc7438d971b1e3964ad6842d1ba220542af91f2a5ef3a9c2e085bf25ee207a74cd66f020a59bc40881a30342485411491492b5a37446c686b70d5a59cc0d181a12cde485411580fb10263a649a792e9257a205440d94e72c6552c69ad95caac67110cb19533f9bb208acb37881100b259cc0d181a1242a08a43c28105229256b46e880fb10263a6440a84e70aba368c7cb8e7c9bb3204402c967303460684b379215032608a411585ed020a042407d92cf2b5a204c6c68dd11d32376497488151036139c2ae92490da61efc82692011a7a110c2d19203267e46e4968567383460684b379215032606741138229045617b4b39881f296208ac0d181a12cde06742f683670de60f24733948d19fe340c0d0966f237a1b4c40d912b259d523636d966f020a45249ed8dd101f6204c93988149ccf399c1e483672ce6207c189822b03460684b379215248a089c75382bb057a041408480fb259e42d4a46881327b636a4333868d0b723744b3386db06a64e2c75484172cba4904a174e67ac1e3a6c81287850c6a18bc31886f306ce4854922810901f64b3c4098d8d27b64a448bc8dd11cce37446e38577208a4f9440a8443282a59da733ce67029659d47b784551b11399e82293e51ccd52c64088f7d00b2052cad6949729624dec7578dd105760af4084881327ca024c66986db06a60fbc1f8842d0d6e593c409881f0c5e39649208d972582361c40e81752cf1593e76d86111d4e1db4b279062acf33de48314e67902a110ca0a8e66acef3fa428356759b8e052c7b7965eaaaf369caab9487a90e206a8decd0503460684b37921504564b3c95ed3db25d2374440a881b0f7e4b42b39d66f033a068c0d0822b0bda59cc922878106ce1bcc95e85c1237a371c0a581090de6518c738927f1edd59ce0ce87810456068c0d0966f242a491411382290bda20447be8059029656b4a4b94b1234a4dec6e8810910264f941b480931f721b6c1a9942507e210b421986b722e146f690a91bd259e204c6c6963f102959c60f28208acdf446440a566d9d563d6c72f566b880247cab34ce8728d9599e9ed912b20a2206c3df88149d5f204402c90669a3b3474757566590be0afab31c2c7057d598640a844f282a15a4a02565fa48237b2b2ed3e50ac24112831c81f20ca216c831565b8c6a41fa8f0cfd323c159662dc8e9aacaf139c3de87b0aaab3de47ff5015a02a20529bad3752aaa031c7bc5655a3b642c2955c81308864aaab29c81d04b2477474e56519dea480280ac38b2029593e7bc881c9b6f1bcc6db564d807a4d2a7e9c81d089e1ef48b753cd8ff2199c9e688d925753f6e7ed8fd30289592e3de87acac9320542738815089e157470353c5a78a360aad1c03d2b4540c63fc90309adb358c6b68622996b17b4a7a55f3abe6205265dccbb196a38e4185820299e3435412286c4a663205440d87bf23560e449e083d3079e4b42a07c811011209140e988170296503c9988059198a33c4b23ccdf1b0d591607d848b103155c62f09570aa8328dc4098a23204e5502b21c56929f550de67f8cfb19fa50dab20c4df10294a4e2799292ac7f4a44b1ecf091b0946ce36d91b2ac773f7c08b8e5cac73137c3f08e5cac6f204405d823f203d50e640f87812871390627a8e40a2772064273913aa603437ca9154c790361b4c40e87bb0eda531c8749300ac6b43543758208ac6715749904dc9903a058c6e45631977e4e4298dc4e72635413e40c855d09ce413c89d8dc720bd4c869908814a1d7113c875562f9cb6361474390d2a063196c818530d8cce4c32aefd1ef2bbd49d640d865b24e947ae02491eaac5b1ef48a387b4aaeb3a9c2df9476a0b3015482c53098f7a4c228fac4e71b0a451c22391f4a613199c9845435983a304c6119435187255d2b15d1a11aa63622b14c30b25f1376e2f09294ac1b58343228dda9f7b09d47de521b94f24b3454a921a9f9f36a42318fceac4f330465e804f1cde082270dc81f0f02) (ReplayFast.packedGroup 6 0x53d28c3c3670de6461a9c5ca37204e5332b33d21b2aa53526211908a9aa335446a484b8a37b0da40d88e9aa1e70b3c16988289ebf207412c8f5e996b064c65a52db8de64b6a7a5c6db1e953d46338904099a3205c0288cd120bd3a669218e98a7a34f440d94f0d903e3c347a84f418b86524a9b8c5c50f0250ea98dc7012635410e33392af290544360e08d831c1e5932885d10b221a530c5ad53c98db60f543fc8f4d1e964f22914cf4b23e9565637985c1296a188265dc24f00b205dc65d5039a072205c08b8819102a28944098fdf09165654914904326e2400c7a090f301e628da81cc81301f6206424590391029523671090f29a4b0d9c2c191871a49399e1d386f7082958ce1ea9034a6e3205c543811714de2ac49b8555daaba548aac4d3c70c6a0d3cac452bda6c250629b9c81915664dcca9154cd947e5542821c81514de410ca9194cd022e2ac2a8fd51f102d42160c89084a2fb59cc8be51918af24642a58c7bd0626207c38090de9ef7096c92556498fbe19543da4f0b9efe3c2a721c147029a20a2974cf1313653cf62f08f3cab5b368c755545d90220914a2e53b19fe24ec26d9c4c320fd33665498aa8a827115ca095559969e3fecaac4cd199a2336410454eda87e53b2949c385252557167bf903ea5ef205c185941e9d331f84a0f533f82ee455286fd24306161ec28c0c7f922014ace6e891f2a07f157c81f54198db6506284dc81f0e02426a69bcd8923b60e7c292514b902a139c7d355a78896587278fc53720e559ae36288d10d85456e86d944b0ff2199c8ad4d1d902a206c32d87bf1a394d26a4d9001269135362af87f90ce20e146a6966b205134e640f94ef08b250e48364e838dc23a0a81fc38b23e5549e17a8e52a4574e1c915952725f5439617a81c106160bb2712ce5b27a53ac62f08eb0ab0b057cac255d5a54e29bc8768e212baa410c40a8e2521ca52fc9a48d9925f551960af9464a32f3a9c83150ab9026157493653ab9b9e0164408857d07c647fa9a3d4b50dd61882801ca4b14922a6c54e94bf0a7a400a8f8d66523e156264618610a24b4494ac45061a3ae418297ac81b1f061ef497a907aac834c94714515ba2b6207aa1ecb572a8e50f45b25325a97e4c9296cc31325b1362e40f82cf0542418a867c81f05aa09ac86751af8afa371c2bc8df5102d54660b195189ca70c1c7294f9f90220d9c7cf4d1b9b12490468d84b89f6701f404891aaa5c346ac2b48391113a582a6e6c70127953fe6409835324d94c968079349102e364ca4d8d86a74338d411893a09d9b130c1ac84b89ed3342c683881324820d447c34e3f86b6130c71f55fb829a0b6cafd54ef8eba53baa76d22b29da4bea8a1ce0f05d945d633393d2a6e7045c40a8a6f26e5424609f9090aa8b36142df94929b431f2c29686a30ebe3682689c8150f7e0e44857546d8de61784a36533d82964cf28e3d1c71cb14a8e6808d84a99b205c542900f299940760e087aaac031984b005067902201548334dd9a28e1ef46ec50718076012483856478eda43aab13c8c30c29585692187e12c2a589cb2354739d4e51ca747c81f04b23a3a9d0c089274143ae875881ca7a71f7c9e988bb0f5150f6aa3943d0c7a2d8aad5c1b1035e411a9c8d3911e4a2ef2837d06f2b56042440c55ab87d256ac80e87f90cce0fa495185eb0b8a1bac2fe8d130f0218b2ad5ccff19f6460a90bc17d049e083a815d40d29c5347640d83d50dae157c1c88d1d205539c61b387811ce13d8640e82c91ec14ce61c28d84a9773a9c2e294a0a2bf3a1c8af504187060e5c8205137903e05f489b52a7a54e52ec40954d182fa59a2660ccc1197a4abc32d94d12671477616991dca33b097c135881f233a434432d826b103e436c90b95ab0cb6097c40e87f904d6207caa28eeb1029467640993ff102956ae12f881d0b5e436c3dd826b103e56ac13b82eb04ea0ba48ce865b22ea450c4088f690bda45246c691691b0a3a5440990d11d9a4c943cc87f70fe63fe440e85af0f7656ac6e8803d29e220546e686dd088e4b827b4c65b0bc23da2970c55925c14c963dd93250f6a375c83887d90fa2374440a8dcd29e215647d951438cb6450c2f08f68a28745d432d827704be20743dd826b103e0b9417490db0bda068c8a48d8d2286361474a881321a21b4ca0d91af102d45d68ba8d8b1eea196c13b8275233a09ac40f82eb05d2097c86d85e31ed2064c86588170fc259049a351759b163dd432d825f103a1eec6e8803d22e94d1e40e85af0f7656ac9a393ab10220d8c865881720e2373c2f1881d0b5e43442bd83df2156465c81f86ad0df235d469c8f1f0ed647bc40a53ab90264ffc40a4ff9a0e2432c40b84610af63fe27b4cf6904ee09d48ce825f103a09ac40f82eb05d2436c9d5881321a2569c8a5823329e2374483887f9264b1eec9928057102d4eae9ff88149ed309dc13a919d05d2196c7b482352296097c40e85af275608cc8a5825f103a16bc3dd8d3704d6207c95982752302204a9d5c61504be20748a582330b5e1eec69b90db04d6207c40a93ab1cb13da6ad392cf1031569e11695a707c6091440852b3903a1db41a892b2ab4f50d411687f92b4d466e6c28361233547661b4836723b2411a8a1c5a7228536f66de8a49223a388c5128a2310c6292a78fcf1f1ed157c62f785a90be2)) (q (ReplayFast.packedGroup 6 0x4f8c99850b790320f54a0c4cc38ff251fa9eac811049e014440f831302fa096483182d5226e4f5405f81290292412466190b71022093c9ea80bf00a205248248cc327ce207c0be825920c60b5489b821722a64abc6678d8319de0afc40d8d9504b20b2413c827d102620543df91ab2ada505cb488818a2a7085c40d93e7103e05f412c906305aa44dc15f82c904f6204c8a993452356205285bd4d1041e42dc9578ccb1ba24d646c1881b19de0afc164827904fa204c36991b12662505c40c92e510294b0e028881f06260b540be82591cda44dc0ce82412586206c7c5881125ba40b440882410436030410793a71bd540b666a93d5205a37c48da86e12d06205266ad247057d3e2e120881f033a0c4c7c5836704b24a346d482d519aa502c40c848b256a4b0c40d80511b2a05f4b3288132482130c25f85a91eca196c3698f370f7e2052a05c19d103e05f412c906305aa4f6c15f827b236a4b3a66ac24100a2207c0be831319aa083c8c6881f05aa096489b8051048205f41898cd5041e37ac07f881310324bac40a53a79022021c9d354d5a7b64b3aaa8d535251e43c2a6ed0d504821b2aa57d0dd089e207417a94aea8b7121ca2d54ef903e4274a7794dc9c433884aa894d528165232b5cca6f102a51eca91900f150e54cab5bd2cb0a6a14fc31c882aad6b0f54a3f52fb9c524beca9956b3902226c495b8fd09bbb55446ee8e16a90708cc3729272a0c7207c16a90629f87376c90196772cf55a967a996a4aa9f0c1c0be954ea5bf4b7c2b08fc2acd71b0cb3592af2905406e80d92409bbf418496654919ba23e6a7fcc5691ff14c6ea4695329fc309447f04df3804a37ca76bced723b53c0e37586690d255a2637596889b03076c9674d7b86a61b6c3084d7da1aa09148144f8b9f16207aa74d4e9103535fe3fb8d7f1afa35ec6c08f032635385e70b955129aa502cac95667ad5628fca6a938b144a564aadcc8131446409cadc50ffa1fe599ab58d0ef20c2441496696b0ac2b1f7cb0a54d796e6535a6a1cb731a85398e5b98e62a2172dc46a153eba7d62d72971d2e322153f069718b5c9c5f2a9c7175523954e548a6decdbd14f9466e6de8a7ea1fb36f487e511da23a29f2830d11d14fd43be88e90fca54f4a9c87750eda54e43b2878d2a714f5388671090f0a1f3388487c4e179c2e43c2b3bd26b1fe20afa9a4cd0d2691573e8c695ceabe357c4409544989c65122659ccb32ced5436a869060ab2b3414aca4d4d87b63532aa2d4b52a894fde9fb919a9c2338447e055edabda20529dfc7f9277d44f623f85730ab6155ab50c70f2d4139d623e8e74a30f0f248c352fd833a4bf2a1cd439103d56a60c595a89ea30f747a853b185ae4ec28bec1bd22f94bd63df92f4aa330624a8c55278382549ab23d647103953bea77881eac03340cb00533da67a20426fbcdf7103d59360e1964c9983199c66052139a0e484a6bbd2431aed3ade67f8eb6a37b3fc48de4cb783aa32da864c663219145a62ef9168a807178ca01564f9a12593a9b0c6ef26c21b32829c60b0c12414a706c81b2522383489e8d84a54317849505349a48211242505541ac72207aafcc7012c715ab6b569118accf4414b335537aa6e3c9ab56c1032d5a03ec51b8dbd1446388c9c595f924224bac3fc89b31c2e55049a491071c5e52449df8a86a423484455995f914fe377caa98a6f24355ac6aa98ddeaccf599c6ef56af849e5a52b56c0fb10255aae70b90f8a69329fc53d8ffc9f1703647c5543f902e2a148078cd8a97f52fc65f943f26915aa63fc91918aba13641ea9190ad4f4474afcd0fd14fe441299fc1bf267d437e86f83132bf156ee6e790b09ce3121c2be8e70a64320541c89320a1c7438cadd56a58db60f54b355431a862204ab51c78127515a8622f8df6ad3f3aac41587770c554b9640d87bf2a165a42addd5bb25c940069c38f0f20023f1299ad33510355a7694391daad373964900533584264cd2b4cc433085a480a8bec23322f95a5e6688d86a09f205c02c8e89209d46be25d84b906d246bab4ac817102201640a5951f26095a4e7558f5b0c553a2640b814b1d12417a853c563214d4c76a0a91aca82f2044037814b282d3ade6828eb726395a46409924108fe15749248d8906a239e4b47cf8721ba49ac83e568d83a6394ab45cdd1007a51c440a56898bc24792b43c3531a6541866c2844320c150e623194389c5709ac17654d9aa8e5364a618e2aab5308d4ad45685822e446440a5449890e5122b41c81b0caa49da73bc8170b06117473b51ff90220f741d091fea19313cc86453c78dc24f1ab40c76d23c559fe0258206a2e3396472f878106be45c2793c6f31e4d484688e8dbd1c4628dc9088a22aa6f17d42ff8624996f32e465b9536abaf36a423193bba776575a996c3d5265956feaf488db2b7d59f60d093e29b6b207c06a82a71b6949ee93d83f6acf750a445693a8acf34f942ae9044a583092404481c9045939d622e8e74ac9f3444a204f6f97661a845da567582960b5412a830f20413e9640a85691f4959de90a958ca79f19549e7542f860220a2b14c06f102e052c08b962900b20c2c127817319be3344a7a8d869fc3054c7f054f5816e008405950819d0e3b2a733c3670b06399aae0c7e32b8153ae40d94eb2101461e2c191869b1f363c8174eb39d66) (ReplayFast.packedGroup 6 0x4b3aa07c817022e2044a07814b048a3342950c6db2541335e3b68d14a2d32d147ec4d599c72394aa64d4c922322052a64d4c91ab245a4ae685a51036549c40e4ced9b8e4112a64cd91023e4b3a6acccff1a063414b175169a2d23564a64516999fe340c682962e9ab335642e0870d0f023b4c40b95cd22d2206cb35881ca24b482461391249da71f8476954c990320f543fc88150abe51faa1cc81f0fc250e2a3cc1c328f1413e8769533270e55328a2c5a5228959167c296451025337e0ce82d5057d4626ade94c31cc5580e1e3857d2c06462440956a99c424e2c512547d82fa0c4c127947caccf28dcb3354eda9da54caa6bd58f29ae530ea618b56a65f2044124932ea3030f8c8c0538f9022016466255e9826a57a2752c811004637d2af4c3d52bd2436c081848b1d4a206c32d8815026e44dc3fc938f2bce0c2c3df8105020e03ec09895b710260bbc27396a91a3a4bac4088cdf00b2413c7f893952c6e532415f8ced248d337e2ae81371022093c02c814b19be411c66293951f9e417c1b48cd7235e12cc6c384c30a863664a20961b248157a640a8ea5103657a432d87bf226e1fe4273941b2c923474b1492eb01f6204ab14c811197658a40ec92ce9d4b0f5489b93dd026e3a94408824f00b2052c8238369198e512c72d8d8d259d512e09b8ea51022093c0a58059208e0da489b88152cd633149ca8cc709ce512c7448815226e139c3fc915f1e1203ec4094e899d125aa49dc4cc789124612744c24f1d12337ca3b8cd7266d3a967528d8d102a157c2738cc70ff21b6c7a694c09d4b4f7496751a5a5d620429d6cff1057d331e66380fb1025459e40a881b07221efc1a7834922cd331e66393ad10363ecc40a53ad81f6041c9d6810325a646947528cc71036067489b865b0dae573ca388ff1102a1efc93b8569072235a48da92cf242a4f6c67c8dc7029620441e491731f3133e68228cf9079258448b9950099f333e4669945ca8e30674a3893ad057d334e6698ceb1fb546960ce807d275a51c48c68107020a0afc16882db234a08dc663881b0cb644dc40a87bf27b25354408955728b95356784881b0f7e3834b1f8dd11b2253529eccd8d07124b3c89fd13f236946960ce807d2b9d3a960ce81372b9e3a94663881b2bba2052752cea51022469409b945d198e0674a3893ad046e04146f582bf05b60b44aab4ea5a5d62052b08d3e5013e0d3475453ada75a4f6c13092cea75b098c0ce8261275a573c04e96110dca374475283531d5158461308263275a097c86d8cc7103609040ce881128ba46940a59215204637ac9ed822d012a334c40a95e92c2241146758cf91fb73f6c9ec54839b1249041a68d232cbb10cc83f4cc7902a4bf42b4966b037a4f7412091370db60d4c0828107259e48546c6805727b6374475483f129be204466386bf0d72396cb2e51a58482204402c802323495976b0a946ea8e351c4046965d27ba4b3ab2ed4710592204c40d8fb3102951c61648813058a0b0443e8241033a51c4408945d00b2052c8d28023056e04148c695cf2992555c0ce95cf0dca0904082947125a6204402c91a500460da40a5945d0592204c163926b27ba4bf49ac92151b1a4f6c1a9965d29f246146e8881507de10b475155579036196c372824100b2205499880b919e6025418193db1b0605dc8da820f1dea555a741cf531d063612a38c87d0592204c0ce9137020a041cae786e528e20b24409819d2522573c89b8d8d27b63744a418814a8e34b3c9ac8d91236a206c77a865b102a58fc1c49470a9071b94a418f0910361efc9685137903e0c4c0be82d504b2362c89b90631cda4f547bc8d931fea410c9e88f13048203ec4099663057e502c93582c504f6463408391b51a4248546c193ad0cce015cae7820f0dca4a4467b8f3d1c86411404d8efaa7a32044127802100b24f4277dc81306a61b6c1e4965d1d525a1c77d8814a087207c0be82d504b244dc83193d51ef23fd40cd902f00ae410c663545587921b6ca2a4dbb8db636ea821c19d1e25331e408824f02964e746624ff59032207c0be825920c64f547bc82d51cda3fd4408824f0042016466388110bda06743fc90432625331e0d98cc7037241240a4815319a93fd640c83e30ff2122c7fa8814a7ab4f5465e881907c61fe42458ff5102932f640f93d5197a0c4c0be825920c636d49618cc127ba39bc164881304f609e4967912b0076070c83c92e11029330640f831325860b2493593d500a233049458814acd7045c9ad528b90361b4c40983c906a638b42b483911d4216a41fd84491efd4b0e40f831327aa4b0c028817d04b20b5489b82bf0bda40bc660928b103e0c4c0288cc1102a44ac07d92d329f54a2e1e486db1b761b2486a947701f6206c40992e1102953ee409881b0da60f241a98e2d072215a4a7d85a92515598e12c82d5031a598a9eac81f05aa096489b881127aa066cb35814b273a06ac6fa566b90320f5440f92c327aa1fe42f688110db659aa9eac81f10224f54b3a911910294f5640f82d502fa096473693d5216e086c92382bea16f207c16a8259057e4b0c0288811049e207c0be8313041e4abca6893d505aa096473691370592491c40980c1216e505c40c88150aba330c40c8811049e22949f3901f1b8e44ea661ccc3103142de40990b70db6204440f937b273a))) (q (q (ReplayFast.packedGroup 6 0x42ca8f9c41723e54e667719398ad23207c2e09690a47b2e4c91e5691903e396c7ee56d3981a5b4c40d4fdd903e1e04769523d968630345cf940b22823c945d3939b27664e4c945cc0d103a3044945923d1fba43d4b488e26adb7118c3c083670b063ab2b6cc7e30f0217142318e5b0e855976261965cadaf0d7c3758f349e8710dc7a156d58db65134b1a56d39e4a42de88a90b6ada359f496756cfad1a361285bd11b1c0642dab66cf2525c95aa687c96a8aceb4ecc6d892092ac2449c61b96751c4d5b165c5881b199e5b12b65d4a52a194cce9998d86a18719bc86156c38fc65b0ab64c70122bd513e3f1944ead8f466c96656c5a0c63c6466556c38caa1ebab60d2e92b25332e5cf8f2519955afe97496aaa16f307c40f881d181a3b8c85b515f8f7e137c3f0915ea5f7569497d56bb969e2ceca4795592d755af687a8e26a66705d499954eda64a53b2b5dcb43281645046614f3799ca3a72880d27f2201332e8898cca9ecb2e9c72792b59c06446c85b515396762e7caac8b43221646248a0911722a545b637983c922d9561e8919586a03352dc61b8fdd222a4e4c9cd8c112412308c80c5683a54e51ea6f8d2351bb54e9e3d387a10e161c2493f86c0a1470f84851502d8792506296ecde520fd4a7693f929ca2173fec88552fb9ff656f2af5d35f2bd535ee6bd9015a02a3962913cb8b10364e4cb188bb3176a489c870822525f6424ab5bd6b70c764b2a857c515215d332e9cd8ccaaae70bd4ab9532f902201c49974f8bac1a48028a9d11b22a54b9688a8e4f1985332e8f69152a68b43d471356919e5233be89193431dc63072660cc111981333e5a78ffb221d454e88f93b3224e52dc7a78c372ce944ee8f68cc3a7364ecc85bd11f296e449c61b8e272ceb3f7487a51218cf619f49004d9d977a3672899d133186948269049120a51748246145343a6864482660d343185157565d68bc2a22f2eac88b510397562f0a877d0ef220543f687e9102a20b43bc882519fa1fa4412893cc67224d43de63390f6a1eb319c87a4d738d8235cc3614f419e823612a06c1bd25e5459e4459166a69334449a4502185a64082825d04b103948ae70b922aa2df45bc40d4f159e2a205ab0ec5692c3959be1e7966e9da73b4c40f54498afa5122659c0811965565668195949fc30c447f052a7a1e24a9ab50d6a1103d3d462768f50a67f062499f560199fe5802878ce2121e14f6691a9202a2bb45749ec8d88a38f3c6488a555996765562825c5ad0ec2412a8ccc8170fca46648e3532d8dae4cb2815d02b08565032821c34f208547868f0919ea7a34f44aea56358bc21b6c362963526a239ba961c623119a189a65ec4e70abe4f2285dc81b0cb642ea83bc81b02ca45440fd9076a1230b1417c823b21213356ae3900f23694c4e0819118a0430c3481053c98af24f2277dce0f2a4d3d56163926b1bb54a160de96732509397e40e87012c8e17ec2f98e5e9edf43f48828a6f1b79584e8ed96129f233e447b792e706a218d47aa559196762d3c7fd95909bb71b4c6ed4e438ed2367aa76d4ed1c5155665a19558aaef55dc9814f3d9f4638a267bcf0f1a434f44ab1520b82c2482a6f9cdf3102157161e38d0d2b8945065cf9140a8b309040c59458a2834504a618baaa8172e7c88b911317563c945c494d6a987442ca618d42a7a3272421989c6a9175684873543d950e2d3c5cf944b2a662d0ca1e8b571a862eac8a05641ac82424aa51ce5929463622831cb4f2b4a418ab0dd61b2915410e219927aa03b4abc80e5303968a2d5c98154e59ff65392b27ca9d2c9e2a6a7facd0f1a223dca9eac81b1c8e45ba831cffb2b1d595e3f09656a263206c5c58f2522613c562958f14ac5745fc6c4516f8712195c843509fa13e45bcb15538da71a0fbaaabc7f91d0e1b0a925c25b24954f662d5872a9fb755ecb5c557da9b22e4a6eeca3f1bb9466640b87e52331571668795c49f0f1da47c34d459a8a55f2a25ca87289555beab795629f53476c7d44ceba1aa1bcc9115491a5965242669c4e70ff24c2267cd53519f1492e0e482f524953ea67d48d88aa03551c6a15611999a411a950c3d525414d9e40d865526cd4a863fc92a0a0db0bdc83651739ba23ffa67cca87151e51c471754bfa8f652fcb5c5605997e5812a6bcb4329ad48aea9a922b21e1512ea9a944aabcf54d4abd54d7a7d6535a962d2c52bcd46d65438a8f102e571c71794bf28e329bca9950fba1aa09149b652f3832608c48a6503f885a40fab0ec44f2c3938063b68d7aacaf1c04b2b5531aa6230fc7005635ac6a4bcaaeac9b31c2e29bc53c8a8f102a2044aea90fb27733c3cab151458bbe4512950c66725414b7e67e8cff25bd554651b96671fa255428afc65b0f695ad6b5a88189d1317942d18eb6a9c7168c986540da81a4e0c21894e2a8972a3cb5c4cc78ca23922a0ec811102e0134a0e55c9820e446440a5629820e2064b2287f92c5203fcae48812ac53041c40c84e710294d9e9b3881aac93371c2bc905ea837207c16b8e8eac3717b486a82270d815106a1f8a7124353f065a18fc0a83b50749ca4f3b83823daab46cd052992207cb468d9119a23cea6ccc3ef1a5a42c2a74c42d07160fba79dd119102948869108810ac3f204c2ae961e9a0b33fc6818d051f060bd479d94e8a35f0e7c8584cd1823e) (ReplayFast.packedGroup 6 0x204ca648f0921cb52946c253bd8db6205418393bd01f620629dec8131ff2207479d9330ad6b03ec40c524b902a492cb5a88131ff2207412f83d5277a46ac40b90e510354d36273855f078e3bbca6056b5902a492c2af80fb2d69492e40a924b102615a4b229249269a492c4098815211a5b2440f8ff9103a5a6440888192c8a3604b358ff9103a097c40983530ad21e0440d83910dc2196c3df960b210e35a493b8f6d1a764904af88d892d1e484c17195b0ad334b849ad881a9f6755645c99018a49703ec40c56c9a11a206440a96c910263fe42b4881d2496206c1c886e10cb61efc9708fb32c16421c7b68d3b2c8a4924af8969928b94fce714909327215b2607d8818a11b205440b84df211a207cb6492531b8e4fcc93090452c8a53c2b64c817211a207c3f0934d0f02205426f96c927865a22b64c817211a207c3f0934d1ff62d3c5598b3b150a267487c8815201e43bc70f910f2d925aa4830943f2aa6523cade8a3709be2e7c8e980fb1031474e4098a230ad20d4c813948d2a6a56745a1955928161784a6191d310362e2c7928ef30db63662779c81f187e5b6c4d9902708c61e0460e8a3715663fec5a78b3b133a39648b886ad24023bcc7e290e7212650228e9c3530ad2205c3f0846309be1b84ab38d991b12474cb51848d264153c69f29248a787205c1cf852b2161423684688192a4e206c37080fb2662204a846c815103a206407d8ff89d230bc417e8e2aad93040c40c5019adf64ecc5cf8f252031559640b84df0fc25594929540994de50226dfc0fb1b7d48be5cf8f25245d4d3640a934d2d923a44b64881509ce157c1ea80fb2c8a4232748d5dd10254ceea719414a7af3fe440e56c9ad924d3440a93d7102615a4370839106163fe440e960729be44dc79d87bf1e124b429ebc0fb10315b269a688152d924f5c40b84df0af203ec6df53d7abba204ab64c817102a137c9a6865b0dc20e44b6488130ad246ac89493d72676436c74894df2786207c16a908f0bda06749b686e70dda3a0c3b491ef1a254f5e9a688152d92204c9708811235615a43df865b102e1b841c893d729e22074b0394df04be4f0c40f954f2a4e0b549688d8f211d36feb228dbe9d07204c1a98e832dc64aaa9e1d04f22bd5b2607d8818a9e3196ca7896c92786070440f82192431423e409835323e2576c9558e82aa9b27244e39387085a55329a6c81b269a423c40a911901f63fe2847d35b1039584e23185832c253536273855f0db63d346a694c0a35f3d9c40e534d8bc2206c9a6881d05ea097c40b881509be46bc40c908f0db63d2c07d9645020a041c4098e330ad20d4c7b5924924863664a3f83d31cf24d3440e9527103539e640f904f1e12543474392870f6a36249208e792d1e140c77a8d23240151fe40988171e961b6c7a686c30f4e5b2a9a6c815235e206407d8ff8a35f205c40a855f07aa5914ac04cb7adf64eca847c81b102a423c65b8811235e206c847934d07aa20542af8ff901f651fa9a6d35b103946bea4b8ff926b6207265bc81b211e32dc9ad881cac4f0b4416082be996f205465b881901f63fe265bc4e72c05423e0ce881b0392205440b84df211e204436d9119258232dc40a80fb223132de4098ff90ad20d4c40e8ebd1ed6097c17a95272486207c7848f531b3232dc6e881eb07e2537c35c904f1b0a4a1c92096452d1d32de40d93dd196e4b3a6ccc817071614ac6cc51a3869e470c8d196269bcf204c1a98569102e4d7c8f895db1bce4aaca7c8f531ace476c8d78d88a11f205c40a84df033a206c84785830db6575c78a83c9236603ec4098ff90ad20d4c9a692911b46207475e8ea308361074081825f2a4e1da4b3b8ec1103e4ff48e08dc49ff33fe44094ebd870a3af2b7ed39918154e468979390adf73c9472756f99e4a4452a04cb93174e57547018db121c23674a0455a7897e569aaadcf7f0eae556c7bf56f79c6a08c411656ed968a4c0cb7655c1ab82205ab6ed6dd1c514b96338946cacb70d74b2d5125a24a205aa59c3c9296620aa7f9c4ef1fe5582637786672c1142fe85f8d88a80f307440f8c0d103a501c6d5952b25c95b7678790ec9c2f385c53c899d151e51eca91964f2db940665d39018adeb0214752549fa23a44127a1c9c9138e3f1421a8f4299f70da425e528fa51e38a267eccfd19f60f4c8044ff7902e160c40f84631d5a0d6c7fb53f9903e0f4c1e7904f1da73b4c6c25495a92a4fe4a4f504f87a6413ab47d68f28613b2e35f83d31d9536060ee8d80ade706ac0d49046ade34c6c714504f879e396a769c5c31da553de40880592b555b8e1a984812dc5581e1e79606a56b2e7c5c9914125693e1e7728f871055527e40f85bd293e53da892c4f11ced4c6e51b931aa51f28dc4ce8813144a52349474d519aa23622b59c99d2d655026a049124addb442cb76528faa664a3c827531b9026288c813931aa34f0f543fc91a6addf4c0c5c956ed973e450488b8cc2add7041c6c152b5974e4ad2b74c243204142de60690b69d5f20440a580891d5d5b9e9d98c0d222a4e4c88d928a9d970f3c76556e59e1e438ab71c47d1d05413e4ce904f2a65510e37985e128854bce0de92f2adc34e74b1a504fa41a43b48278d0f1f8942e63ee90b8adbf26cc87154e5969e5392a67d4cf10214a8ea5292a2adbb3f1487650b38e2e)) (q (ReplayFast.packedGroup 6 0x2f240818a37291a48ac7fe955325c63c648898cc323da535c5378fdaa55f4ef4b09954d1dd2204c89b91f328aa206436d856906a63af478492af00b2093c0a593e907a6413c9c78e872a3651bc92187e128394abe8d583f1103637449ee8f3f20124abc9a592cea9071b6c409856906a63af47848f5300b2093c0a593e907a6413c91193951b0a4b4c1b494e91b224a1c92492cf290637441c8934b0386206a79fc81927b64b3aa2ac6db102615a41a98ebd10320f2493992e126ae374440d840327ba58fc2f2945527b64b3a8f9d6132a9a3ba440991370db615a41a98ebd1b4620441e491b323e64d5c20e8f3f11aa1fd4b1f92910e1a17949438ea31efe4904aad876908b2112478f94b29e7f3ba4409881107924d5c2b491f323664ef4b09954d226e1b6c1a98ebd1b4658fc948870d0cde3a8ca3787691e7d4cdea468fdaa83b093ca8f941d266e51da945c6db0ad20d4c75e963e9ecf4ecc6d896751ece4a2a774c0fb1031546e40d92750b46546aaa6c6db277a205c26f954d102615a41a98da31d7a3ba43fa951d0bc2529476394df08c63c243c0962f1cb636142ce8d571cd23ea2a6fd3bd102e55349688f25173e54747fd8ab316762a144ce90f9201e43bc70f95b920c250fcaa992e3169e523cade88131dd230fc7fc8c0d204e288cb098819103e307c77190b717925aecace9535291a040c51b4fa9a4263ea4b4950b79ff62acc59d8a85133a43e440b900f21de387c830943f2aa64b8c5a7948f2b7a1afc8d58b8b2b2247b485b8ba717265564ace8a6f14f154769de88172a9a4b447928ee90fea235436d88130ad20d4c75e8b9f2a3a537ca8e93bd2a9a204cb09881725a23c9477487f5187e2acc59d8a85133a43e480790ef1c3e56e4830943f2aa64b8c7fc8c0d1b46409c51184df173e206435f8103255646ac9ab8a37183a2e2c815948d1e3254d4889959d16864fac95a93891c5229bc98d54df97923b444d994a51cb658e43df8b8b211f1b6c409856906a63af47848f53102e137c61f8ab3133a43e4adc9061287e554c6d18a23201e2a1472d8d851cd24a1c847959d21e23f14a6f95a0a11f2acc59d899d21f243bc70f92e31e32204c1a98ff914462d0ca6b91ed2dce2e9c5c993891c523b1cad08a6f21d9537e3a894129f5315d49f64ed18db615a41a98ebd1e123d4c40b84df07923b44a2a840126ad54769de954d2c26205c96893dd1e4a30fc5598b3b150a267487c900f21de387cadc9061287e554c9718ff9181a137c5cf8819103e307c771825925562f24a8e8fa9049e204c16a86db0ad20d4c75e839129be423c0cf8105259e51e471881e926953ea65c58f192226330c8f694d72b3a29bc53c551d987e2acc59d8a85133a43e440b900f21de387cadc9061287e554c9718813204e3fe45118819102236e497095351716567478c8103146e5472968c6db102615a41a98ebd09be206c93a83910f7e16a42d194df25a2475ca868d3f24923ea2774c6db2a9a204c2b483531d7a4ef440b84df294a3ba478490809dd3584c40f8ee3183e4ef440b954d1dd23c945cf924b1ff62acc59d8a85133a43e480790ef1c3e56e4830943f2aa64b8c5a7948f2b7a444c40983530bc21b6c7638c3f1ff230346d190271446137c8f48a37291a54d4ace8b432ab2442c8a092b5216e2e2c5d394c525c22e543ea87dd1366522c849524ba77a205caa686db102615a41a98ebd09be584ca9d8f09294a4202a9dc8171dd230fc5598b3b150a267487c900f21de387cadc9061287e554c9718ff9181a137c40c881f25562f24a9d924b049e205c26f88131dd2207c95582d504b205f436d856906a63af46d183910cb653148d5960b29be490c3ea87dd27d23a0c946947720ca49ac3b48da91b9e013c7bc82bf1eae00842f68f1d26da3ad46ba91eea4972e2c78c924b29ae56745378a78aa773c4c40852ab85aa09640be93dd0db6204c2b483531d7a0674af281bd23e20afcaed84bf259e4aac7a994571e164904408953b1b313ba636d88130ad20d4c75e84df103649d41c887bf1ce616a42d194df25a2475c7748d3f1f533eec7d4554d81f6206291ed3b32515444640b87e128de19bc33896caabcb067416a92d32bc9547659d8b4327d62acc408951d25c2444440d8b8b2479400e801954d1fb55ad640d8b8b2b1e492aa9dd2432a75492e40f8c1f1dc6332a8d1c1e121815b862f086db19e2513402c814b062651acb11951f2dc1584e40e8ff901f62062a08c81927d20f24a084e31838638c2afcc7bd2bf1343e68784df2c255a0e36d834f2d06468a8e1cd6723854ef69de87f92495341635e86b522e14ef69de88191a0a5ad4b3586db23e95ad640a8d051ff22072682c0fb10314ef640a8817277a14a492587a30f22341407d88189a0b204c2b484491f4d5a0e75e8f52a38734cc8e153bda77a204c1a988150ad25a0c40b924b0f42206436d8ebd020a041cb6594a51a0a3564b4851f5a662204a8e1d1c31b114ef607d8818ad0717849258815103a1b6c40b87a10f461e44ac49683102615a4b23844f0b563ea2b41c0fb103147ce1c591f2ac3b4904b0e50039fb6409c8018a252d05492e40a924b1e261b6c2f088111e964ef42af84e720620f5440d8f4d280644649e4881725ee59ac6d491f510394ef692585e11e9620549de881f2d6a) (ReplayFast.packedGroup 6 0x4d4c1b4810527ba488a802c6670db6204c2b483531d7a3c247a991ab10360fc46e888192b921b2486a88111b0a364476a900501024b3a802c8191022052c40985692d0e4b4c967924900a63624821901eab1b49e489b9612a4474e7491155c9902220640448f7d2b9238d4ac69358a5171b6c2b483531d7a368c9488e5b25155a3e4098f831f0a5a3a712c8131e123d4c3ef8da306a615a433386db1c4a33f48ba90050d9a3944a41960909024d4c86d90d50dda13e4408924927f60da47508f01202e02246c48f1b2cee392c7ab55e584b2204c1a995e519bd46ce40985690db60d4c75e968723664a446dd8ea324d6337aa41c2d504b2204c1a986db200a1b0c15f95e5abca515c920555b81f62062945c7df26ae4a2c76a85c32ab64262a08d2792a9a199c40c83c910225044a419279226e584aa08d41124f3553440b84df0fc649e49e191f310263e148f2c813294a15a437585e126be492472c91e51db622442df8e7f1b0a5b2c69f8fbaa3e703ec40c5279aa9a199c93c86db23e6204c8f496130ad20d4c1f894191dd3204c784881708c60d4c2b487e309be4f0c9af866723123ba440988170fc6137c9e190db2c3259142808503257252e48524ee99dd23fc4769848127f649246c485bd213a35bc6b594889da7396c7694e519026199c3d78e250d9a1edc28184811ca1462612c82d51dd147a693c91f3102e584caa687e309be199c40f825905aa3ba4a0c51f381f6206293cd3bd2a9a205c3f184df2786584c9af83d324f2204c8f98463209e3c24b1c950d261a3b5477a924123d209646fb51e99f06204c1a985691ff23e14b4751f395662cec542899d21f2205c80790ef1c3e49e4adc9061287e554c9718ff9181a204c9de92d1144655341e98c3f0fc6137c9e188192c2639dc4d9881f183e3b8c12c82d51dd22f248f986bb23d228dca46922b2b3a2d0c9f59189289e2e2ca6b96cd17264e247148a6f2635513e40983530ad24d7c26f86db289e559c92092d3249250c49018d3f1e2e4f1a8f9c81709be1f8c40f825905aa3ba436d8eba9dd31b6c0ce8de6a4f303ec40c4cfd99fa389273bc8170fc6137c9af86db079246cc1d380fb102615a41a98da326ae5a1c73b90b125223a8cb04852d0ed21fd493c554d8db62064aa68ee90bc247cc408814b00b253ac46a87f11a5e1e047a480fb10313d26409856906a652947848ebd1d8e58bc72d8d852b9a170440d92131e921e042f085c124261b6c409856906a63af4a5293e90d6644b474d93111d453d269ab96871d463d2489685f71b2e116486a86e90c4e0da482480c5086a50b47378ef702ea59a2988c36929d236b2a79c39129e534be9de8c3f23e626cc4088ee91ff62d3caa68b9f2c262acc59d899d21f2207c60f8ee31a5e28dcb549061220a387c88793111026288c7fc948d181a48ac7fe9553291e56f479f8ee91ff62d3c5598b3b133a43e4b0991f3277a53ac69796a920c2441470f910f1366207c9888813144628dca46922b1ffa554ca4795bd1ff230348138ee3183e30fc35f8bc92d7629bc7ed4f3fa356206c5c58f251e7e56448898bc922754c4607d88189a5f040c40c54ebaa9a47cc40880591dd2178436d881929d634bc409856906a63af43c094a51e123a1c6c2962f21f64c442e091d928be484c31394e90bee3a8a922d4e928bd34bea75954d103247cc408814b13663ba42f086db277a2674697924519e251349588a372d52525c5e4929f1ebe0204b1193bd1dd2553440c91f31022052ca758d2f1e4a2e7c2f09245292e4a7c36d8f4d1e962f244d99613273257e4ac49681150e5b8461f8a25183a29bcb3a5623981a30fcb118c1d14de3c945cf8b4f1ff62acc59d899d21f241848828e1f221e2e2c78c9113243629e4aa9959123da332c7b38c2f186248c43ae875b2ab23f147e89002ac47588c9bc5681ab1215a41a996872d02475cad3567597162d3c7fd8ab31676267487c949f1c3e443c78c9113223a388490d8a792aa62a3cac891ed2cea48c4aac90032ade51ea7afc6db0bc21b0ca26881119e21e0440c8059029641148ec945f271e4f948218f5f2c2a528c6cb84592c6a39bc18994bb212a3bc43c987a51aa54916a08954cadcb26cc4088cbf2dc9400e4ce90029a5f1b6c40c881b0722196c3df93112b96411469794e69ebf0e2c21683f4a9d7584caa691f31022207c9de94eb102620647748f5f1e7e2f245a78ffb15662cec4ce90f92b7241848828e1f221e1b6c2b48353187e3fe4606902714463b8c60f89b30bc2491451b92d3291a49249158ffd2aa6523cade96b522a6559c7e293009e7f016440c9673048a59f40de8f3f234645327afc6db2662204aa75d54d103e47cc40888190bc21b6cb0980f5059253ac7af94112a993d7e678944d2c4652b2abad0fb2ae953ae40c8313102201640a585e10db6206c93a90bb0722196c77a94eb21f64c447af8f5928be4e3c8228d8727ca459c9c651f39dd21784aa6961310323c4c37993e3103e47cc409955f251547ce07d8818a7c759cc36d80fb102649cc9708dd110364f6c9f192ce9dd355345cf86db2c262acc40c93bd1676267487c8ee91026288c2b483531b46388483091051c3e44dc8f9945513664abc46a87f5187e3fe48138c0d290646ac9ab83f110362e2c8158dd11e4a51f49ee8c1d1e7e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c2c4098f2b0cce4e247848de71fe20b549fc94189bcf379caa68133025e5914785962919b6267487c80fb144638848309441102e204c9df8ab32aa62cec5c588151e56462473b89b3020628dca46922b2b3a535c5a1935f27123c247a98a85201e43bc88492e31e3230fc7fc8fdf0fc64f0c4088bc910363c94127935928f233246668a6f208e4c6c1b48e29230a3f6472d8f41280e58e477a82171f0641e295dc81907aa1fe42af92bb2d4a35049c24de7aa9a3f7c40a8f2b102e1f8c07d8133025e336c8c48e770db609646f3902f199a5bca9c4cb8b16762a144ce90f9102a205c80790ef01f6288c7109061288244247858813277e2accaa992e31e3230fc7fc8c0d23122f2440d881f183e3b8c5378a792b3a2d0ca6b96cd17264e24714810326353cae8c4881b102a3cac774926722313ba65cf881b1e4a2e2c40a88171dd23c2c40993bf1d963b444d98f2b049e46249ee8bc9222223543fa94a5211d444640983530db620542b48ebd1e123d4c7689119102e55347ef91112102413c9a98369259e04bc0999610a4cf093c9ee86db2a9a219c0898115242a4e749338ea49dd3205407d91189d9720547858a85133a43e440b900f21de206c8c48f25173e2f245c58b3b103e307c7718ecb10263fe4adc93bf181a4184a208c3f15664424aa992e31e32444c6618d1d29ae56745378a789d97205407d91189e573c2c7898810a313205440e8ff901f644629dac7012769499e1e492669a3b2e7c79291ec9e1720547859119026a5532785cf0b1a3a207440d954d103246244338113022a3cac76580fb10313b2e409936110220224752cea526b14d8640a85690db60d4c75e881f1e123d4c1e4929126c21fd49454f2b9e564b3a8c4cf0b0cce1b6c68e881d102a55347ef88170fc6462407d8818a313204c8c483530ad2207c7658ee907e13c2e68e881d102a3c2c1ea87f90abe4464af4881727fa5602785c81b1a3a20749ee954d10323c2cb149214a4cf55344338ea5102a016401180b324ce107c93d4f0b9036347440e8f0b183a207c40c8ab31e4a1b6c5c588152a9a3f7c59d899d21f2205c542900f0fc2118c8778e1f187e040c51b96a920c25104aa992e31e324fac07d8818a7d7204c51183530ad2409ca468d992a6a56745a193eb1026409c5cf9113181a2074b228a6f2a6638a49c492b52d464e0a785c8190db6067440a954d1fbe0b5407d825910260d4caed85691d7a3a8422484431ea6359c785881128fa4aaa68ecd1d102a206407d8ff89a3b553440a813522315876227856923ae4684b0e4ec99fe20b747645131973e44c293cd2790f515536aa688150abe139c68e8d4d0bc24f226a6c8152a9a1fe41ea8d1d1a9a20442739035026e1b6c40b814b26d2178495090311e22500caab881b21aa33ac02c96e128be0da4ae2881f20861e04720844129454da69b488152a9a1fe41ea84e7206a57a440e4d1daa9a205468e87f907aa157c24595809a3b55341ea87f926d220542739035103a04dc36d88171a3a4a84aa64d1dabd217849d59449102209148ec8d1d10224c4c40b92c5103e1e0480f54498ff251229b4d54d26d24ef440a855f09ce3d342f093c89e9b0f543fc84e7206a1b6c7a688172962507c6d485e1280648a29ded3692a9a0f549de87f9102a157c27387bd2176430c7c693cd2cae516cac0881f2d0612248c18245037a5304743966f1e5e0e149e587af288a373c6bb8e15232a43042888d891cb2086438a90969f1b0f543fc84e7206a42ec40b94b1254209140de80591f1a5124b4b50978e22425aa24d4492885530627783d50ff2157c861944929823a1c1c2953ca6d3553440887f9102a5124a214f65a2263d92b4bc817048a052c757951f2d2d407e1228089029657140de901f1d5e410cb0a94a31b2e4da473794bb1a895716ae2903f203d4b1618980892a3e51d2accc7f91026566489b8f092589599616a82592cc93f8616d8fe0aabb2a1c4ce8a251c4229e45478817102651ecaae8e171c32342c9dc55c7933a388453c8a8f2b8e38bc67b90eca7a326cc543899d291a29bca99881727a23842aa6d54d10293efe3b685a51f7d49e646c87aea027206c3dd9012aa9b1b6caa692792822556c409856906a63af49aa906f2c265a1c7c28fbaac271b6c409856906a63af440c93e9079220440a5931906d23e146d694e91f754d5636d955b102615a41a98ebd28221784aa693550db6556c409856906a63af4a0885e11d8e368caa686eb24f2199c40c83c907a620440a596130fea3e147dd838b284a10ac2148d3b1a5a3a7c7f486930b7e3614a0a9264ac2749e440c881f0db6556c409856906a650442f0954d0cce584c746825925a649241e4881127d21bac2f086db21f60164a2f967323b253a47da8e7ea6ab5a1c9aa8f851f77204c2b492490dd6178472c96891db622442df8e7f1b0a110c7dd555b81f62062a08d279277a553433386db2c262064a08955b102615a41a991ab26ae5a1c75e83f110363744ac68f091ea638943fa95c9102615a436d968706a63af41f88f091ea63fe4333825905aa57948d986c9102243540a5930d09024d4c92493fb06d23624a2b82bf03360414967939d2b054c364098f090fbe199c72d8d85261a3b5477a92412d1e1eb427c8f852149572694588110296572436490d5200a) (ReplayFast.packedGroup 6 0x387c887948f2b7a3c9488a92e517924ecc6d8946d1022178436d89b3187e307c40f8b9f102e403c542881d18163efcac494b7144a40e4aac92311726561c80c913126825b7484952e5a5a22054972960701f62062b03c8131ff215a4a5293c12c0e5b3c40e52e5aa9a4b4440c881f102a206c97280fb10314b967fc881d2cfa3342a36d54d25a2206440a8117102e51b497287a70cde5b2c07d88129d771b6c75d52d19032553496890ef0dc220541c887bf21e2204c1a985691fbe3f1c79688150ad24d84b0396bba94a36e2968c0fb103143c640a90ef21e2204c8d593c125a25734abf52d1a6c2206487790f1102620548d58ff9103a4b8440893e925a255347ef87bf07224724370856906a63f1c79696bb1cb201645e482452ce61adc2f08f5523b24b5431256bb9ff62d3c5598b3b133a43e4adc9061220a387c8878a6f2436554ca4795bd14f230348138a23187e207c60f8ee302065aec51b9336a5a343c48778815102646ac3df881724ce20548788ff9103a207c7718c1f26c23fec5a78ab31676267487c95b920c2441470f910f2882554ca4795bd150a205c877881325c226cc606902706a6288c61f8b9f0dc22064aa68fdf25a217846d18f251d8e040c51b948d245656745a195592d76530c5e48f65216e2e54a6290930fba1f54a4550f181f62062877c81926c22054aa68fdf10362e2c8778bc91e261b6c2f08811136643c4b738ebb0cce1bac3ef85c520de1fd43f88c3f28323cc472d8f2b27d239a4b6b878126323b6c1b486310c5e18cc9348fa31f2e3aacad0919910ce36b4537843519b23aac317863108c615d469b959b1b35336666c83531e123b94a749493214e5a242fb84af2691336660693611ff62d3c5598b3b133a43e4a4f8e1f221e3c6488e8a8719b2554cac896f927362054512955d21da55647148b9321265bec9c8923ca333205c2ba9198adcf2e2c9b08ffb169e2acc59d899d21f25534537949f1c3e443c78c911d10363c945cf90f121de3c4c4d985e10db62f2440a8fdf2dce03ec40c56e79026288c7fc95b906a615a46d18ec7204e5294784921b14f23af461f8e5b1d0e554c6c28e692b224a1c68e96e7174e2e4caac8fdb1c2e386454395a1210235e47354fbf8db62054aa68fdf06a615a475e8fbe9f4b204c2b483530bc21b6c3de876d089e3e947038e96a1e34d848778bc91716206c55988191ff62d3c40a8b3b133a43e440f8c1f187e29bc88e949f1c3e443c78c90f1103a30347718f3501f6206279ac813144656e4813921b14f2554cac896cd172655647ed948d020628da878c81901f63fe26dcc0fb25a63eea795c7bd228e3972877c81926c255348778f2b011236e440f91cf21e2219c3758f3506d248826dccdb91032206c87888152a9a04547fc881d2cfa4b3a878d3611b72205487788192a9a3f7c40b87e327864b4c8f24db981f62062795c81521de204495b89b117162acc9b0899d21f23cac537911d1b7203ec40c4db99026288c7108db921e24a9c90d8cd5297e5644aac8b93225e2054409856906a655347ef87bd1f961db47d2838b1a9e3964700512f987e206cb7d8b8b1ff62d3c5598b3b21f2527c70f910f1e3220640818a37239e409c8719093225e5b4a795d0ef24c6205a877d0ef102603ec40c50ef903606f440c9361102a55347ef83530ad243bc08981151e56022412286db00b217848ec91491d7a52947df881d27c63abca2e94e91d4649ac96a80fb2cba365c92494751cde11f440f94bb2c5e17dc961565d86a63964b2e8e649d471784308863501f63a8a7dfc7bd1f7d3cae40a88111e560e1436d92729e572044aa6881921de3f7c40a8f2b103a4f8e9b088150bc21bcc9f1881f2abe58fa795c56906a61db43de8fcb070a3cac36d8ed89e5716ac7954fbf8eda0d4c36d85e11f7e359cb0e4e018bc23802877c81b1e4a2e7c5c58ab326c23fec5a788151676267487c8817150a403c8778e1f221e3c648898f0b1446388483094412aa6523c36d85e11d0656745a19559187e20547fc8c0d103a205c2b4835326c255347ef8ebd294a577477192b5183e3c243f087812102396c6c28e871b321ad4682912d1dda504a741ce2114de29e2aeec815103e3c242b483531d7a5294b488d849e1703ec40c5361a6c23c2c40a88132bba3a0c9b0954d1032045c40a88171e16204c2b48fdf2bda207408e811f205e041c9d292d09d073c2c40a93611d064f5cacc9361102a3c2c40992e11d0646acaa688192782219cb7a92151b2255fa741cf0b102a4d8440995dd102e3c2c40a87bf26c2204c8d5954d1fbe206474196c30fc64f0c1e986bb289d3a0e40c88171e1620543df9361102646ac9f485690722582c970954d1fbe581c1e98da31ff24b44741881d27ba1da4933953b0fea336c09793f5258d499e8279638a6c34d8488c8814a6c34d8409a954cadeb5bd4408536181f620628e1c2490112585a9d2c1c1023e383c9d2817722a146262ba84ba9e571694b0e4f0b9e16446440a4f0b9e16553408f881b1e564f749674f2b902a207407d8ff8a61f4c3ca864f0b902a446478580fb10263cac8c4881b23864d849338810a387204c1a986db102a15a475e954d0226045481782d504b2576c750844908863d4c8e1957f1b224b3a785cf0b1e56199c40a881726be4aec40a881701f6)) (q (ReplayFast.packedGroup 6 0xf54a948814996b207c65a88170626432402c9601103a0964aac82c7029633a4543881525e64b94b31903114de2acc5a78c3f1dc630345e48c1f133a43e408192bf146e5aa44098a2326365b1ca4696b1204e554ca258ccf2b4a4becb768e292c9e400497096de996b207c9729601103a2054aac90c925e632d44d984df133a43e4b31903114de44745598b4f187e1efc1c88259058e05ac7718c0d1792307c0818a372d52486c53c90ff2aa6333c07d88131446409c2b491c9291a3ffcabd82a72d724004ad292fb21c65bb2b00c8152ab24324979881f25da4b94b0092e507221eec07d93771025580640b831300b2052ca3590312c0248ac4098daf276d580636b865b2c0237ec27584ed07a655fca5a91470b4e55d485050c9902a446440a881125ca0f2407d91ab102532d6aac865b0dae32d412c82c72192160cb3182bf1fe20b5c1b3918727fa532ca3152e5aab24b9440d92b70ff22acc40c92791e4a2e2c5cf8c1f103e267487c92f3179230fc40a8cc3256e1fe49158ff8998720746068ee3020629bc51b96a9223a486c53c90ff2aa6333c78c9113198647b483192bf1026288c8139336a57f03ec40c4daf902652942278569273a205c0a580590f7a23547ef879f09d613b4a0a8daf20be52d408392cf22fe4afca3c9491219548ae07d8818a56f205488c927925ca206c60f881f2ab2267487c92f317924adc9898a372d524184882922b256e5564972881b25e6157c27393c8a457580cb6389b301f6204c5119027294a523491591b52d8a139c6df56c5903a30347718c3f27a25b12674c81701aa33a479b905ca56f5564972881b25e62f2493c8c1f103e267487c8ab3256e20746068ee314de4474a4f9551150e30fc07d95b9243629e4aa98a8f2d8a548cb5d931aaaa3267487c9559103e206c97292b714de527c88e881d1dc6303455992f3179249e460f900f2aa252b44098a251c42486c53c9553187e5b14a3d8f131366400c953948d270e3c3c51b80d9283552b640f899d21f2556440d92e5256e29bca4f911d103a3b8c6068ab325e62f2493c8c1f204e52b451195b9243629e4aa98c3f2d8a3f6ca468103146d52b697295512ab2206c40f92ed01fe485407a94acaaa3307c40f92b7103a3b8c606955925ca206c9798bc9133a43e4537911d287e527c559955324f25544aac92e510364bcc93c899d21f2207c95b8a6f223a50fca4f8ab32aa620747718c0d1792307c61f96c52b3a29e407996a8aaa356e453c959d187e5b1295bc0fb1ff136fe40b8059029651ac2b487bd2ab24bb47e58dd1070a451c80e8cb3020e360ab75c81700b2052ca3585690f7a55649768fcb1ba20e148a3901d19665baa93cc815103e49e4aac87f9103203ecb318ff9103949e640f881b25ca49e4a3e88170af213bc9df8dbf102549e640a881f2ab2206493c881f10364b94a3e8817243a03ec4095279acc6207290ec7bd09be15a490e844f070a59bc33885110a2649e2972d2e50ff220449729603902a139cb0152e590223c4c5c5899d21f24b94b5490611362204495b95511ffa44145599553220e5b2c6678f19169e207cab1881d1dc6303451b96b31032206c7928b9f183e3b145438cbf20c630fc07d881314463d94813957717253b1640f95592ac620747d6881106ce4b9440c8583058e09640c993fd0de64b549678ec51f2a36341ce94b522ad5b2e40f9563103a598caac5563903203ec7fc8814a43b137c86192a2997f2a1c5478817289651ec40a8cbf243a558a972c10310315aee08188189dbb4bb40828edcad8b441cb6252fb969e4beab00d6011ce6196c36b870b2afe37eaac4c56906a61b6c75e52d193664004871554d971656429e4c5e12791556640a91192ab204d4aa64ceb86d233aa9b0c7f921853a4e8378e92aab355649b088192a9a4b4440a8117102e562407d881326be5aeaac4d2d12ab22064aa68815022e3f7c40b87e327855566aac92d12b12532440992e50f42553440c8117102e20541a985690db63af4b655141a78255faaacc0fb1031562659d9361169e2acc40a954d10324b4408b899d21f229bc88e943f2aa6523cac48a231c424dcc5a1955922823feca4f8e1f221e56f4a058fdf102e204c1a9900f150a3e9440e8c0d245e1b841c891ab27e24f047d885e11d1655fa917c81f1dc630fc60f8b9f10362e2c7928b93174e48bc6d894b7268630dc90f923718223674870909302065bc2ac4c0fb10314b9696892e529922064aa68815022e205cac4881306a615a436d8ebd2d96529472d558981f62062972d54d10324b4408b8817102a3f7c36d85e125ca56241c8865b2ad61b2c378960b01f62062b05c81306a615a4b05912927e23b1c6aa900cab134b945e48c3f183e207c9b08ffb169e2acc59d899d21f22064aa692d114de527c70f910f102a045c88e943f2aa6523cade881b17165644ac48ee328da03cc7fc95b9181a4dcc7d9546d903e5624771881b26c22acc40a954d10324b4408b899d21f229bc88e943f2aa62e2cac88d1d1ff62d3c59d949f1c3e443ca4795bd1e4a44549728bc9276636c4a3689b3187e307c5cf8817201e2a14b5493732ab248c45c995612b0e40648988c0d21263efc947558990364d8455988152a9a20649688117133a43e4537911d287e554c5c595911a3a3fec5a78b3b293e) (ReplayFast.packedGroup 6 0x45b640e8cd11e754a4e408881525261ef426f858322da03ec4098d012546529474394b50e1245fa7f9d32d1022206c32d881507921b5cb228ff301f6204c993881b07221efc1e486d71ad242fa681d1db1b12115c29250bf8ad237e485f4e059c0a37fa687cd1d2765341e6838d0e9fe720643fc8ff299ff33fc6819690ad57599cb558ddc9e5330e479455d99872576287bcc3721ed445e61b95d8a26b304489a5127987e449a86ccc3f21b156f6ade91169e333c6488b5113ab7a444a731ce6322254456ade91149ffb398c88a5535aa6a3ff2a6cd4d91a855396a6c8b94aa8f551c5ca4cfb9b8e042c67d4fd79fae53927c3cf87102545b68b688109da73b4c40f4e939d26207a851c5e7214532e665c8cb2a6d7441c66750ffa1fe333a996ce49265a4dac40b935b1c924cb4aac881f26d620543de91192dd6204ca5785692d0a1e8c8268dd11f76205ab42ce49265a55649b588172d0a205488c96eb102652942b494af0f7a207c184939d0bd25054ace929b23ae435c6d4941ea73b4dac40b8e49265a5564b42881522325bac40994a5273a50346f7535b903a5a149ad539d8ad24dac40b8e49265a556440f830903824bb497b939d1c5636a4b228fbb259e435c6e88d8d2ce252d47438fcb0f4643eab75d6eb26d6205c724932d2ab2205488c881f273a55e2b75c81522321fe427396eb102a03ec88c56eb902652949b5932d2dd6207a9b5ce49265a556440a9119103e4bb49b5881f1c924cb4aac881522324bb495f94af0ad2137ca028dd119a24d2a9b5c81d020e3bea9a5c81f25da07049a592cea57f205488c80fb1025370e1e98dc2a65b206c36b932d257e4cc4409532d902a206c99695590cb61efc303936a9c93392440a4f0f903a27249c38f0f07d65552724ce4909ce54a43fc911901f64f3c72487f92a5255641ea90c509ce456c33392630abe207c07d8813277e122c8c988171b8e4d8440e82c7290a0afc09a8fe322e63eea9e7c813103649d41c887bf279e588436b8d5b2cde4b7c9e08d84a6c3139c3fc881326c2113c6ec876d2559498e724855f09ce54a440f95591022498c40b857d269a096416386f71d8646047ea848b057e04d409893b106263e829a6c811269a20728c0c5ed032646027eac48b1fa94d36a948e4909ce1fe49b0934ca4c7498ca944e49902a3924a5e8cb52a52207c9f088130ad234cc33386eb1d520e4436b8d171dae3f2499893c12ab2206440e8259058e199ca4288170ad21bac1c886d71a2e1efc3fa87f120fa15a437583910dae345c0f681df1f360d4c75e4f9b903236146c88cb3259d41f683e90dd206650ac7cd8fdf282a52d42df8edb1a465adc02c8e369f930e442b48fc90f3e13b427594150b4e551276bd3e1102615a469995290cce52f43758ea907221b5c68b8cb50fea1fc49af86d707221bac2b493c127e23614a5a85bf1db6348c76b4d1787a6345a754d4bd1a6630fc5e4899d27c2288c71088131c922d3c5598819183e207c87c881b1716409c7548817150e377cb589553199e3c64b6693e11ff15b3640e8c0d1dc6040c51b948d2896418cb668b93260629bc98d8e291e26593ca4d92d09f77041c08292ed28f248549a592cea73b205c0a5939cab3b0e14283539d80b24bb4a35939c9d534f844099559103e54a465a8e49297a34cc40d9027171630fc3fa87f10cce2f244ce90f91446388483091050ad22d3c5598819183e137c754935f103a30347719485020628dca4695351ffa554c8838ccf1e3256747dd8a6f1fb6418cb668b9326063494a948d330cce4fa4a0c4d2594de556440c881d020628dc12c82c70dd62acc4ce92ed1a4a065490a8105259e51e486590711ba23ffc7bc96e507920d9c2c18e67083645ec8064d25aab24bb440e8103146e0964163899d25aa041408392cf28f2485486590711ba23ffc7bc96e507923492806c41d20193496a7094b51a493eee9f08f85102556765c5899d21f24f845118e2120c2204c40f9529297a34cc40d902710323aa440e8103146e5234a9a8ffd220a2accaa99107199e3c647718c0d201e30fc5e48b4f183e2a14ace90632d9a2e4c9818e2914de4c6a6fcc4df0a5237e2699d3e1102615a4a5e8cb52a520d4c9fe86af0d7e529475e8d331f753aa6a528ea8a7c303ec40c4e499c92204c07d88189c932044789881f1c92207412c9559058e2044a5e952906ce20542b486f7196a206407d819327c259641a993fd2c863dfc35f86af07e5392640c80fb1ff22052a5ec81f2ab252f4b31881ca97b206407d8ff91029481ea0a92069d531f8c26f935f1e55592e26f964a996b54a475d88152a5232d440c80fb27fa3aa4a5e8e489d53206407d8cb51d522042724c8130ad21efc32a86e12492392471694f8a97b4bccaac56c38f7e137cb614ea9902615a41c883530dae3aa2b37c4ed2cde1a3ca5e4cb5aa5232d475d4dd9a82a376265ad559103620649798cb49dbb59eca098d889a4334847144dd98ad237641c28fca996b205440d81bd2a52204437b95591032207c65a88171dba03ec9768193102615a41b392e5058e0d4c96a93fd020e4b3cb219659242a015c9cf8f7f07924aca972cff9103932d693195289c5b55643028e2ca0371304262901aaa5354a488c8814aa5354a465a92e50dae4cc2a94c0fb102532d665a88190ff2))) (q (q (ReplayFast.packedGroup 6 0x199c07d8dd5209e506265bd39b2a5632dc87b4dd5969e2a1c6ea89b3102a29bc40b8fff133a43e488e96a92436288cae38a371026409c9e895a527822e2c831949f26d64c6c7838eb7181a30748a28e49215e1714a7987df266245d46fb90990ff21fd43f8845915663d0c69096ef2a5e42fcb7d8ffd185e4ecc88d9495055e37749928fd727214bce7ff92f32661375685786671ffe4cc481692f3a5e655627ffcf07102242bc40a8eef215e3924b5094b52b693c1e9989559228a05ac1638815215e392412c937101f6204c2b48f070e021c3472d94151b1a0e147ff828b1baa5ae2783c815228a0964aac82c71e0e205c408814b215e392402c80fb10263c2437593710b8a458c40b8e49215e1f7caac828b218e3fb4b1d5163857e04142f68e451db636342fd8f409bab06449674f07a15e39249b88eef2b6a03ec9fe8e5b296a3c1c40951459c9253cc40e88150f7a42bc83793b5228a505285fcb4f2dde54bcb7d8ffd217d3adea798e49102a1ef485793b520de50542f48eb70e0213ac3ef963d0b8a1e046fb9099268e1c6c38c84ad094e03ec6ea563d89da19b43d654f3a9e642bc40a935f01f658f440954f3a9e64cc4b358816aba7445cae953398e96504aa79d4f326722072a79c0fb102546ae5a794bf245a5af299cce4929924ce29e0d0af1c9203ec40993c12356413cabf85c327dd46ae40a80fb2356204a998c81b0dae4cc4a7950bfa73642faa79c0fb10255ae686d82bea35f446c87bd4b7268643da6d8cf25173e540468e93b31b6254ac8d74d43969e56949495313a7364c4a85fd11f217d42be40a9119215e556440a8d431026392478494a52d72598ca799163215e5ae49ee92cf22c642bcb5c93dd28b220446b4921502960164aac966302d60b1c6a18813294a20547248f090f02093c6c681c3010232e401d8e5b1b0a4e3c6fa8dd10b8258540d68eff21324254a5090111f1e39bc0f28ce520d553ce40b8cff2b123612b5cc8151a863fe440e54599e2642bcaac91631a86516404696b91ff22052b5cc81d27ba4b3a8b1cd431026206c36b9330a68b33049a250af902a446408190af2ab2458c40a8e492d7253cc40892f32bf220740b58bc924ce2e2c792899d21f229bc88e8d431446388490d8813146e409c78494a5277e52347438ab32aa6579c8318d1d276651446068b9f133a43e4537911d1446388487f95f5273628dca468813204e579caac881d058e26cc40896b9102a137c8078e490fc215a477182592686449c71390f5222e33049c98ba72dde5b948718e29270e3c3c98d8e7b150a3e0c8df924ea8a333fcac48d84a627447c68e90bfa24e4ecc85f8e26a9e7458c7248d431026040cb6d5267ad7220547248d4310261efc93394f2a35f2e9c9c98ddcad7b3feca955209a41243de88b90f72d794d166ee9345183a3b8c8d75163a2c64c4c40a5163a2c62e2c5cf90af1e4a267487c8a6f293e44746a18a231c42486c40b94511366205454388112b8e4dacafa955925e62f2472496b910263c24a528e87204e28dc98d93d120c634749d98db11d32205ca288811215e556487d8dd11f7543ee40b831321f65144408814b00b242bc7248e810e0220547248d4310263c24a528e870f0215a499c946f1f96170486987971fbe1c747e787429d0343ec77190af22c62e2c40b8a6f28a226cc40a8a871a86288c4ce90f9223a388490d88112b8e204c8138a3727a2418c68e8b9f1e4a527c9b595f52ab24bcc5e493b31b624c6c2b496b9181a4d0c8938e2721ea445c1a98e8119822acc9c98d212b2d3a6660e8ddd27262e9cb778d2115661fe474c4eff902a39246a188131e1252947438569267251bc7e585c121a61e5c38e90989d330f5436d8dfaa1f7350c40a8ff91039514640a8e491a86204c78494a50f020d9caca95891b09458e6a18813102a15a41c88e4922c6413ca2851639a86204c40a8e491e12458a857cd431036204c36b93309a1f418c68751bf902a46fc1c290ae9cd716147354f5b8dd2137c7ad91ef0aea4ae2690c9b314de20544ce8d20a8df205472496b91e12529474391190f021c0499c85e90b82434c861946f21f61c747ef924328ee3a647e782911dfd5586ab09123224e5bf47a74d43902a03ec88c56618fb2369299cc8151c923c24a5293392cc14d1690493449bbb558489191271c4e5bf687a91172bb25bf491250bfa17e43d29a2d127222e4d12b5cd6b91bba2052970c46325c13776ac4963da94a58f2b48c81510360e4426f865b2a0542fea5b9116a9e715a41a994f2ac7b3924a64963cad73205488c80fb10255bf6b7e8c0ca33f466c8cf56abad56466aaf3d5e72d714dc637593709ad3052cb7a5327aa02343a8b1ce492356458cabf52e18a56476c2dd94eea5273fec8894ff3969e54bc8b64d21a1c65b946904f3d82ee48527fad52b2dde2d947fa8f3ca3c345a4abe551984ce075ca8c5597adde2e9a6f9c81100b237ccacb8df4addf2d3cb7756038a6e1d5c839532d9f72223c6f44e499c924cb440887f92c05574e86c92251c4e30cca9851f19026207415f91f12ba64782724ce491fe6205c40c92932cd6207440a80fb1ff14a4e40a932d10224a4c40992e110354a4e40a80fb223145b67fd95009ffb3c947fe4ff39c92207caac8ff3060e4bb440a911922da4cb440a92932231) (ReplayFast.packedGroup 6 0x30cc9129393174e54ac9169373271640e27faca371026288c81396c12a6546662f0881709be1bac8cc8c1f103e206c7928ffb1676040c51b8817201e2a1487e8ab31c3e2d3c887881d171630345e48ee32a4e29bc6de943f2aa656448e3939b223e03ec5c58ab3146e36f4a1f95532b225afc5a78817201e2a1440d8b3b1792204c511902727165b049b99533245a3fd471496fb21264ecc9c894b72ba546669e1881708c61e042e29171233249bab4ed2bd0f32207440d87a10fea1fc446a969d28e2207ab4ec103103a03ec409881b27ba51c4831910d1021418e40b8e7509be55947998d0720c63fdcb4e963f1ea6149c296960d0ef2128c25892871056362421394f2a21b041c082910ca8e34f740838efaa3333b6c3ab91991d554af60818817201e1fe45598c0d103a4af440d8f251676040c51b8817201e2a1487e87f91566387c26f87f50fe223545c58c0d103a2f249ee9471103e30743f09209102226cc037824f2cce5aaca20955325c603ec96788131446593402a90272b2629bc0978cc52bce54cc97f953929ae3f04714931322d24f0c6d58cb6a57b4af440f8c1f1dc603ec7fd8b3b146e2a1487e8e1f169e443cb5f8b8b10362f244098a23204e4e2cb60906128825484aa9947b241d4af640d8f25020651844d99667156628dc07d8c0d17923fec59d8817201e2a1487e8e1f169e443c5c5946113665aaca2095532b22471c9cd87e109be206c4098a23204e3c24ac9952128f648b4a9596fb27664d149c98ba7173e4dc49e192bd079e36e28b2d667146e204c51190272b265482904c10301f6205c40f84df20c658342968d071e66160c3f088131e1258fc7a9870d250e4824b4e8ff724824594446876909624b72a38c81d10364f747928b3b020628dc40b900f150a43f43fc8ab31c3e23545c58c0d179203ec77188131446409c71194cd20c25104aa992e328e2205c40e80fb1026206c9ee8f092c8a4b3c6c68f531b86207440d93dd259e36340828f77020e51e4b2280fb10260b5412c88d52122040c7c1878f266a5a744088da7057220749ee81051eee4b3c0be825921222044127964d00aa04bc9ca96372042542466295fd0172594c9ba81a719ba338ca138ee1285d369e127964d00aa0afc09793952c6e0b0481080b91b4e20a418092169b8758e43868e5b2c7e2044127964d00aa04bca8483691b8551c660f92cf1b1a51c471194cd14de4752a38d47b29ae471c99893b32df651c440b881b183e288c7118a371026409ca6690612882554c6068b8b17922cec8078a8521fa387c9718f25262644947a98dbaa8e347844d98e292b2651c26ddc817167628dc8078a8521fa387c5118e231026409ca6690612882554c9718b8b10362f246dd9312ad3b3c247a9881709be160cb1f90631c7e5a72998d39b21ed380e8818e02a98f206c32d8e951ea6531a6dbc06f27ce36dc4085541a1b60964aa05009a0de396ab3fc2172cfd5816408858323fe3452aaccd012ab1345640e876d1a024a4468a5313973e57d4a6b9312a9a7490ca69553f8cb654faaffd5c309da57fa831c8170b064ae26d8cc0d103a2e2c5378db0a413204c40b84df1e664a442c1963f08c6396c95c92872c7213f427f93ed06a23a82913cffb171654b4913520fab22483aab0d561198230747719208a7e73fec59d8b4f1c4653348ea947b245a54ac5e496c1276654cc9f99344ab87196cae154ed985e30c4157875b29d936c69cd8b4f2b4a36c4831952f1a3a38a49d995332c0a43da6f8c4df0f7e37c27a5d57f1e964022a30c8170fc21e04ab294612ae14a8e40b9291254553ce1a8907ea103178484052f38bc21bccaaf9558a10352947a59080a5473ccc840564b8fc6592a907d22d291e32dab44d4a526be36e2938c8170fc6137c9e185e10dd61ef4938926d2d120d4490753778f7a4dda687d47b1a1d4dde9bb8385254555662f092db2522361284fc81d089e49b43b68351213d578e93f95e29e4f49fc7935327a45a4c9a6f8d1f71be13bbe0818eef2ab24bcc0c694f3266220548578e4908c64d7c33395f9103a0b1cb318df721b6413c38780fb1cb6508c9fe93ad1026041c08283471022590c766856927421b6c6d18cfd1ea65a1c3fa86c91b121b9c7258ee523123e1a6fbc81529e655649798eef1c9257e440e90af2cc6118c6fb54239c92556486d87011cb62074b2282c7275a508a777d2f32ab242bc7248667031a4cc47778811228a413c0838105274250628a2ceef1022205472480fb10263c242b492f32ab245148579663102e1f7c36d958906a63d4c776881501f6204cac48e4929e63c247a990af22ea3bbc2b4955925161b6c3fc88171022052caac92f3031a4cc440a808904921afc7be96f72086378a945d28b07a63d043028f8529f13bb677688151c9253cc85791750ff23bbc40892f31d0a4cc2776d28b07a64f9cabf8f410b86167430290991dda36241279244a51742bc33394189bc7008c6f14eef81f6205440990af1dde3924945870d2c7d4a2eaac92f301f653cc40a8813215e0f2472491452cc645d43fa928a9c07380c8d74e85aab2063404482491efa041cb7b4cb79ffa32da8a2c81d102a03ec7fc52f3a5e655648a282c729e620548578e4908c61e04742935f20de3a4c72d96d92c720aa47f652f382064bcc5e490af1c92)) (q (ReplayFast.packedGroup 6 0x5afcb4e8ab327162d3c8cd96a71c3e443c91d952d22e148ee40f8c1f1dc603ec51196c12a6a554ca4795bd245a29bcaf34e0d8f7e0e3c7a88e0ca33346643869645247554b626f87bf246932ee4088d6900de052c70e8cbb1cae4b1c04994a8a47746642c185e5247638fc6c44ee78aea3b9a830c0fb20c156f65cf95012b7a4cc49d98d1d22062e24a965061820628dc40b900f150a43f495e86d3181a207459d8bc91026288c8138e23299a4184a2091092c722e243fc88d50fe21fd4559955325c64c8440f8c1f1dc65a44805943313664594a3d94d7238e1784a6d8d7b22d255f472793b326621e8473a935ead232074990881f183e2cec0818a37102e403c54290fd1446388c4099027299a4184a2091090ff22accaa992e3257a58e45c48bc9173e5b04a90947b29ae3c64b4896fb2a264ecc8818ba723c238a45378ff4ad2320747718c0d17924e6c88f87f91566204c8138a371446388ca6696c12a4251ec59d91ed276652dc88b90d91c4e54c4619922527262e9cb4891e0aa27207440f8ee3183e30345e4939b223e1fe45598813204e28dc5118e23299a5b04a90947b1ff62ceca5b9331222e433c86c8b4f1c4e48b4a98952b18662e9c912963121c2544cb48ce2914de3fd26bdca371446564c40b8813204e403c5428e2914de54ca990d2bd102658e42f088170206118c26f87bf0da637e42b493211af65a4424696a2aa83303440e8ee327364d0c5cf8ab3146e288c7118813204e5334a5b911721b2389ca988c33244a4e4c5d3952b245a51ec53791d4adf70aa4a099446ac734af43fc88d50fe21fd4b1c87a10f325beab1cc81d2c72207c7718c1f1676040c51b8817201e2a1487e8a231c46204c81394cd20c2510488487f91566554c9718c0d17923c94aa08b9f264e58e440f881d2a822e7c7928ee3183e205c59d8103146e403c54290fd1446388c4099027299a4184a2091090ff22accaa992e3181a2f249c096c12a4251ec7e0911326624ecc68e950122d238a45378ff4a64f2d3c7fd96c1291e5484889947b264e4cc2731c817201e2a1487e8e23299a4184a2091092aa64b8c731939b223e564ca998e2929b247b49d994b7222e43647139531186648949c98f73174d4d7e9af94a52afe168caa256fb9676040c51b8817201e2a1487e8a231c46204c81394cd20c251048848ab32aa64b8c26f87bf181a20745e48f252df63c14081881328e24f74831910d10215bee40f8c1f1dc651c4a938b4f26e629bc91a8ffb2d82523c91695332a0238a47fe90932736539488f96fb276652dc88b90d91c4e54c4619922527262e9cb448b9ea2e317848b88ddb1cb21ba43b4912123de4fc2782c8171026178426f87bf0da648d46fc83530ad2344c8b88ec70dd247ba832c81f102e46dca09924305524192aa0c8171026137c3f193c32d124af440988d50fe21fd4a19881100de205c40e9639103e1efcaa082d5102e1f8c08184df278617847828d970a52567c8588dc70b06373c9ca881127e202d405b9121249a4cca782c6eb0bc24f743698f551bb6480c72c82bf111a0d7c26192012c8a4b3c0d4907f0cee59ec30d86931b9e0e9c782812f28d150ce40b954b102e1f8c26f86d3224a1bbc1d38f5328663e2c8584f73a9ca544c6fc8f729f17168c7c556399676040c51b8817201e2a1487e8a231c46204c81394cd20c2510488487f91566554c97192bd0f7e30345e496390e1a46644d9916528f63f048048b9f1e4a43fc95e881d27ba53f46c692cea9fb1efc40b96390e1a040c4098f0909be1b4c7a98e5b23ae48d43c083652cf63ee490150ff969e350c7fd922d2736540468e90fea0134af43df88172c72205c3f084df0bc2402437585c50f020e9478194fd1c16391a87fd3b3268a4e4c5d39547212638a45378ff4a333552cb1f52bd8ff2040c95e91991e2626cc537925b17923fec5598a372d56599c90d90ff1716554cac88b4f1676523c40990271446564caf3922d196e23543f887f51566206c606881d2cd65b5a65bcb8b1036303440e881f183e3b8c65b8e57020e3deab6bcbc910362e2c51b96ab2cce486caa995911ff62cec5a78813204e288cac995e7245a54acb7d93b321fe523c7fe939b268a5494409856906a63c243c09027144617845c5881b146e1bac2e293190fbe5b5ca0c8edb209e55fc3178fa3225a4fcc7508edf1dfa2a1c22484df1a6d54965cf8f252a49466695e881b103a5a769ee912b259d3dee17a8e331ef54af63fc87f10fea4af43d087992d3a3fec59d8103146e205c8078a8521fa2acc70f8b4f221e5afc40e8b8b103630345e48f2523322e7cafa939b1b7a466440d8f251566205c8078a8517162f240818a3728c226ccb3396ab2882554cac88d1d2766448cb338c0d1792206c7928b8b1ff62cec51b90fd1566387c5a7910f173e57d49cd881d1dc6549c9a1937314de48b4a958ba72726330488b90d91c4e54c461991352262424c71480fb1fe9448e07d8c1d181a2f245c58ffb1676040c51b8817201e2a1487e8ab31c3e2d3c8878b9f2bea4e6c40d946113665aacb3394412aa6564468e93b3296e448c40e881314464594b60947b245a54ac5d39393244a57647948e272a6230cc8999131212629bca764dbd903e307c7719527223e29bc6de943f2aa6564468e93b3296e445c86c8e272a62) (ReplayFast.packedGroup 6 0x19bc743920723ae0d2c82b84c322ba14ac8588d2b21594a8e40b87e10206204c7848b3b146e403c54290fd1446388c81394cd233651048848ab32aa64b8c26f8f25173e536c5e4881d181a4a8c606881d102e040c59d8a37201e2a1487e8a231c46204c81394cd233651048848ab32aa64b8c7928b9f29b62f240e082f51a1a394c60e8dcb102226cc82c959321a233bc0818813103a070417a8d0d1ca6372c408806f102e1f8426f87bf236e204c40b84df020620740e082f51a1a394c6e588110f7e396c6d19171103a4f7488651719cd645c2677cb8b2bea535c9cd8d1d276652dc6778a6f2a6638a4aec52a3a54653144d98b8b2b264594afa947b2736535c68e93b32ac24e4c5d391e11c5229bca9951b7902e46dc8fb8cec9cb748d440b4dcb902e1f842318f0909be368c9488dcb1d0e396c7fb877f20c5343640e8c0d0206204c7848b3b146e205c8078a8521fa288c7119027299a466ca2091091566554c9718da3173e536c5e4937314de3f0468689b32b2654cc714916926763ff468e939b27663d3c60e8ee328e24d0c8498e6b1e0a489c8988cc1226a445c79495309e9f2f2459d8ab3020628dc5118e231026409ca66919b2882554c9b98fc1150a29bca6d881709be3c2440e8d0d1366564ca99900f1c5245a499d8d1d2766303487e910925c63ff49cd811f023a3c945cf94b719de57643df92351e9e34249c181071cc64d645a74f4f902e118c26f87bf246a1b4c2f0920327fa5a8aa98cc332a623d3aaecc81d181a3c945cf8b3b171647845d39393244a57647948f4f2a6244cc898909327ba4b3a686c11f25e64f7496755b390221bccad95505a45a56f2868cab321a13b362618ecd06b25412688cd111a1a34242c18d02a40f1db490391d706963e72903d2071b093c4e07d8f129fdf207c16a8feea9b7536c07d8ff89ea33d44b1f5543aa863be2a63d177298d57be1a895ee998f1b4c6635317902e340426f87bd0eda113c94885831ea2361478a91cd228e4c5c2d292431d4e1cac15492f09b97205c2c18dcaa1a351ec8689164a9b7536c95e969b2016207465d8d091a1a4e0c081920d20c2303459d8bc9146e03ec511961f1c462acc9c5919b233e387c3f887f5286e307cb2792bd2d361944816564f902226cc789959314de54d4af395531f824b8c7fd964f22d2536488a93312766393caa391372125536e07d8812ac9f587c559964f1c523fd46fc8a86a4af160c92b54378f7e112425f86d308b23c243ef94372c062044037814b0bc21baca6d906f0b8a57343c08d851a5250ac78185630d2a37ccb4f4f1380de472ab4dd69b19764af408184bf1e2615042a285470a92351a789c1031976483483092bd181a207459d8bc9146e2acc46a87f10fea3c4c40889b300de599cb5580fb14de4844511921b2b26554caf392e31f82472c8d68103102201bc07d91cb156628dc4d996ab2cce29bc90d95531676483451195932bce3f0490892e300b2052c40e8c0d089212fc5cf8d111a121b4c5e484592c063fec2f095cd0f02563c2f0969d09be476c91993f11d564482ac7cb892b1e3c649cd8df3169e48b4a958ba722064ecc9a2939325ce4d448a086c8a35b3fec91d569b81f6204a6a3cd471bd937ceb228df2a397052c08b96792c8a492265dccbb01f6204a65dd2bd0da632ec32887bf0bc2472c2d1914129b5596e1a8965aa397472cb4d533b9ff65402a1bcf090ca21b4ca1b933b1e1219443699437235a538cb1f533b89da4cea65dd2bd0bc232ec4529434997732ec59d8103146e4e5c7b78ab31c3e2a1c2f08b9f20c24af43698c0d103a2f2481388d50fe21fd43df96bf271603ec8cd92cd1446554cb6092e3289654847e0969d1712535c78c939b1c4e57347848f27102229bc7fa936f287a46ac9d98ba72c6201640a587810f46045c1858d3d1f9e59149d49202ac634d149c9963117663e04870956d2c81389e6068bc927362e2495e88d50f7e4e5c5438ffb173e418440e8b3b0206207c60f91371dc62d3c88f922d2a562e9c88193b3296e445c86c8e272a6230cc912939317663e04a23956d264a544a65dc0fb10254dbe408805902961b4c2f0936f173e2f2465d9417272a093ca7a95ab2de654e405e91d91f2247b49d990f7183a0964a6882bf2ad23d52b4ecab3020628dcb5f938b23364b34aa98b3b204e1b4c2f080fb14465b04a258fc11ede387c9718a871ff62e7c5e48f252cd6444c9cd923b2b9a3c24b4e8b4f14de48b47fa943d27664d149c98ba72a8e424c1a9957f28a638a476386e91f2548ee40f8c1f226e3b8cade8b4f24594e5e9cb85e1257a48ec4529434a47748ec5c48103204e17847fd8b9f20c24af43698c0d103a2cec5e48a37156623543df96bf09be4dbc9c580fb23365a9c5118e1f2d8254d4aa992e31ab21efc23195cd2a5a4a5490196392d45356640f8c1f226e09647718b4f2b22523c78c8d59103e0c4c7718c1f0bc22e7c5e486f31c1a1e8499893b323da3d8c99186351b693566408814b00b229bc9ec96372bce0d7c31a8351098648b483f95bd28d2045c72b90d504a246a40838d5928e6362a9cbc0fb1025362e6c593969b6b51cc6da4e0da522552c2f086d31cea543470685a32d3558e68eb848d091e50aa91dc103204e3fec83092bd181a207459d8bc9146e59ac3fc87f10fea)))) (q (q (q (ReplayFast.packedGroup 6 0x207c07d91e704d649ac94c836124b2412ca108cd7902e137c78a8d88a097412c8674ec9831a598c7649082a2ef113c40d87bf22ee335a837cf09299241bc6c25331983e4cc2af9c81f00b2052c2e2906f0fbe5a843c087bf2992045c96994151b0a59e46c683892be650ac9678d4b103a43740b18dc9058e41a41718fcf2d46391ca77839b1e0549d640d80fb10261efc8c592750ad2529436b839129ce03ec409881b0dae196ca8192d30c0a53e282cc11f20b15a4e3979692a97f2a1c40b8a371026288c8b29593297d38e640888170616045c6b48e392d5d331e663881a99d73b6c6758626a803204c2249400a6ff4dfc1b38ff1232e4092aa7d54f2a91462e8c58ebb2062206a85dcda91d1d462e75d918b217620728c5cebb1036462c32d915f0da6536c85e91372b863f7c27584ed2bfe3d4c408928329ba052ca2f8097208942f6a6d8ebb10361b4c32d85e1217a51f47a5881f183e2e245cf8ffb169e2cec55996bf020628dc97491051c3e443c4d9966714de486caa995911e325a548af947d06263aec40d918b0cb61b4ca6d85e10d96435485e881102960164a34928323b24d44a2f86f1173e2f246d18f9123da4ecc99885af202643a43b68e551eb2526492a569581f6204a7a5cebb2316536c40d865b0bc25734ae184eb1e955abe408806f2d5e20428c5d18b29b63aec40d947d22be196cb4a8ebb10361efc32d84df22be045c75d881b0da6536c2f08db72a7e1b2c40890d5029601649548f1323b251a46f88d3d1cb236cc9ec518b81f6204ab4ac30b022e1b4c2f08db72a7e1b2c86a96951cae041c71c4db3911a36ca8afd15f1d7642ec40e515fa9b63aec8af881709be206c32d87bf231617843698dfb1ee2303459d8ab3020628dc8078a8521fa387c974943f2aa64b8ca9f89b32b86207c7718c1f298a490c86d947d173e2e245e480fb10264594a3d94d71f823c64a8293311fde4eccb7d91ec9ee3206c3698f7121861c2c69390b2a2bf3aec40d865b102e1b4ca6d810322be207c07d881329a6475caeb90cf054a0a9c2f09283217a1b2c40886190c3e187471e92011d5a3bd46e38fbd258d475e8eb8b3b1566040c51b8817201e2a1487e8e1f01f6204c5118e232716466ca20955325c63aec6d1902728fa457c40f8c1f1036196c5cf86d31712536c5e48b4f2b223fec2f0956b2d823c6436595210de251ec916952b174e57549d98ffb1026205c26f87bf201e2a1459d8103246a396494a92010eda1da4aa091ef176a19d49f852c79cae4b1a8ebc81701f6204c75d8df91035457e40b84df1d76206c3df947d29b6040c8af91d70e1e205c3f0846309be1efc6cb956524a614a48fb8e0b1022371c2c2857501f6041c0828dcf00de41144098e3927e20b9c6d18449097e504c1c493052c061cbc39687511ea6093cb4951d781f6204c72d8da322be1c34231865b0da61784735956b1bb6480c3b496a323de4fc41c491d6a8fb3aec40d94db28f9477e40983510986477caf754d3a98e207275dd4db1d76534aaf7d5ef102551f637585e10da6194436554d3a9a651f407d94029ce339c440893ab0f021784273847f1b46464c89e934f0afe3a1cae58d7d1ae61edc8ec8ee5105656b425c87692c1e1cd46cf54038bc2204c78486db07aa500caab4e718f0217841f183671ce23ac496d937f2b2a17f49fb547da8fa303440e94d32546536c0818a3715663b3c4d996672dea59ac53780fb17923c945cf8ffb1676467c70f8b4f221e5aac90d9553291e444c9cd85e11026288c8138f092b26579c91695011a3a4eccab09393174e54ac5c5865b2b9a3d2ab7acecf2546204402c814b00de51f440e96f5272a4f7490a809720893b3ea6d85e11d9d45ae38087bd1d0e572c3d984ed282a45ac2d29314a8fb03ec7fc54d3a546536c40f831329a651f4408806f02960164952881d04b23d8492d83d52da9496e92d94d2a54b51f4951881100b201bc0a5881f0bc20c4ca6d87bd254a0f5427391090db6157ca0196d52aae3d742238fa6a213178465e92a5a54a534aa3ec5e129b63b3aa69d4d32546207ca3e96bf020628dc97491051ff62d3c60f8f25173e2cec5e488131446409c9c596c12a6a44248878ff9103a303491d8cf90206204c5e48b3b254651f45a78ffb29a6409cb5f938b146e288cb6092e92a6a4414884910f1ff22074606923b0bc232f267cccf9291e444c99893b31a3a40c4aa6523b9566554c537948f2bce48eaa69c0fb254659ac7fc881ca8fb4a8c40f94db28fa20442f08ecea5d34ba4b555331903a303477193309e2b3c54a6991cca54703ec40b8813277e3fe49518c1f103e2cec0818a37102e403c54290fd1446388c4099027299a466ca2091091566554c97184df1e4a536c5e4881d181a3b8c989881d1dc6303459d8a37102e403c54290fd1446388c4099027299a466ca2091091566554c9718f25173e2f24a93947126e629bc5a78d431f823fd4916939b1c524cec88f90931a3a53949d98ba7296e4e4c88b5313a62628dc5118e231026409ca668a6f23a94c4ea3d8fc1262648945c58811298a51dca82cb3b169e3feca825477a486207c9ee824f02fa51dc02a92cea44b207c7718c1f1e4a2f249898b8b0bc254fa88bd117244a4364a9852a3902e137c40994db1e121f84951844f0eda1ef438087b50ce2) (ReplayFast.packedGroup 6 0x552c73995e3296a340aafacf25173e2e2cafa8a6f266247546874d039aba463ab50d275102e57048c552c39ff22072adad18b2b6a2074163908102064b54969927501f6204c96184df0fc659ecb50810301f6204c8c595b5103a0b1c84092d525a64b0cb3d87e309be49d43758259057e340cb2c918b2b8249d2b2cd3c32cb20da4408881d04b20b1c848816b25da4b3cb268ccd025e3c84b1b80b923b95a8640f8cff2d424d1c9b885c508c636147ee909d074a3c0cb5c8d7128f25952b2cd67b2cb2354476e4d038fc6137c375918b06ce0e9c2c196591a0657048e652c3a31656d440e82c72102040c96a810725a649d407d8813102e4b0c8c588172b8249d2961c81f268e4b0c15f9479820e171496181050dd651e489592cf22a208048de933ca58744ac8115347903e17149b896a10cce0d9c996959524fe4d1c961941520823962adac0fb231649d4ada93e51c3609acb3091c4a7cb56d493a93e501f6204c8c588171c3a045c40890451b8e592c9ef88131022592c1b386eb24724c24ae0918aa7bf4f7c83795c1103d471670d88131a021f8c26f86eb0cce20448e2958b06ce0f741f08d910bd216fcb16918f1d6536963ed8da4a613207ca6493089b4b1e146d2564ba31613b483795c1103d56d607d92752b6a041c08288131a02199cb2587091c36462c87292ed1b0556d63de93e5102e56d40a590451fbe4ed440f918b2b8249d2adac8170f7a462c93a95b5276a570440f55b59022462c40b927509d613b4a5a95b5103e570689592ed259d4f9607d8813089e420493a918b27ca570426f8e1b1c0e4e8cb308e1b04d61ef44098d01089e1bac8c588112b160d9c6c887090bd216fc0838efb231e47c29d1c7bd27ca204c9d18dd10cce386c680918b2c961c24ac58fbb24e157063de80fb1026462c93a82390206205cae08ff523f637449d395a31cae041c9678f751c66058484295f32b8249d440b918b0f7a3fd48fd8dd1295157ceaf981fd20e95986976910cab17562c40853a79fea570407d881327ca113c703927510224e9c2f4930924ea1ef48fd8dd1102e52a48c5530990221bac40f96a10e024c243ef85c50f025984837927f0fe2550c84c54a9820a041c97694a8a74f041408393e510261ef440b86eb2b6a4e9c40f8f7b213d3fd640b95c101f6204c93a918b09da41bc40f8ff509da13aca5a87a32202364489592ce9feb2044ad192ed259d570640b87bd231649d489595c1102e44ac8c592cf1b224bb4a0a9371103d57069da881f25da4b3a840c0fb1446204c93a8ab3231617b443981950322420446a87f10fea570440889b31fea3cac8bf91e5242a383caf3cbc9020628dcac990271c46533453795e7169e403c54295331c5254bc8cd95352aa656948b68d1d2766303479296ad199e2e7c6a1939b103a137c99887810fc24d14a9296bd17161efc91a96190f5a15a48198d13209e1b5c74e852d0a5e1b24b1286e91eb64c7c77286331c854796b2692cea2ff3fd426f918b01f606440ca87e322fe48549e192d323c9477640e91dd20da43ca8bfd5c1102249d4b26918b03224b3a795cff509be403c8c596ad1566040c07d8813204e28dc5118e23299a466cae089b32b2654d4aa98ccf032206545a7927517923cac5cf8f2522fe383c90a95f914de2a1460f95e72a6656946a18e292a5e45b468e93b3252e3774a9293b72d7945fe93a918b2b8220440c8964d259d4ede9db8b8a9e573fd48c580fb1026420446a8191032a3cac707964b0e124dda795d18b2b8220440c892752c9a4b3a7fad18b032249d440b912b259d570684087f50fe2462c0c885ed01f6204c93a8ab302060d9c96982bd05764b3c6c695c10b06495c8bd8eb31fea44ac89255c1a316064496792752256205a892d1252b813ace08188132db64b4c2c184df259e363446a844f1a0257dc08f8eb32512451c6c28f2b22fe46847539147261d46862b491a0abef1bcc1b383c92bed57062c184df0de61f8cae091cd23de3ebc76d85b90b7e4a748ed51a1a4861e2c85a91a11b52597a759c3ed1d6542068c5819124ea420440b912b259d42068408ec901f6204c26f90c31d92420408180fb1026462c93a81912db6207c22787bd032a4a6477d9604a187430caac50819d92462c0c880fb24ea2acc9679081007a462c40e816b0322065440982390206137c7fa86670fc6458490e96c320f5420689588169feb040c40996db103e20748c58191032a3bec8958103102628dc5118e23204e53348cd96ad150a50fcaa98ccf10265b6c8078b4f146e288c7119027299a29bc8ea947b2b4a3fd290ed6db1df6207a764d18b032203ec409927510223b249679299243a44ac40b5299a4ea462c0c8910c9d93462c55980fb1022064493a92cf1d924a6401e918b0472137c84086670fc64bd43d75081a256420294cd12b102d3b260c8910ca103040c4d98a852d5a333c26f900f1026409c51b8a231c4653348cd95932a6a554c5a7916528f656947fa8f0921013fd67fd8c0d103a2d3c5e4881f183e3b8cade952f1c5229bc7fa5561981a2f249cd881d1a3a4eccab095252dde2e2cae19331a662207a872cd8d21c94c7698e8d84a2ef20749489176a4bb1f5492e56458f7e205c26f954b089e59140c68d010b063b2494c844f102e160c3df870108c638fc71d93eca533)) (q (ReplayFast.packedGroup 6 0x1fe4ae1811706164eac1ea91931b8e3f3c9d496492596157412f918b058e4b3c0b183911b81572e07d92752b96040c40d88172cd604dc81887f910263c249838e70ab97205c40d95cb2256041c81155cb81f6206c8c5881324ea205c2ae847f0ff240c4b3584e72b961edc3dc82c71fce437440985e12862414c26284c12a2940a68c582c7205249d440b93ab2062139c3fc82592156196cae183d52102205c08b831309ce1fe497591931022371c7f5930b218e0a4415f961b1c8942ae40b918b2b82206a840c0fb102540a693a87f90dd6199c1ea9028a06303ec8185661a4ea462c40992eb2cc22042818d275206249d44099081103a0d4c8555081902649d4840881b2316204c93a92eb103e0964163881100de1fe40a593ab06263e841ea93bf19d25b52840d3bf102d3e8693a881306a642aa7ccd2411f323d1c6e38fa0a4eb462c93a80fb102642049f38ead27764f9c8c5908124ea44ac90553bba77652bc0e082392a3233449678f3b00ea00f46eb81ff2ae552bea579059241552be40e87bd1026205ca5788111e6634529ddc81709be07048c5818d0472040c40f93bb219e598c8f3935d04d6041c0be830719c2207408282c32cc2482c707967f1bfe204401e8e9101be59142c18e0919ea3c5499582b29d5b462c93a93e721023ab413a933e9d5b3ab4935927527ce42a488688109d5b4f9c8c59275210244ac905c107020a482c967526b81f6204c8c5927527ce52bc840818d103e598c16a91e726ba09ac40e926b25a64b3c3de8ead09be34043f1912b278615a4af5870923e13ab693a93e72102205c8c5881f26ba44ac96753e7a316420407d881324ea4f9c7848ead2bf22074b3193dd294a33fc6c28d8d259d3ab68409275102e3ab440e912b27ba4b3a756c0fb1ff14f9e8c59081103e598c40e80fb1ff14206840806f1022040c03a80fb102649d48c593e72db6207c97692cea7cf4204037881106ce4f9c07d881323163ab43c092f311aa54da756d275102e462cae0881ea10303ec40990811d5a207cada94c91cbe4ddc7d59275103e040c07d88132db6204482c84630fc2137c0e08781231608e40b582c704be0bd49fe8107020a4434b3d93c528ca3a9ca1c8fdd213a34e4a558ce70f2a52746c492e11c7a4fb472d90b11b8e41dc81b5377a6ee207272fd2752b6a07040818ead103e1e0484080fb1026462c40b912b2cd60c2c08b881d0f7a1c0472f92f71c3a052c02c92d3020e44346d4905f27523dd48aa92c925963a9c8fc879d21293eae40f810301f6204cb6d88110fc2137c3c092752cd6387440e92d31f56426cb3d91da9cbf205cb35918b102620441b386f31cbd56d67568c1d103e56d407d8a23102649d45598103146e4b0c80784df2db657e44d995932d5a462c08180fb10263ab440f92c32db657e440e9275102239ac23184df0f0242040a58f0d04c206fc8a893fd1d4e3b9c2f08ceb0c0618c431986011fd250042b49014ad5b2a148b2947b2d5a23543f881032db626cc8c595f9103a0b1c4088e6b0bc2579ab56cf25173e5ab40818813204e28dc5118e23299a466ca9a9553199e2d3cad29293150a2f24ae18ffb1b614b0e07d92c32d5a2acc0818a3701f6288c7118813204e5334b639553199e2a1c40b8ead103e3074ada9081169e49d4a5f918b24ea03ec40988171d5a207c3c090810e025584408814b2b2a09840df91511d4e45ac3f887f50bc233ac30186310c6649b28b5c81f0e02204c22788170f023c243b68da30bc245ac675943b069618c431986f124d9565640b927522564b3aa5fcc0d297e462c3c08f0906ce5654979927f11aa54daa5fc8111366052cac994bf14de5694a998f0d04c2519c0df91511d4e462c163816b0f022d3c5e48ffb0bc2484c675862f0c6e4c94a538e291e4654bcade4f0da2564b3a936d26d0ac63c32ab0c81f1026462c3c08f0906ce5654979927f11aa54de3799536a5e73c249794eada31649d49768ead2ac23ab4b5092750b06462c97692cf19a257daab0d10d10213ab6b5084df201e56d493a8f25173e2d3c0818a3701f6288c7118813204e53348cd8ab32d5a2f2475689b32b2654d4aa98ccf2ac2207460595f9183e4e6c93a95c123154e6e542916528f65694949939b169e388ca66919b2b2654d4aa995a514de54cc7148ff31a3a4ecc6ee5561a3165ab4559810301f6204c8138a371446388ca66919b1d5a26ccac995352aa6333c40896a109be403cada927525da3c945cf8b4f17920b1cab092752b82462aab0ca8522ca51ecad292932ac23c945cf96ad0206409c51b8e23299a466cac995352aa6333c5a795a52526137c8078bc92bf2307c53795331c523fcc68e93b3252e3772ab0ca6f2a6638a47f98d1d2ac24ecc46a87f10fea4cc4af38f09259e3634a5a4ddd9bba54949db96ee9d5b3ab4b5080fb24ea20743de8813089e462c97692cf1b1a3452756d6a1020603ec40996db0b061bcc1b384df201e56d48408a371446388c81394cd233649d4559918b2d5a2f241638259057e3fc4756845d287e462cae09274a87f2a14a1f9553199e57d408183670b06204c8c582c704b20afc7f88ead08ba4bb496793fd1b1a52d498b9462abeb57d4aa595e3296a1fc43fa9251231e4ff46b0923f285212dc8bd946323b6406c8e6839d071e352475f55e38de6) (ReplayFast.packedGroup 6 0x467c8838ccf2c76403c03e82331e4a59f489592cf150a564c1228e952c9a015415c82bb025e29bc1a991d528f648b4a808ffd2802015493a8245103e0964b1d807d020636547fc918720ce3a3ca845401a8024bfc6068d8d0bc2368c7fd858306ce495c8bd94630f0a44945cf94811c62380c5d3952b17161b4c0f381e31f9a480a97fd0672a124bfc7475593903e49d46f5967d259e36348958a851e4a3eb42f088131b462acc0818a371446409c8cd9553169e2ceca478ffb25a63b8c12c8c1f1c4653348cf9107199e58ec80788111362160c1b386f324ae564c8b2917b28f648b4a808ffd2a8e204c85183670bc234043b69147262e45e474391df2c55551e6068f9f2ae21e148928b9f1c062e9caa390931c5229bca994fcd9b263f32a00c8130eda477ca0091e29d1f3a3c7bc8dfd1d3a00a466e8e049f3f20441b3858309be14ac7cf9239073a473484587dd24b93eb693a918d020a040c969963b09be08d40c982c71f5a57848a692d5259e43544088d8d0b060d9ca7094b5299e1884a31927f0d621afc35c8d571f3e48e46ae968b2112456473992d6a337388ca66919b14de486a6f5cff9103957de03e95f6ac7703ecb1d88131bd6512440b927529920674960881b2bd24ffa960d27504664b048d254c9820637ac4098f09289258ec1ea84e708fe205c08b92752992587c9a78d8523a259ac27388130aba20743de8701213d474640d87bf0cb60e248e890871a624f540e9830b1ada503a9eac7810b8a4f54345835f1d3535b63c083670de635b47cc4deb81f637ac40b9449103e0c2493a81d32a164baca074deb9bd658eaa24d63b09ce512440d95bf01f6205ca2e881f062658ec93a807d2ce6052c122805928d64bac97f881700b2052c08381352a3e401ab39d67310254baeb1d92eb10255176a2480fb2a17205cb1d881b0caa1efca85961f1cb2204c93a807d28ba4bac409545d902251741228059017a1b4c8ec9367098653cab39d2eb1021512640b963b24ea45f4a2488109bd749d440b917d10224bac40955a9ab52041c6f5563ba4ea205cb1d967326fa01f407d8813020e463494292fd0482573c40d8237045e1efc32d93ff227e5354408945d2d5e052c7f080590172025418193db248e4bbc81182d1057d4a1608192d324ea205cb39807d01f6204c9be928510365734aaf8781265a3d42aafc81128ba026474a513f820e36341c492cf204644fa942c5e102061e0493a807d22fa4a1440890d5265a557c7a8cf512ae158eeb1d88171d12052c8e79275049201f47be819d01f6204c96981071c6a206ca6987bf263a045c12f95fb1e26393492f91a92cf2331c6798f6905a2576a98ed63b26fa205c93a807d01f6204c96991cf033a3a247be81071c6a206c98e932f282e199c3df94d302961f7c78493d321b6365ca7b95da9b2f0674409881723be331c6cb92491b0e59e490a8deb2b0958ee8e792751d123df40838deb2b514f4e40d881327a658ecb1e86bf0d7a59e4a8892491b0a46e46634e89a4ea473c07d881326fa3c2440892911d124bf440d531d90263c249488e8910364bf493a4e899d124c728e7d37d102e49d403e91cf1022052c98c836924414df640b927500fa03ec409937d25fa44dca6982352b9d38d671a8fb6ab9f0674ae7537d903e205c93a937d2ce64b64a58881724ea03ec40f903d103a204432d92d3225653ea96cc059048a3df40838e9525b204549ed809b25514df681e881d26fa178440b927500fa03ec4098da329621b4c32d87bf25a6041c0828f4702963ed440b917d24e93ed6a858fb5044e08a40d09149242a014c86692a92cf247646e89051012649246e991b10d324dec9b392411b4a37927a3c10325a652c481e881d102e49d407d937d10223d1c40b9275103e44ac40e4f47ace63d1a6f2cde52cb53ed640986eb103e09642f086d31f6a4d9c2b492489e8f36942f083671ba61bac40f82591026368c369865b0f7e3ed49b384bf089249242b18fe522de421ca4384fb0b4645e422a8f4720e659dc15494010bf24dfa81ed37d0bc252c407d88130da60d4c81e512ba2565b429bed275046a064c9be8e95a31a45329bed4b1103e205c40885e10da61bcc93a81930cb64df436992750cb616bc74a8fad259e5a2c9ed4e9581f6204c74a95c122ed4df640e82c71f5a4b54967937d27b617ecb4554b1a4ea206c40f8817225652c4b3e92cea96303ec7fc881ca4eb49d43fc94b1232203ec40954b181f652c4818927509ce1fe4ae18cbd10264bac6699275102e57a465e4cd3903a334c0828e38a963205c65e92752062139c3fc881b296232f4af49274a963207466987bd0e0252c480e96af25d603ec40956af902e2044b578d691e7a4be265eccbd206249d427387f9210220743de8701265203ec8189081103a49d4775881321be529474350df902e040c93a881325d620440a59081103a113c2ae847f0f7a139c3fc90df20621c049d587811b9a045cb308fcf20be4ea496492cb22954ca640d865b265235fc1ea8dfb0fa21b3c36a8f89103a1574227913d20b619e42834cbda4ea178465e5081a102572c32d92750ff240c427383d51bf61b5436788172b860c2c08b9029026e040c9d5878108fe15748c9913d1b8e15fcb248fcf27523d14965918b03b239f28c5c10320621e0493a847f09ce))) (q (q (ReplayFast.packedGroup 5 0x335cab6920524fa1af4a62556990361efc26f852b2ad234d493e90b0a98f207492b927525fa01f407d95cf102608d4a634e35a4ae49d40ce82d5020a599412c92d3020e576c8ef8e3526ce1b4c40d525781f6040c409963b24ae5b6c40892751bd653fc12285e125a6453440d86d3103658ec081846310265a8cb6d88110f0249d403e84df0fc254b49018fb9239637a470583692c2d495e92b881b0f7e58ec26f88131bc20e449b14de19bd6495c40d810502064b4c40f826b102658ec93a8de129a6428c91a8fc3057645246c68e0d1bb537866f5881b0cb61efc409963b24ea040c0c994ff1bc2204486a85832a9656cc73a87a10f3642e4b4690831fe24ebca708d84a17342e440983670b0645ecaa587bf103a340422791470e1252d41f09289275e4a7436696771b121b3c68f90551b42398273ad54b06ce160c73a94b528c63fc4b3b90831fa643ac40e8d890b4e4a72ad9c81106ce56cc35891fca4af040c96992751bd658ec409914d1022495c93a8deb229a2044379810325a6204c1b3963b0b0645ec40f8105020e0c1c26f826b1b464534408858325da4b3c66895f69b47368c94895711f3e40ec08b8f832b6d55c62f08da30de60d9c2c1917b103e3964ab89473204a49443c290b51b5237b426092411abe358c6b292010da2577a948c8112522160c8ff86f306ce137c3c6879b2076543472c968d204a355cb23514d8466074c8a681a1221937ae409963b1bd615e426f91a69bd7204c6f581032c7639acb6d88110f02118c3f084df24ea4b4cb518ee72c9a206c3df94c51cba1fc435786bd2a5a3a5490194130ea21d5cb494e95846a064c74a552daa5a206ab26c1032c76118c3c092d32d460414b6d881124ea08ccb2692750466040cb1d84630f024b4c7738e6b2db620443f084df00fa14ac7098e9522fa17b495c90b11b4634acb0b8fc706d21edc25c84c52cd959367098e950bda4524b26812f2a2e0da47dc94a29bd7207c6f58fad020a040c969963b102649d4813881b214648d46c982bb229236347068df91bb5364e081963b25a6207c6f58fad204e204c40d923504b237e47e14ddb80aa091436985e1231a4b4c6ed92031cb222346c984c306be41fc05e94691e7204bc67d91eb2175383640d86d30bc2160c1b392570de638349018e5909863b6c6f68d5d08ba45e27e1c6d30bc23f0a91ac81b0f7e58ec26f9234a147206c369865b0f7e1784408858306ce552c92b86f321463834ad792031cb2130c76d8ded1aba3ae2813c81f1bd63eb42f08ab3020628dc5118813204e466caa98b4f1676523c7fd9275231a041408392d31dc6096460f8e23299a) (ReplayFast.packedGroup 4 0x118c9698107020a44fc7a991df21b6495c93a92fd1036341ca7f919d1026534c71a9366a3bf477c0ce8e592ca2553a8efd1df2cee543c6c48d1b1d9a46ec900550f90361efc2d4950f1ae2521a8efd1df2a0d436eb1d91390fc2137c92b927525fa206c3df819d0cb61eb486d8d071026040c9698e952a5a3f0a6b8cd711de1341e40988112aca204c6838810a7df1cc439693ef2a195596b1d913924ae49d497e84df0fc2559468883a129a9341eb1d81032272341c92b927525fa206c32d9198a6cf206c3df81032272204c784963b08c649d492b819d0da64d9c8ef87730ed259dc7738ecd1a323b4c2c28fe522dd44e693a9257033a58ec03e881f05aa44e4294824102fa137c736963b24ea495c26f881f02fa44e416a819d0b06531cb32913704b241944094e6da98e599489b82591cda589c40995cf2826419411b82a91b8e3fbcb7492432b764bba89cd27524ae067440f82d5020a58ec97e824102fa206c26f865b0f7e44e4ad486d3298e599489b82591c6a4b4c8c695db23be55a46c4956d240a4a0493e86bd060e531289cd27524ae067440f913903a6479c1358307020e433ca63827904f6453c8a15139a4ae49d497e881b0f7e067432d963b09be20442c1881f02fa090416a94c72cca44dc89c825925a64634aed86d323be)) (q (ReplayFast.packedGroup 2 0x58ec89c90db267220742249413097e495c93a92fd1036067426f87e10cb61efcb0c92d32aca59dc82b834b227e4fbaab2c81321b65594b1d91390fc2137c683925724ea040c9b28fb91b8e0da4ae891c31c15436e081963b24ae49d497e881b1a0e436ca7f86d3033a196c40991392a5a4674a698f090f7e) (ReplayFast.packedGroup 0 0x2054b1d8eef223158eeb1d881909ce58ec40c87f92c662062b1dc0fb1026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000000080002000000004000800008000000010080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000000080002000000004000800008000000010080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000000080002000000004000800008000000010080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 87, 107, 122, 157, 175, 205, 207, 219, 234, 243] 0x804000800a000000080002000000004000800008000000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
