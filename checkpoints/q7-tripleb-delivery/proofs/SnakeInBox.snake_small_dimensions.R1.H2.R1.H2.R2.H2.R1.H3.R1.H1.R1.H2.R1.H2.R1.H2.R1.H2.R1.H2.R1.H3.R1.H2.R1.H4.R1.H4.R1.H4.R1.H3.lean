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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc7d8830e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xba1540e815)) (.fork (leaf 0x1be2844f81f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfbdf03de)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe25bd24e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239454869)) (.fork (leaf 0x19a2744688b) (leaf 0x140850))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4528a3) (leaf 0x153876))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x106e0640a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeddd4254)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb7d68236)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11de34270)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14622c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x122814)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x101dfc260)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe75c7250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1368bc)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdcdb224a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15787e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10c611266)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2744d895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf4de2258)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x125643484)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c638a7)) (.fork (leaf 0x10617b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcbd9031e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf63ea)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe45c1380)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233c668cb)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x113e2043e)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e2444788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd9dac248)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2d452825) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x109e0c264)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x5b036)) (.fork (leaf 0x17627c4d81b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf0dda256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x121e3c272)) (leaf 0x1be36c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e23a473869)) (.fork (leaf 0x15226444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x123816)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x20230440841)) (.fork (leaf 0x14227448821) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x103e003fe)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xea5cd252)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13625449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722c454889) (leaf 0x2b9))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10e615428)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1322240c809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf8dea25a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc4581300)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x128649276)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc9d8c240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfcdf23e2)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba354668c5)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13583a)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd7da8248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x154878))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1328b4)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x87)) (.fork (leaf 0x1b627c4d893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb9d6c236)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11fe38270)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d239c728c9)) (.fork (leaf 0x18628c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd1d9c244)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844e899) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x102dfe3fa)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x129822)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12681c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622a453889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10d613424)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12d8aa)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc2d7e23c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x126e46274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f89d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xffdf83ee)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5250)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6b8d3)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x114e22442)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15e27c4788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb024a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15687c))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x10ae0e264)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x73066)) (.fork (leaf 0x1422744d895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12c828)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11d88a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13a844)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c54869)) (.fork (leaf 0x13623445883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd4da2342)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c62ac51883) (leaf 0x152874))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x105e04262)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762744d893) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12a8a4)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xb5d64234)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11be3026e)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2744a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xe0dba24c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762bc568ab) (leaf 0x63e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x110619268)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfadee25c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc658523e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12a64d276)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 21 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x120810)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744a815) (leaf 0x144858))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe2dbe37a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x111e1c268)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10760740c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x85)) (.fork (leaf 0x1b62744d81b) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee5d5254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb8d6a236)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x11ee36270)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14624c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c22844f891) (leaf 0x150870))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1025fd3f8)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1181f7)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe7dc8250)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb0d5a2b2)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11762726c)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14224446889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdd5b324a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10ce12422)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2744d81d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf5de4258)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x11e80c)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x126645274)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021fc3785f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x121892)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xf616c1d81b)) (.fork (leaf 0x14227c4e899) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xff5f73ec)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14585a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1288a0)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c678cb)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x114621440)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x141852))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12589a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x10a60d264)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf1ddc256)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x122e3e272)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f23a473869)) (.fork (leaf 0x1922a444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd45a1246)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844e821) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1318b2)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xeb5cf252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb4d62234)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a2644a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c578a7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1348b8)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12e82c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11f80e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x12964b276)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcad8e240)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfe5f525e)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be35c678c7)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11361f26a)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd8daa248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x10960b264)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5602c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12b8a6)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1398c2)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x15224444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd259d338)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822844e891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b22844c889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe95cb252)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x118e2a26c)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722a452889) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10de14426)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf7de825a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xc357f2fc)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b846)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043c841) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xced96242)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x130830)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x117197) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc6d8d3)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x115623444)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b124a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1722dc4c897)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x133836)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x610a212422843084)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf3de0258)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbfd782ee)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x124e42274)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2444688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd55a3344)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x106605262)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762744d88b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xed5d3254)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb6d66234)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x138840)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x12781e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1722dc5a8b3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfb5ef3dc)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc758723e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13c848)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 10 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61cc3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc8589310)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x13a2540e815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfc5f125c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe2dbe24e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x17e2ec5b8b3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd65a5348)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x107607262)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x5)) (.fork (leaf 0x1762744d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeddd43a6)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb8569236)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11e635270)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 21 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x18622c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x122894)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844f891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1722644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3cc738e3)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x116e2626c)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x14224447889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdcdb2362)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16e2bc53827) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ce12266)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13a26c4681d) (leaf 0x14b866))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf55e3258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xc157b2f4)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x125e44274)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x121812)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xff5f725e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x128820)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c668cb)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11462126a)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3345686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12581a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x109e0c416)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf15db256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x12263d272)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19226444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x123896)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xea1942a845)) (.fork (leaf 0x1822844e821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x131832)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeadce252)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11a62d26e)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb836e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d22e454889) (leaf 0x2bb))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x134838)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf95eb25a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc4d82302)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x128e4a276)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xca58d240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12f82e)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe3dc024e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394668c5)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1358ba)) (leaf 0x1be35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd85a9248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x108e0a264)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x4f01e)) (.fork (leaf 0x17627c4d88b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12b826)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xba56d236)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x139842)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d239c728a9)) (.fork (leaf 0x13224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd1d9c336)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1422744c821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea19431825) (leaf 0x1035ff260)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1298a2)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a228448889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdedb624c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1622a452889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10de14266)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf75e725a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc357f23c)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x126e4648a)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 33 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043e841) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xce595242)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1005f93f0)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x10d197) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11562326a)) (leaf 0x1f23644c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de39c678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb035e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10ae0e41a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2844e89b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12c8a8)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbf57723a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13a8c4)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e23a472869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105e04406)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x10ea1b)) (.fork (leaf 0x1b62744d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xecdd2254)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb6565234)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11c63126e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe0dba372)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17e2ec578ab)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x110619430)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xda1341680d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfb5ef25c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc6d8623e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x12a64d498)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 34 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c718c7)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x120890)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e2644b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe35bf24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f63cc5d8b3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x111e1c436)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x124898)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x132834)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x7)) (.fork (leaf 0x17627c4d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee5d53a8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb956b236)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11f637270)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18624c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd159b244)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e899) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1722644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe7dc838e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11762744c)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a224446889) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdd5b3364)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15229c52889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10d613266)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2844e895) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12d82a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x11e88c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x126645488)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 33 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021fc3783f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcd593242)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xffdf825e)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe5dc4250)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x114e2226a)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdb5af24a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d418)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x72064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf25dd256)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x12363f272)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d239c64869)) (.fork (leaf 0x11e23445883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd4da2246)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee19c2b847)) (.fork (leaf 0x1c629451883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x105603262)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x13e2744d81b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12a824)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0xb5563234)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe05b9370)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x10fe18268)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12e8ac)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11f88e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x129e4c276)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3a473867)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xcb58f240)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfedf625e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c124e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de39c678c7)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x113e2026a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3946686d)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd95ab248)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2b452825) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10960b414)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x5a034)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf05d9256)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x12163b272)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19224444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd2d9e33a)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844e891) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x103e00260)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1478de))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22a452889) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x10e615266)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x12222408809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf85e925a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc3d802fe)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13b8c6)) (leaf 0x1da394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x12622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa611421803) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f899) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1308b0)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c728e3)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13683c)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdc5b1360)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1338b6)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744d895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf45e1258)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc05792f0)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x125643274)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239464869)) (.fork (leaf 0x15a2744688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xed5d33a4)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11b806)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1388c0)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x145e84506))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12789e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17a2ec5a8b3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x110e1a432)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2844f897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfbdf025c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc758730c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13c8c8)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 17 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b745ea4f2b9dba2f4a794cedd17a13c9e76e8bce9d5f3abc5724f259d5e2b8a791ceaf15c13c867578ade9e3f3abc56e4eab9d562b5a78eceab15a93c6e7558ad29e333aac5684f179d562b3a758ceb115693c567588ab29e273ac45584f119d622aba787ceb115593c367678aa49e173ae45274f099d722932783ceb914953c1675c8a489e073b1c5204f019d8a28aa77fcec514513afe75f8a189dfb3afc50b4ec19d82282a75acec114113b264fd8ec91d6a27b277dcec913d13be646286d89def1e9c4ca87aa9deb220c24186249de7236444c86e710313bc6465808f1ddf0c2c06e4eed8ee21f243d24eeb8baa255c2e94ee9899e22cc33a4ee785623a1a772c5d90a8e16ba771c5230a4a2392770c0e111953b7e5f686e917dd3b765e58e9517993b6e55b854f15713b6632386490c961934746875b0eba23926cfc8cb01ba367c0714ed7854e0b8c11a82da9dab28845118ed3890a233a768c49501262342758caa91d262aaa755cacb159a3ab62b1856511a204e446c4ebb956e247455c4eb795ce2ba4759c15f0afa2332757cad91d362b6a75ec4c30176234a766ca951526245c5344e2b94fa033c53f4ecf9d9e2a3c53e8a7f1d863b3c7638eb9151e38ac51f8a4f14c23b3c75c8ec5151e38ac5488a7514ee29a452e8a4d1d9a28ea761ca5312262952715ca7f14fa28c44848a329d9f3b3c7158eb914a23b1c5218ec3145e3afc50f8ebd1d5e3acc75b8ebb1d5a3aac6bb8d75135d3aae75589bc9d5b3ab44e54ebb9d76275275bceb713c53ace75989f29d5f3abc5014ebd9d7a2842715ceb91d8e3b1475f8ec114ca299c5298a55149e28fc5208a31146628ac50c8a0b1c563ad475889eb13da279c4ed8e2d13b138ae4fd89f513ee03547154ecf9d723b1c7628a7914f629a47658a61149e2904766ca291442240c5114ecb94d2294c4878a549d933b244eb8e8f13b13b2675889da9c57140c4654eb9948a3a645234ec79d8a3b0c5164ec59d8a3b1c75c8eb51d6227f44ff89f713d627b44f389db1c562762763cec114193b1675f8a1a9d873b0c7608ebd141d3b0e75f8a1c9d83281474b8a069d7f284c7488a149d7b3abc75c8a009d5f3acc75789f09d673adc75989e09d6f3aec75b89d29d773aec75e8d751ae626b275eceab13753aee75689c89d733abc75a89ee9d5f3acc75789de9d673adc75989d09d6f3adc75c8d731ae226aa75cceab13713ade75689c69d6b3abc75889dc9d5f3acc75789ce9d673acc75a8d711ade26a275aceab136d3ace75689c49d633abc4e68eb11d6635b46b589a49d673aac4d94eb19d5a2702757ceaf1d6235bc6b689a69d633aac4da4eaf93863ab646389be9d57230c4d84ea98012252c0054ea7801225240054ea58012251c0054ea3801225140054ea1801225040054e9f801224c40054e9d800a23d40034e9b800a23cc0034e99800a23c40034e97800a23bc0034e95800223b40014e93800223ac0014e91800223a40014e8f8002239c0014e8d919223144704e8b918e230c46f4e89918a232446e4e879186231c46d4e85801623040044e839152002a740c8a7001539fe3ed800a9cfb1f640054e7b8dee001a73cc6f5000d39de37980069ceb1bc40034e738dde001a738c6ed000d39be37580069cdb1b040014e6b8d7e000a734c6bd0005399e35d80029ccb1ae40014e638d6e000a730c6b30015397e2b980069cbb15c40034e5b8ade001a72cc56d000d395e2b580069cab15a40034e538ace001a728c5390005393e29b80029c9b12bc0034e4b895a001a724c4ab000d391e25480069c8b129c0034e43894a001a720c4a3000d38fe25080069c7b127c0034e3b88e2000a71cc46d000d38de23580069c6b11a40034e3388ce001a718c465000d38be23180069c5b10e40014e2b886e000a714c007086a0012713c00708660012712c00708620012711c007085e0012710c007085a001270fc0070856001270ec0030852000270dc003084e000270cc003084a000270bc0030846000270ac00308420002709c003083e0002708c009083a002a707c0090836002a706c0090832002a705c4170011382620a80089c0f104c0044e0587ee0022701c3f5001138061f980089bff0fc40044dfd879e00226fdc3cd001137e61e580089bef094c0024df584a200126f9c24f000937c612680049bdf092c0024ded849200126f5c247000937a611180009bcf08840004de5843e00026f1c14d000937860a580049bbf05240024ddd828e00126edc145000937660a180049baf05040024dd5827e00126e9c13d0009374609d80049b9f045c0004dcd822a00026e5c1130001372608880009b8f043c0004dc5821a00026e1c09d0009370604d80049b7f02640024dbd812e00126ddc095000936e603a80009b6f01cc0004db580e200026d9c06f000136c603680009b5f01a40024dad80ce00126d5c065000936a603180049b4f01840024da580be00126d1c05d0009368602d80049b3f01640024d9d80ae00126cdc02d0001366601580009b2f00a40004d95804e00026c9c025000136460028023000d363e0028021000d3636002801f000d362e002801d000d3626002801b000d361e0028019000d361600080170005360e0008015000536060008013000535fe0008011000535f6000800f000535ee000800d0005) (ReplayFast.packedGroup 6 0x13047e4504b91a21aac7c087bb0fa222d437e8fc70e4e1ebc81c874b1e8a399c7448fbd0aee156c77585db1c7a1a447e08fbf12ba1902824c5790b5538f67248fb71c7a38fc2775047919a408480288d0a08b2c8c59c50438a32146c7fe504184860a3a81fc0e5119540f63c088d49cef1b9c42d8f989cdb3a24733ce671cda1c927cecf9d1cee13ba81dc8d10d4e123c3068fcca07312ec3bb87aca06f23342ec85770a7a16b27dfc8931f7d40d623a8f8a9c93392472284ee9f871eec7e150338722238a802c8cb205e039c10e88d30cfe18248025031903a263c410502f91960844073502d8a8614ea815cd251d46349a804c7bb201140a6465820d01cd409e37e87aca04b32141748c86a04733d467b883710723a32810c8cb042e039a80fc0e71195407674686cf0f01406e35386ab1dc13eae7d588d0a033232c48280e09f5723642b08faa9da3024476888caa02f318c639501599723a8465d50139a8a400a808c6d311ad403e465821101c1403632188d0a01723643728e691ff5402625a86fd0f5a3ed64ce8fb4a00f3d1c46c500591a61304459866e9f87130445986fd0f513fb67f68ed101b21f5c7e14ea59d4a353a801cea51a993fa67f488d4a003209c41288e49fff15dc2ae8f5c9ffb225444888e49ff7207c46c4ff98a1e254c2884ff584663fd27fbc8d91fe62064419889511c93fd636b88d69caf23342d58e570b513fce46c881b1346207a7cece471f393fc627084e70a1d3e767ce8e8c9ca7394c4664fc39fa23f0c4694fc58fae117c7e24fcd9f9a23427f7cb6316f23e327f6c90711953e767ce8e790e453fae2fd853a9f97227c7e54fe9858e24cc1644f8d9d4a2e6c5cb8bad17562eec5dc8bc9178e3b747968be917ca2fe45fb8c09180e305c5c98c1518522ea46128b8f187a2edc61c8ba518a22f146268bb51e5631945e18be318e63ca45fa8c8117be30146488bf3182632746018c211956304461a8cb7183a31246618c3118c2333c6228c6f19be317463e8cf118da32346808c7b193634346458ca91a32326465a8d23194e33046968cb3199a32fc66d8ccb19da335c67e8ce91a1233e468b8d071a4234546958d1f1a6e34a469f8d331f193e767238f9c9fcf23342ec853d0b613f962ed85df11c93f8e67a837519ed3f8669c83df1a753f7e3a289570e85392e7a28fad1c9a392c74f85db0d693f7639289910e453a966a48ea51a953f6e38087750d8a1b0a7ecc5cd0b16172a7ebc56110313f563538fcc9f8b3f144654e539ca639542d34fd38f763ed27e8c409081a1eec37e8fb49f87232c22f8fc29f9f3d1c4364fcd91363f2e2b086389f9319b44c386729f8f1d3442387269f8b14244b0850a9f87232c35084b30a113f064688fb70c723a047dfc89711c93ef6306860b1d113e366a38d3d1f193eee68888531a253ee625d84f09f0b23343938f850e621ccc2c685970b9d3e06204840b11a619fc7bfc5791efd3dde2028f9711a53e86204840d1ef31bf47c34f7b8ab63a227cac0350f76234401988cd1b4a00dc6c98d950dfa3ed407086ab04223e547c187271ef616342cb8eea9f2b3edc7478fab006a1bf401887bb0066233401b8e971b2e36642778e491f2a211c4288f93078a3de42c78fa09ef31eec2778fb71cc2392437e88d11d1e3de47bb872b0f8a1f347c088e50d8a19547464f958e4e3e547d14fb791a2190c4c2863a9f6b12d47d9c7cf0f513ec67248e591d193ebe2e589790b993dd67ba85ca9f5b1d2c3a688e49f57234446c889b10b618e4306860b1e8e3a2437288189f531ba446c4fa78d0e233a7d2c8cd1f4615042a38e891d1a1c0436287249f4723342d489790b4d3e862cc8eea9cef392c7a28e8d1cee1c8a7cfc34112660d0a7cece771d193e6e5b981d716e93e6639e89910e753e5e33f8f669f2b39647a24f93909a214c7b288d69cbb23342d387271cba3d127c8c6d310fe1ff27a0cf4111a93e3e2a18e890df61b243924f8d9a9e35146aa8d4d1abe354c6b38d5d1aca3cba7c2c555119a1c94393874b0e9a3d147c286850d2239a426d88e51126195c741c8771d0612c27c5c7770c1a12ec2394f8986ca24dc1b34f878ee21f243d74f85919a16a42da85a69f07164c2ce8eea9f03234427884ef09763a2430586430c72398474088e49ef73dec7bb4f7f8c1219c27bec8d10c12226c31c4f7b8e623de27bbc8d11d1e35f43d487af09761dd4744860b0aee3dda7bcc8d11d1e35f47ba85cb0e661ea43d784bb0eea3a243058f778c72219c29d4f758aee25e42e687330f521ebc25d8f738eea3a227b8cea507f13dbe469821103f53db60fd88d29ed71bec7b4c6c70e493d9e3dd84c109e13d9618983a09ec7096c12b8e869ec3235c19e83451bba0dc47454f3d84c23cf27afc8cd089217742d84f5d9d26180c2a0853a9eb7220c4374f598aba172a7abc2e705c63a2a7aac8ab10fa214445e4f539d5222b442c8895117d3d4643d88911e913d3e32c8f449e9b1a0434488e49e971cfc4c787429e9321d44ce88709e8f1fa43f58e889e8b1d3c3a48e8c9e8711243a787289e7f1e3c79f4f419e661df479fc7911d193cf612e8e869e7715743f5853a9e7303ac0768e8a9e6f0ad41598e869e6b23440e7892303953cce46a87791cee1df2798c291052e3a2a797cd691af13b7676e8bd69e5b)) (q (ReplayFast.packedGroup 6 0x394e09a81c49cc3235c1d5831906793f061b883731d153dd605480ab1d0d392e19483271d0d400e4668f5705c20b946ef8177074a0ebc4714fbb8eb21d7c7464f8d91aa1b4c3da876710fe38f2724c8cb0a1a38fc2844e3d8ef223527bdc7fd11ad40e6296852f11c93a0e4158827104a20a474685270a5223927d0ccf5105a33da7c1c7950f323a327f6c1211f3d410613583a09f57235c1b9812106813e0646c823b06e20da449083629cdb234409781db038d3dfe3e287cd11c9381e11d82ef05a93666459877709aa1e926d4cb7303c22dd2781c5330a6a2392780c5ed0bd623926c9cdd31d153dce3bb8f72a0931c047445047806623348238fd12091365e3ba8d969b2b35041f68d429ccf399c6cbc7010f4d4126469867f2091411e8238cad1b4e2c740198af51b2e2b9c6d28a931e1a3ac46ca8a531b2627d47648ec11d7e3c047818f0b14c200c45348a751daa289c51e8f0914ba29c45468aa11e2a2b247558eaf15e62c1c01b89e71df627e475a8efd144a28e47838a5914da2a2454e8f13158e3c747928af116062c6c59788cd006a36a46208d8b17fa3a5c6c38d9918163a3c4658a7f01c240fc5418e07120a3b4454c8d6111a22d745198f11203628d45618f051e36295c7918a6b15de2a0457f8a9716323c3c5958abf168a3c647908aed15f62c545938b4116b62dbc7bf900f040e07bc0f181eb16162ef45c58b9f16662c3c59e8b2316ae2ce45b58b53170e2d9c5c18e6d108e21447c08405081a1bf47d587bb1f26410442f8f9d1fda1a147c185930b3a15542ad85cf1d121dd47d08ef70f5e137c26d87c50f9a1ccc7df88e50e56195c7348e829fdb1bf43dd8f9d1d1e3eac7c38fed119a213446b8313198a31dc7f18c9510a2211c4688d7f20721f147bd87cd0f8a233442688d71fc2347461687bb19461bf46a88d2f19a63414428884717622e6c5d68bbb17923b745cb8bab17722f1c7968beb16ba234460c87751c7a315c2b0855519ca3e847248b7516fa2e4c5d48bb7178a3cac5f38bfb1812305c6148c3d18a2318c7c6902b202a328c6ad8fbb183239a47358bdb0e562fbc5f18bf717ea301c6028c15182630946108c39186a31346248c5f18b631d46388c8118fa324c64e8cab196e330c6678cdf19e234046868d191a4634b469a8d3f1a8e3a946aa8d5f1ace3cbc6b28d5d1aa6400c6a28d3d1a6234ac6908d171a1233f46768cdb199a330465a8ca9193632346428c870f36392a7c6cf8d1cc61cbc3954f8da0564054466884d11ae3f8468e8c2d1aa2334c68288511ab63eec5f786c30d961b1c5ec88d518d22d1c5a68b6316f240947c64e3d91a238f47db8f751f413dee7bd88d11f7a3edc7e085db1cc23bac27985771ca540e63dd87af2072412c7b94e6d9b2a364c6d290470066233481f88cb01c22414468901b1efe403c7688035006e361c7478d7b1f02101420687bb0dfa1c9c7368f950f9a1cc43998fd90aaa156c7a290351d121dd477b84df1f093e567368033119a232c6ca8d931b4a411c81f80e1120a234480d8f81006a1bf43dd8f7f081a3b4401b8e8f0f5e40e43d48e6709be3a242ad8f949f3b12ec3bb87a69ca712ec7444fe19a7234ec7f0888511a93dd632a865111c93e867a28e8d0d8a1caa736ce8f1b2636646d48035208e232c6ca8da5207e03844828ed111a2406c0188033119a3dfc820840d16ba369c58e8af51b2e2b9c5498a5313ea3b247608ebf1e023c0c7858a6114d229d476a8a27147a3c2452e8a71151a2a8478a803713ce3bec4fc8eb51dfa289451c8f0714b229b45448a9d1e262b1c78e8f2515e22c0c53f8a8315323c445618f1b1e462bbc57f8b19165628cc51a8f0514ae29ac5408a971e1e2afc78c8f2115da2bec58a8b27168207ac5998b3d16ae2dac8078b0b161e2c8c59c8b5316ce2e0c7868eb115923aac7578af3160e2c6c5978b4516b62dbc5c381e3173e07bc5c58207177a381c6b08cad1882362c5fe8e97181639b481590151f4623344688f810f76328c7bf83fd1ab210346a88c9517622d747dd8c191d1e35ec6168fa10dfa3eac7ee8c770e4e1cbc398873317de34747ba85611ca633947ce8c871fda156c7a290351c923e3c7448b7511ae334c7b586cb1cd22df47f188d518d22f646638fe1168e2d346828fee9cdb00c401988cd1b2a364c6d29047207e232c070890511a2406c76880351b5200dc74b8d991d1e3e0482087bb0dfa1ebc81c904b1cd93fb66a083eb1a8541067d583c120813dfe469867f116e3dfa823d0471fa2411c01988cd11a619fc82450478066233401a90471fda00c46d280371d2e364c6ca8e8f1196039c8028fc920520854204840d061e1eec46888cd06161bf43d790390eea3a242ad8f8320953f266ca8d931b4a00cc4668fed1196039c469867f0af21a942608fc8a09723442ad88cd0aee3f9c71e8f451d1a1cac7378fdea09b23641e083a0a00b408480288d0a08f00cc823904d119a1f5c33f904b11a5413682387d700662334824904b88124022824c8d30af212cc3508fc8a06f195c47250479d1e00dc01a8033119a411c2ec90372092102420687bb0fa21bf43d790391cd94126469867f2091411e01a8033119a3a3c6ca8d93006e36940188fed208e232c073904b006623346ca8d931b4a3fb446580e72052086c469867f0af2) (ReplayFast.packedGroup 6 0x5940988118a3073a5438286e50d85426644088d7110e220c84c8344a0df3a5483751819d260c5c08f8118a0db23342ee906c9e1b2204786502d9d2640b2741ce91011a01da7f6c8d706e63fb281cc825104e40e4741517f9d2201ec15580769fb73a547ed4ff19fe2232a7e2cfc511953e2e7488f8a9dcb3b94466517d91021f944374f3b9d263cea8bdc2d9126e0b6a8bcc8cb1b563684073517785ba241c16b51758f4e25a43d75019a03240fa7cfcf9f11ad3ffe3f58ffea2e73a6404f517186be23628b7c64111a145b631e88d0a2d7187c46751698c3a233a8b3c623119d459631f88d0a2c718ec4684e9f9d3e1ad28b0c5b11199457e16188d4a2bb3a54361515b9d4621828acc7ff11ad455e40d88d8a2ab208c46c5153903a23628a8ce9d0df1453e40c88d8a29b208446c514b8cde234a8a4c66b11a5451e3bf88d4a28b1dec46a4f538f9a3d4a8a1ce950449450676888c9092d44fe76888c9093144f63be88d4a2773a5c2375139867a235a89bce93023144d616088d4a2670b1446a513185962352750cea1062144be16488d4a25b3a6c2ba512b9d2201da894ce8f005d449e74e8254a24b0d1446b51238676235a890c34111ad447e19f88d6a23b0d8446c511b86d2236288cc36711b1445e1b288d8a22b3a8c1e8511382f22332888c1731199443e74b806aa21b05d4466510b82ee2332884ce930a75441e0e488d0a20b072c4685103838e2342880c1cd11a143fe40088d6a1fb16b446650fb8b5e233287cc5a9119943de40188d6a1eb3a9c45e50f38ce2234a878c61b119d43be3fd88d6a1db037c46550eb81ba232a874ce9108e5439e28488caa1cb144446550e38ce6234a870c50d1195437e33688d29d8719a4469509586ee0df447150bd808e113c4664f139e2642f454e8ecd15262a5454f851d119629fc5418a6d212a294c75e8a549d7f294c2698a54a17b42f475f8a7f14fa3b0c75f8a7d217a437c84a8a6f14ae3c1483d8ed51dfa3ad48488efb13ca23e44f34ec394d229b47619094a1bf294c0538a54a1bb234c335897b0cdd436e46784831106153c30d50d982e2233286bc7b709823bda86ac26504d23a1a7f7c8d907d2236409b8feea1a702dc0598e86a1a319f424184f4a19f1e944c987aaa19b232c10b805101b9432e58e85e1163d3e467c888d6a1931f3c37e8742a18f0c6c74350c581c6232a861ce8f0dfe117421d50c192760e82848d09113f13afe75f8a869fc33f8469f50bf9fc234f285ecebf15113b5676a8a24a0f741ec51a50bb91a2023c10b9084a173233c325861ea16f1b4c3c050b598820a6462150b396e6193c5ba50b18f76365c3d387031d1142be226872aa15b1c2413387a6a157179c0d08e8d21533a7474550a797623b2c5d750a597022e0c5b98b7516ce24bc5af50a398821d4462150a18c72234284fc6a10cd1427642e83c511b1426e1218368a13308c446a509791a20fa404390849d933dcc77b506b9e8a41ac7464f0d91ae220c44388d504620cf2715c3e921093b2e35288d3041e085446886ad11953ae60d781ad1d0d3b1e1b188d89fdf0f247f74ec59d1e10ea767c8cf0c4625c430f4f09919e22042a2861a9e1723442ac86490c793f567ea88d09d631da43b28e889d57232c770890701cd3abe17282e111c53aee3d489970f49424e8498ebb1d5e3aac78a8ac91d623c2c7848ecf1d8a3b1c75c8aa515262a9c5298ecb1c56295454a84d9144538ae5148a411c5629545298a95152628c451980cd09fa232a715ca4f147629345318a751c562a2a784cf0914ba3c347668a709e173c347668f0b14ea2a347678aa69d77421c579509396122c1c8498af51d762bda849cf15158a3c747928ec1a10e2bc278acf151d823afc54690931e1629da760caa31d7e2a1c53e8a7f15422a5448c8a929d7f424c5398a711d9642567838a58a1273c1c7848a5e9e0f3c1c84990951d7e3b048488ec8a12b3b545135093a0f628da848c9f508c227da847cbbd1d3e2efa846cbfd1d3a2ffa845cc0b0e123032844d089119632bc1878caca11332b43eb8cae9dff3bfc46b8d13109e344277fcd11075a344a7f0cfe11a763e1469c4fe19fc2235a75bcd591d4e356a754cd611d52358a785cf0914c63c2c83d8ec7147d3c267848eb71daa3bfa75bd07b1475421e573908715ce3adc469858315d1421e466816315d13b7e5f78edf11b209145f65085838a2342841cf731d121c143d25081919e22042a6861aa0ff23442b0869b0c8141f67de8f7310d941ee5188ed1146541e65498a950a6214ac7464f7d91a2158434d8f7ca0ef1eec43687a70e063ef283ace991d1541ce3dd844b0e021c92838c8810bee21d2837c23d04ca0892836c4450b6141ae367872ca0d3192c3248f44a0cf233c2a688cf11021a2c310506588fe1892831c621119d41862a68620a0bf33d41c58cf6a0bb3ab476886350389416e46788830c3938e667a837b19ed39562e78e551c723a3282cd0530cb63eb282bc619119d41560d188e29cab172c72a85cea0a719743308f44a0a30a8c14f8e8aa09f021c7454fc9990a321c812879711a93b9e1578ee6a00b073c4684ded85a637b416c4fef84860d7a7b5c8cd02ba0ec40b94f8f8b562332759ceb30b06234a7c2c88d119d3f6628b8e8c9f2b21fc3ee8876a0973ce474580410195))) (q (q (ReplayFast.packedGroup 6 0x2344324923aa4ff1534466527d840223341029061119d49ee8848e889cb7396c83152799196084487552778c9a239293acc7d191937e66fc88e2a4e73d1474686df0e8949c63259168a4df1b44394526d86da238a935c64b1d19496e92d88d8a4d3083446552678aee15ec744526596a22d9a931c72713121ca2930c45f1ced497e3259164a4bb151c878525b86da0ef488c5259888e1c9c9228e3712b213da92bc47921d1495621e8ec4a03b23442aa864922dd38ce3928e330e593d0646a8f411e7e120480e5253888e145c27b52519e7e3a343679146a49f2354369888b1c794936225884d0e49492e3e0844b09061a1c27852498cfe48d285dc8d107d204dc85d4f85911e3e1446a52478e261c6487b52459c6e38cc2795243a1e23914831521991ae482490c52418cf648fe9118674a20f441c48f9104a47b3a249148ec4a47715648b75239848a1e3416952378cf648d62bc8674a4070f6c9015233919a444448d9112a463235411782e3226148be84e83c10e7547ae7a2865523d548b624585150a2548ae2208ec4a453161c2c28e88a44f056474352259da2023c8735031a062236272ac73b0e7e39c472a52238b0215fc744522188863b1290fc317062a3a1a90ec133226d479646a847d1116235436991e4a4373a347a286e10e89486646b90f721fe1b442a58e8ca42f152c8b452158fbe1f8474452138d924572908c8d5090245ac726913ca41f40344bb9164a41b3e141ed8872a4170f9c1f6886ca30b06948c25209905220ac7465207a31a0c4c18f88d7240b2204437510191a244044859004a4073e1443750c78632431a900c229228547fe1209142a3fb048488551fb8456450a8fcc18b031e3d5a8fbc131226d47d60c5818f1d1547ce38e871f1ef53e167c283df11ad47c601d8169225147be26390e8a3db1f943f38e88a3d73eb43288f44a3d31f94371915ca3cf3234647902518f6319c63651e591aa1ed471e51e391a615e433d90f29eab23641b783e122353a9e3dc8ea70d123d528f0c3a904b20e828efc8d907d204d48b851dd99aa33aa8edccd519cd3b566648ca51da947666448c96a3af31ac63c51d5988a31628e9cc1d1861423660e8c36a11f423c84651d196f22e3a8c9cb791729466e8c88b629e532d345b14f27969a2da2787cf0f1671421e8438b149e472bec58a5199a10e2c3a76fcafb161d429e84590a7188d422e8458edf1865422e84591991e463c9c5f0508ba116307a8ccd1991e52466c5d35199a32e46645c85197a32a465c5bd5195a32246545b25191a322464c5a751919e1e464459d4f0f9e2e3c3c5924f17a10e3c5c58850879e3e421c57e4f639afa35ec74780531ec600ba8e7ce91015201ec0d38076a157178c0cc90aa9fd716143f08e930aba15147f550359d22122481a4fe18d123a9c3df8851111222f275bc6b109393bfe45d86da9e0f0fbc0d94f1d9e3a3c1a83dcf1d150641ec77f8a9a9e3f3c7478f8eb7150940ae8158fe0a34340ac8d0519da33a46828e6ccf31a05472e6788d02a39333cc68051c799e234028e2cccf19c1470e6678cdea383327475a51bf9906324a8decc81192546ee6418c90a373320464851b798c631d28dacc3d18a146ce61f8c50a36330fc62951af9e2230a276ecb9b1db946b65ce8edca3572dc45c251a996de2e128d3cb71170d3c565a18b58a127424c5984f13a1262cba783ca831e3d3c7678e8f0714b53c7652b8a6e9e5f35447974f259aa235528d2d1a516313b068d28b16a12746948498b1a9e433c8457f51a5a34a3b047928f1d1e263c5456351a59e422c128d1cf2116013cbe6a98f2e9d4b351c7524fe19a6e3f828d0cd351fc142fe69990bea33f34c485f502b9a1e40aa8cecd0d205542466859090a11334248484efb9a0e3bea75accab1d693bf66548efca02b329c80a90891965405680a8cbea14f30bc76fd08b18353c465f48f109e332f9478c4f1b97c63c6a846cbdf1e45422e793908b211a2f7476f8bf0a11b4234600508ba116303a76ecbad1db93cb65d58f2c9e572ea4795508f974a3ca2793d19b1e4e423c5d190a71765423e8478bc0a3372e348cccb77232f2d848cacb4b23272cdc8c8cb211e1f2c3478bd08715f13c7e54c907aa10f3bfc8438f1f1e2e2aec54b8f0ea10f421c5754eff95023ade52b8a6a9e0b279c7824ea993ca3c12797cf2f1d523adc6af4ea99d52359a797cf2f1dfe3adc6ae4eff9d523592815d02b1a463bfc68c502ba05634b2848d0911a423bfc68b5091a05634aa77dcefb1a3e3bfc68a4efba05634a275aceb5211232da75ad01519853bf677e908919693bf680a8cc09dab3b548448cb09dab405465e4f119e223b5476f8bf89dab42346044f11a116305a78ccf191e223b7c5fb4f11a11a301a78cd08b18293c6e78d8f191dbe2fd278cd08d18093c6e8458c129e473c8c78d8edf17e53c6e8468c029e47422c6084edd9dba3c8c8538bba9e47423c5e44f2d9e5a3c8c8538bb89e47423c5e34f2b9e563c8c8538bb69e47423c5e24f299e523c8c8538bb49e47423c5e14f219e423c8c7898ac11e353c868438aeea0f741ec7908f191e222af283dd08715d93c16782907b1daa3bf475a8efb2121463e2a888cea31b0c9446c831d0fc6235a8c5cd1b213a34728c4c7e70a8a180c88451878fae0c3c46551859d26) (ReplayFast.packedGroup 6 0x48729d3cfa922ed4e9616c893505ad364e8858da71b254e8e3828efaa74308dc745513391aa44c44809132a56b08bc745515391aa454c11892b511ad454e46a82ff226143de87b88d6a2ab23648aa897522a54e7e04788caa73323341d89398a73b4bec74b8e8aa1ef45644b790f6a7373a5c1778e8aa733011486c5397910643c27beced1011e3df29cace971d194e4e44088789cef1f2473b53918fca4e22770c04f1dc14e3e4058804a71b13049c5c7bb0f4d4e263809212a70f066c0cf8eae9b3b36747554ef390b63bca716c8d71d1247b471653859d9645ba9bed37d119d3e5e2258f96a7071f7444c8878a703220446b537f919a463c886537d8bfe42029bdc12902b244da6ddcee11b7643aa8c7c123231e235a9bcc4d71ee54dde9b98d9f1bda3a2a73cd0a3189138ce3968e331cf23a327d3cfa72101424e84981ab11a14dd644d886ca6e7232c075808521894dc620488d2a6df2c7458f819903423a2a9b6c30b26d7023c1694fd98a2a3f629b4c23111ad4d9e86c8dd922214d9637e87bb0f514d8e07780f111c54d860949136a4030a9c1209200a6bf1a8491b517f811a45fa9aec40d080a21ba8cbc03d2347056c86c4fcf91363f3a8afc4cb0b02116c910513591aa44d449f915e9df71f3c26787a49dab3a6c74652e191aa220c97051c191a6130445990dca61b4c348e0528ba5164c3476a518ba3163bea80ad30d20293aa675491a2a11f4a248474f1ba5123c6a782cea91e0a465c5ca4f19a5123c628d7d289235d3b067548ec09e433aa479050879e0a3aa484351a59d524692845cea925123c14845519b9d523c148cd51959d523c148ca50a79e0a3aa494490a718b146667828ea923314d6e7828ea9232e2e3a787cea91e0a3c3a78bcea91e0a3c5a78fcea91e0a3c7a78ecea91e0a3c728c8cea91e0a46445b44f159e263c528ced18b233940ae8c5902aa343462c8d05091a3164242844d18b2111471694591c4a3874a2c8e14efda61a3bf275ad30d193e3ad29acd28b19954d5e9458ccca6ab12e425e8e889feb1b547fa88d4a6a704d489b535189921ddc3d24da7a1b2369c885509fa13e234a9a0c8d51d124d043638e3ca69f05ac0b68e86a69b24941d0534ba14a2d1c5a853498cc6197c7464ecf8c963b3a9a3c8d91d1a48243708ffaa68b4c9475088e2a6872334100815d21b13ea61228fa8a5331b9494c5145a28a262489e53418eda1dbc74452178f6e485a99fc45f10b61cea99ec2eb05e2238a99dc609113a21b299cc8d1113615848b75337952a1474549507b91aa31a4812907aa66b23441f4813722054cce204840d0f554cc667e8cff1f423394674532f8d0e43e2996ccf525f633da995cf051d523c5c8659044a6531edc25f87a6a64f234c100815d1ed94c96149829511c54c8e3e487b0a6431c0c98fc7b50f4d4c761d8815507414c6e2fb85ff11a206ac1058f6ca63342d461a93179832308298ad18b19de4afc8e691a121124c4e752919f20264c2a8b1d16312fa4282988c6fb0dfe3a22849c5f9119d4c26416838511b14c3e33d88ce9e273aa4789930f16163b6c9849092a61f3b048494edba5562bd2945ccc5231a331a754cab71d522adc55c928b1db6233a945c12311993aa646b918f15713c16782844d1d514a26944928b11a94c3665187c319414c2e6ab8f2ea6133c848d25251a4a22352983c4c9091e43a2982c4cd08b24882981d0cb15ed4c0646c824325ff0f048b852fd8096411c89452fb908220fc74652f985fa0c0447151fd831647f2918cfe924623a2a97bc4cd08b23b1297ac23b05c645da979c6c50dba4572739ce73229938b63648f7a9c7738ec7168e88a5e302bc05687a6a5df13242668e88a5db014c975c03922514ba67698483225d4b9e44e83eb05b9494e28b844724a64b964ac84f2a4bf2344245925ea5c7146428d88e4a5c3235436a9217890638f296fd2df12b2233c3249216a5bf233c324854b20c54b6e42792daa5bb2334426854d1f454b6e1d688d69ceb1c9c73a8724a5b31134225912902b6233272cd0f11cb245aa92ec8cf0d0e497296bc23f22854b5601e9128a27717642ab85cc9e033c0489d52d39f823e22739ce73229d4b46290851f11c94b3e10888caa4df3d149378e8ca5073d1494152cd9e8a3a34368872ca597234444d923aa593427439f52c79e8e21c2772c8cd0bb2151c772895122c14b169369118a5870e8c47152c18bb23a3295fccfd19fe3f8c6718ce8a57b236409683731f114aee93692b987ba3dc283dcc6d18f6322a766c8cf22d225b48b54f1d9e3a3b3483d52b78672446295ac881119d49fe100927f119d4ace6108c34a5632c742f48b1ea55f23340a892a69deb1a1c77a52ad99ea210467b4fe991aa01f41738fe8a5572c740c98b1ea553321417a8c86a54f233474591f5254b00fc91952a399ae33a2950c8cb011e43aa94fc8cf11aa3934240905aa53b2c742f38b1ea5372d245a84e45a07e37b479c4f83990a3e0c6434e4d9c9a391489e4e47a07a391c71e52998d8e457294bc207042649b294ac8d907c20dbc7635293834a069c7435291810645ca947c73f131a1d02946cb1d0bc62c7a945cbd91fea2f6a944cbd90daa2f6a936c36f24d94a1e5b9865f16e94a1629e9108a4ef191c93b52839d1a41ac36789510e554a0622f88caa477)) (q (ReplayFast.packedGroup 6 0x531e58e85ef163d4a1e94388cea98b31043a98c42a9872dfc5a38f28a73b4c249ce54c18e0e117439d54bf8d4e158432254bd99f233ec7d08cd323b543ee67a8cf710724e528b0d16112a243ea8c7d18f119d49467118e2724a152ce79d94b3221152ee467847d0c0a43c29afc8b30bfe4d7a9ced3af27393756468820d220a375484254b991b24bfc1e094b79bae446a6eecddd22493b0e46986091d8552d61069084a5ff4bfc46c54b391b23ab497f54b19c2a38642bb85430ab65252a57cdbf22094ece46c8137276552b63e49026a957020ca1454a98c0618147444fbb98823eec62154a78a8e19242ec912ca94b157c88454a3a8ee21b2a50cf8507b621d2a4fc5270a5a408a8d2cba128ce2e7a8e2d1c5234a527458951a5a34a2caaa4ecb1d163e24a4585549b98ae3154156876b11a94e5667a939519ed5266467888121e1525e25e922aa92b47b493d5493919e17fc4418483231e19f487850ef91ae153436990ef133e3deaa48ce351d19523e7c283d310e93b0e469869b0b123b0aa46c70324a94bb60b092eca917235c8ac898b21fd522630088cea90f131c2658e88a90b06440c688e2a90711ec8745481919e220c2fb8ecca8ff232c1848d9ea88b233c44186870c0651129e5c5a10b4a43c2955caf71e4623345938b2925562c2c76f4eb19d624f2aa3ec6c71d624572a3dc8d1113617dc91d926b22dd4f1674a8e1b1d724a4c9e288d0a8f351a47b987a4a8ef0ab43b388d4a49b1b2492651a78ece469aa3ac7710f961e92a39d1870f963d5c8bd51a790fe4d5a8d5d1ab234e2dcc5ba8b6b16be24bc5ae547191ae22047bd4f11855a0a948674f1b919e22049214e4389e6390c2784d859afe3614773823d060e0b4a9abc86f130a21da75aceb526ad470e75a91c29e573cac78d4ec19d822caa8e2d1a516594d5e9ab91c4a5134d5c66e4f199e324a247888c2aa8df3c64613546d9e323092a35cebd096e232aa34cebd09a6232aa33c68f119d4a4675e84d1119550ee710943a9b1f363c94853e7a1aa3a1c86393e6a42348444675461860e461c18594611195511e3e09446a86b50d446751539f0a454a9bdc11b26f54c162bd9304a3fb47f446652ed81464bb294cc6fb253149fe100820524fe43e296fd2df119d48e61f59238a3d31dcc8f4546590fe1f7443751f184c247c29e9c315048247eaa1fc265287d4bae02892eaa40309741909200a7231dd49c853d188864f4271cccf519ee38e49e95395872a4e52837c319054e08ac837521d864648728a2d14511a9518e2fd85410afe442277ccff51df13c8e7548f22a8c31edc25a87aaa8bf1034439545d9196020c8624f359e6a2342800d00120721a0c27a545b9d9608348b1d16311a140167568561200a08344685459913221daa2bc8cb207e2444876541591960844a0a5455910621caa29c89d10e5514619083231d0d513e2ff886ea89b1a6ca25d2290ce9511e2419446a893111c39554478da6222c3c154458a8243c2a21c4c124931a6c3049248a883233c2418687210150fe19092d69dfb326c77e543ba876235aa1ec8d707660db4892543ba412152c8ac54398a8a442279ac20d1e6950de029903ea86b14fc3249166a0af233c82b90f0a05f232c028902ea86702c405a8e86a863232c86288fd207d4c3698691c2a5d7028c0a992eaa85f3e8446c542d9e2e3c3c82292ab161550ae3db87aaa853232c86288ff203d40566459359a6b2326480a5427907633daa12c7b52159508e07c851d1195403e4658055201d441e88388d0a84313d44a684f6a58317749605331952a2a4c07c933711954c2e46b8cd119ae33bc8e6919d1d4a4c2c809919f26624222a0fcfe320462362a0ec28918594a2e620893d188547668ec928aa82f0ec4a0b541b91a6437c8a48ecb13064412a0cd38d20931c0c82454178b120e82a0ac05521d9504e3e7845f0e7d504620388b911a5439e46587cf21cd444e466911311f6442aa07c8d31d86258c879540da2ca25cc8b64f859f0a233aa05c8cb041a4312a04c15702b63a1a82bc97d20ad501e936810702163f026f9cdf31d1550164688b5d2166500e5b38b7ca65f2334225932ea80323641e19117126e4ec29ffd0d504ea36cc8bd53fd9b7647d29fdc7cf11954e2e262938aa7f33bb44b28f86a7ef1ebc4b287a4a42f220c90b53f59b523e6c47152919e724a4288cd1711bde44629f9c8d70a923dea9f8c8cf0c923b327e5cfcb11a14fbe0b68d7b04c200ec9ee53ed81de03c484a8f38a5870e9c96150a5970642945ae8b66a7d7365c74453e98ee21f2c8674ff99ff2232a9f3c23d054e47ea9f2c687279d4f8e44c8f94a7c302d4894531f8ece4c7a8ffc32123fd4f7e1148272a7bb3a1c7ba9128a7b711749ecc57b27af10fc76253d5a30e1f3c6cf53d38702238a9e8c57b21854f3e3dd844b09e54f363b393cb8f6e1e9a729c8d107d2394a9e4c0b127794f1e5c581f917114f162fb8fcea06733d467b905f20654f0e5b9934916e94f06466820122214efe0cd819f11c5463e8c7854f11994ef6045912aa77702840518e86a72b0dd41c988d91d1620dc9ca51539106454a9dcd35719b54ede1219176a76b0f1c8f053b391b20f0c8b853b191b20f0c88c53af870620b446c53ad89ae135474453ab91aa08bc89953a9a1d62434876521d82ca) (q (ReplayFast.packedGroup 6 0x471c9dc8ced262733f48449312ab7b52a47ad55bb8206238a866c08f219956e611e9142ab6f3b447fc55b587260e5474552639e8a498a9d4c4470e4d391e369887f1c8d4bee67a92fb19ed38262ec854921f941660429430a3e3014405191f0a3ab45ac8b4946723a9414e82990589c17232c0478e0b1d5638249b14f6380763d8a705c8cb2032382c9d44deb811e4ea2705ce0b26c555be46591870f92431479c956f1bd60b5286fcf3928515236228948ca13f1a8484f897f21bd56ce7bf87aea937474ca4d55b18be617d474451458f224512ab2cb732aca2dd2908d2111d1956be7568faea96b52d446855ad8ab64422878d12522423e1487855aba6c63aaaad4c54d20ad569e3e787ac9c6338c427a55a58f6e13c2848d0912625493e241924eab47559474555a1a5523a2c64282ef190d4e6e6428c8725524e6c7c14f9587da0f9c7ca559f8bc6179c746506b96e62df2931d263088e41aaacec883119d566e346868311c939367998e4d1d195086a1084f7089a4362ac7d58f1d19563630186052681411e823958cab3320c441a88e4a3ab463c885530b897e1104278542d80a64f82aa2c8371d1948ae22e922aa97b23646718ce92979467e8cf9012aac7558caa24ebfaac63afca164d959b2a4c2a98acd9526294caeab18ebf2655526ea4d91d49e0b3afcab18f04a36f526c8db5017a936405a843cebf210d466e75f95632335465675f95632329466675f9198a6b73afcab1935a9e1f3afcab18f0e9e2f3afc78b4f1d9d7e3c72822d56320894646ab18ebf23213c56ab18f149e27558c7898b4316b53a966ca8ea4a02736548095597a936316aacad563167d564eab18b3cab23526c62f524f8f82493aac7c6e1243625543a04f4f8abe453a82cd0591e9e3eb2ac6c0492251562e2598fd909f53ec67998fb0a4d719249355589807a3d8aac3c08321d944de08f9136a1e3463c8785585841203d4a2e50a7824e44da6fcd1211bf244e47009120a117558ca4d8ebf2116475494590a6a62736548d09312a5f74ebc74c92faab073ab498055818552528aabfcf5711a955f644088cea7670fa49d9557b8a8a51c28c9d193234955de46680452aed513e440944eaaf3461c3e582d4aaef233408f83b521b155d6a738767225d55ce43989a1294555c612082d6aadf37046d68df2aadb123caad4e559c923952ab5c6d3207951563b39454a5174a2c6164d959b2a55ac46c8d411142350a6cacd9511a155ae6a083eb1a8542965b690a4aad348a43508674aacf0f6c7c29203134621ca72dc4f5129e13e272fce5f1cb5559632781df11a13ec68788fb122d547de08f91f6aac72ccc8498b34aac323445af8b6b2695557e07f90ec9b5736ac745555da77233b2aadc7050e0e3a22aacd2e30d0a4f3aaa9c2ff2aa5489e0b09226aaaf474484751cf811a0aac8e75555897e1eec38187a8aaa701041395551897e1c1c9ed554fa3ae4762aa6c85b0dc21c1caa5c45d0e8155263708740aa8f0b6c48582dc9cf739c473d9154aa8b3afc86588cd26de4cc4a1655438812234aaa0cb7303b62dd2a9fc201263554f60ef8b4716ea2d44a01553b841a02949934ebd8242443278fcf1f1d7f294c52a8ebf1d7a232aa44cb5316ce530a849d0932912234aa9cc7cf0e8d52d604794b4a66f51b461c4f1f9e3e3c7499b8a7e9d6f463c9cc514188821c0c3dd872aa07b23543da903ca60b1c0c9824e819c8218b4740914111463adc45255379fea08c490b553581fa0a84750553391960fa404782d511963ea411d82431e7254cc3a051a3919a00e48d14ed585de1e5476a553388c240fa7c5ced1011e3e2c468553188ba549aa97c8d71d1608bc7b0536b87d24daaa93c4bf24554ad695a8f572a4e3a2aa96c24307d24db2a95c2e7010a45eaa94c8d30cfa4372a93cfc1224d549646985ff21b9548e8c79166aa43023ca8a551fa8d21eec9c587b101724feaa8ed1a516fa2e4a6d0c8cd008644446d58da121d9546e1538e869b9b37348425519a6b2335aa8ad51505a5545e7f6950ea83b023c616941d26da545649f82d4aa2736fc74554fda9fa21b2a88d07b26b1543e7ab92f505b20214745550d9b5a515a90bd21711a9542e08f9138aa1311840298740aa0f178c2e64e3d91aa120c71e4f2b826a46028d2d1a51e55423e8d2908e9e5b469479651ada34a46b276ed1a51db9422e8d2908aa14f4694853550591960c241529503811e45eca80cd9f1ead53fe1218fde9c7b23544418e3ca9fb260443b54fb91aa3a2c7ab822d225d53e625a87bb0f6153de849935ca9eb394c0d288d0a43f235c743811f243d3b5676a8e8aa43f235c90f8fc11f3d4b261e092c8a9e7232c05280f3218953c61538235228553be16c82d7230e3ea43a24dd19ba637448855445919e120ca224e558f9e3952a76c8d10d4e15842459162a9d7232c047940aa9d3156c8c454e7855a1dac46a54e58626538e1d583a0a9c304dc1b554df87ca0fac43a54dda5b60eac73a844b1199536e7b98e9327cd53663d494d7933a1eb2804c7cf201153563e0844b09e1534e15282ad1ded3d6e3b38f5aa4f3232c02a9278a9a323340229342a99f12cc33e8674a5372e0485290b32535533646580551d55532e9548f831d2e3f02984c609115e225c43953afa75e4c2474554c988b2525a9a4d349119d) (ReplayFast.packedGroup 6 0x4a6c25a8a7f2bf252247968b8b2b8a51bc78991ab235a30b461c91b1192a34146978c7721463134ac895bf2bde30d4aea8c22accf236444d959d28be17dc467561fa3da469ab2fc8d12cbe17dc467565f91a6103420483c10dfa2bdc7908b0b1626597c76f9593214630b45c58d05072e50446978c772c3e234c20488d1081a1ed4a0891a70dfa599c77b561f91ae334c7f1959d26ba517c4d18ce511a22d7457b8f21238a2d5c5b5929b1e2646acaff91ad236a32544678b4716a25014ae2946f18723134ac895bf2bde30d46108c1929a2463cb0f5667a65212ec8f656658c12226cace8872abab2d74aea88d0a5034a0487353fb814a4fea7e2c2a5057a0b748bb8fc505ad598e8f69356acc3022c8bd4f2f8f8238f2806c48b20193a967528f2ea1c7234c33e84c121c5597e78e8a7f2cbb1edcad352a5919e19242f9853f22d14e267a29388ab432334ad095e325495866b0c8a94a4c31f549305617a326585c782549788ba525aac7cf452b1d451624091449cab232c35087cf1ca955367a2954d1d19596ea378c38a713115c3a052739e8a49cc22b928ea4f748a493d5215a42a4e247445659952a3c0c54953fba8d24feaad3c4b52b4d595e7688fcca7f74fec3d65655986a555c61156539e4e58aa81fc8cb014240fab28d3671d15593e2f8926b0c4939ce2b08e72ac9b234c2ff867d238141ae2ab9156a1c7234c2f8869b21c555b6465956d21cd5836b06906aac975014ae256499e3a3b7ab23cc392c8b3134aca51db811244aa8c5c5f1299d5316af79597298a474c9e19556abab233c5a390b32ba9576666c8ce919fe42248158ea51e5e57648c58cf919f63f8c66891daac873064a6151b79bee08dc16a5411880a234c201941121ad589eb139176a07f022c81f55bf9fba56fa78ccc7f19194fbe04794309afb2c740ce8b1ea987423485195eeaa7b3a6c79c503d8f6a40f48a3c95b228d58365af88d12c1a54f4a6155f3abe62c729ceccf5273a33daacfcb1d2b3e2c7aa3ec7011c3a51f2758ce131d6152c670e860b296135fe6bf8d7d27dd46b68d68f189dbb3b7478c51afa35a46ba792cedd235d3a967528f24ab2356448db4fddab2231c2acad59118dd3b067609594a38b4714aca4f2d97323cb2ac9cb292b2547561f588d911420fb4468556f8f9e55baac6c9812b193b3676691d4aa3f1bf4a8f54efa74a53ba9e2ce1727895886b1088d4a13f427c4694e099c122332723ce4711a94ece9d988d8aa631c0ca9852519c524942a64c587299140461d892db075640447ee54dd875253729afc4cf26bd50ee712943aac830b9c1f482a5060e021c12182de9b1f36346c7508fa12606c28a5d14b11a557c63b495f09ec7028c7b1524fa49e2352a93c7032a4d53c611394f09f133e2446c515f8dfe457a9bdc32326f54f4e15393d2ab13056cac4510f807e03b40c7804d221d58ceb19908ea4ab114492a5599ab3233da9add35b211d58fe1c7838d1d15577eaef8cf4ac7b20c467b55879196508cac3563b8d3658e62f88674a34b2df48c95585ab0a232ab15d62b29113c1678291a4a2db23442af85f322d958de25d84bf1d1158d62ae9188a08b41147935633968e4d6a85fd089217d458e468889f09261a9c2b09162ac6307bc0fa9084ac5f0124745510da21623dc886562da8ce48ca955d2ab2b25565e6259596a29712cc34e914aaaef233410081572aed58aeb0b8b7ca423233c799958d1cb24842b14d0930bee42eab13c23b1d153f167688fc4ac4b3d14a09553da08a3a74a9e936eac473c5c809ca9501fe2a4a85fd02b23163a9485f8f2520263cbab10c6cf0f2a40f2b0ed61d11ad3ac670c8eb0aac744449bf9562ac3f233c24187b720ae13943d3561da24a246c88f5589816a5622b0dc7b30f8a1eba8fbc14f23ed586654995bb820256ea717c95f1e1538d671a8e2f0b9957b6af688caac2f42cc5af507580f64ef2811ccf519ee408c1ca839320e9585641790789bd737ac465561396e62dd4ad1c1db2b454c4e7148e231c4e4d1ab06cb5f16fa530cb0693c2a3a3423c8e891cd96e62dd49e181df03b642a298acced262a473466b8cd31f424c4ab08d28919d9558ea339056abf329a457b95f9208a3a74ab1560f8dca4cfab06d29d20894b8e41792e29c6338c4278560b9f52545273cce792b2d582661a95eeab5756ac4655607990a321c17682f311c558160849406ac073a6c7455601840e3db2affcb971e5957f667a93af19ed452e2f8867d229537ce6d78df2abf72c9cac955f994d22bdc46690451d7e4a3483c55f782ae3caaafac20d1ed957ce8558b1eabe311f4af255ef9892565a9e0c045278157b610b8ef0a0b3232c9538f3920b157865be95e0abd73b7c82255e98f6a45d2758c4bb1d61579e6368c7aabcb17d498355e3990a321cad082f305da4efa893c291224d498e3e09262abc330d45c991a51841577eada8cf6abbb41145a94ed5a08a3ca2827cf57209d4aa66428c8725523b52aedc559107240c2aecd0bf2025575e6118c349dab1e6476a55d59e52555aae9cc7b2ba33124acb8c6cab9f114c2e655cd8cfa54926e0cdc105b5572e58e8b1f26de3a64acf55c99d3a41e28cbd1971199571e63d9014a09f0b7416c8237209d57165c991a4ab8741145a98b66ab83023c6ea55bf98fa46fc8f3930d1dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x5c9615d82d8ae473eb47bf8f4aae4308ec0978f38ae3f13fc72d571d9ee653e2a3fc8cb011e51fab8dc89b20f93ec67188fb0a433235c3ee8881243137361d4934c9f7b3ef47e74dcf9b9e3732b8cc8cf0a9a52a43439498ae2f2684436509199f234bc848511791b2446c4919116ae2b08bcb0e57138bfe220443a57119f8243c2b02c8cf11024b7ab85d70b119d501ea039605020a3f02997c8cd0a824cbab87c8d7062649b47cf570d929e1ca2b85c47f21715c2643a90711f0a54bab83c07b27914f0646683b127814cee8c38307219d514e459877128a6268499d57059f7e3ff485d88d8a1af22cc86b537d9da64df2b81c8cb061643b2b80d34d2dff22e446951bf98fe46fc98691c7233a3a948cf908919fa33b49dc8efd2dfb4094646512f91aa0a9c114912eadf7461c18487a8adf3233c46a88832496120ca2284bf09764d02b7bcdd51d1545c60ae858911a5589637e9624abd72c2c4668af5219657aaa5bd4b722e15bd61db83bf26c54c1e3069306ade74c147ff8e88a4a71eec92956f1a12606a47a456ef9f521b9c16b56ed8bee226c7a456eb919603c418290c4ad332364b4c8e8a9c8b183c79d51e391a617fc8f1562f9bda58bc7224e3391aa1ed446b887f109a55ac7238e32add3461c3e482d8adcf47b446b567991b23a2c7e09678adcb556c77d56e38f6a3bda883c8d1011e441a9c9c5ff27254e5e9cb88cead531d9c46a822f2d515b8646593bb1d0e014475556d3ada6233ab6fc4c10f763bdab6ec137042e0742b6dc4610e7551c62a69470adb33d1c7448f732305435e3b390d6ad0f4354b4356d782565a22b5fc1552d7d485e46a8767242d5b5646b83ab2a17542c46b56d3880a5932722ce4511955b467d486e32a2941d69dd92eb20ea3a1ab67c3c729c54e0e44093829b1f363c0ea81dd11c549ee2ff8e8923da151493d53838ee24e0ab66d2db07415b2e34f8f52a17f0f0c98e54bd99c6336467494bd19fe42fa76cc8cf111652ec8f6569bad361d5476c56c9a8ce080427856c796a255845b6929aad8b3ab42b09084ad8736346c380851eae0b626e0c8cb010a3704a2b55a9919e1a1cad456c185ce02140759172ad7f0eac8fe50e791961a9c25a845f21cd5af6202945eac574634a6f51919e3e3aa458995fb16a64644b1588cead772364120832127654dae120936aad73112c42685b2ad6f17f487456b599c6203c67254498e9e5122b59ce3f241d562e71184472b15585e8ca9616a6b72d7c9ad5599ab3233d2886d10d11995ac611791f4ad5f194c8f5549b9832526a8f2c8d50ed24792909c6e524254dbe9b790cb1199375e768850521d5378e6f18dd722054dd63049374ad5b226c8ea88d1011e37b2b55d4e7054a45d26d5d23326ce36aab54d47705c644cab53cf5722655a9674790c6ad470b648c3873a9ba7374c6ef91029d7b23347ab91f91d795a8644d848b0c895a7e467888122d15a763a688570e81535ea6b9364a1df43bc46b569ba4ee1d5c76c5639899e58e2a49c84d29255a667e0823922355a5e3e0844b09dd5a4e43f9692ad2b4124a7c4e2b91a204dc71554d588f65352b49d1ed10dd395e72b8e8cad231ed482491749bbb377489c568f9bc2375c0c454a59e8e5292894c0a3225158e634e9638ad1b1f7446c55b9855e56e2b45d01723715a260aa91f503115a1e9768e86a22b0a6c88a56859026338a9f9c5dd21f938ce369887f292638cc22191ed27e5524673a9490a1df222c8774f91909a15347c856838bfe22cc7ad50ef91ae213487756818bfe4d564419670ab0f232cac39354acc721fcb31514791ae21342a187e71f21514e3049452a763236409b93b0a7c71d8c9f14ebb8f9e556c75d54e382aa538a79fc4831f2d3d067a08f3f228d59fe1c49114ace7232c02a82172ce559f60788ea0acf734148445679825a4ec2b3bc12d0311509ea138cf4a8072d44a0195c4aceb3c8c86595faa957232c07594aaa50b154c942567391960c2c6f5563dac7a33d2b29cb4716a2594c46752998fd24a62b38c873134621ba879c8cb01d651728a4d14912ce43cab37cb7d1e5958fe54a8a9301fe4cc4b1f9618ac8f51b4b23564f9c42152cb27535581fe3a2ab0fcf1f2c3d483e90788d0a8231a4c8b755bfab7e1d9ca0855bf91a2233cadf860926aa0f0c46c889b2cdb22cca2a55bfa6aa0f0cadf566ba31e4d0ab34cd891b0e362c95355bfab7e1d9ca0855d5989a5642adfc76711a2236444d88d3119e17dc441945ea91329fc78b55f9aaae42cc467561f9e4657ea9e0d3c11199524e3698724acbf1fc43924fc5a8ce0804241930aab73098cadc53558ece4d52a4dcc2d2146526ab33cdb305a550165a89404a6ab4d54b3388d128223f1420488d2a6ab599c3db88b50dfa3e1a7e2c8b30c122274ace8872accb12fc8f6566791a250441cd83972cce1824b3288d12822599c304869b10fe3f14204840b281e4d5c2c287e526aa233ab32d59d1f8a1024205966510e623641f5965f11a21a6c3049493119d597ea9488ce9f8b22d486b5493ab3a503c3e0867d0906524c25c84bd0b0a43c489c9341068e3f129aad3552a51599ea0888d111a6599c46984092cbe0f0420687b71dee12fc25d941111a2587c46b959d26ae3d1c6728fe319a62bdc7908b0b162629a478f8edf2b262d748e28b5716d6) (ReplayFast.packedGroup 6 0x569a850c2db22ee3b448ea90a0a45b117c3e7922cafaf2c2c86597b2afab5b1caff57d3a3aa0f5443650e58a361f1c87257d1876e0efc4714fab91ae0c4c7d557cf8f9e4d42be6c7bb1f3943a63bb90e8af970b8c46a4dbd91a2021c6de9104af9355cca8a5787af0e2332be3cdf322215f167ab823705b55e2e8ea978aaa1b5434147557baaf6235abe1c6e710b653029c9c7dd27255f063b894772a5946ce8c393f69d730aa47438eb92e0d46c68d891b3251630e2a25c7bb098222cc6cb8f9d28955efe7ce927aa3d71f3c372955b0e753b7e78f8edea06f06449fa4e858e9a1d2c742903723d54ea6324906927513b367698eccaf7b1304a9457bb87620e82bdcc0eb010a03a2bdbcf4527534ea496656a79b22362cb5388d4ac1b5834ae257b5a8921d3c22390e0a7fb05fc9fe5603a662404cb019078af672c4cafd57b191aa3abc89955c1ab822342bd7ced1091e1244465830b2a29398678e84b514fd450e12e9142a6c30c5c9b052358d3648d28c4ce931eba46248848e87119a463c73057ad91020fa446c87dd2f1155ce8ea947707ae55cabc6cd911b165e32bd5cf1d2f53402453f5381864e0c649c08f48af4f15e42c494e511995e960d185e111995e8e7538facaeff4234bbf54c596d62e02a53c555294d582661690a32c115dfebbf94c49b7b36f46e182d8af43545446a579f86060b84aa3579da8ee0aa4ab94ff1891e3fc2bcdc8cd031e010c7b5579988f24c1abcbc70904b24cfa782cf051ba24402bcacfd91ccd5e4e44d9070af23021cabf578f9e620a3aa15c76728555e367ab822d224d5e2e44d94b4af0b19dcbc25789a3aa0f9c43a56c388aa5b0aa3ac8b328e95e1e021818f22213c166ed8ddf2215399e33e8e66a95b1eeca5654918f923f0a72bc5492d7144b632e912cae3f1ea44cc87a69c831eec720548fa3aa523a7d8c8cf11aa1d9c4418fb0a3f323341da91f8a787550485493c2a3f347e446656b78cfa22cc3bb84792d6e5c7c86751f9a3fa47e47ab80432465395622f8e549ed31f047b44e6788fe396aaafc8cb009a557aae4c67b119d4d8608e9360a5634cc495895c926dd51667a39458a1a31eec466844b0cf64f3c7cb8e4308f243443808e671cea49643338e56a1a31eec466844b0cf6434491185470a823e3c82494909f671bf47d95193a6562d1c7948f1f2cea594c46791931e0a55949e18e9d26dd5e1634b8ee8a14f04748535783919a19ec96e53eda7da0de41bf9362af033b4404788cb0d42133c94053119d124c44a4b50ab963e2c745b98b752aca198c855515982423a2a870c98b0e4d39ce73988d8a1eb1a3487a4e499c92438471b8e8cab5b499cad6536991aa3e144409369226948267fa823111ae48243ee9158aeff4a2caf750bfa17e2362bb8d5652ee13bee384825f1df53d961d48f64a09b46343ee904caefb23641db836d222d5dee9778e41a0921ea296ac16104c24b528b7d16f1c824282bbcc1331f115dde2219492aeeb1f74a275773919a112c96e5771a1664f0c4688e972a823a2a910ce1320924882835c83920d55dbe06180bd22695db66df9102aed71dc4a2c5405919e2d1ca02512191ae047c18b9120aed3233c441848322d55d9e11d82e305ad53e63e786fd29f137ae1068deaaecb235c117837121e15d8ea588e88aec30aa4437575f8eda5a4abaed1ed11025cd2895c07900fe44aabadcfed2e295d6646c831307864af44658f812cf23ce4babc04d1d5551c64269470adef262c39556c38e9e3d2ab56d1d511365ab4b6196f6aeab0fa41899516a26f3a1c8639136aea7062c090817a9cc3235c1158e60aea31d9cb495587952a561c54954ff9f5253fa969c8d906264b4a86fc8cb041a437aba5d0932e9551c6a3888d6ae9f43ac8f05459913251644c0886ca1d70a34875574da2fe4f9a875c28b21d55d2e1ec886ca44316049105749a8d219947b6571591ae3a2c7e09714ae8f527cacc5745898222c43e69364a1a3233491190f89f63235426087b70cfa120c7d890d09eb3117c42d8f58ae87235c1d58fecae8311e4744570dae1a1cb2b9fcfa90dce551ab9ecf7324153afe466812103164432874c477090e43a2a3ec8d90486477ab94cfa904865ca4a3e532ba6563afc466572f84865cbaabfcd8d1b0e51dc3b3957f27495cee1df926cae73233401e9366ae6f202c4048f98a6fb3a2422c923ca4d3118422f926921d53b067608b1d238a3c8457b8af5124e2c7a8c8c8d31166103ab17d62f1195585eb0b88ceab0f1474ac34f419e822352782cf051e1f3c3c8c854a59c2a5292ac5ce212b153f163da8fc4a71338849c4564f9c52593a987d30f26f95abe3b894770ece5b0c46a56ad91325ab2742ce852d5d52f633e88cea4271f7c90954978b0e525a8a2d14511a93cbe79788d4a7f702b49fd55d9abb252f28c5c69d231555aeab588d4ae6b21d44cd886ea81b50344684e458b0a3912b60c07d2d814c1e3bb9306ad7f5afc4664dd79d96375a94cc76d25314bb613492eca8fb385ca3e5675acea4aaab99cd8b1b0e4dbab98cd911b1a4dbab97c3e905a9452646985ff0cfa4522b92c08d2e4a44aab96c77724ad508627a94672841433686688caa7df4fbc465572b91b20fa47c057298fd22362b8ec8b329925c72b93c8cf11ae152ca5491ed1cbe522a81ed03d11a9)) (q (ReplayFast.packedGroup 6 0x59d457a82012f9606940d38f3d0f76554485f877709763bda803d3c3168e2d5285fd18d1e8e42fa9a5d7fd08125eac7548b0b1d824d2c204840d2c0e5ff40fa8deaa6972e2cbfd8edd2bfe5f5c5ab8b472d8d37ae9af8579288637ac3b8934a9bd713049a594770eee37ac8c393649bd723440528deb21fe11841f49527200d4d2e3dd84c11ded581ebfe9607109a22042a680a5081a2494202934b28ee1d9c3ba877711aa499c17f8e6110ea47549ef867b03d207d4987943b019603ac07694432b8253ea9efd7fd2c0e2494440934b0eea1ddc9338e6117164f7cbfe840d2c0e2204202892526961dd43bb92671cc221d43b388d5081202941068b472d063674b76863111b2419c90092931ed93676bfe8409124a2d1cb41960711024d2c3b8808f0ece23548e7820d081a10143ba877724ce398443a91d528ee2d7c6ce8b47011e08345c580a51ffe5bcc8248a7f1e3a3aa48e297fb16aa3b745b595ff17025b1c5b98b75250e5504beb866326ee57b49b04d9d91b248046ce8e86a7bf2344ad6930514fe3c7475491c52ff63b74aff93c3168e2d529b0d1872435398642680a5212617dc2ff94a911a2110c106927f1ed94d2e2028925081a02949ae9357289e424c468820d264e3db4a339772aea757fc76e5607968e5ff40529607171622d42049753212617dc302860311a22d7c106932715ea3c848e297fb16aa3b745b595ff269659d478e8e6114fe4c149b05753916a5ff42028f5b11aa0bfc5a39607124a1024b4188d707522e2c05297ab0dfa3aa48e297fb16aa3b74aff93c32d8e0834b3a97d715ea011410097cb2ea606940d392931e7a431c9ef875127ce235404782a729e25aec7f491fb1d16216ca0253619ee642c2a02cfa927aa1d12b41cb8b23e22c2cbd58ec11d525fec5aa97d71ec75f5476e5607affa235cb038f630af21014b4188d504620bfc20483a926be22e40f781f503ee19ec2ff97071fd2501446b96071ec61014b4188d504620ea445c81f50bfe5ffc9b08ddd291e57029b0cf7d080a5a0c46a823105fe4d7c45c81ef0bfe02949b0948f226648c41668d9ea6c322e4202976b2ffe10249af81f5014a43fc8c38fc2a80b236490086fd280a235c6ee93612406523c74387750eee570474795aca80b50141f497d311a21dd47ae93ad2c75501646c8b471e2a29fc78e8ea9238a2d548d580a52eb25f5cb6391ad1e5a5014b29808f2bd61304795935b0f765becb174f63880a5a0c46a823105fe0ea445c81ef03ea07dc2ff80a506260e7c46c8fff2ffe3df4b8388d1218e3a3c01d8f6327c25cf413984612b821d44ab786fd1e95581e20488b928ee1bf49c657fdaffa581c95593712f555ff6b038b8b15ee3c848e297fd16ae3b74aff8b472d8d581e57b8f21238a581cc0298011e3a3ba453f5801a5565ff45ab8edd2bfe2d1cb63560795ee3c848e288d116ba581cc0092ab253646b4a028f2cb0031bf44598f1d300229fc2c287cf2e39601677498052b4d601e18590feab4f1bf426095a708124c7aad3c8cd04020ec4022815d26ce3dac10680a5011e45e404788d505fe083405287bb29a65bec879940b017e53ea774c6a10bfe19f42598409289622cc77487bb0e0248a423c95a6b00b22cc5c558039e3a3aa2c00cf1d231629fa9e1c8d116ba42cca6254c781d601f40655565aaca5ccca6393c2a94b17c470c857f0a825292bffc8b3246b19ec2f884c124695ff67898b5723554a6e5ab8b6b25355e4e8c69451218e2364bc988d6aff73c4c8d58b4716a9581e5ae88d11e2646a48d590b316922d52af1d5e3032a065cb03568daf120fa4b4657f99da250329acd7d11f113d662c286a11eb157e634688e4a30304cc8c05195a32a57e29adc7bb09825c7a8b0d16111993bce2ae8ef2a28b235444191451ebd548e7699522abf357e49ad56b1919a235c08f814f2a165ac488650a9a662404c8549078afe35fc49ac53aba7562352bfbcebf1e715fd67a296f72f6d4eae17193aaa26f14c42959282a44f489c89b55ed91960154af64dbd9b7a3a2a6f8c2371be20b5287fc8d11196023c10695c126ed50e646b94390a8a203487f57f3ada622e4b404e9f8d023a7a7c7c8cb014a0834a554f5f919a4b042bc867b1dca3a342248f5f1f1e463c96d9138afe331dc83d5651919a08b41d89650a87742f402290f8a433235c44087dd24323a344c5943aa4e71bf493950198896390a97dcb1d163e5ccc2f392faa4271bf43ba92129b47368c6d690189b3b06947294da59b4a36728e9c8cb014a3ce481455ad9d121504ad65597abde565c94591d2afdf1614a6752e191aa1d8c970526f909a49baa08c815102e1d1287bc8d70a8643dc3648e88a4373d147a5885b08ae486a742c8d11d0a50447d650278f9e409abf6c70b0e2e1cfabf5c47f1f2d59b6b4189a32cd95fa646c812f06e63b1a795d2931e563a1abf3cfff27a23a22bf2c8d928a24c02972d2e509ed5f8e2068ea49ebb156c7ae53499c524d22bf0cc850f26321ab32c4bb2cc94186467868720c15db6465945d01065db28edd29323b54cf60d1933cafbf03b402780e8ad9f5b3c46b57dd9ee63f3abedc40911a5567646a959d22795f2e0a88f6ea9931c0ca64522d8d4e48b2a73d4e70ece5f2caa357d9a9ce1d9c16d82e711a9569e3bb861123de141c3d54fb59f6a) (ReplayFast.packedGroup 6 0x4faea9393eaa52317fc4674da389fe13eabd3d0c723ed36b6467840d1b5a102426787cf219d36b62ff84cf081a1ddc3ba867d2ad1543646580531de14fae26088b31f2e1eec23c93eaa8fb42749a65211919e23542418883088e1104908577d810e0f8c0ee9104ac8307641c792b89ed341247b48e88aa5b236412183c1062654b4b208fc12efa51f4a86840920115436465830b009e023ca8652fd82da4bf2a3ec8d904860f04189947d2a5a59047e0977d04ca43540468dad2f4d536625a87bb29b136b61339008af4f232c185820d2866367abbec8d311b2090c189952d2c823f041f483c11eaa5df4bd388cb0616013c0478dad11961c2413388b32f824e326d6c28f1b5a0a746d190ed2522082410c943b11661bf498f8eed2f415e9e46c83e911a60f04189947d048622cc26797a70e12435417c94751d220234a1287752452427c46757a791a6133c45988d907825e9c84f88ceac8323641f483c10486021cb208d9b2fd2234c267957f11665c7cbd3909f119d5c7e45984cf0e1251d4a1257e991b2366cb2080871b0e0fa412183132fd255fcb8f8f572af2103425a90ceae3f23641f4971f07564b6c6cd80872afe233c46a87b5119a12d42258f2f0d0e120c7d186cf09f6151c7ec571f91b20fa46cd808706260f049a6957f096a1eec45a90ac9b9b0c4c1e082591b99366e46c83c1062651f44658d9b04ca5c7c106943305063bc2b8fc8d309822364b208d9b11661c2446587bb2e3d366e6cd84012c9a233a6cdc8d907d2021c1e0824306263d546cd90dd05d6370c9619701269a234cbd388d3098252f286ec8d907820c4c86e9641010e232c18588d904860fa416f94772e5e366c1e083131eaa51f41d592c3119a03dca568f8f11a6233c33d952511a6232c185896b28d2431476591e2aa4b549446954ad919a52b43dd88cb11b2502ca1993d32df152b646984c1295943769a6964d119d52f6a5e90dd2126506a6d8c07d2269549645995249b37232c1859641010e23641f48243062654b41e0947d2b0a03d40ea820921da366c6d888cb0616561407a8087041243b46cd964128d2383c46c83e904860c4ca9683c128fa0b9c6da94771e6e36dc7438de52322235474c831307560cc419a88cd119e220c92596211f1e3d7c4695191ae024d341d091911d861044b3a8f07211d36d617388d528d2236412183132a5a0f04a3e8db507560ccc46691ff2776492c4674db585ce235404388d904860c2c1f482d30ec20bd4a3e934d11a65e9c6da88d925ae3fd481e88ce9b6b3a1c6da967521c6233a6d8d72f05be45cca3b8f371b623b4c9f38e8711aa379486983ab06620cd446687b524a25be47c788d3228a233a869d4691c1e5c049a683a123223b0c20896751e0e423ab20c08711b20fa41e0824306263d54a3e977d060e590446a90d30816236413383c10812234cbd39149119d434e46583ff21a6232c18382eb01ee0b7ca1b8ee6a1a750ecac290d31b0a56e43e092e1119d50ee1fd88e2a86f232c05b9436a93b57749818f22ab27461c18387aea12b1614a745757919603b4bab56cfa31a1f74b675545a6ae21bc84990baa0d7577c07b9032a2af23648ab906b2a8937de6fb90949e3f3c7cafd9593293a3b7a730cb471cc2233a9efd0451cc35474ae290b316be3b526cad5fb1db63c7298ad289262a365297fc321047e4bfaa96c8d90782445a6ecd3c11bb24e62b64ced32d914cee18582432a295096a12933b2f415c7e3d3971f28ee54b285fcf2b2ac1425684a8df52cf959d610481d501064412bb9c6872ee5401e76f8ed49ddf015477752738f9249caa41c4bb29053b764678483111656a2bfdd1870612433ab44c3c32d11395646584cf1ca93c7678e95fb2b265274b245793b0062c4cac997d72c2f2bdcb24561f919a2bd4865961ea6fb4f0caff4f639e2a3d8aba9cf271e5646acab09752a313180c8c456ad91325ab29d4c64b2751421ec019086ab2b313caca4fdd989e3f72ac8cc4f2b2146c66268fdca8df51bc8d851eba8de30eaa36d46d236156b6a368c3a9e5b2dfc79655c596fe5712760cec116a9476e7608b569e273b0478951c5a38a2d52795d1c516ad3c9e8e28f12a6574cac7934f29a6563ca2791d32b16a53c7e78f8f229d533c7c7544f1d9e3a3c8a850d54721415fbe2fd97eea81350247954d7b9af6476aad8d5b12b5943de87b948a9c3b38748f553fd83064ff2b5bc4c72d6d521ea43937c9e1f3c3cb0b54439166510a725ce4b2f255eae2bc86950cf219d2779c7eb1de53d762bb8f5ca1cb4394465522d896a48b2becc7712fb13cd6468808f1e69539e3b894e6af975f2c4695381a31a4e02874c4c921d1576eaed88d8af231dc4bc8536991064da2a38d47111ad41ae83588d8aebf386cbaf5749a1265d22910ce1524415c1e1559706aaff1dc4abf5107a3aa441a9c4ce1f27113a068ea8e80a303053c8c05047816a09840b69046af1b08dcbc651ef891e181c8f7574ba31a5d2aa4bc6ff292d4d2671093489cab395446550f98e421c7c87c4deba6ca461c9f753238dfa4c8a9a5c7dd2dd9581e78882d6affb5ff4b264f63a3563d8abfed7fd1fa2232abeacb472fa95ff6bfe9607081210349a581f51bd54d2e9a597fd2c0e102420697ab1d5247145c597fb1dba57fc8038ea9238a02945a38b552d8e))) (q (q (ReplayFast.packedGroup 6 0x3ffc92056dfac9a235c954867d03ea07a42048fb1119622cc2ff81f902ce233475f83ab23ee5b7ca3b8deb1bce5fdca7890749bdf1eec77b4fb18bfe3ec495488b311ae593410581f91bde2364b5d83c3257a541486891ef119604dc1f4808f249258c28f7c20b03f2541446691ef230e3f0a8f7c3e91196082c46b90cd2522545c1559408ad7f0134b444defac9a10246f7964d11ae10241fe840103d24aa4459820b03f2059cb5f91ef07763694a3b88cb011e37ac3dd93652af24f540c08f572466486422683e32b764b928f7d64d03ea235c95481e92d7e102486885ff0cfa22cc0fc8167269a47bca3b8de6a4831ddc459955b248137be4598def0eee1dd4bf34def8f763bda6d2c8b32dbd379e38488d7119a47dc465808f04161eec9b296fb27aa43347ab95471bce3a1c6bd912b1da636941178def21e147be45996deac735b4c20688d1294a226c33d85ff0d3a58e42c08f731f9e5af48f7848f0c2e483a920c4c10bfe1ddc3ba8f732482171c2c093d6a47f130437e867b0bfe1eec91f8dc30b8e4882bdcc30b00aa5ee2954c67d255223442ff86fd28953d9eaad94749e03022c777544b8d36512a954c4092c9943461d492db075643426d2c8cd1d1647d46d254e186260fa411d837129c13b0678991ab168e3b02b50d26b2d415f863de82fb1f653f267e497e1255211243a78f00a84f509c7b38ee325a1591e60c8c2d2146591a6dbd4df1e6f022ca8a4db591725b4cb97560998425822a01cb4728054c467f59310aeab235c1d59754ae471bf42ff909d10aa5c8c8c687eb2182370ab91c6fd1ea25bb443e9722a517404ca0d91ccaf2b3bbc4654e2589663894bca51e798ee479c9458c7c9c1f31dc8de91b918fa409463390d8a51746c49458fdc9b4b3694919541b952a14c454956279f82338a702ce0503b20774b134de99bd23a1aac7cb7316ea3e3c331958eaee35dc4b4055499e8a552474653d3985a596ca5656a3810e0b9c9d256efadde5a8ab05cf4b0e82461cb0552b7865e4ada8f1d29321755de646c83172ef1549629892e4aec351dcbb05519984630d473c57858bfe5e1283dd07b2a313e3e5ba934916e552b68519644ae5f226cb89554f91aa31a4812954ea97b1ef43d452d199ea33dca13932d107a4b42806c64b20195c061e181550311508ea1184eeaeff555cbbf4dc391663dcc3d34e678bfe171c33e84c11166170433a56b391a217c432596b31ccd48fe3dd88b32f9a365c91f5045a08a3982acbd59718d936565898d94af2b389cbca50dd87ba448ab11d6232399419693590649e5f023cb565579a30e1f3c950571faf5a5e429c1c5ff11664e0aabfd09f216659bab6bd6d71d15427eaee909eafd3192c9415065a0ca3a32bf8d5ef1fb9565626088b32b2943868709140a62b0f74892509f96be2d9c84f8f2ca633596c98c5565aa3a5594730542596be509446850d998424362958d5dd25623c8a8dfd5dd208943b64658085284643b286cd1eb21b150965a3926528495bf66978c6911aa31b463f96fd237e3bf46698eb5262a5d74bf84d9b96be2d9c468966f1e5a559484fcb471da9509673095652a3951d68c3830927ed5e862958e669c071534b5c4f4f8eee236444d8f731e8e3d3ab89c7dd2e25459e9bf9166a4335ba49b24e299c4238947149218a32729fc78e8b4716a22d9c46788cb23264694bb7d013239948f6465808301d6407a8f4c6fb23d156563b89322a93b2c2cbc99199293956663b38878a93f527ca0f852f2b314c66b2293192b2952be46588d1010652baa1dc23104e53afe46683ab1d7d445646c83c325a54e7e8c387cf0f924e7c6f6533d963a2c7c6be933d26dd4b0e384918705ee1e929b1d3c316925b1aad6cc212b5952bea579428a99b232c10894cca23f12d49f455c991a23cc4bbe93249c7f13bc71f940cafff14ac23f84eea6471eec99150df909a38b2846cc2321193f5e44d8fd6aa370aaca8d4dab9e523b5499895f2acff065cb3f4f9791a624947b65171818a0304139554b90b6552aa70c3c329c147a636491e89d673acc8b888cc9b4f23341d58da69ecf33d441e8cf6a7d757549459590ae9b3c7cbeb8af6aa43090c1f4830b2a415e4e5859792a1b35914aca928ba51630d2b40cf292aad36b6a96840d080a36b446a87672d02233a948c8cb011e367a6d6c40503ea07bc0f48925081a07e4204952d1b5a232c778950d0616023c0279429252243649f3974d1d220aac741912b2d5a233c769867d27d636447b38f97089a23341d58daaa7d754b4745823729ce21b43f59418ac830f8cb2050d9aa5a10249488405124a07a40fa8dad1196023c0f781f91de2013c467966d0636429c7ab8e932852118420690d9081224940fa8dad11960c2c04781ef03f23bc494888cf0636429c7498461081a54b42bc93eb21be08dcbff94e72acd5ffe49281f50636429c0fc8dad1196023c204840503de3bc42308e932522233c2bc93eb21be08bca1480ef2dd654b4bff95c907fa100420696a92eea5b5488f918f1b8a4584a5a85e107c64d8c96183b9070e445288fd11f07c65eb4a1d511fa23e441286cc8cd0756130408f90d9247a232c04790df2ede030c05e822f2aea559abb7c8cb011e437c117976ea47b19f43dd844d1b2e13c423c90492479447e89c911f1c064b0aa1dd2c32271) (ReplayFast.packedGroup 6 0x577a916d22d2c495b863dd94d324314a16aa88f72ae9b3aa4ba651c99dfa3ad49449611233a33f48e497e2a1cb31a446a8e6721c937aeaa895b0a47f1bf4be6955123d94ad695a8e8aa2fb1dd48be57458ee22274a2f505d913a417291ec8d919ca38e491e5785a3b655827fed1872a6555c6743951b2ae143969e990172c7141763b18872a8c74364b1c53858c9e4e12bf5cce91d4a33fc8e4537da6fa4cda848d3b921214906bd48f1cab035ea4b24563998ee4094b1c5375af52600aa52d00914fd566644185f7113656628b2d65b22c9554e14b95529c57424c2fb8e2a9b33467cbf15439a8ce418a95ac23b256937a66ed8f9eac7346e4b1c56db983231dcb048c2123624fac8f391bd2db5373eb89840511a54a063539280a2bf4caca8e52fd9eea4bf2911c44324fd46c685191b0a2cb428caea56778c5e45aab1cd30d2c7147d68fa96771d155a6eb4d91649d070ea484c5713ab2a3ec2b6dd1c32db548f68e3923c9c0b46747024db5850209e4b3e4edb9e3a3b6c8435639a4ea5b6a815d02b23964ee47f18ce2a1e7335c8794e67985a428c8da566da37a31ec98691a92db7471c77e923da33a5574702cea519fa4726844919ea5134a248e456efa51233ba9dcd3b9239143ce9dc8ceea37b31f48de51a998fa323a793cf2723513c4e78991a89e2b3c548d451ab9e4e46aa95dcf1323554676697919ca34334bc8d0519f9a5e467a73ec7a51cfa1e9a706ce0d257552aea5590f2ac174a3cb0553a5a74a5bba6ffcdff1c095db6bb688d0a423253c90852b19e3a4ac2806d00d11a15096a1288ce9c071a1c701572d89765cb27ebcfd711b15fbe35097ee9af702c46bd4e1d9c36387297ec26925f95df6bbe88d0a9071da4a41567f876659fa97fd2ff11b14cae791932a9de73bcc46c50e98c0a43a2bafce172ebd4c6698c93d29e473c7c79150f3a1e648f48c396daabf73ea47635087a10e57eaa4fd017237550ee1da943aac133064b0457b78f765edaba3d7470a52527aa92c4472a494e06914963a9f6319f42608fb1270217fc18988d71166481c3bb87752452525c93d85c30ce94e069c088d50bfe2364b69966ca7034e042ff88d91f624634b26840d080a07bc0fa81f91cce58e446b88811b6a153498797132eea5d844688e830eee1dd4911915f23aa23444659757011e5e2cae08dcf1d5a3d5ca4a91771d1e37a28afc7770eea488c46b88810bfe457c42694391ee558e69c0935f2c9a10249c08e671f622364b1c91cf03f2431c747840d219a461c26086fd1b323ffc841563983ea1014206918d11a258e4a52937511963dccb8396a49ccf59340fa81ef080a10349c085ff11b23ec48c68e670982560446892412c9a102480497eaa483235c44097ad2e265dd43bb87752482488ca3194391d5a417442588452f1643947fe978511955faeb2693812b0223446d6958111a2593420484c11cce17fc7d8918d11b210147a881f9081a3a9c9f297eb2e8a48fc37e8deb0a623c0c2bf928510aa5522ac0d64d080a103446c8fb1231a52949209374a70359347d888b311b217fcb69966d27025604b7097e111ae5dd43ba8777098219f4ab457e1a39e233410084c102ce250c75f9669218e468c3e797e106563c4491856e191b222ccb268fb109824e04ac091cf2dc23cbc46b56e19196029410588cd0402059c4a183190636431cb7092eb219a468cbfb92c306565aa2ac0d64d119a4e0410088d90bfe5b4cb3688b31f6246340b388d12dda5cbc44d8f8511ae56049d589431d7e59a49538f57246201f4899832d2686468c06190c7010245cc327907ea7034e04260867d116617fca7c87770eea55a2751d41b23254e063dd938111a2232c047964d0802082c733867d0bfe3ec48c688d92da63d4445984c102ce10240f481f507fa07e41cc8f052bda534cba286fd1f863bdc6f592192df65eb4bc490cd11ae21f48638e831da613d40808ea2a703130445985ff1f624634b6988d926ea1dd43bb867d2ad24e02751c8cb230e26543ce93d5286213c427a8f03089a040c75188551d7a238c1f196eea703232c7d896d311b222ccb9788d70636250cb2681f9231a4dd43ba85ff11364e04ac08e670cfa13040b387bb0dfa5b2cb7d8e851b5a023ca0590cd2f424a4c7438e831da638c427a930b0a665c6cb9194352a913a1626088d91f624634b6996ed0bfe22cc44d86fd2d9621f49ba8e671ea23a14b2688cb042207e446c8f7d1ddd3a1674286fd0f465b7a742cf4b1f5a3a1434985592d663d1290cc6fd0f761ea490c8defa7aa3d5aa74c73d132a1d02b6fc5ff0cfa512a7f7c8d50ece493a954c07b29f55b8e02892d49f6359342048fb12dc64aa49d98fa927223fbc37e88d903ea07bc20684c12dbe117c7d997cf21921c54bc09229290e53a471556dfadc62364b2681f5119642ec20486fd0bfe19f4a2552a991a2593420485ff0cfa1bf4a254f2fac9a07e4202840d2eea51dc2048db511a207bc2ff966d11aa07d47979712adc7593420484051f621034bba94772e2617fcb3688d51b6a23440fc81f503de3cbe7e19009230e232c9488f2e9f631304b268fd111663ec446a87672c9a1024b714fb19f62235c95488cb2c9a082c0fc9757011e5bac20083fd2dbe2364b9583e9026e59e492d8d8f80fa0b9c6c756dfac9a102445996df1bde)) (q (ReplayFast.packedGroup 6 0x1bf4be6808f041a057446b8fef28d612fc7b694672e4e180ca548f73272253f4a3a91d52da138a6a6b8ef71b2e4c7c3e687c52d9623646718e291f4234149a393db2a9a2bdc7138f1f20f242fcba98f231e2e57fc92290e4a68f236442d8e290f76235c4408f73295215142ae97ad29164d1c882847f0cc618943469000ad971bf43dd96fb29a6023c10683e929ea4dacae096caae4f12fc37e87bb11ae22048be8e892e4e1514784924309ba5fd291ec5f722fa4d2c4698e891a0a3a4c91e943303fa3db2907c8d32da65bfc46b84090dfa5f34870901d119632547f787bb1102548446c96ed2426483c465830b11a6083446b8fef28d612fc73c92a129525eb4a0e520fa9ae534c39a8dab241e4502a7cc30b2b82413a6d5c8cb2a422364185808f041a2204a548e892f5a3d24749936d2d5a08f46d54e7991ae3fbc465952111b234145af8ce30616234c1068a7f2ee62e2c60c8a691d5251aca07929116165d345a397852ea62d44aff8b6728da4cdc73c951d2c1a53e48e64e7991ae3e846688c1918424fac61a96391cf23f7280ecfd111a54386b6996ff11ae3fbc66888d311a24d2c67290e10fce34142048c95203a29fcb4d86fd247e5f3457b91ed286a4ab2870d6d311ae23449a58ce52dfe17dc8be8fef11023344469935d234e1ddc2048c951fa229fc87096d311a6235c468934b11b217dc440935d2dfe41c444988971fa2232c8d38c6908020ff4204977302ba1ddca6f8fef2ec22e2c60c90b314d23aa45ae8f271e4a45f43dd8cd104860c2ca8a96af1da2022c37e976315ee3c7c79593c32bfe51b480b8f7f11023fbc46885f72ec24d2c46c94df11964edc170830b192a469c6348ce51716234c60c946b1c723414b1c90d92c962d1c5a84f7fa9ae1f1439a970d1092210c4c58f7f24ee450434c943f1ee54386bb18af71a0a4ab2b4dc7e711a24d2c46c8fef0f762204121969b2f9a47b422095550e6a4382b4dc5f70e0641247b9972d10e64754bd7525f9e46592a80ec7e711a24074bcc9048a03b234435384b524a61f9c2fb87bb0f4e53644338f730fa6407492f84411d1a4b943688e7509fe4504424969aa55b31dc8128c6921462e2c60c88d1216629a47548b5d1e4e3c9461691b5202e46e49868f1f1e564f0caff964724ea3bf4aae917311a658e48ce8cf519ee4ab4bf1883f20f2467c79190892c9641ec67f543f8ab63edab86c7bb0e4e5c3422684411fea3dcca1f8e931d0e4354a1656058bee5ed444094672e165814bfa92cd08821fbc8f6949988f252628f4d1e90ee24c8c25f84bb29525d729ebcf492ec24b9ab30c2ab2cc14d2e440934aa4b3236412183c922395a8671385f72d4158ce3dd84472c664962907c98b08821c9ab19cfb92091396e23f8e5aa157555c85596329c074b04701515fa08a432c8558af722bd5f9eaa88e88a0cf419c46b52338bfe234434d92caa65f216c67b941f100e4e22718c8d1091a192ca064e2f91a217dc44d8e2f25953ace0ae8eb2a81f51ac25a95ec9d673acca074f69919a112c7b48e31265d3696534974d293a5774b7bca9515264cc429595f2a70319f49c056a18ac21a9cb5056b78bfe19f43dd8d972d6e55a2922cb672c193f562838fd49c7f234423f864b1c7d49662239259248a5bdabb9d77311993ee623c8fb8acaf16fcb2b92789dc33c7c5a38b509c73232c71c95fd040e03ec770524988961a1c80c97ff28d653328f7c8cb011244ac6cf952ea1a350bc6684f19a04a3c62a82cb0b1dbd395e2ec8e56a5c73f6441992e31fb144ce1c3838d11c55afe6c396beab8b5cccb9892b4a8c75474a31507bac1241ec6744d919b1a36448fa53b586264ed2af7d3192bdd556625a955911c95bfe20696fe9e3b3c745a88a6916ce5474ae28f8f2265539e11b94e69e03232c10880b11e01384e05a950ca9f3506c8cc54c9a38a46aaa0cd41929923dca98bc297262d579e58e8efd2bc649d2af7cc2124ea30d477e95ef2bce53e270ace151c2612fc8585075897e41d2848c8cb009e03fcb8151dd99ae4774b779090a8bb232c07c945ca0eb12ec7a34e31889615ec71854d589765352ae7c5e72b9d401e5859006a9e32c2c53488cd15ee3b7c9814daba8664a4298bc043287553e68dd9015261a53e29f5d5d527d642d498b53039daa4c0c6d54de799a248f2803c8cd15ea432c80356b3aa3231b2777d0471d0d44ee42d913aa073236481c9030a86b1d9caad9328a9f3335ca7c547f9196083405c947ea79b3bf466991bb202a470c95f55078aae541aa15d46b122a50ac4ca93ccae47404c8ca4fbda5321f0420684092da61d9c77b84bb097e3ef2b32cef72cca469ab8dc34f06a65452718c5771ed136ae5348dab1da95c763e786fd2e39424667e90909d0b534cb7d917aad9750cc90c55d9a4ea3bf475a91d723b231ec80a8cd92dde38147f18fa119a233948b995d89b574a347948dab1c4e41e275eccd92ddd53e6b778e05a51238128b9d3b923963e846725763aaa25d8a899d0791e51597e3fa965e9cb7145472d542f9fc650ba953c6991f593cbe46c86e51e5d40ae636902a9e5f23647a38fd791b2216c7eb502b9842334c63b8e0f23ce409463d930d1dfa405495fccd311ae335cb7792bf2112467c81597e2a463158442d845f0d4e3ebabf0c08f20660c14a05929101ee) (q (ReplayFast.packedGroup 6 0x226c2fb945518d2405c46a90252696334c63b95cb15ee3c7c79593c32bfe57bc770964aa0575bfcb8486fd2da6438446897cb2f9a32545c58c1916ba29a475490b31e4e3c948518c2d236a40ac63490171a0a1eec8c0908b19a638a499b95ff27862d1c8e25181ae121bf4b6990e111a217dc8c097cb2f9a32545c58c1916ba29a475490b31e4e3c948518c2d236a40ac63490171a0a4e5c9028cd3168e38a48e2937ca72f23648128c77171630645ae8a691d5223448598f271e4a428c61691b518d2405c8dc8fe319ca234c3ba8deb15ee3c7c79593c32bfe591c93a91c92a225824b258b4716a15f2e20488d2a0573414b6988d321c25c2446c8fd111960c4c5c58c1916ba29a475488d121663c9c79290a3185a46d437e83ab02ba17dc3b394551eb651d4a8f91d520561024469502b992a5f34994975119a640ac441848311961bf42fb87bb2f963e049cb946727fa393c85c97691cb23a2483492630d8e1684ab1872aa0575d3479593c32bfe4cdc8ec920eaac71134ab151819a0a5b4c46990e12e1223647e888cb06262e2c60c8b5d14d23aa446890b31e4e3c948518c2d236a1bf41d585f70f76235490b8fef09061d9c4418f5b1fea334ca8f918111aa234c0ae87bb205643028c0cc952f9a4ca49a08e4f272e5d3479593c32bfe4cdc907964b168e2d429cbd7cb28ce4e5a815d6f92b7d5c26b7f96d321c25c248ee8a7f11a623442fb889b234e4d2c68287bb20565b4c870970923ba232c53f88d311a217dc44d91a711aa31a49a58d050756057418983c1081253948208c952f9a46048e18f472aa2590a8e1cc69171630645348ea911a25d3479593c32bfe2c2c469815d07820eac189904108125f3446a830b204a17dc63b94a329fa5284a9587752eb6404ca4e964b1842436493a8deb238540ae671902b192a466c465830b2da623442fb889b234e2354837856126960eac0ae87bb1e020f1c73d918d2d9e1fa483a904104d2435485697cd244e536c08f817d1f3e49e40f3910b2492499c9ec92550b92171c8ab947b1ce239bc8a04e7b9196015410883c71e020c2cb6988d10bee226c8d388d520de4d2c1d5815d0f7653f4a50907d2082538c13490d5244e536cb6a8125088212fc7fa822f25ca1cac8768e7b1c6e3a2c93597f92abd466e6d28af70d0e112cae58fff1f721fa4aa88e88ab97234444d94fd0eea1ddc6f54da599a623548128c7718d22e2c60c8b5d14d23aa446890b31e4e3c94ba68f2b278657fca36901723724c3458588d31dbe3694b258c2121b249d4b1c8efd19ea33dc95f883710720e4ca8895cb20f2466cbbf5279acae49e4a938ed10b8e3f3283ec8d1113653f43ba96ed119617dc18d90c728663a3cb2b927920fa3b4479d861522d940ae20488d2ac872e2c60c8b5d14d23aa446890b31e4e3c94ba68f2b278657fca3690171616234c57b8edf168e3694a78964b2aae3084b2191eb20554776469840920115c2668288d302ba2e2c60c8b5d14d23aa446890b31e4e3c9487096d311b20f0420494e5192a09a4b7f970911964604ba68f2b278657fca3691dd171630645ae8a691d5223448598f271e4a234c87088d907820574a72970923025d3479593c32bfe51b458588cb14fe10241d5831320825b4cb7f97cd08020ff464a82431fc6339468285f70ece5154994966323aa334c88d836d2c7e52748cc964b184247ac9f58e0f261a471c8ce97e3233e422467e955d1dfa479ca619557168e4c0a8eec8d518d2405c8ee88d9081205741e083ab06264104b7f97cd0f76422c440830b08020ff4b7f88d904860c4c1e08f55075605742fb920529be4f5c88d94b72a2a0b847ab8339011649b49df94db03fa554488551dd99a6581486c91d9ac96475e5a38b50a117597c22091eca3033c048c090d4ae13234c2049008a38723548128c7718d22e2c60c8b5d1d5223448598f271e4a2bdc78f8f2b278657fca3690172372334c8e1830b0bee528c1d588d31fc60c4c20497432a565c2464a8b472e66404c77e908b232a475cb2191d92a22477291ecfd111a5469e3b3888328bd5bde8af96f7208938a646a8c692c8a5812907c8d919ca3f8cb6d560591b233947f19638a1c3234cb6988d711021eec87087712c0a1f94b7f84091c2a47b4a5484bb2e5a517cb4fc78926655816b6990e111ae234c80ec77111021024b7f935d1c2a53f43018605295241249c8878727ed438646b97731fde1eec44088d32dfe438480e918d0fba23640ae84090dfa3f44be688cb23da083422084bf1c2a534cb7d96cb10d64dacb028f9725be50ccbfa935308fe192c8c7969ea03b4384b6996ff11ae5dcc7f787bb19a22e2c4698a691d52102464a901d119629fc106808f0dfa5ed49078e29241e30b446996d32dfe235c20486fd2f9a428c870901d1196023c1068c9508020ff4bb9815d1fde409463b87bb110233445c58c1914d23aa42fb934b20e2469c8be976111b2224c44b8c692ec62bdc78f8f2b23563c948da901723724c3491e96ff11ae469c634888126ae1bf43dd97b511a6102464a8b8b265a5f54b23532d91ae4d2c67285f71fde334425f8f731a0a1514b1c932d08fe192cb4f523da9ae5bec74287c526d648e41708b4725be5b1caff964724ea3bf491e844108ba4b94bfa969d1c86149cafc4e2996be38a446984092dfe) (ReplayFast.packedGroup 6 0x339453f8b8b14d234149ac88d907d2232c0478a7f0dfa29a43b394752a2a4a447d4823b2b3a4e44ba8559d91b2334c7f6920f1d164cc48af535998d2591c93a91c92a225bdcb044e85adf6534c742936b05ca0b84a19840907fa3e5c90c81fd025e0dcc9ac5391a72252a2b68d4752da13fd646983e91196023c10686fd0f76235490b8fef09061d9c7fa959d28ea547c7d58e0729d64a447cb8e8b28ce4844a114f8191b20c4c1f488cb011e234c10681372dba3e0420096bb07864ec492d96bf2e524b4c1b783fd1b7e0754471830527dd494e7e888d2a0db5bfcb6990e12e1241b4466952d24a65a54047830b11a608343dd868708963ee47ff90491cb6023c185820d28d612fc83a92911ee63f9ca7e91d5113652ba72dd24b203213c446a8ed320de396c6cb90b124ce3a24a3b8ee5291a3a3c9e48e8d27ce431c9a794dd214e43b272dc40911a55a563dd88cd0d0e112c7dc84b527ca5bfc28088cd2de63ffc3ba9694a4a74384b84906d119a54b43dd868708963ee475388cb096a494c72d93e50a36410c4ce88ad2de64c143f4870125e63e947ec92c125c6211c2ab8547225a5562821d06d119a232c25a93e50d0e396c92996d321c25c24a9687bb08963ee475396f3260a1fa43ba8fa529fa211c821506dae121eec87088d32da641b49858f03041a0c2c04796ff1cfe05741d58dab25b641bc99080b1016a50ccb9490c7024e43b4a6d8ef6a6435b4c836930b21c25c2478196ff1b564b6c8128c770f76365c9908c69171630645348ea911a639fc83797a72e9a3cac8d58f2520ee42fcaff946d202e46e45af8d052a42338c53f808f0616083464a8f9725424a44a1483fd080207f423094af2a4a2d1c83591cd16a22d9ca8e8c2121b249d4b1c92bf19a65444bd694c30c061814a54955720924f64a7850ed8f76110470a92e529ce424474590ed2fb209fc14283a0a0ef36acb6990e12e123c0cb7f8e7f011e0c2c469820d261641b43dd907725b641bcbd3952107560574047830b041a1eec05880b528665ca4749811f024e070ca8a8fa9215a110470a92e528ee424482750ada18e4d2c7cf8561113617dc3dd94db2fba42b423c972d206a51f4a1086331c6a455a83bd291285241dca929022a0ef5b4c836934b19a64384b84930b1e065bfc73f8dab1a0a2e2c60c8a691d52234c96d906f2f4e5d3479591ab1e4a2c2ca908ce30f76365c9908c690616083464a92a12a1a11845a396c716a257fca3690172c72436483b84410e0638549ec92e529ce2bdca2e93a0a0ef1eec83b87eb1ee63bda83bd6d311361eec6cb932118d24b6c64a8c1914d241dc3bb962cae5302c405a9226af4f57b478080b52f4e50ca6d5d0e111a65b4cb848f032dfe39fc047830b041a4c2c64a906d171630645348ea928d612fc25d940f20ea3e5c948950d28520ff42008b0b2e9a07f45a3906b1e563d8cb638b512bfe51b47f3952119c636ac3b395bd2e5253f48ea95149b5731a480b8d052c5a2d7ca578b6723aa53f4a3b877529ce36acb098cd328c558b6a908ce3061617dc9a5889b1f9e5f74a518cd329ce536c7ff963922562bdc86c93a1a6de3b7c82254af86165704a5793a12a29507e972844d283e408c23f818f2c5a13d273fd30b20115c7e440971f2ce14c863b38883264252a4b384f03a616402446552bf9dfa3ad48e48fa1257d4b6e3dd88d509061d9c44193212b1a59c2985c40911a541b6b84952d21c13f9e46a92170d8e56f2b84d6ff0f765c24466868708963ee4b6988d10bee55447f38fff2fb93f9e7f390a3171630645ae8a691d5223448598f271e4a5c24b0f8f2b278657fca368c2d266e5754466844b0dfa1eec7e396d31a0a5dcc6698ea715ea17dc870906d0812234a836cc952012483c7148a7f2c9651547918893112e59627f3d6d311a25c243dd88cd0d0e112c7dc85f721c24d047ff95512fb94d0646893411a0a2e2c60c8b5d14d23aa48598f271e4a587c79593c32bfe51b4bb98cd311a6102464a8fe720da0c2c46885f7119a4d0446c840907820c4c12187bb0d0e112c7dc8ea709061d9ca2a924b2d2e4c2c8ea8893112e51ac7b493012a2a446c96d88471d5a3b440428fc1269a3c0c027870920364fdc7db8e7f24ed41b663490172c0a4364b258b4716a13f9e80488caa6831eec466868708963ee42fb88d5242e120c4418f5b0d9e1b1c985934124ce3f9c727906d20c95c26b7f96d321c25c24815923d11a24d2c669889b171630645ae8a691d5242cc7938f25214630b48da86fd0bee1eeca2a88d518d2405c6828e412da65c248158d05171630645ae8a691d5223448598f271e4a428c61691b5113617dca2a8c69202e235481290e12696334c63b8fe32f9632548ec86fd2f9a3f8c68290a3185a23442fb8b8b1dc2204c83a8f470882552c86190690b7e4ce28ecd74d1e564f0caff91d92bdd39066718e410812234a720cc952f9a4f343f590751e8e390422095510f9a4b9457b8f1f1e564f0caff96472c724cbcba3868d1c7d4f3664a8ce31a0a2e2c60c8b5d14d23aa446890b31e4e3c948518c2d236a226c2fb945518d2405c46a902514fe4d2c669885b0ac231dc46995cb206239cc57b8f1f1e564f0caff964724ea58e49e68cf518f620e4636907924be5822770cc9518322d745348ea911a242cc7938f25236a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fcaa44dbd9b7a233cb8488b3098217fca948dad11ad5efe46c83c1269937b6b8488cf116613042ff84092a5136f6b848dbd1bda233c33e85ff2f7e1bf4a2557bf898222cc2ff95290f76365c46897ad296a3ab437e94972f7d37b66de970909825b4c45988cf0cfa17fc4408fef22fa37b4a29972f212a58ec46c96330b0e48a418482a52bca3dccb96903508f2513c43993091da23a04b27923922f618947468f4505d21fcc8a84ded898222cc2ff95291fde2344bd6959506120a940478ded2e3a51fa8a8c7ed22a15c76bf7971cabcb182426088b30cfa45f4bf795691ee611e4af24dbdae12232c45988cf2fde5c72a3fc8d106120834a3f95c11b79389671297a121895bbe66b96ef1c0a45cc7d0919d19ca5faab6ec08f07d25b72945c8d107d2023c10694b529ea3ab47438e9124f55dbe5af8a6915ee3c7c5a88b6711a22334a8e960d1e3a3c5c711976e9e5b29a478f8b5116ce59bc796928b1e513a8e53f8b5f14d23b7c5a38ed511a23a8c7875709ae12233a839c84d0d9241ca7fac9a110e542de46a887f216d598e3b38e152cc541b677e8eb52c225bfc70257098f765c2446984092dfe3de28ebca692e9a475a929ce1528b1569624195a4ae135bfcb8492531196023c83686fd0f76234c7fa90e1119a1a1c2258fb910b655447ff8f731d125b64a3a951f0dca49a4a7593890e825ffc3888fa4a1c33fd4b8488d324a6232c1068a7f20da1bf43dd90e12da629a47e297052df6534caa18b0b2e9a588c64a931f1d3602c405a936b2da641b4b8488d324a6232c1068ff51f8a409463b86fd2e0a588c98f87bb1b2e5f3464a8a7f21c250bc9a597b520322d7cb658d0515ee338c5a391c8a6d7334c682936b19c62d1c8128c77185a428c5c58c1914d23aa479591ab1e4a46d463490172372234cb638b512bfe591c93a9639257e33d467b9511107220dcb04907923325bda9b5d36b2811588e20488d2aa875b4c836970911a6494c465820d1fea3f143dd970529a61bf4b7d90e114fe550c2008c95263e1e9c74d80b1016a431c8fb943326d6338cb1196d320da5c244699253119608347fa8fc50f765c14a6986fd2df6550c74d90e1016a02c486391f728664dac6718d97263e5f3464a902514fe31dca17934b2f6a2d7c682901915ee2d1c8e4562399a62d1c68283fd24de2bdc72bd5511ffe3dca937d02518ee31a461690a3171630645348ea929923c948da9017237247144698f1f2d8e2d44aff964724ea58e495f8cf520be5444b1f96091e2e5bda80cd7b50d0e112c80c926f24ce395a8e4cc69185a428c5c58c1914d23aa4a648f25236a405c8dc91c511a63c7cb638b512bfe2d9cb23927523925444b0496f72c46547274dc7bb0dfa1e9ca6988cb2df6216c469808f041a3e5c93494eb2522519ca928e852d5a552474d855724323d5c1f4973f229e3fcc431886b1cbd5c16b69906d2e12234c92988cb041a3fd47e29025214630b463b90e1171630645348ea928d612fc25d90751f2e10241fe84012b7a07f45a38c9518d24714a648f25236a405c8dc97e12e0a5d34b6395ff2c8e42ec5c58a691d52234cb84925311960834a358b47238a5c14ba696c72bfe2d4458590e107fa10047cb81fd2fc25b4c8368ff5097e41d4ade8c69185a428c60c94c91e4a46d480b8409192a519c7e29025075629fc63b96fd097612fc37e87bb11024d2c9098f351d1252a4784854508fe137483193492fe95bf66698d052bde5bdcac0919915ee2a54549816f02065c3a85dcce321762c2c64a8b4714fe1bf43dd8a692696484cbda8b5f1d1252a46828fff2dfa2bdca7891932c1142ee6698d052c715c8e53f88cb2e665c8ab7bca692ded5c1646990e12e12494ca3583fd0802232c1068f9703fa5f84b69906d1fea12fc83a95bd18d230b48518b8b183229a47548b4729923c948da9017238a102464a946709763f141d58a7f0dfa1eecb8288cb011e08341f495f7026e42ec71596dd06265384bc596bf269652847f694a32e2a3d5c6df912b205e55c2b82cce32e0a216c37e87bb11024d2c90997b51d1252a42ae8f090a8a21d4989847f20c6441c9a48e8cae0b334c68296392c8e57fcb638f1f1db62bdc54a8a9308963a9c7ff85330a6a3f1c7b9970529f95f86465820d2fc13f163dd88d311aa120c3b388832a3e59c47cb8fc52b195d1eba392e5088e507a742c47f0a5613d2aded2992b793fd692988cb11a65c24b698ff5119a2e2c870906d14fe3a1464a96db1616100460c8a691d52587c79591ab1e4a1a1c682977319a6432c57a820d07fa23641898a691d523cac1f48fe319ca023c09b90bb1c565b749d8925b0c9e58fcbb48b4726563c8c78b96c7208a55fc87256db985a428c60c8a691d52587c79591ab1e4a46d44668d0511b25dcc66990cb15ea3f8c6728edf25624294aff93372db62d1c8224e858812234a7fad70911b20fa492988cb011e234c10686fd0f764384afb831307563fd474296d32e1241b492988d921c20eac7fa8c2d21462e2c60c8a691d523e04ba68f2b23563c948da8b0b11a6232c1068a7f0dfa1eeca3584bf09763e5c20483fd080207f45a396c716a257fc9ac958123322bdc54a8a9302de1364081970f249a5c629acd02518ee428c60c8c2d266e57548dc88d308123254465820d168e0eac46c83131fc6) (ReplayFast.packedGroup 6 0x572ab31cc691c06428c6168b8b1832233c46890b314d23aa45ae8f271e4a46d480b88d30812325446a96ff2cc6235c6698d052c0a591caff93c3168e4712956cd052bfe4cdc714566399ca235470188cf11a25bfc46984090dfa1eec7ce8fd114fe3254b8490931102598c6828af7255a3344845939726b9497692e9136a0e71eec46797092126112c3438fb920e53976466868708961bf43dd8881109a15348308f1b1cb942ae44091ed1e915ede37e97b6a3a329fca788b0b15ee233453491d1283642aa73acf572cc141ce4409072ade7583cb795073909a112c3dd86fd20e639d49215663919e1a1c22587bb1f72598a701c8cf1c06120c6f688cd08963ddc70188cf1bda233479f96ff1c06233c4418ded119a1a1cb84909311a607c4925905d0ec62344b3881a5034e23642048e1529aa3da486a8f92a4975c24b7f8e03119e220c6f688cd24961a1c84994d5097e1d9cba8967111ae54b49a04f9387823e4a8d3c92b1c264a4c74a9636a04f41d4b764ded9bda59344674ded9bda07d4b844ded9c065c244698ded0352409c3b181a5034e435446788832126469c701970911a637b40d490270ec6233c4419093288e5f94206945f1c2a5d743c29482a34f235c1d5840d26ba59c48c697bea04f234c6f69709204e232c70188cf0352220c8498767234e5c240d492d92542235a8d3cfef11ae54b420696709c27384c46550279c061f043b384b5204e10244694ded91a65c244968deca8c30214b4c4ded9bda23444698e03119e5c2484988832e8937b64698ded28c2236446888d31c06233cb8490931136469aa30c8d32e1224b446888d31c06233cb84909328c2226c8d35461ae12424c4678e032fca0f04469815d0ece220c121840d28be4d74a3091d52d3653946dc8dcaad37233cb4d88d69b7336e4b3351d195ee29fc5348b0b29e25c8c8e84e039c0659344674e039c0624b4b84545b9da2516a6f6c92d2e11380e7018ded0f765bfc7bc4ded9bda2354467969f2d564b64b2656ab8f76233cb84909311a25aac83e88cd08961a1c7ff8fb92dfe5544bee52d9861641bc3dd9709125606940d392932866435496c950ca0fb5bfc83e83c71c0637b4b5596b714fe34148208ce3119e23449a5964d0f763254b84938103ea369457b844b0d0e3ee4aa88f46a70341f41e38e031bda5aacb5b8a7f1a0a410467188d11136233c9a58c952b9653f457b87750eee36942609380a0fb5bfc4678e032c9a5c2483e8ded2d565adc7808e9114fe34148208ce311a24d2c64a909303ea369457b8fff2aa25f7283ed6ff1c0637b4b5596b714fe34148208ce3119e23449a5964d2d3e0c2c3dd8c952e12424c83e870921aa3e7474981f303ea5f7493c8da52aa22bda83ece031bda5aacb5b8a7f1a0a410467188cf2c9a0eac468934b2d3e0c2c46a906f192a5c249a681f5231a41f4ae58af71b495adeb5b91dca083233c701964d02ba37b41d588d12d564d2cb4f830b0f762354b8483c106265d0c82094e52dfe07ac0f981f504d23e748ee9501119e4d2c18587bb2e12424c7498dc72fba3e7c22084bf1c2a0d3c97294772a2e03fc6de5501aa024f9a6dec04f1d555aae46788d11bda5aac6f688d906263f8c1e08ce5119e380cb268b5d14d23aa446890b31e4e5a7c18588d520de1eec64a8c692e1230641d5815d208236f453f96ff03d607cc0fa8f9d17163c9468294e504d22d1c8e293c32bfe51b480b93e523aa4074669963921b2592c5a891d700aa3b6c7808dbb2026487ab55c8cd28865bfc9a053e591b2090c6e58db32a2954066d995012cc15c567c297149b7b233cb26815d11b20f0418983ab20820c2c3dd9709096a5364a7285012dfe0ff420081e504d236f49f292e52d5645d4ba1844d08824444a6d8db32cc24e1ca39569f9c064024465501da11641c26f6ce030f76233cb84909311ae2204b268ded0ee25bfc80e945f22fa38543f3975d2c6e5a7cb964ded9bda233c46b97731c0659340ae888119a2325463488d52e12424c60c8a691d520c2c95088d116ba42cc9a58d052dfe07d40f581f307fa100479388d919ca45f45c583c104863c94b4d935d29be5d849eb87772d5e545497a82e1267a3f446d98e3914fe372ca6b84bf2b622bdc78f8f2b26c657fca3690172c724364b2595dd1e4656045499013161603448fa54d791b20f043dd86fd29ae1cd4b86898b2d9a42bca169450a5430c2c46788810f765c24849892b034a069ca90808f21aa23643ee8f4923aa545411e92932866014c95092d9896a4b626e5c2691b9536f625a88d904860c2c46788810f765c24849870904d25364280850725ca5cb422091ed1e924754a8a8db31b97372c86a4ded9c06402446556b7896a233c45996b6addf31dc8129274aa1b54349f34e03919e5c2470181f52c99380e20488d2a5b35c24495950d119e023c02980e925b2147497250a19d96081c75790a0afcb10244694dcb9b965f92921c54d0d0e499c9218e02acc741ccbb14eb19d62598aaa7cc772a9d3fd67fa886cae2f1dc444e96ff2e2e5d12a17d51120db3bf48368eb5285e3344b775709ae12233c33e85ff1bda36f437e944a9b7b233cb8488b3098237b4b5b88cb0bfe54a40fc87bb11a208346de86fd2b2a435c7e194971b8623548c39579011e5b2ca7584611c4a2364a92885b1c8a)) (q (ReplayFast.packedGroup 6 0x5e74097973928ce07940e8864f1bbe4dfc8315799a16617dc4408c95231630b49418c6911aa31dc67288d916ba592c9e996ef20da5444a8c95571daa4c0cb988a7f1ece5e648f6579d87d217dc4408f672a1e47b4bce86372e593d9ea6f97612a1d3bbe94188d511b25dcc75895511dde525430186051ee63d9a777c15d2cc64804468808f041a53d4a1983e90812545477790930c061814a5a8dd51ee6556c1ac835527ee5eec9ea826123815256468808f041a53d41f4854d0d0e2204b31920122fa42048308ed308f247b493394952ec23ab497a8d7b22063a1c82395a2a383546ca874eef91a2023c10694f507d21a1c4409663240242048308ed308f239b48f697612a1e35ec777518badfe236446a92832316233ca9088d10d361824b3191c1288623346e688d711023aca8e0c67d238136de46b83b51fd9462e46788d92cc6234c8c588d911aa4a0ca9088d10bee598c12c83c10616090c4408eb1119a0ec4ac4815d2f7641346db9450a317373446b4eb1910217dc3438eb10a9a11e4b9687770c4a18b47fa54cfa8a25eea759d6631b9a235c12c83c10616090c1d88eb32b124d348268f37a8a2537c79b5283a50622cc46592830966235446c94cf2506462c46754cfafde573446757ef91a20fa435084b32cc648043e79781119e17fc33e97ef299e4d7c2048587119a420c7b983b11d2211e477d9207282e07d40f781e92c62394c1a48e872132465c8c7861aa317232c25986092fde462ca94858708123dccb7252ada40e5eea941c8cb201210244694eb18bee45f4bb14ff19fa2234a872d1ad21c95e3e185805504b25e3ab72c8cb0d3a12ccb7287cf1dee3fc498356658f6e1d9cb325165985a4592bafd75f1eb61d9c3db87e72c6e3bdab4bc8d1219a478e8f188d0a7bf339446c88d719a63f8c8728b4727bd3ee6343844b0f763ee2907cc692c8d512e37e944aae1314fc7225663919e5934b3181f52e1149762309578a18b22cc8be5663ae12234c49696629d9f11fc767522da51a48b27ded4452c6d598e46996ff2cc61024701c7bb1ef1598eb7f9709119e424cb3188831c061d9cb384e039c06428c6168b8b183229a475488d32e123ef45a394c91e4a46d48e288cf2cc6220c3e096ff03e607ac84984090ece3f4464a8e151dee5af44658a7f0dfa341425d808f28ea5a4c86288d719a6497457b8f1f2d8e57fc99b920f2ede42cc318951d2ed2136c54a932aa4bb233c24187c12e12424c343925d2d2d3ef646788d32cc623447de888309061f04b7f8b8b2e12424c2048767192a5af437e8d05112e3ac4b0d928319a6235c70190a3185a306446788d1216629a47548b5d1e4e3c948da92ad112e233c24187c12e12424c22586872d2e3f847e392771f7e3bd429385470b42498a956caf71e3e3cac9b195ff266e483cb258b4716a14a0e466844b0d0e5a5c7f08fc724ee3efc77a85270a5a151c941557187d2023c0289570acc723548128c6918ee5bfcb8488d303e607ac5c58e03214630b44679093183229a475484091fa232544658a7f0f761bf47ce9663011e2d1c8e294c91e4a46d480b92ad10b64bcc9568c691c06428c6168b8b183229a475488d32cc62d1ca648f25236a405c8e28fd114fe232c2048c9508020ff446a902518ee5bfc467907311ae334c682926f1a0a41cc66988d7255a380c42d8c69214630b45c58c1914d23aa446997092cc62d1ca648f25236a405c8e28fd11196023cb7f84090dfa1eec7ce8a7f192a23548128c7703e607ac4679093089655447538fc71ffe3d1c7448f732fba3d4437294fd0f5e51d49e28b5f271222549ea90cd239a59648118b0b298a52748cc95ff22be57ba937caf71e3e49bcb638b5119c657fc7f183132e8657bcb7b8edf1e2e2c2c99890132f694bce4668af52ee6587caa88fff11ae334cb638d051e8e3a247b997dd2bfe4bcc37287af16be4e249ea8f1d204657babdad4e11d1541ce9568e0310b623548128c7718d2428c6168b8b183229a475488d32e12598c5a394c91e4a46d480b91b9238a3f44465808f08121bf43dd8a7f192a5bfc0f881e503e607ac46790931102484c3ee8fa120e64d2cbda97ad2ce25bc4bb08d0515ee2d7cbb78f1f23925824b638ce318da57fc40b96472bde5764668949b075647448fe92192c6e1e84b1a85c11f314ab66348e03214630b45c58c1914d23aa44698b4729923c948da9017238a102464a96ff119e4ab44698e031fa2232cb3188d918d2428c6168b8b183229a47548b4729923c948da9017238a29fc2048c9508020ff4b7f8de711ae334c6828e29266e57fc85296c723ae3b6c09b83c32662404c96952adaee6587c46b8cd32d8e4ab26f3cce511aa409463b8c691c06428c6168c1914d23aa45a394c91e4a46d480b91b9238a3254467970920e6341457b8f1f2d8e2d44aff964724ea3bf48368eb52a225824bb796f7037a3b7c78b8b0b152a2a4c99890130206040488a8de6acc75bfc46984090dfa1eec7ce88cf2cc6572c46788d308122344b31934b2dfe380c68288d518d21bf43dd8f9d1fa229fc64a93cd0fd23d1caa895311f9a16fcb214fcd91a2158444d86fd0bee1eec91d8fcd22de553489f8e232892126c77f8ef8a79b233c469840911a24d2c46b96ff1c0634147e88b8b214630b49e68fe31dc1572e46695511e8e) (ReplayFast.packedGroup 6 0x30b464a8b5d278657fc8d68e672c96596c8b2963923625464aab8f2926062a5426d8e58ada3233c999840911b2462cb688409231617dcb7f975eada323441f4808f2dfe1edc3b3975f1dee180c30284bf2c6e556c8f686cd2da24572777c25907620574826935ca667233cb2688cb23161d9c3db84b50f9e4cca941c7670f6e12d43e79332a3175bfc467964d23164a0c46a8ce511b229a47548409192a3bbc7d88b0b2e9a3cac8d597ef1dde102433e85ff28955fbebf7978514fe4ac4b3188d1011e0834a7a97ef08123f0cb31920111a2023c1f484c10bfe431494585ff2aa25252945d28b2cc60ec433e85ff1d1e07a4b1891971d5a463ca4c927aa5174a4c94585870e0e48aa7e1d585230e3f0a958c8cd15ea432caa88edf2562366c75185ff29293a8e46b8cd31fc6341475190e49bc723440978de31bd2440a7b3c8d1011e0fa4a8a92912a0608ec7b38e8b05564634bb68f3d06b20e82777d283081232548c58ce511b229a47548b8b1dde235c6698fe3168e4714a64951111a22d7c682961f1a0a54445348ea911b24a0c7778b472992471446b8fe319a62e2c2048c95231633947f8815d1a0a598c46a88d924024a0ca8888d1011e0834a7a94331dde235c1d490cb25aa102480452d594fe5614182830d25aa5c3a7f8caf71e3e5b1caff90e52ede3fc453f561f919a2bd4b0f96c716a257fc5b390e5284a54747c7954121523fc4a44558591ae0c4cba192012866083404783e92a2a4a44ac2951b2ea954465348ea911b24a0c7778b472992471446b8fe319a62e2c2048c952316339485995112e4a233457b8f1f2d8e2d44aff8d0521ca54748048a7f2dee4cac76f933120262c2c09b9114ae4b2364a8883e914d23aa49418eef168e53248e288d706263f8c6698b8b081232548c58ce521965c9457a961f2d8e2d44aff8d0521ca411476f8b0b026e10049d8925b07fa58fca528f16ae4b432c9419511041a598c77788d70752235446c920102ba3414b928305061a47bc53f92d5252650240588f6cae4b235c1899743041a023c1f4966307521024900951520125614b9252d594d23aa4b3192831dde2d1c8e28b8b081232548c580b525aa5b8c0698b0b2e9a475c54991992d8e3d8caff93dea3df057410688d70752036c06b92d52e1f4a4c7b6c3fd1eda07f40b7970eae4b4a4ca0480b105565c948f75585847605741f4904704c202d47ab8e8b29ca53ac1fe9585068e36fc07b92b92fa154465348ea911b23bbc5a394c9238a235c7f18cd31716102464a918b19ca4f0caff951119ca236477788d71fc6334c2048c9514d23aa45a391c5278653245c595ff23163754343966325062354204918b2aa2432c5348ea911b23bbc5a391c5278653245c595ff0bee235c18983a904623f8c6698c9524023394ba18d0521ca592c5a8974d07864c74384826120da29a480994a5210d41b67ab906d1d220aacb3094750eea3dcc6f58e4f10c6418c82b864925d242a43e190871f6a29fa836ca691d0e487c74993311ee6421c9fb87cf14fd3756b0f8b512c963414872551195ee3c7c5a8964b1a0a439296fc0b52dc53bbe5c58eef25be2d1c68288d5204a31dc6348a691d522bdc78f9753231642fcaff8e67202e46e4b3188d924024a0c468808f041a53d4a1983e916be23342048ce52a22375457b88cd2cc6102464a8c2d18ee4b54b71906d01b63a7453f91d11e3a308ca8c965b23ce50ba6ead2931d0e546c6ea912b25ea5414745551191aa409463b8c6914d23aa478f9753231642fcaff8e67202e46e4b3188d924024a0c468808f041a53d4a1983e916be10246729515047641b4949951b1baa5414a87506d94d23c7c5a88b672cc623542048c95185a31a463b90472dc6584c585951d1dbe4f4cb77906d2a225464aab8ed52e624a3498152df9dde2bdc4669663076222045c5928311aa102446c92010bee42cc6828b4725be5e6497d937b2f3a461caaa8b8b1dde233457b8d05168e22042fb92df2f32236446a92832cc648041d8840921664bec9bd979d230e4a4c106815d0bee45f444086fd26ca5f34a35963721563db42a28631287154166c59504a6f74a4c106808f07d20574097937b03a23a1ca8d864f1bbe3b346bd579d91b22354941840921664bec1f4808f2a2a08ec10695052f3a543ca3b8e14aa0b23548128c7718d229a47548f1f1e563d8c8c596c72bfe399c80b91b916a23254616928319ca2364b999505026e5afaa82cb0b1dbe41149e996ef20da5444a8c90092e454bee46a902518ee31a45348ea91e3e3cac7b1918b2d8e57fc733901723722d448d58c95185a4a0c6728b5d2c964f4cb77906d2a225464aab93031b123634b9895fd21ca334497d95051da94bee6c68d8911b204b488a530394d242a4794900914fd5e6646a902518ee31a45348ea915ee3c7c7958b471ec6462cb6395ff1cce405c8dc8d05216646ac466815d2cc60ec49418409192a30b467288d9208e02d496a96e316160ff42008edf2f320c1406d80d314fe2a4c995951d27a65bbc83695112a32555c8ca9303163a2c7cb9892fb1afa2d74bd28f5721ca0fa44718cd1062638340dd8dff059e4a52bccd663119a00f474788d5204a31dc6348a691d522bdc78f8f2b168e3d8c8c596c72bfe399c80b91b916a217dc440928311b25e641f4808f041a))) (q (q (ReplayFast.packedGroup 6 0x58dca548545240a42ac3d096b51ff650429cfccd321e6468475291bd233d404e467949111aa5b4cb7f964d1fa229fc4658409192a0ff4200815d235a2d7c468902518d229a47548b47238a31dcae78af72ede3c7cb6390552bfe5a2c9e996ef1dfa3ad4b08901518f65acc8e892df2026233cb6996ff2c9a3f445a391d11196023c20486fd2f9a573c42d96630fba2204909939f097e58dca5496350a8a4814b4690ab0b821e84b0597371ff54e7e46796ff2c9a1024ae7921311021f747e88b4723a22bdc465820d011e29fc37e97cd0f76216c9b28ef729a65bec3e6939f2a6211042de92e52abe47e4434914d20721fdc87a51f9ab9e5b4c3ee808f2dfe598cb468f492dd25ab40f291f8a73f233c44095cf0fba216c5a38a6929523a24b46855d273e4c4cb019770a027334caae91cb233a3a948cf91bd19ea33dc82f88370726404cbb85641a4d2582a7fdc7190e262012ba3c7bb2b9e4d943e69746ad8b233cae796d31ffe55447b9964d10b61f74ba087050dca460c8be94fd28ea1fe484991d52a2a5e2cb62835d1ff54b7eb3192df2c815c665a38b5f24ca30b4467960d25665c62b08d61123964674b3d8ea4ac835904b3151adab9e235c7d08cd12da65bfc5af88d1292223548128c692cc60ec45348ea9168e53248e288cf18ee59340ae8409192a1eec37e8fd12f9a484c4658a7f2e82023c1068af71e3e5b1c79691ad23c64c44ae751e397165dbc8f1946f06165484b458ce3261a471c8ce8ea5233e46f4aae8efd24ea52b48f591d1281e57b402a94151dee079c0f9952529ce5e1c78291cd2b0e5a028f1ccd118ee40945348ea9168e53248e28af71e3e5b1c4688a7f119e232c5af8f2d2b9a5a2c986964d2b9e235c7d096d32cc65dbc9e996ef1dfa4ee48ce8ea5233e46f4aae90f319c640549008c7b2d66474496f91e2ac8348048f15013a662404cb0c8e8b05ca5902b84d7092a4a55227edc6fd2b9e216cb3186871ffe55447538fb91e8e3a24b6c8e950dca3f6c38993890e8a53a48c387c508c249a4a2b9469016a02c474293cf2526489c74685331d5a3fdc417900aae33428cae85741919e573c7ff95512e825c62a48d6ff292159ee8cf91bd2cf643449515491919e5934ae788cf2da610243db87671dee12fc83a95bc9af7467caae91bcab4b1a1c22595a4aad35f3cab450d1a1a2334a95dd1db2575600ec0191da9b2346fc73050a598ee409479757c38f925f0a6cac20d1c25459e4669663076a573c87d95df08fe192c021818f2f0e519c8b34f2fa14646e270dcc2d2bae386aacbc23d252542368469596ad6730b4b594e1ba1465fc2ac8d0252b215a86b778efc9c3f387cb504e179c2e386c7975803af26600c6ca567b99fe59ea8d0ccfd234146f667e967aa3d7308c8f5519d9a0a4672aead5d52379405e80b91bca37357548dc51bbabaa46eaac8d59123755776aee90a4a9f353e44684d899b123642b00d60111a53b3e76788cea5034a0446555f7834a57dab96c6052e59360e6c18d7aab9b46b473350559ec6399aae7d6d32b9d58060fe9600adef2d1c5348af71e3e2d4446696f7119d573eae788ce9afb2c7458f8d7d20a9573eae795cd29221024b26571191ae2a54998901309b25c4285fd4f51d0d573eb7f95cea49f2344106808f240253d4a1955cfab9a573c701533387ba5f42baec6872eba11e4840518b913a17dc7fa55cf8812234a806d00d2b9e3a32ae6d5cd2c9a233aae6d5cd18ce462c63b8ce511b2598c5348ea9266634142048c950ece1edc92788d116be5bfc85f96ff2666493c468820d011e23641f4918b2b9a10243db8767119e120c4418e3d227a50ac77b84b509765114b1b955b1cd24fdca3a886f27aa381ca7590931e6a5704a8950bf919a2bdc78f90bf2ebe235c66988cf1fc654b42418883185a3ccc86b8ef7171612d4ba995ff168e29fc7338f1d202e4f4cb368c6d2a32474496f8e51ad76478abafc7b70ece233c77b975f1c7a180c3669636a49f462c46c95cd08121edc3b39663249e235c46783a9062654dc24188831c7a17dc79996ff26ba5af477b8e69112e58dc7288e4f0ab65114952863120b54a96adf934d0e12586c952905722d24a7c746868d0c4e49dc22b85e510ae175a927d18b2b9a1d9c92788cea667232c2049008ab9b5734999966311b248048c584090ece1edcb6888d7119e08c41d4831311064a0c46883e9011e0834a7a8de328665bfc4928ef7096a12eca81966326661024b6888d923161d9c3db96ff1dee12d494188d1011e0834a7a95850dfa51d2a81c8cd288a556ca3a95032a2a3d9c15c9093224a0d44a5a55cd91a622cc26095cd119d4a0eb3188d926665b4446784092316235c6e690d717163414441848306260ea41188fe319a61edc3b38ce50bee42cc9418a7f2dfe5af477b96392cc64ccc20496d111ae23648c588cf1b9a1d9c3db96ff1dee12ec44185f72d7a50ac9418a7f2166435c5c58d0509060c4c1d482311fc6334c9008ce51fda592c46b83131fda47542fb888309061d9c343948121b65114bb290f120ae189c31591392ab616442cd82b9057a51d477592e727fa543c1088351009a5c02b25caf72c960834318976920b6519c8c7919722c958e64668af50d0e5204878863106e6592a8b2d2931f2d592e5a38a691e3e2d4475494c9238a) (ReplayFast.packedGroup 6 0x2332a48d5511e8d452e8a59491119e46b44668e171ce5452eb31914b2716232ca4888cf2b9e5b4c9a591ad204e059c46b83a9119a0f0c18983a12dfe37ac3f590752aa25b4cb7f95cf2cc64d2c46b8313075217dc44d8f732fba5af496184791f165c6c84c4deb919e573cb69889b235a2334a7e87770eea37aa813d14b2cc6524446795cf2da64e2c204934b11ae08c464a902718d240945348ea9168e47148d68af51e3e5b1c4668b0b21963ffcaa894431dbe3dcc5c595ff1b224f4cb778efd29d2334c63b8a691d522d1c8e28af51e3e4154b45930d16163b7c46690cb1b22598c46b83a914fe232cb6988cf0bee42ccae7889b0d0e3f8c18993b9233a5f8c8cf91bd21e6405463d96b32e464654aab93312e22401c7b08b5d1f0a495c96354e99c2e3ee4744538b88124022ad2d1c72dde35ee8ce8efd1af65f8a813d6d3119e573c8d688cd1106409cad24d9998f64054b7f9610a5134a248d0d1bd23423662a48c8d1235a233446795cf2cc6216c7ff95511ee652444658409011e5bfc37e8fb9271651d474496d924d21b9438994e8ad8b02d48665741919e573c8d688cd1ffe55447b986872e825b1484086e5230621943fc9154a923233cae791ad119a3ffcaa8885b08be38747dc8e88a29746b446a88cd0f6e5be28d6c8cf2c9a46b446795cf2da6452ca4888d52cc64d2c66988d702ba096485a85f7216640946348a691d522d1c8e28c7710b6158479691590616102464a94a3231a5b3c3f487eb20ea47846e696ff08020ff4585974d051a0a1c1dc8ce32d8e1eec37e900926ca5f3485894d314fe37043e287371e8e513443190a11fe655442208b8b15ee4b947b195ff1dbe5bdca37968b261a53c439c96632b1241bc04792932af24244a1954f196ba53c4aab91eb2c8a5bbc77e955d23964674752919f237a33d4b1e90fb106a566cb8554a3acc6102418595892b9e1584b69934b11ae057412c85f711360ec4b768f852dfe10041fe94fd29461ddc3ba8deb287a3f5c8188fa90e6e5f64bc68297009e40249b29555051e51a4a6d839b0772022c850974ea2b33f44465578d91ae08c4ada978d22b2448abecc0852fb1452eb7f914a9ce73ee46f5514b919e59348a588cb2922235420486fd2da61eec7ce91ad119e573c9a58cd311ae32540ae8a7f0bee42cc8128c6914d23aa45a391c518ee216c739918d0fd21fac83a8f47289a42c4a6996fb1d1e554422e84411716218c57b92e51e3e5b1c82a95ff2d164c3420083fd2dd2598c46595512b9e158442d96d32696235c11886fd02ba17dc44d83b11f56204c6f7952b2712552c3a490690ea251eca0692b51d963b446d08d9eadd3338cb748b0b2656573c9978e9922cd4cae8e3919d1d4a467c8de955d1dfa49d49e9951d24ca4cac549941b0a5655243248b5d11960844a4888d52cc646b446795cf2da610249a588d704620ec404791312abe58641dd934d04ba47da739d5cf2da646b48a588cb292223542048f2d0ac2216c37e87bb1f3a233c9a58cd311ae32540ae8a7f0bee42cc44d902518d229a47548b47238a31dca7e94a310ea3d44a50877510fa37ac57b8f1f2d8e51345c58f631cce57fcb45930d08020ff4a1e8ce31ce640c4b748b0b2c2a1bf4ae78cf522ce5d1caed8e990f42486ab0ad1c7233a3a948cf91bd2aba3bf493a93d32a3a4cacb0a9658add331a463b88d5204a29a457b8f1f1d522d1c8e28f6314fe399cb45930d2d8e57fcb6995cf1dbe5bdc9e996ef1dfa5574b0891cb202a467463d8ea52d66467cb9191bd2bbe408c998929d2329513633e84c12899452e46791ad201210248a5513191aa0b941ee83e322625ba4a5e56a1a7a65a8292bc8cf24ae11e4b3b51f7841a233c2fb929328663e5ca3391f722d63a1c7698d82a86702c4047815d2b9e50cc91390a703863d5c9d24defab9e1fac7b9845d0eee556ca3b820d011e598c46b823110b60ec490083e92bee3eac40993a5286637bca604f2d8d523d4aa1ed66311ae08c41d895cf06263eaca1e9099069e0d4c1b7917705c23d5c7578043277e07f47b551ada922235446791ad1e5a41bcb7f88d12b9e59340ae840108120ff46d68fd10f76232c6ca820d2526395c465830b011e5b4cae7946920ea43ac778960125220a2413e951523aa0f8ca7e947729ce5f64bcf8e8b2cfe238a72bcef71cae5bfcb2688d120de3f444658d950616083404796630dfa10243dd8f9d1b5a0ff4200815d2b9e216c1d893651dee534c39b96c929f236849ea54f991a241bc4658d9525265484185820d011e598c3dd95cf2d5a53e48a783e3231a3d1c8f08441051a0ee497295bb2e0536860f38da0ad934a4c10687bb2b9e3ab42ae92271ee602c46c184412d923e5a796d1ad2da65bfc5af88d1292223548128c692cc629a47548b47299247144678c772c9a05742048c950dfa3f44be688cb14fe023c1068f2d11a2232c04786fd0f765934ae7885b2cc63ffcaa88fdb2db23dcc92783e90e2651d4b204f2d95ee3c7cb638f2d2b9a5a2c80996ff2c9a3f44465820d011e102437e87bb2b9e216c5c593c70982525cb7d8dc324d2502c7129708a027404cbb78ce327a6493c1f48fe325be5bbc8e88efd2d663ad463d901525124e7c468820d011e04846e995c103ca444a9cfd6e1273e12fc67186fd2b9e598c3ee88812426)) (q (ReplayFast.packedGroup 6 0x1bf43e7960f24395f76aa897cd2fb940ee81d97dca5d710244688dcf081a17dca978fff0dfa2344be695512fb9387eaef90fb1c3e5d5aa97c0a50422059c6e7971311b254bc97588cd04024c9c976931b081a4e643b89207221e235cb8b8ff511a2475409b92fea7335c4c97588cd081a059c052820126362364108952f25da4c9cbed8ce52a8a31a4a90830b04864e6480788811b12463479b4d8982ce233410080a52e26084499388d9078601546c4931b081a5ee46348ce52fb654849cc900f2236233446c83c32cd20c4ca7196992f364b4c7ab957302664ffa88dccd106160ff4200911b07c2500457b8c692e262e2c6e7834d19ea2d1ca9a540183125004b44818d03224be46fb510fa5da0f0c88794e311a20994949500f95ee5c4c5c58dcf11ae334c7f18b472a694bfe97f9292ae2b1c8438687aea21f1034204877107860294a718709221e5c5407593f723661f2c807510f814a03b48878275223e403a975d2eb0812103470152ebaa5e015446c83c3014a08440b396292f72090c20692eb276a5e3c46b812d2d1e5aec440962b24b14bae206952f11b2548446884092c524bac8c692071eba1dd47b9921d1d1e3c04a2852eba5d60294108952f11b25ee41e192bd22325dcca7182792f354466a9780a504225ee446c83c3257a3f8c6e797132a421024672954518d22e2c6698b472a6a2bd4a7182792f354bae46b952f11b254844688dcf081a58a48be9318ad7723641e1812d2d1e5002bcdd10f256954d660c88d1216632545ae902518ee3c847938f25238a4f0caff946d2a6a5a2cad25535a1b254d4a8e552faa5e5c4c20697db1c055c56b8b97452e865c52a97c8d907865514052821102ce5c4ca9788cd2fb64c9c9cc979b2d7604dc1f4808f252601449758d89073e446480491d2af3754bc57b8f2116ba23448598f272e265f6c8128c77185a3394aa28c691b9e2e2c60c90a324823c948da8f2b26c65a2caff8b472bc14e664668201014a059c6ec82ff23e24e64900979b008a371ca638e872a364aa2a97c8d92c52551405281672e2654bcb5d8401239e3e648f88e512526514474383fd1ede5b748c281ff0c9e5de4833552f91b258a4468840d2a5e0c4c90388d70eee1dd4bb14f99811e236409b96bb1b9e58a41e180a50422059cb898f9911b258a41008e5d03fe080c04788d907d204dc20080a504220c4c92d93b328023abc7d4836f24da4be418296eb2cfa49a43a890c89cbb397446b4f999f2e102420692931d1e0144abc81890bc23e6446c83c300a2023c18992bd2e5640248e94f9991ae1534426917d1f320e7c903912925d61ddc85e90fc9f331bf446c83e9026e0f0c0b393b3280244647d4968f23a6117cbe7921d1f3247b493385c5205943f693390fcaa5f10242068dcf11b258a4a978167014a49f410888d92a8a3c54204840d07864af41d493a9074154be46b917d11a21bf49dc531991024c626d8d51d2d414c66ad484792ec54ea638482ff04e209b4a6392b51fa65d5a93ec409081a23446e788d92c521bf493e97132a8a10246e788d919ca31a45c58fe3275149f646b917d27735f34bb153a998ee40948518c2d183223448598b5d26ea3c9c79291b52d161bf464a8b47238a4f0caff96472dde3bf475a955d19a621343dd93a92771487637e97cf260a3a2278ac409192a0ff420088d121662d746e788d92c52409463b8c2d19ca31a4b898b8b28ce08040f281ff15ea5c1c5a38f211e2a47149e195ff2b9a5a2caf091f124023a1c90e918f2ef2235c668888124fa3c6c986864f2d824e74aae8efd2dde4c64a8e9535a4824992bbcc2ff11b20f0c95e83a904625de4936833706720c1417095351b6254baaf0cc95185a30648519241266e4994af08d98aa8b373caa2876711061034b388605202223347ff955b0bee23440478167014a4c6c20480c72cba51d4a184ebba5de3aeab73c85b1d1e1174a8d93a4aa8b404446688d9081a10246e788830ece029410896292a8a5af48ea87b70ece35ecaa8967909765b9a728c8d11ca22362b3cc6fd2eb345d43d79759230e4dca808cdcf11065c4cbed80a50422059c100931b0ece1034b3888d907865af48ea935d231a120c3db8d7b097612d427184e5097e5d44bab901111ae4d34bb296790e1246cc9b9511b91b20f0c1fe8401014a090c88d93ed1fa253327bcc7b51ef1573eae78405081a452c46784092ed641d43b89253219e1e2cb964f19985a5accaeb8f192b22471a842c8d1041a023c84253b9919e22042fb9060a38f4c348e354cf84b20f04a67555daaba4ee48d04d99a04a31dcbf896ef1dfa3ad4ae88d98a35b30b4b2d8f2eacc718149024d7b8f6e1d9c77b577591665dd2ad2d30d2b49471e8e38d7aa297233cb26914b2cc6233c8d688cd2b9e3ffcaa88e731b9a3ee4b7c914b1ce641bc46795cf235a23347ff96632aa23dcca4888cb1b2a023c106951f2df2452c739906f2922232c6ca9293041a023cb318dcd04620ea48d688cd2aa2233cae78fff10b60c2c74882ab0162360c03c8f471d124a447788ed30dca5ab4144974122aa453caa395b5200a3d5c15d8ddb2245547e9a790c72dfe547cba74fb991a2385c7dc8e889ce7233c8d6977311ad52462049008adf346b446688d50f6e5be28a5c8cf2c9a573c8a591ad119a524446791ad1f72) (q (ReplayFast.packedGroup 6 0x4d4438b977b0eea45d2b89d7132012232aa58d4b1243938b69828e2ca3171dc48c555a598ee5a2c86c95a4ab073edc8ea9582a3e7235c440871d23e651c475b56f38dfa1f3cb7957db91ae1f747ff9662a84b5dcc46b55e98ece57a2b48d3550c0a5a4281dc8d10bee3ffc81d50f3ac2243cc6718fe325114d563b39354a4832bd44668c95204a31dcb45930d2aba3bf4b7793d32b024904a125523a6d2548c7865023a696408cbed55c5ab8a3b52bedccd32ab95c4eb8997db081a55e43b887c90dfa4fdaabcd57915ee3c84b898f27168e53248e2808f014a08444669327034e0694a9797b910b6409463b97db192a0ff4200840d02ce373c100931b2a8a31a45c586fd24825b1caff95cd2d163d2463b954518d24094abc8af71e425c4c7938b4729922e2c8e297b9119a5f6c6e792412d8e57fcae6968b0dfa023c0528211264e069c0d282012a5e059cb348ebf1eae454ca3b96e716be538c6e7952f2af20294b898211119a4c9cbdc8f270dfa059c75f82012cd23d5c8a996e716be51dc63b954518d2409457b8f21168e53245c591c52fb64904b6395ff2b9a5a2c047885b07fa10043e7845f267e5b0c9d2973f2b1e0fa41f1830519c652149e095e0a9c7538c04794e123a5538e67194e310b62dcc8e681b708ae4e92a71d5e1278247c479e8185218e538a7a4c8d719a23e849a587dd11025eb49868b5f2ec23d2493297372dd640dcbab808f119a338cb5a83c3102e4bd499a948b29565b5c8c78e8b2ae2074c8015037aaba3bf4b77964727a64f0481b951cae6f235c9a58b5f11021f7463b90251e4253248e292412d8e57fcae6968b0dfa216c3e7845f28264cfcb619737102e563c9238f2aadcf51dc04781a510b6233410081b903825b04b739177274e4abc11d8f4ea2a7059cabc88cd040259a475f8f5718ee5514634902515ee3c84b898f27168e53245c591c52f725f6c6e792412d8e57fcae6968b0dfa023c0528211264e069464a83fd0802103498d952f2ce22204669930d22a6373ca9797132af223342068167014a080498d96691d7e3d5c37e8f27011e084499381a52fb60704b7397cd1f9d454e8a986fd0f9e4fda8a9d6eb20be454cb2396ef1dfa51d4aae90591dae5a5c6715153a3e2546c8a9574bac6e5f348584f2b99c65782793d52f1b9e23449a58cd316ba55e457b8f2121663c9cbdc902518ee5c4cbed8c952a8a31a45c586fd24823cac9b195ff2b9a5a2c986974b0eee38bc7968f471c3e3bf4b77940327a5387ebdc86fd2a5e373c9a58cd311ae216c05282111c3e3a649b9932f230e5574b4294c09c3f5ee437e81672af254bc6e7934b11ae3afc66988cd014a084470f955d19c65e6c40987512a953cb66e7952f2f7238bc37e974b2af22334468934b11ae0eac0b38ebf1e5a226c20680a504024c6c10896ed1ea2528443e96a9255e5fdc82c8e99010a407c8c3921b08c24b2c9538f4a9c5f234444d885b1c5e53b4b12574baaf22334a978dcf11a24d2c46b83ab02ce3afc100889b2e260ff4200840d014a4c6c10893272fb65514ba595672d624fdc8d98fd526e55ac695796b1045e5a9c892951b071a0e1c7478051260e56aabdcc0a52e260844abc88cd264e0f1c02a92ed2f720c2cbc7808f25265f7c76b96d6af1f0c2c05282112f7255e446692ed078e5c4cbed820115ee54bcaa28c6902ce2e2c6e788d12696235c66996691d7e41bc1d58e1f1eae3a2c11b8b472f1e54d46719661243d55e6a9795792ce65f0c7858dcf0ee2029420694590c0a59c443d887d011e1b9c3e48e7724c21bf423085c70b7640847ef8f5301e6414c74f8facace73c2cabc952f1ffe373c3b884092ce61f2c206976b0fd24bbc8674f0baaf254bc6e7889911a217dc7188771081a3c2c6e7952f2a8a1034bb5918d11321dc4468934b11ae17dc906967122c60294108975702ce0f1c02a97b906165e54780965720de3b441688fcb281a4eac2dc86130c2a3a2c8b0968f07565a1c08d8f9e9e175f0c42d945909223c2c9395579aa5e55e442d8dcf1b1e4d2c468808f11021f742a68fff014a213437e9213081a5e2442681670c0a4c6c91194a8af1359c47a497891f8e3dcc22e93d12c161e8438997371009488e93392229f8f1bf4753885b1ffe59c47a88f492f123dcc44a845d27a2110cb05879f1f8e1d2c8298f4d20c5598e440854d260a21347b996631c5955e610880a500aa54bc6e78d8f2696234420496731ffe1034abc4d8f9b1e084497580a500aa59cc204952f1ffe1034abcd3051ee6216c37e957908be48748ba87e90dca460c3878746a60f103444d85f71f9e5af4983848f0c2e52fa6c7c40d2a5e23446e785f708123ffcbee56a5ad4a3dca81dc8d1260a40eaa9cc6e52a714bae6e780a525d6363c8f8952f081210347ff82110dfa55443dd97cd1ee61ebc7a38e892af253f49e281872f15363eb898dcf2a8a31a4a9792eb081232542068b47011e100461688d707fa334c8128c771ffe02941088b8b1832428c37e93752992471479291b52d164c34b0797572dd6363c6e7952f1ffe4bac204840d2c1e1bf40529629026e0fa4aa897cd2fba3dcc74490cd2109363e671905f2aba3bf4b7796472bfe5b1c9208af5264e5544be68f73219a3a2282fd05f1b1e577a866d475219a4f128e9d57123a55f7637e97dcac1f) (ReplayFast.packedGroup 6 0x17dc8be94b115ee2d1caf04f5594fe5e4c5a39264a6c75994468523391a21bf491996df171548ce71790a3185a3064bac8b0b11a242cc5ae8f132f524f0c8d791b5080a40ec67288d9204a31dc64a92331c5e428c6168c192eb22c2c46890b316ba3c4c79291b52076236446b8fe319a61bf42028ce52dfe3254af48a7f2f26600c9b195ff266e3824a8e8b4724c948ceaff8c692c8e5a2c976d6ef1dfa4c02bd4d7a930054c0646b8cd31fc6451a717c8d11c5e1bf4b6f4e2f9c5e0c2c98092ed20762364121840519ca23442fb9759161642cc5ae8f13204a5bfc60c8c9517163c949198a7f2f26600c9b195ff28da3d546c38cd12f92385463495fd2b4a54745a39264abfb0c2c05288d911a217dcafe939d01da013c325901b207e515ca288ed12b06503270ac5f70ece515470a91d52d265ebcb9657c9810a5f24a954d87aeb22e2c9198a7f2f2623448598b5d1b0e54745a392649b0f4c0481d88d9078238bcb7f88d10bee3d546c3902518325d6458590b316ba3c4c5c58f25246629fcc01979326c657fca368c77080a057437e87bb1f3a58443b393292ea15846634968b29ca45f46728c9521b25bbc77e8eb52c22405463d908d2aae2d1c46c8b5d11a25d64585827926322bdcb2495c49b0f0c2c46c8d872a5655cc46c83130616090c1e094b928c254527aad759171648cc53f979311a242cc5ae8f552a3a2d1c9324f55a60240ec46c88d708020c4c0ae83c129ca090c7aa8fe307fa334c60c9759161623448598b5d1e263c949198a7f30065e4c9b195ff28da38bc052840519ca17dc81296ff192a56946da8c69040e51548ea909b06da4be494b52338dfa5bfc7e94e2fa012232a81dc8d10bee4c04bac8b0b21662d74789902518ee5bfc60c8c950ac2226c202934b26aa235c6698c69207638bc34d9233246a41fc8b78fbb15ee193c79096c12be65ecc8ed9363235e570c46896ff1c5e48d4980889b0bee40ec83f864f2d8210149a588d71efa02941d583fd02ba080483792ed22660c2c97688d12696235c83785f7113641fc32796c11efa48d426080a5075605741008fd51e2207d40f79707244e5f7cb438dd11b8a5f146c95133880207d40f79707244e50a4b759687218e37146c980ef22663e7aae1cc2d2b0246d4ae1968b2cde4c34b2396ef1dfa43cc80a8c7b2ba24acc8d28b471da938be46884052696235c2fb96ff26aa31a46699759161642cc5ae8f13204a31dc60c8c9517163c947178c192eb22c2c46890b316ba3c4c5c58f25207602942fb96ff080a4d54634934b19a6235c44d8561260205748128c9506164e1481d88d10bee3f5437e94d8a70b29fcbc9980326c657fca36938521f645bc3258ecb281a3b446eb8b472fbe4994aef951d2b4a338c1e094e5062609dcba192b4a1f723442fb97590ac2226c81d80a506164e1481296ff080a4d546348c19161642cc5ae8f131e4a29fcc01979326c657fca3693012696334c46b815d192a43eca2d8b5d168e4992a2dd51d2b4a338c1e094e506260a0c13c9743256a03b4a2d4e2f985a38bc851937510b646d453f922d2d16600c9b1930d2bfe591cb778efd21e6405463d95d1256654745a39264a8b7515ca2d8eaaa70b2344b60938526e540eeb7f88cb0dfa3f4a980c8d1119a510cbb98c192eb22c2c46890b316ba3c4c57a8f21119a432cbd991db26c646bc5c595ff28da0ff420096d30bee4094b7f8c9511ae334c9808cd311ae3064bac8b0b11a242cc5ae8f1315ea3c8446690cb2f66476c9b191af171657fca3696d30bee409463b96ff192a40ec9aa8a7f18d25924b14968b2a3a4c3486c96ef1dfa43cc80a8c7b211a555c5a38ed4a60323646728fe306264c0458588d121662d747898af51e42233486597b323b64d8c8d795ff28da5c4ca8e8b4724c94c064658a7f014a58a4a8e95ad2b4a3824634830b04861ed4a2a91d521364c04a8a8375280e3ab47688085294e3f0474b804f20361bf4bf48fb69b6b3064ad68ce511b2232c81296ff192a235c6698fe3062656947048c6906160f04121945526e63d548ea909b06da3f0402795aaa5f33abc97c8db49c13306461690a31c115c4e46c8fe319ca409464a95a518d21bf4af44e09a5665752933c84d23da499c2218e08a13723641e0909aa7e711249f955d3a14657528d4c8d919ca54b47f195d5185a4acaaeacc772fe257548a38efd2dde46a463395d2a45b2c2cbc997b3245a29faa65c375294e532aae3cc77204a571a6e7cb0b119a2bd486595811da93ae60b6816b1d7158a6bc98b0b119a2bd486596492b855d6620497592c52373cb8988d50ece59e40b387b50dfa4fec20695e9119647c472890ef26aa54fc466531ba4ea3bf48a357599b9e5c4c46a8767081a1bf4bac88d926aa4a64301974aa28f4c34aae5629ac522364b8988d51b9e1d9c20693550c06181482492992e9558a6b8988d50f6a373c3b3967911a2059cb1491e5228e1034bac5147a28e2334100840d0dfa4fec8ba87af2636232c8c394652d8a3942b14c8d7081a5d66b8988d50f6a373c3b3967911a2082c37e93fb22ea232c1f497592c524d52b3cd6792e263fba8a3c8d50ece451c8248e32acf3102446b8dcf0bee5c4c46a88830ece1034b5e935523aa1ed43b386fd27f659e4af492ceae271024b8954718e264d443f39470a6a3))))) (q (q (q (ReplayFast.packedGroup 6 0x57fca3695e914fe4d5446c8fe319ca51548ea918d24fe31dc6338c9521b25bfc919840511a217dc46a876711064d5c37e87b51dee3e3460c8b8b2eb22c2c8598b5d1e263c94bd493c32bfe51b4af48a7f2f264d54a2a91d5231a49fc6338c95297254745a39264a1b32334b14951d21b256b480b8e092602426c77e94cb24e952e60ae820119a623647f18ce518ee306486c95ad202e3824980824321363bf420083fd297249d4a6595a09f1b23543da8f8d22fa1f9c71d965ea4ff48cc46a96ff2fad5d6e07680eb2eb548ceb7f8e0324654fce9f988ccafaf1f2437e87b50ec21eba919d6ff2eb248cc8e797d724fe235c7e981f90bfe0ff46d686fd10b65e047ac88cb041a525c10083ab02ba4e347498fff0fd615747228585231e369c8d1910d218e4624a8d8f9f07ba523c6fe8de11eae4ddc9d2830d2b554e367e9938d0b0e54c29c6d6ff1fa61bf47b9938cab571184ad557ab9eb2232cbc0885b0dfa17fc2bc8ea7246e5eac9e886a31ee659c4bfd8e7d10f649a47f288e52f461744423969d1022456aa4bc6fd119a3ffc3dd84c1292e370a7acc85b0dfa133c22f8f591f665f3ca098e1d0e2a521a7e9d27f19a6235cbeb9233204a31dcb7f8c19192a5d645858b8b1fa6232c53f80a5041a023cbc998032dd64aec7928e13185a428c8da96d307fa2d1cb6395ff266e46e498697f1264e424c200935518d2591cb778efd21e6405463d95d125665b6457b96492e3236440e081b92e665cc494e8d7d2d823d5c81183dd2c4e3dc2b6cc85b0dfa29fcbc98fff2fba5f34aa88b5f2db23a247b992651cc64fdca8e938927aa4732bf8cc95204a31dc8518c1925763c9461691b530065b1caff933723724c3437e88cd15ea432c7ff96491b224accbf896ef1dfa43cc80a8c7b2ba231a43b392992e95384e7e992331196023c10680a524fe235c709942920de4a4c0638f969fa75bfc37e8fd2a16312d485890cf0f765cb423c86870896368a93fd7d72dfe10143ee927f1fd6513ca4b8f72a4ff5f5c20287dd110248cc8e796ff2eb22c2c93f938f11960294106808f264e424c0d297ad2ec25a1cab0958115ee15347e3556197165f5c202934b2eb22c2c9c78a7f30065e4cab095ff0fba5bfc93f88cb014a48cc106932721263d6c63491cf034a5eb444097612d0e591cb77902518ee30647608f2528da5a2c64a8efd1d6a30b499b885b0dfa428cb788b4716be49940478fa12e32583463d92b3202a36649448ce31d7a4bd440b954f2956526c9b78ed52aae2dcc5ba8f8f2c26198c9ea921aa1ff232c052830b2d0e069487f538fadfe1bf47e95687a6da08f4b4354258a9a21347ff9305242949febeb84050fba220491991cf2dfe23342a6884d1ffe485474793050af6110c465927f014a08340478f9721260694a1293e71f8d48563ee88811ee659c443b860529524854364938eafaf48ccb7f88d907d25f5c84f88cb014a0834047931f11ae0c4cba1952109825b82a90d521214630b460c923311b24dd4bac8b0b2f5246ac84f8a7f2f264ad4ab091af236a2d7c98f88d706260ff4465808f014a0834b7597d72da60fa45c593272bfe2d1c20090931b6a4994a8e8b731b523e6c0da97d125894ad646c97d7263e48ccbac909f14fe5e4c46596d316165484bd486fd19ca5bfcb6f88d706265d0c047820d014a4dd48d586fd214630b41f4902518ee306464a8b8b264e3c945a381b9236a5b1cb6095ff266e46e49808efd2dde591c63487b50ece1ebc9ea956f25694c7e84f92331196023c052820d11b21bf41f496ff11024c7c26085ff26321eec33e94972dc2370c736854520c549ee2db927aa6331bf4b6f931faeb2427c53f97932466232c10680a52fae5b4ca90937516165ea48d586fd214630b4672902518ee5bfc60c8c9517164c9c7928b47212646d4b63917d2bfe4cdc8dc931f204a31dca9090a3185a306491988d926ea5d6458597a923562e2c79291b5213e29fcbc988cb168e5b1caff933723725b4cb7f97d7041a0294993909322fa023c1f48ce5192a06e4b60931915ee5604bdb8b471b225cc4af996e109ca3b3abdbd2b31b325994634531f96be499498f8a7f2f262d1c5af9265204a31dc8518c1926ea2c2cbd491ab1e4a46d4b6395ff266e46e437e8c950a9a2134bdb92b31b3231a43da94932eee3b647ad531f95ee5604b0692b31b3231a498f8f5b0fce58dabdbd51d16e62dd47c786632f6d3b662d18ed8a13f1bf4b7f8fd2afaf5b4c91988d92a424dd4bac8b0b2f5246ac8518c2d19ca409463b8c19192a233457a90cb2fae5604aee91af236a5dcc46b8cd32352427cbac88cd192a30649199521185a428cb6990cb26ea5f5c5858af52b025ea4aee91ab235e46d4bb988d719a646a437e96dea13f427c99b91b926023bf4b7790d7241d46a65c595ff168e4cdc6c891a8aa4348cc46c96ff2a42232c37e8fd29c33235c2a6888111b20f0470c8e930aee1f9c301910921ee52cc4378ead06425144bc8911d25fa4eba919c8d10dfa5b7c46884052dfe48cc71790a3185a3064bac8b0b21662d7478997a9278646bc8da903b19ca409463b8c95171657fc99b91b926c631a46cc92b32a3a3d545c588d1216630647178c2d2146101481d8ce5204a31dcbac8b0b16ba3c4cbd493c3235e46d4aff933723725bfc919936318d2) (ReplayFast.packedGroup 6 0x451c74e95571dfa3b54b778e312b3d3d8646b8313119608c46bf904708c23d84947873f1f0a3d9a976cb0b30065e4cb6395ff20aa30b464a88d116ba42cc932951d2cb64f4c9fc90a525d936061d888d704623eac18982ff04020114a63815d0e12098412e954b1d263604b6a91212aee047c90f83dd27da05ec6d793bf0196554415d8f7328ea3a82aa5c26105fe531c79e807b019603b4a8d94faae7b1d4437e885b26ae08c4a84918d0632431c9ee8e8f08c2023cb9e960aaa131d4437e885b26ae542437e8e952e9651dc7b991431f52552aa84ce8727ba3a3ca848f730dca5d2a906d2932a753a4646b82311ffe3a4479e96d5241a55447b94e919d225f9a7dacfb509da13ac82b95a92cd548ee468889b0ac248ec918900d222145be4688cd311ae2364671889b0ac248ec812916f293e4e548a38efd24e65bba6dbcdb72dfe59726dbcdb70ece220c0ae935707620804acc88cb014a1014b7f911711b25104b7f9664a8832344106932721260694a208dd90f6a1bf4beb87af1ecf461c7b34db79b6e5bfcb2e4db7a6ae566446b82310ece05741d8804504020bfc46580a5298e5bfc88b88d9062636dc9fb935711ae0c4c6db96ff05fe011410080a5090608c43b3815d07625d6475388d7062636dc17f8045298e120c1d8826104ba542c82580cb0d0e362cbad9765243e0ae484993bc9d4f5394a1d87b51d4e1bf484e87510f5e586c3e6913b11ae0c4c44185f7290249dcb5e93cb0c4e177c8ad862b0ba60dd42ca90f0a2772344106913aa7ef4444abb93f729ca50ec3da86fd2fae4274adf87511be63ff43d7565d8dfa57a273ad43b0dfa1d44a0953f791ae0c4c6db82ff008a531c3b387092a163cf482593f927ee362c8c38e74a277023c1f4956eaa17235c11883b100f60afca858f3c9e973d2c89d8e48ab331bf4acc88d50ece5972accc8d50ece220c9ab88cb014a566412c91a711aa3d049ab9599119602943b38883246653cc10693e32e424fcc2bd857723c9469e46683b102ba469a8f2c54d11aa220c8f290deae435c8477753f391aa1d9c8f293f31f221f9493353e3880a48cc46a8f4126ae56646e688d92dfe4f8aa79c8d51e821d9c44188d10bee2274b5e5233a6ae566446b92331b9a23647ff94f2a4672354acc88d71e824d5c6e692329e834d5cacc82591196029446a876711063d04202959911960c2c05288d51ef23b74a7596ff08020ff484d808f06164d5c46a876711064d2c7ca93552126570479c91b71be208dc89382ef2ad5426e46c952d07d24fb484d918d1f213d0646683b102ba469e8d388d7209a3d04468820d29ee4c9a7a0c767110617dc77751a7a6ae373446c96ff222d3b764688edd11a93de67bc88d72b324d5c6e688d91ffe53ce465830b041a023ca7980a529d6235434387b70906031c2258f97234e13ea7bcd3572b32235c6e688d911aa1d9c44188d10bee226cb5e559991aa5664b7f8f78a7e7153446a884d0f6a1b4c9f98f40ab335664bac8b0b14fe600cbc988cb014a23543b3888318ce2e2c9ab8c9518ee3fbc1068b472d8e4154aff9217119a2bdc10080450762057420293272c9244449a196ff08020ff484995e3231e445c9ae968b19ca36449e992751dfa4c048be87e72c6e35ea6c8cb4711aa1d9c4418d91251a4a743db84831c9a416a90bc40511963fbc10688d50ece5bfc49292171f7a35ec7348e651eb641d4ba455d399ca4c027f7cfef26ae232cae988cd080a05741008dd92ffa2e2cbac8b0b14fe600c9e195ff1cce23448598b5d18ee5664bc98c6711aa325446b8cd31fc62d1c932951d27a6405cb7f840107fa445cad08ce52635574eae988d51dba2342ae9c405171656649ab88d707523f8c66997fd2eb22c2c53f9803278657fc73388d10bee42cc5ae8c77185a5e4c46a87671106319c64a8b4724ca54749e9965b202e4c34ae988d10bee2354441876711365af2ae9cce52ba65574aeb8efd2aae49d47c18dcf1c424e6ca9b8faaa467236444c8767110623442fb96bcab335bfc46c88cb014a23543b39117119a3ffcacc820d080a4d5484986051f2e556c83ac8cb014a51d406394ea9f7b3ef46bd559991aa2364468959920ea35ea88bc0a5222e17dc2029354a22f2344202820d26aa5c868499326a5a7014c6bf556596be234458588cd15ea58a4b249564a4bb3f7c92e8740a7e3463ca684f839f06120c9f84fc191b23f0418992d32e42445a9abd3572466435c46a5357a4664d5c7f788d6a6af48cc46a84050ece4d5c3da96ff22ea54b49aa90930c061814b48904911964bc4ac9820d29d6031c7cb5175a6ae5bfc91988d50f6a10143b386fd22ea232c106927f253223642008ce518ce31dc8518c2d18322e2c9ba975916165ea48d58f25236a29fcbc98b472d8e57fcb2390171dee220c64a958126ae49fc1f4923311aa10143b387b52dfe1bf43d7918722ea232c106808f29e64bc493493d529d61f3463b8c951d4e3f2493a8efd26021b4c85b8e47109a3d0c703953d259956064668af704020574ac0974907fa4d747c68cd32602579c8d45299a4661014b7f88d50ece1bf494c93550c065d2ac03c8cb014a601c4655357a6ae48cc7f788d6a6af5bfc919840511a217dc46a876711064d5c37e87b51dee3e346698c1917165d6458590b316ba3c4c79297a92786)) (q (ReplayFast.packedGroup 6 0x2ac05288cb1bc20964725815d209a533c46c8fb311a205749ab83b104b2413405288cb0152509498288d92a5a090cb314fb3a686234410082ff1f6601f4173977d2e3e44bc30186051eea55dc6e28dc923e644049a68d972ef607546df83b9230e4d127d9d35707620114052820102ba376412c904d119651a417f8f31287647cc7d95009a0124d2a6f0d35704b205741d8804504020bfc46b8de104624c5c6c6807d1eae4f9caba8e93216255dab31d6630c065eb470c534ba6ae4c9c12c83fd08025b4cb7f815d07620114100959905fe232ca6392d31bc22204826934b11a254ec84981a72e6a4814bd6947721fd4d2e9a5918b20e2392c46c91d501164cea725d34b1c965efa6f0c8d7046250ec798812102f606546f090dd26494c9eb7f8db718d24d5c1d8959917164c9c05280a928d202ac0f688cb08be4bb405288cb08be02aca3480a92dfe4d5c1d8976b28a25fb4b7f96d3015202ac05288cb14fa47a42a6888128a25d643e7946926ae1c241ce8f3d2f9e3a4cc0190830af64bdc2d1859f23be232c22f85f70d4e4a042ea862920c5477e8ef88d0afdb4d3484e97ecaed70294465845f2dfe236442d8e1d1ffe4872976d2ed26ae0ec402288cb0f9e5bfc3848f3d0f5255dc46b88812ed63ed427495b729e94bb69769451269a4274bf652ed814a232c22f946926ae236442d97eca64f4024993576b9196117c46c885b2fdb1f3cbf68fb2a3d351449ab83b1008a0bfc46b91e926ae2d1c46b97590e120974a04976b19ca4bb28f4ce75213a4d32c01d6ff1ffe117c42d8e1d24395dae7ff845f10b6387490e51b59ffe3dccb385327a64e46d4b6996ff1b6e31a40ae9357008a0804acc82ff1716232ca63976b19ca600c8f491b5264e3f444658b8b2b3236dc63496ff2da64d5c17f8201008a531cbb58ce530065944a9d9093241a5544bae520dadfe232ca9d90932f5a08349ab959905fe080402294c711024804047920d1f4e418423c8e6d29bd47a66ec86fd23d254ec84988812dfe56649ab9201241a5f34a6f5651adfe54ec84997ad26ae566417f8201008a531cbb588812da605741d8918b037a480490690471d623764b2894df1d1609cc3bb823b1bea481c7635803aeb22c2c53f98032f264d5c17f8201008a232ca638881185a0ec4bfe8c9511a22d749e190b30bee462caff8c771cce4094b458d991d6223426cccaf726865924851918f168e4994a8e965b1b32575caab8ed52be611fc93854df9d1e411c8f68e8b29be5d8497a576b91025b4cb7f815d040256649ab87dd26965dac468953b011e48041f49093252659c4bb08e8f208e5d9c7b98e8b1ffe37627e8cfd12221477e9ab87cf04ba098438491cf28123cf48ef947129fd444699391b511965b4cb7f935704c2097490688d10bee45f49a5959905fe080402294c7073e0e7438483fd080236dc0ae83b104da09bc8888709277144466ec91112686552c6e28dc71d261eecba596371f125804b7d947727da37f46fb97b11d5e3a2c7008ea1277d4c9e37e96ff11b25b4c8da87dd2b325d649ab82ff008a4d2c46891cf264e216c7d08e750f9e504c9a887190e2655ea7d0d75926ae23648da96d326962344acc96ff0fba5dac8e79327204a31dc5af8fa119c622046db8c691716325458588cb14fe0834a9d808f2f26600c84981a5168e5e14bd6976124ca4154aff968b2e7a33448a38efd2dde4f4cb6c96172c195cf6047935705fe080402294c7239e216c0ae83b128765cf437e87511ffe53bc6ec97c6a64f216c0ae83b1008a0804384826104ba3cf49498e932a764c9c4658ecb08be1f3cbcb94131c3a1b849778e491e96541c88851b587fa1004b6996ff1b6e05749ab80452b320bfc5c588d7236a53948da87cf2eb2117c46b815d26ae0ec402282012b320bfc42d8e7504c20974bcb86e124764a4c8e793271e7a489c76595af2aed539646c8ce529ca4d5c5a388d718d25d64384826104ba360453e92ed239e5022a72d4e5213a39d291dc85b11a217dc353923aa36b4d5cacc88d704620ff420096d32dfe36dc634815d0762011410082ff17165d644658a7f298e46d41898fab168e3604a72943b213a1bf43a88e1711ae0c4c1a5835706b658741ee96f501964fe415d82b722ed385e67292ed2bee0834a9d9093034e385c465820d037e07040de956f1fbe1cfc7d484611d8e4fb48144e179ec24804a0451b5aeb22c2c53f98032f264d5cacc82ff0402011446594c711ae08c46698c2d2da65bfc6db8c6902ba0ec45c597fd192a236467191b511964d5c130825d241a2e2cbac8b0b14fe600cbc993572b320e7c5a396c72bfe415413088d910b60bfc10080451196531c46b96d32dfe36dc634815d076232544688b5d216617dc70b889b24ca54749e9916f1d964c9c7488dd9222255dc79e951b00f636cc8bc94faa36b50ec85186fd0ea246d48dd820d2a762d1c84981a7034a5b1caff8ef3034a069c46c885b26ae06fc0e0925d2c163ea42308d7f27ba392ca8d91429de72d7c932973d1ffe3bcc57b911118ee59246d790252d165834aef96a1228d46ee61693572ffa428c8da8ce311b25d6458598032f26235c6698c69192a23445ae93c3216617dc44d95ff204a2d1c932951d2cb64f4c8dd8f1911a217dc7ff97dc9e332bdc6ec91112c9236bcaef8e8b1e32) (ReplayFast.packedGroup 6 0x29f4b2495dd2bfe399cab28c2d2cb6429446888cb0152325446c96ef1dfa574c95b97e0a7d34b7405288cb28d25bfc9f452dd880a36dc46692dd11b25f442fb8fff2dfe5f72be8cdb72fa25bfc5c58db7119a566470188d125ba23647ff8ce32c1e232c10696eb1f5e4fe466993572ffa5d645858af51e42233486597b32f0a57fc73388d1239e5bfcb0788cb07fa10048c690c71d1e411cade905f18d249029fcd3f91d2a5544b1b87bb1d914fe67d78cd3185a2e2cbac8b0b1b6e2bd479088cd21965eccbc295ff26ae56649fc8e0325ba236446896ff2c1e29fcab2965b11962d1c5af96491daa0834b7583a904620ff420097fd1cce338c17f8c95269a519c01d904704e6428c82f8dfb2baa4fd4b2a5467a6ae0ea49fc934d1f5e334c5c59759161636dc57a8f21119a432cbd997852bfe566470192dd11b22344b7f960f11960834b75823107fa100449297fd1cce3ffc67195f528ce07fc6fc90332482463c63488830ece52ecaad90749f5f36dcbb9560f9ffe583a96ec40525ba36dc4668faf11ae5bfc7584fafa6ae5ff45c597591b6e23348658b0b15ea3c84bd991db1f5e29fcb2495dd2bfe399c96e85f72166380cacc902518ee30b4b14935707524fe4189934d076e56641fe82311f5e232c9009315041a5bacb9d8db7119a5bfc75892dcae775cec70881ff01de382cafa94eb08c2461c964562996ba58a4a8e965b1e5e555cb7f8eb0aaaf2d1c76a95571c365bfc9864faf9f5e4b746db88cd11ae17dcb7f917d29613ebe96e97591b6e233491886a708be17dc8598e0327f22c2c57a8f2121965ecc8ed959917164d5cbfe8c9507520c4c9a6909d1f5e156c9e1975925ba117c3538db7119a4d5c1d493f906264d3484e8faf1d5a56643e792c924020bfc98a83e9239e4a4c31a8e8726a6463ca9190e6a7872d749e195ff1cce5a2c46685f72dfe45f4a58568bad165bfc3e795f11eb63aecaad8e6aad17409463b8c692d162d1cae992651b6139ae735922ea5bb101496e8db72fa14b7696e95991c0623448e783e926ae4c5490093f91b6e0bfc5c5823107fa0ea41898f652dfe5dcc7cb935711a24c54b7f8f6506265ff4bac8b0b15ea3c8446690cb2f665e14aff8e67239e0fa4900902518ee30b464a845f0f9e4b249498e87026a52d453e95652cb63cbcb778efd2ba60d2c70e90631d0652a27cbc8cb041a023cb758de329ea5cec74381ff00763e5ca6382730dfa424c8288f60a9531c1ca5491b4addf5bbc9e9965d18d15f869ab88d1262a5bfc7b291cf2402233422f87cf2fc245f49648e871d264872964c3a904620bfc01d82730dfa1d4496457e18f9e117c30186052ab64d449644e2d91ae153444086030c0a38b296ed3f926ae56644689315213a3d946db97d1aee6235a701d6ff1c055bae04796eaa62b473c900934ea7f35bfc9fc573b91ae5cec98a97d0a7f34d5c12e959927f2234496e91cf269d4b769ab8db7119a4fe4130825d11a24a4c96e854d0e125f84be79599239e3cf474992b7109a4c1490e86c911ae47b4abe8f7aa56f3cf43e7845f04c21c24863906311b20fa409a9353256e0ce4afd922ea7f336dc46697e125ba17dc202917d29614b7649297e1080a4b7438493f911ae5f84bac8db7119a48c446c831319ca4d5cacc840504ba098449c8b0b15ea3c8486597b323b60bfc5c58c9518ee40947f19293239e0fa479e813526a62d1c8c796c720aa57fca918a7d2c9246fc73091ad26023bf4b7793d32cba31a296ed2dd0e124fe296ed3572ffa2e2cbac8b0b1b6e2bd479088cd21965eccbc295ff1cce2344acc8709192a31dc81291cf1e7a4b746db88cd11a25f3c106808f29ea5bcc46c52dd94fa55948d692dd20c633949808efd2dde4f4caf48c68a5bb5f3c46696f311b1418ebe796f2aa474a4c2fb820d2bea023c0e894670c9e548c8314fe3aeb223349ab8b0b15ea3c8486597b323b65ff45ae93c32bfe399c4669231216630b45858af51e42432cbd98b4724ca5474b2d8fe2afc34d5c12e8db7119a566446597e125ba4d3c75c8eb1239e234296ecdb72fc24d5c465825d04c2566420292dd080a5f846db8eb111994b7646895f528ce2334468820d26ae15348e7808f1e7a3a4ca7a88d9109a4b7422192149d7356649ab825d1d715f869ab8b8b1b6e232c12e95992fc24d3c7d18dcf00f64d5c17f85f72bae1dc444e936910e5575e8e795d69b9f473c46857e1a6ae5ff45c597591b6e23348658b0b1cce232c12e82610e12566420284012fc20e7c202959926ae2e2c6db89390e1217dc6e7946703ca45fc3b897450f923e1c786918f2e2945fe46693570e12575c8bf8f3d1d264a1483a4dcf880a4d5c5c58db71196097413087092bea4fe4aeb57e191a257d49fc81ff15ea3c84bd991db14fe5924aee95ff11962344106826104ba4a4c46b83fd19a61c248bf808f2fc23cf4a7a8ce3248231a43b390749f47097475c5715ae2a1c7c7d155d7aeb229fc5ae93572ffa399c2fb90b3119a432c5858af51e425ecc8ed96492bba57fc61696292a3a596c7f18fff2fb957d694995f49fc7428c66988d7185a325446c8ce51fc65754aeb9557168e373a986ccd3192a4c3446b96ef1dfa43ccae396b318d24d54ae9d5d311b136deacc8db72dfe5b4c20083fd264e40240f981ed26ae0ec402280a928d2))) (q (q (ReplayFast.packedGroup 5 0x234446a91cf2da64d5c11882ff075236dcbc090d710b617fc45996711e1a473c11882ff0752463418d90c724163cf401d8d7f04e6118437e87512c153c367869161231e047c022815d1c8a3cf473a943b2a12232a8b0d357119a36dc33d85791166435cb6985ff2ce221ec43e83a91e1a463c46686fd22c243e42ef85db2b65435e6db90d70dfa5b7a86bcdb721ae235496e820126ae01140ae83b12f824d9c7b588d111b236dc2ff88b32bee235cbd696e1119655a43ba93a2adc3130446888b3014a083404796e0aad336dc26088cb0dfa17fc459867d2ad157de46a84c105fe05740228201116607e4afb954b2bee057422f87cf239e480479e940925923d92aa5c8cb2a96531c7b2943b0dfa42743a88daf1be63bb474595330476461c48383e92c0d5f069ab8db711b24b749af88cb116617fc0ae88d12f82435c91b57c1af820f0412c92aca46f36dc2ff88b3098248dc202867b0af255446db935f119602949ab92dd008a235410082ff298e2344106815d076223642ff88b3062657dc118974326ae235411883fd1b6e4d7c46580a525ba011410082ff298e236498780cb01da03bc078913526663f02ba1d7432a964d3413986fd213a1d447b090beaaa3235c862854d2aa21bf4b5c97cd24f542fe4689781239e480485f52dd9b6e435c6db88cd25ba235c2259782a5bb23346db92dd11aa4d5c4668db726be236418983a911960294459820d2f020fa46e684c12886378cb7052dda88623426e6cdb7119a112cbc14db7880a36dc4668dcd1ffe4b742fb96ff2fb94b766db88cd1b9a3ffc9ab92dd04b2566417f88d12ee6235c11883fd0752554c8e7906f2dfe4d3c90e80a525a608341858ef12bea4f9c8639293260a10040ff90a7269a3dccae48f5707725a44139917101924d141ee9134a43b4d5cb7f88cd1ffe232c22f87cf0dfa216c90e93512a713bc610680a507520c2c7788f2129d55dce6db97729e43473c96980a504b208c483790c7269e4d34afa827b22e137369ab92dd11b2373446b8db72ee54b7620292dd1b6e2334acc8f212eb24d5c05288cb08be1f3c91894690d4e23649008f751d2655b4b7f930528f13c865c595991b6e2334bac8b0b15ea3c8486597b325ba029453e96492aca4fa4b0780a511965bfcbed81ed03e65bfc46b854d19a24d5cbfe975921962c2c8ed95dd2bfe399c616965b214a234405288cb0f9e117ca348c9511b233949008f75026a53d484b8ed1244a3fe435796ef1dfa451ca13939d0d12212c7168f1aac1f4fa496e80a5119636dc466959917165bfcb0781f3124a5bfc9ab97fd2eb223348658b0b15ea3c84bd991db014a) (ReplayFast.packedGroup 3 0x601e46888cb300e3654acb936cadbf5b7c86b8db70bfe22ccbac8f0d11ae22046db85ff11a222ccb4690d71fd65e0442d935709821014bba90c50eee3dcc914955b08ba3b1438d960aaeb323542029354adbf36dc37e96de9e1b435c6db8f0d0ece5fca786d35707524fc446888d51e1a5d648e796a4aeb336dc78687752eb21ddc91488d111aa473c9ab823105fe0ea486b885b11664de4022815d1caa53446db84c12da607e486b88b32eb23ffcbd554d1a9a255dc8c78f3d1c8a5424a1d53f1a1ae36dc9ab8fff27e2391272ac8cb1caa1c2473a53799b6e3c34bac88d12da607e486b88b3119a3ffc9bc97aa9e1b)) (q (ReplayFast.packedGroup 2 0x58ec2c38f732726235cb69943b2ce23cc403e9368a6ab23542029354a7074e0c3b390d72fe636da9c1c8d126ae5b7c12c8db721ae17fc45988d505fe4e0cb6f8dad1b6d4e0e46b938311021f747f597ad2ec25a8cc03935f119a080402283b102ba37649a18f310cfa1eeca0c918f04e643a423c958b2411) (q (ReplayFast.packedGroup 1 0x435c46988b32f7a234a86bc40921ae36dc2ff88b326aa4d5c86b8db711664e0c91a88cd07624fc40ae82011bb2011444d96df04b217fc17f84c10cfa) (ReplayFast.packedGroup 0 0x233c86b95cf2c99435e86b88d30bfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000000080002000000008000800008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000000080002000000008000800008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000000080002000000008000800008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 107, 123, 157, 175, 205, 207, 219, 234, 243] 0x804000800a000000080002000000008000800008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
