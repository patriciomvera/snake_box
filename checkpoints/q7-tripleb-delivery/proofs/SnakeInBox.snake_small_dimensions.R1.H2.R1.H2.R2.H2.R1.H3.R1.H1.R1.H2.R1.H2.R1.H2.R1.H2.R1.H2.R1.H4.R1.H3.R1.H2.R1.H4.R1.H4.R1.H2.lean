import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63d479873)) (.fork (leaf 0xfe1dc39857) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x10914b) (leaf 0xeadce252)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb1d5c2b6)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x138840)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xee15c1b817)) (.fork (leaf 0x19e27c4780f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x105e04262)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd1d9c244)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x140850)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023c470881)) (.fork (leaf 0x18622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfadee25c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xc2d7e23c)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12c651278)) (leaf 0x3b83f0700dd1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x110619430)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xdedb624c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x10c16f) (leaf 0x144e82502)) (leaf 0x3d03e0780e91cc32054068))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 35 4 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 42 4 (by decide))⟩,(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0xf61ac2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf25dd256)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xb9d6c236)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x124e42274)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10ae0e41a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13e675282)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2444688b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xffdf83ee)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc9d8c240)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x133e6027c)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1b62744d893) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x115623444)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xe45c124e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x149e8c516)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 7 3 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e434859) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee5d53a8)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1398c2)) (leaf 0x3b03e0700d91ac3204c058)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x620bc1682b)) (.fork (leaf 0x1a228448889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x108e0a264)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd55a3246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x5a034)) (.fork (leaf 0x19226444809) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12f82e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xc658523e)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13065927a)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722644a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11361f26a)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xe0dba372)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1448d8)) (leaf 0x1f63ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12d82a)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11d88a)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xd219422825) (leaf 0x128649276)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xee1cc2b853)) (.fork (leaf 0x117195) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10de14266)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xdc5b124a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c4f6)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1322240c809)) (.fork (leaf 0x19a2744680d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x102dfe3fa)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcdd94242)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x136e6627e)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63ac6d8cb)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x118e2a26c)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xe75c738c)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14ce92522)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xee19c2b837) (leaf 0x1478de))) (.fork (.fork (leaf 0xda13425845) (leaf 0xecdd2254)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x11a804)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11ee36270)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xda19416825)) (.fork (leaf 0x1a224447889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x107607262)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x123816)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a66d4d8)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x87)) (.fork (leaf 0x13224444809) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfbdf03de)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xc4581300)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13d84a)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1422644b889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11161b434)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xdfdb836e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x145e84506)) (leaf 0x1f63bc7586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 42 6 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023e4748d9)) (.fork (leaf 0x1021f43a83d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xf45e1258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xbcd722e2)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x126645274)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xa213c2684b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10ce12266)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x12589a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x140e7a284)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x12620c09803)) (.fork (leaf 0x15a2744888d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x101dfc260)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xcbd9031e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x134e6227c)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3946a8c5)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xe65c5250)) (leaf 0x1161bd)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14be9051e)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 15 4 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 44 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf05d9256)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb7d68236)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x122e3e272)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x109e0c416)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x124818)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1418d2)) (leaf 0x1ee3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x79072)) (.fork (leaf 0x15623445883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xc7d8830e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13e8cc)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x13e2744d893) (leaf 0x2b9))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x114621440)) (leaf 0x3a43c86b0d41a630849052))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xe2dbe37a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x148e8a288)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 5 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x110a1f)) (.fork (leaf 0x2022043f841) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf85e925a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc0d7a2f2)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12a64d276)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xee1cc33863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x134838)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x142e7e4fa)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xda1341680d)) (.fork (leaf 0x13e2444788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea15422815) (leaf 0x103e003fe)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x122814)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x137e6827e)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac728e3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1468dc)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63cc59873)) (.fork (leaf 0xee1cc33837) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x12a824)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xb2d5e2ba)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11de34270)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14224447889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x106605262)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd259d338)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x139e6c280)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x85)) (.fork (leaf 0x18624c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xfb5ef3dc)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc357f2fc)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12d653278)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e27c4b817) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x110e1a432)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xdf5b736c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x145683504)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 39 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 42 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x112a23)) (.fork (leaf 0x104a07) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12c8a8)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xbbd702de)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x125643484)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2744c895) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1338b6)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd9dac248)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x10a16d) (leaf 0x13f677282)) (leaf 0x1ee39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2744688b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x130830)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xcad8e240)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13466127c)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba354668c5)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1368bc)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1288a0)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14b68f28a)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(conC h 8 (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 44 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23dc738b7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x148860))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12b826)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb6d66234)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x121e3c272)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x340580a012223846010) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xd5da4346)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13be704de)) (leaf 0x1de3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x6604c)) (.fork (leaf 0x11e23445883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfe5f525e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc758723e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13165b27a)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x14227c4e89b)) (.fork (leaf 0x1b22844c889) (leaf 0x2b5))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x113e2043e)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x148689288)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x2022043f879) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf75e725a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xbfd782ee)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12964b276)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x20238440861)) (.fork (leaf 0x16e2644b893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10e615266)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xdcdb224a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14267d4f8)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19222424809)) (.fork (leaf 0x11218d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1035ff3fc)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xced96242)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13766727e)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63cc6d8d3)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1378be)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xe7dc838e)) (leaf 0x2023045e8b1)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x14d693524)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 44 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021e43a869) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xeddd4254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xb4d62234)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11fe38270)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a224446889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x132834)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd45a1246)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13ae6e4da)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x4f01e)) (.fork (leaf 0x19224444809) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfcdf225c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x11f80e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12f65727a)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b22644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x111e1c436)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xe05b9370)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x146685508)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1021fc3785f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf55e3258)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xbdd742e6)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13b846)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2744a815) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10d613266)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14167b4f4)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x18620c21803)) (.fork (leaf 0x19a2b44888d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1025fd3f8)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x121892)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13f84e)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c668cb)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x117e2826c)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14c691520)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf15db256)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xb8d6a236)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a844)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2744a893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10a60d418)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xd7da8248)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13de74282)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x610a212422843084)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xff5f73ec)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x120810)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13365f27c)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x114e22442)) (leaf 0x1b235469855))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xe3dc024e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14968b288)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023fc78881)) (.fork (leaf 0x12622c41803) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf95eb25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x11e80c)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13c8c8)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023e440879)) (.fork (leaf 0x16e27c4b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10fe18268)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12681c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x144681286)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xba1540e815)) (.fork (leaf 0x19e27c4888f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd0d9a244)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x104169) (leaf 0x13866927e)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11be3026e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe9dcc252)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x14f69728c)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 45 4 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63dc79873)) (.fork (leaf 0xee1cc33857) (leaf 0x15069928c))) (.fork (.fork (leaf 0xa213425845) (leaf 0xeb5cf252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb255d2b8)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x10218428821) (leaf 0x1388c0)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x12223c46889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x105e04406)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd1d9c336)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1408d0)) (leaf 0x1d239462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x5)) (.fork (leaf 0x14624c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfb5ef25c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc357f23c)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12ce52278)) (leaf 0x1141dd)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x110e1a268)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xdf5b724c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x145683286)) (leaf 0x1101e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 5 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 35 5 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1101f7)) (.fork (leaf 0x102a03) (leaf 0x149862))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x12c828)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba56d236)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x125643274)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xea1942a845)) (.fork (leaf 0x16a25449815) (leaf 0x152874))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x133836)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd95ab248)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x13ee76282)) (leaf 0x1de39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2744688b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1005f93f0)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xca58d240)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x133e604be)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1722dc5a8b3)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13683c)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x128820)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14585a)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 7 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3945a875)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xeedd63aa)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb6565234)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12163b272)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a22c448889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd5da4246)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13be70280)) (leaf 0x1ee3bc748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x5b036)) (.fork (leaf 0x1922a444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12f8ae)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc6d8623e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x130e5a27a)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722844c889) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x113e2026a)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x12781e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x147e88288)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 17 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 32 3 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 43 3 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2022043f87d) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12d8aa)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xbf57723a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xea19422825) (leaf 0x128e4a276)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b23542c855)) (.fork (leaf 0x13e2644b893) (leaf 0x154878))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10de14426)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14267d284)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x15222414809)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xce595242)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x136e664ca)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13783e)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xe7dc8250)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14d69328a)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xed5d3254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xb4561234)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11f637270)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x15a29416825)) (.fork (leaf 0x14224446889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x10760740c)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x123896)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13ae6e280)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x4e01c)) (.fork (leaf 0x15224444809) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfc5f13e0)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc4d82302)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x13d8ca)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x111e1c268)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xe05b924c)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x146685286)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x159eac556))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf4de2258)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xbd5732e4)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x126e46274)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153876))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ce12422)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xdb5af24a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x14167b284)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x14620c11803)) (.fork (leaf 0x19a2744888d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1025fd260)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x121812)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x134e624c2)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de39c678c7)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11762744c)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xe65c5388)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14c69128a)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61cc3583b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf0dda256)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb8569236)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12363f272)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xf61cc1d833)) (.fork (leaf 0x16a2644a893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x124898)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13d673282)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2102202402803004)) (.fork (leaf 0x15623c45883) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc8589310)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x132e5e27c)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da394568a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x114e2226a)) (leaf 0x1141d3))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xe35bf24e)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148e8a512)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 6 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x20220438841) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf8dea25a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc157b2f4)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13c848)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023c440871)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1348b8)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xdd5b3364)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1438d6)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xde13c1780f)) (.fork (leaf 0x19e2444788b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x131832)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x122894)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x137e684ce)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63cc758e3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x10915f) (leaf 0x11b62f26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xe95cb252)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14ee9628c)) (leaf 0x2023c4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 45 3 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x14785e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xb355f2bc)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11e635270)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1422741081d)) (.fork (leaf 0x16224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x106e06262)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd2d9e33a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13a66d280)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x7)) (.fork (leaf 0x18628c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x109151) (leaf 0xfbdf025c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xc3d802fe)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12de54278)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3345688d)) (.fork (leaf 0x13225c4a889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11161b268)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xdfdb824c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x145e84286)) (leaf 0x1f63bc758ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 42 6 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021f43a86d) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf3de0258)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xbc5712e0)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xda19431845) (leaf 0x125e44274)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xee19c2b847)) (.fork (leaf 0x1aa2744c895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10c611266)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12581a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x10c16d) (leaf 0x1428d4)) (leaf 0x1ce31c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x11620c05803)) (.fork (leaf 0x19a2b44688b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1308b0)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xcb58f240)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1346614c0)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da394668c5)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x116e2626c)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe5dc4250)) (leaf 0x10e1bd)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14be9028a)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12b8a6)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11b806)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x12263d272)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1622b41882d)) (.fork (leaf 0x1a625449883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x109e0c264)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xd65a5348)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x141852)) (leaf 0x1ee3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x72064)) (.fork (leaf 0x13623445883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb615429813) (leaf 0xfedf625e)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc758730c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13e84c)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11462126a)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xe2dbe24e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x148689510)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x10ea1b)) (.fork (leaf 0x2022043f861) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf7de825a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc05792f0)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x129e4c276)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xea1cc32863)) (.fork (leaf 0x16e27c4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10e615428)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x142e7e284)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x11518d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xcf597242)) (leaf 0x3542e8570ac1562884502a)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1376674cc)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c728e3)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11a62d26e)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x129822)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14685c)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021e43a839) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xee5d5254)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb5563234)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x139842)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xde19c17827)) (.fork (leaf 0x16228448889) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1328b4)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd4da2246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13b66f280)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x5702e)) (.fork (leaf 0x15226444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfcdf23e2)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11f88e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12fe5827a)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3545a895)) (.fork (leaf 0x1422644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1358ba)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe0dba24c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x144858)) (leaf 0x1f63ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1021fc3783f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf5de4258)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11d80a)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13b8c6)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xea1cc2a853)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10d613424)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xdbdb035e)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x141e7c284)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x102dfe260)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcd593242)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13666527e)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac668cb)) (leaf 0x17a2744d88d)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11862926c)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14ce9228a)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [77, 70, 94] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf1ddc256)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xb956b236)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a8c4)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x20230440841)) (.fork (leaf 0x1aa2744a893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd85a9248)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13de744e6)) (leaf 0x1d239c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2444688b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xffdf825e)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x120890)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13365f4bc)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x13e2744d81b) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11562326a)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x149e8c288)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 40 4 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023f460881)) (.fork (leaf 0x14622c41803) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12e8ac)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11e88c)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12be50278)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023f44087d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x110619268)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x12689c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x144e82286)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13a2540e815)) (.fork (leaf 0x19e27c4788b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x105603262)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd159b244)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1386694d0)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11c63126e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0xea5cd252)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14f69752c)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(inc h 16 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 45 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc0ad4ead880e0f6a755c60d0f5e1e22754c3db1d4f09941318dfa9d4b0fd42d14ea384ae094c6fd4ea190960b9403380a09d3f096c12c8dfa9d3b08c411b8dfe9d3733446704e4d9c9a2c6a74cce4d16313a5e7268b169d2b393458a4e939c9a2c4a71bce37145d3a4671b8a2c9d1f38dc5154e8d9c6e28a2745ce37144d38be7178a209d1338bc50f4e879c5e2872742ce2f14353a0e7178a189c4338845014e819c42280273fce2113fd39f671089fc9cf738844fd4e799c8627ca73bce2d134539d671689a09ce738b44cf4e719c5a2672737ce39130138ce71989709cdb38cc4b74e359c6a258a714ce3512c138fe4a98e3f1c522512735ce3f128139a6424862a9ccf21242b04e65908a12ba731c84508e5398642180c49cbf211c0394e5d908601a272dc847009139661308dfa9caf14a429588649cab215c30587af0f15394e023884e9ca3182c3d786429c9f381425086c9093139365878e091621392e2de85bf0b82170c70086bb0d7a2192724c129109d391e3ba87771bf939164bc897b1c4b12b44284e1f898a01c44294e2193ee381c4fc4e2f942a285c715c0d7109d389e502888b140d388e5188a331c6303fc4274e379446383c5124e3d93ca278c4de8887137d390e72189d313c1390e7218e3d1c5a269471d89971c6e261c71989771c62388c7138e2b1c5e388470f8cdf19ba241a70fce1f1229388671089229c5f38bc4964e2b9c5624ea713ce271295388e711895a9c6338c44b44e3d9c5a38ec71c8e331c6a26e44dd89a91346264c4ca898b130625c44b18e3d1c5238944a18945127e24cc6c589309c7b254c71e894e9c8738b471d8e39139e27444de89bf1c8226d44d18995130225e443f897a9c8326fc4de89a7110a26a271fce3f125e380c4984e3f9c4a24ca71ec509109938b64cc8e0d133538ee71c8e37130938e671c8e3b1c5a38a4712895512ae253c4a18945127e24cc6c489309c7738d44b24e399c6625ca71bce371c6a38c44b34e379c6625d271ac95d1c16257a719c96b1c0a25b2718ce231c5a2562711ce271c462522713ce2b1c4e24e2715ce2f1c5624aa717ce2f1c62337466d89049c63387c4894e2f9c422482716ce231c52251a711ce271c4624da713ce2b1c4e24a2715ce2b1c5a336c66c89029c5b387c4884e2b9c42247a714ce231c4a24d2711ce271c46249a713ce271c52336466b89009c53387c4874e279c422472712ce23124a38947138cd519a623f2713ce1f1215389671089189c47388c7128cd719aa23fa712ce1f1219388e48d8e21908e245a70fc8431211387600488c10015386e00488bf0015386600488bd0015385e00488bb0015385600488b50015384e004889f001538460028875000d383e0028873000d38360028871000d382e002886f000d3826000886d0005381e000886b0005381600088690005380e000886700053806424884510c137fe423884310bd37f6422884910b937ee421884710b537e60058841001137de005883f001137d6005883d001137ce41d800a9be320a40054def904e002a6f6c7fd001537ae3fd800a9bd31fe40054de78fee002a6f2c7590015378e3ab800a9bc319040034ddf8c7e001a6eec63d000d376e31d80069bb318e40034dd78c6e001a6eac635000d374e31980069ba317f40014dcf8bf6000a6e6c5f70015372e2fa800a9b9315bc0034dc78ada001a6e2c56b000d370e2b480069b83159c0034dbf8aca001a6dec545000536ee2a180029b7315040014db78a7e000a6dac53d000536ce26a80069b63134c0034daf89a2001a6d6c4cf000d36ae26680069b53132c0034da78992001a6d2c4c7000d368e24b80029b43124c0034d9f8922001a6cec48f000d366e24680069b33122c0034d978912001a6cac487000d364e24280069b23120c0034d8f88b6000a6c6c4590005362e22b80029b1311540014d87800e114c0024d85800e11440024d83800e113c0024d81800e11340024d7f800e112c0024d7d800e11240024d7b8006111c0004d79800611140004d778006110c0004d75800611040004d73800610fc0004d71800610f40004d6f801210ec0054d6d801210e40054d6b801210dc0054d69801210d40054d67801210cc0054d65885e00226b1c42d0011358621480089abf109c0044d5d882200226adc40f0011356620680089aaf0f140044d55878600226a9c3030011354618080089a9f0bfc0044d4d83ba00126a5c1db000935260ec80049a8f075c0024d4583aa00126a1c1d3000935060e880049a7f06940004d3d8346000269dc1a1000134e60ce80089a6f066c0044d3583320022699c0e5000934c607180049a5f03840024d2d81be0012695c0dd000934a606d80049a4f03640024d2581760002691c0b90001348604180049a3f02040024d1d80fe001268dc07d0009346603d80049a2f01e40024d1580ee0012689c05f0001344602e80009a1f01640024d0d80ae0012685c0550009342602980049a0f01440024d05809e0012681c04d00093406015800099ff00a40004cfd804e000267dc025000133e60028023000d33de0028021000d33d6002801f000d33ce002801d000d33c6002801b000d33be0028019000d33b60008017000533ae0008015000533a600080130005339e000801100053396000800f0005338e000800d0005) (q (ReplayFast.packedGroup 6 0x213280dc51510994066287884ca02f14444264e1d9c3a10c27ebc36d06e6218a719c8570fce3dc47ae4e7f9cfe38cc4f689ef1c7a21344e989d713863f5c80ac9a709d626a2719c9d31c653d1e5e78f4717a1404e0fa81f91bf5404620480d51c75403e42780cd026e3b9a806c74f0c8e1a62805c3131bf54026386870f10c93f4e7e989509c6738cc4ed4ef19de232a2803cef1194d3916722897c9f7b3ef44c6500590a212a480050038cee2152800c8510b82169a7ffc3b50752218a7fecb8104722e0a7fdcab90b8a2aea7fcc8510b7e15442d54ff7979e1c0c5e84ff58e9a21327f9caf51c7e2bca7f8cac715922ae455d8aad113a2a927f7cb810d4a2e0a7f6c5b110a53fae10d88549fd307341af4fe781aa0d727f2c48110993f8e12482d505113eb67628fad1c013f86098884e9fbf128c24e884b05b202827eec6ff0df6219275dcebb10b13f6e1d980ed07113f662b985751bf938fe0c788530be2213273cc17b02d939060bd816d1c5b055c0aa8dfa9c770ee47bc4e399c061172721c8550c921f6c33e4e7590a216ac46e85a69cef21444048e218a9e168a717c8530aba16fc2da4e378d921b146fe4e2785520a944314fd59faa389c71b8e2f1d02284c7108e771cea390c71c8e3b1c5a27cc4fa8e411cf226a44d389e513c625e44bd809309da212a73cc981132a39e44d489e5131614144264e79934626444d089b71396274c4ee4e759cea26c473c8e3d138d39de73c8e3d1cee272c4ef8e4313e9389e7118a3c9fab293c5268fd51c4e28fa7eace81141e3a247488e359c4628ea740ce811c6a38cc4ef8fd51cee273271ac9f11c66274c4ed4e339faa27244e38e411faf39cc4d64fd59ce639d44d94e739ce63f547eb8e331c6a3f4c71f4fd79c8a25fa7eacfbd131d3f4e426894d0902253a7e8cb011c262c0a7e7cb3b1c222cf27e6cb490cce2d2a7e4c84d180e1d4c6044fcb9f963f2442b8c7d0fd231ea7e5c85518f60e8463e4fc998f63d4c63e4ef19de232947b88ca29de33bc442b4e6f9982386c6614fc7999238746654e779cea26dc73b8fbd1c76264a73ace751f8e39147374fc79f7a2642722c97912f63914033884a9f8b2cbc0e78b2c9f87056c4294fc18aae168a7dfc0cf026e04c27dec9891c3e262a7ddcb7b171e2e445c08b8316ea22ac5b64fb9849606b41444fb790aa194c39a84650ce93ed642a846f0e6a3bba7d9ce011c1a37fa7d8c8550e6a2154237864d0ce93ebe0e381f5034d374e42b8dd71ba61e127d6c6090cf93eae2e085bf1d893ea635888649f4f1a4434d847d1f46380435488649f4b1a6c34a8dd708fa38027d1c6a71f313e863f687d70fa53e7e25285ac9f3b16a44284f9b8aae16a27ccc6ad1c013e5e3ee87d29f2b215c6ef8dd90f113e4e26d846308b93e4626c84db1bf93e3e3248f8d8fb61f4a7c5c2410d4a21527c4c851101616926dfcc5b06e231726e0c8511b8236fc2d24f8790ae1e2c474878c9f0b16844284f83848608f46ff4f8180da37fa72cc25d1cb13dfe0af88529efb0fcc7b888569ef70f8442c4f79839a0d527bbc0f5072604527bac7670ed237f27b9c8571c221ef41bd4f71902621427b7c84d0a22369c7b6c51b1c013dae280884a9ed3196432f8dfc9ecf0d9c1b48dfe9ecb02140438dfa9ec70c941918dfa9ec30e2c1c888629b4f21342888da70a193d7e1f8830f07cd3d763c388569eb714e429d88649eb31ec43d687ab0f5e3804299853510c93d5e62d87b318b93d5646b87289ea70e743f088549ea303a47674f4f838a0d9c7a6c35f111e0d6277dc24d1df53d2e2c5858910c93d263268dfc9e8f1c2c3838e009e8b22340974f439d8a19e27a0c7710ede37f279fc26704be13747924f3d8c9e19d279dca6b15013ce625b85b69e6f232428b4db59b6a214a79ac3091e113cbe797884a9e67213c773888f1d953cc677286769e5f141c28484fc9e5b36946d685129e57323c70b8c909e271cd47894f29913205b2774c18b1dd13c9e18783e49e4b191c3944f23979e0ab45e84f21849a0f8270fce1f10993c7e5d28bb69e3b305470a8c169e2332bc7884f019e02215278dc31907b53c6645783e29e2f16ec4294f158c423802789c4dd0c8e23d43944e199c3232e2788ce19196d3c3e3d687ab10c93c3626e84fc9e17194433a4f0987e20f92783c84f069a0d240974f0590a6056478188509dff06f477f4f038b7e16ea780c6890d0619da77fc61110ad3bf626c84989df70fc41ef4ef98aa6380277bc28511460a1a77ac8fb0fa53bce62d836b18b93bc665183f919493bbe42a867511da19ca776c70910c938666598e1919693bae426850d11aa143a771cee3109536d66dc8db50b753ba60a8816a9dcf04cc4274ee58d3e1a844324edb9db62152771c4fb11aa13e2770c69311da1a4276fc35b114e0d7276ece1908253b6e32286030ce93b660f381e11bf53b5e7008ec50c3e1a6276ac84f01aa0ec47244eb383e23aca769c0d506a93b46703854d0ae6151a767c175113605ba766c2ab054e37fa765c12d109d3b262eb85df10c93b1e34a88eb0d313b16351869d1c013b0e33087f10d213b0642a846d0d4619e275fc30907cd3af627f884a9d7710141ed4eb78dfa3ada75cc26904d637ea75bc7011c013ad6281884a9d6707ac6fd4eb1894a3a82757c853080e) (ReplayFast.packedGroup 6 0x39aa897cc3918a144b661c8c4a9c8b30a45fe8e44a2572f545f35129a17e2f12893cbab178944965d58bbea2472e1c5ce51219f9a2dc2711cb5d16e13f3e5ae8b769d2b3a547e74fd19fa23f3a85acabf15a542f655f8ad89d2742cc5544e8f95262aa2860ca93155d39ee73d8a809d173a2c52e50cb94862972864ce8b14ad43365218a569f933f248668c4c9f933f2486490cb18553f267e48c3aa193431c72290c917fd431e86290c717d1431686190c517ad430e85f90c3178142fe85f90c1175942fe7f990bf173d3fce7e28ff317113f167e68fc516e53f367e68e951d1e3a4c5924fcd9f9a2d7a74ad0bb1d2a42f457550bba17242ec56a50b9a16e42e456050b7a16642dc55550b3a16642d454a50b39cf642cc5414e7b9d0639ec5364e839d163a0c52c4e8b9d16388c5224efd9f520be27d9c2430d561ad411e8fb29c0b1b4c24e8e050b3612fc77e511f8be612c288ec75508ed446e3fa8616a233209431851179072208a88ac8390f85444e41c8712a22320e4317510f9072158a886c8370bcd442e0cb8194a213065c0655107832e012a882c2fd05f53bc617e82469cdf0bf41004fcb884a0df2739c42300d53a267448e729f7b3a244eb8fbd1f9627aa745ce891d1639bc4ec4f2b9e563bc286bcf2b21ad434e86990d6a2073164635510198ae31aa87fcc5918d143f662b8c68a1f730c462350f99862311287bcbf31c5143d65e68be0a1e72f345ef50f197962f7a877cba5177143b65be8b92a1d72dfc5c950e996fe2e52873ce7d16d1393656f8e4ca1cb2b8472650e3956e2b2a870cab51595437e55b8acca1bb2a2454f4e8195162a827eacfd514f139fe7ea8a769ce7275c7454e899d1239cc4d74e899356271274dccbb1d353a4665d8cbea1b7436c5304e35a1b6297a7ead0db1faa298a746ce8d148d436e86d8e351d223a2473f8e811421436e7468a4aa1b33a345244e9b997a3a6a70cccb11c313bc66508ef0a1af327c7785007993a401a86acc9b200d3cae63c8f2aa1a731dc7954fd398ea3f4a868cc731fa539ae6388e6aa19f31bc73550cd986e3f268658c269c5330147144e6d980639b278ecc011e3a3f246074f1d9e3a3072865d0c921962fec7e48c0aa1973c7460c50c997ca431e5e990c5977a430e5d490c1973642fe5c28ff396de3f167e68b5a9cfb2cac73e4e8596523a12743cb271d0d3f3e5918e8e9f9b3a4c7e68fcf16423f145984fcf9f9e2cfa7e6cfcd169939365788e4c9d332bbc74c4e9795da3a5a7e8cae91d293a4e85e8e931fa22b9c7f98af69fa33f4458250bd95a242ee55e90b9954e42de54890b594fe42ce5348e7b94aa3a0e7118a409d1727a47de4e239f96388c7458e831412279c73d4e239c4628d27e5c9d51cdf26ac4e04e71927e39c27e3c93d1ce13a6e74d8fc71cde331a7e3cfc7199d3a6e74d8fcb1cde33127e5cfc719993cae7958c8d1f96320a795cf2b192d3f4e7e98c8b1f9632027e9cf2b192939ae7358c891f9631fa735cf2b192538a67148fc9182538a678e8c209cdb39b47e48c109cdb3c7460f4e459c8a3f246064e459e3a306a73ece7d1c8a3f1459c4e459f9e2d1a73ecfcd16a93a167428e7d1f8a2cda73ecfcf16893a167e68b529d0f3a1c7428fc516693a167e78b429d0f3f345a84e8f9d1e3a1c7e28b329d0f3f3c5a04e8f9f9a2d3a726ce4d1d1e3fcc57f4e8f9fa22c3274cce991d1e3fcc57e4e8f9fa22c2a74bce971d1e3fcc57d4e8f9fa22c2274ace951d1e3fcc57c4e8f9fa22c1a746ce8d1d1e39fc5068e869d1b388c51c4fbd9f7a3a347428e7d14153ef67118a369ce339c47de8e451cda38a47358fd2a16315644284fa98ea621327d3c5bd0b82170c2df8fa70c42380423e86951f463ea2754c85908063aa2703ce0701f2034405e50af9c12195c31285fe9fd3100c7f44faf9c123eba856ce07061a02fc05e4f2790b20fc47934efb90b209341f88efb11360f927accefb10b13e4e7018f929eb71eac3d68f5b1eb142ae7028063049e0182854ce0701ee034c05e50a79c0a3bf2782c1511e09429671f8192a14721641338eac9ca338447284d159a3e345414d50a19a2e348414d509f909613f44668eb4a13b05b444a8170a13721442d588cf0b51426642c83e511360f7a796cf2d1099425e1f18858a12b0f6c42c509387ca2162848c5b910a5423e2da8852a11b169c428508b8b4a2142844c5ab10a1421e2db8852a10b16cc4294e139c2617e2841ce090bfd385e70b87fea1031e2442b507f9c22190a70dce1b085541f6052884aa0f713ec425507989f2212a83bc4fd109541d670684d69ccf38ac7334e5f9c3e397a839ce09034d41c67058494a0df38543ad506d8cfa2152835c67b10a941a670380bca0cf385418250659c1e15c2831c09f10954186054884aa0bf0284425505d8146212a82dc0a71095416610b8854a0af380c0165055825e213a829c21510a9414670881dea09f0cec42b504d8672215a825c33710ad412670b83c6a08f04ac42750459c16016a821ce070a8d4106709819ea07f0574429503d843e215281dc21d10a940e610c8854a06f1e2c42b50358f1a215a819c67310a940c63c78856a05f19d442a502d8cf22152815c80710b140a62d18850a04f1e1442b502587ba2162811c513109940867028498a03f145c426501d8a1a))) (q (q (ReplayFast.packedGroup 6 0x474e8e9884ea41348247389235109611c47e3520990aa3f1c01f8e70a3d347a49048854a40f2fe45fb920724b6212a95ac4e7097a4082959c0f5075e0e22958c84b010e05ec018905ea55f07341d78354a55b03cc6ce52ab84de09b482f52a9808600bc82b4f3590b2100c79a52a78f7e1ef4700506185be0ba4431518f85de0b42915d22b231e37fa68acd1521424182952ce1f09860a6a951cfa90e9a0a828cad19510ad4a863a7884ca53f0b64168529d90ae15543028f5ca537073417982a0a533213494bc4e709d237f294acdfd1e82157c7684d9d8062415a6cacd951b3a4062949d13905b21ca26c5cd8b1b1240726c9d0231b264072948c85710aa38048ba860b1bbe41b2815c859103640aa947c84b0a3611ac8d4928d919641da945c51d0a3e21928d4d1a910954a264268519096e407a943d27111963992942c84d1c0211f47b75283909a146425b9022a50300bc0209056a4ff0bcc7d48ec5240245da93ec85710a235fc6c1855522ea37247ce527b87620e2293cc127024a0d7293bc85520d641b4238926d022549d625e90a6a4e7212c2ee846f1dc5399642885bf1cc949c642885bf0aaa3e72937c6290f5149b63f48f5310ad3e5642b847d08fe38046fe854f1f2949ae2ec85e11dc949a60d892609e5f400c6ec902ea377212c283850923763cba933c47101e6415a932c84f008e213c1dc80d501f63922931c5e301d205ba6e2d0291b8a4232930c1c920e5497e3ed8856a4bb215c0d981ad1eba1f6c42a525b8e7e0b9c42a5259909a11f49295257806a415a92acd9f1b3641e2929c84d09863baa928c5250a462192927c47d1099478642a8ec523c23802926c35506ba07146988dfea3bb2e845da8bc723b936c642a8ec51c02182c83651ffa3fe41b26d4c40507cd36966d28da91c79479e0c591e69b5336a46d89018a4970a341458f4ca493315488191d1248f3bcc6324da59b5a369480c524594ca052c533524382424642920c8510b8212a471e509b90a2175c2de909aa47f0fdc70d523d975e3ef65e18bd89c7b214484588d921193ce64298ec51f563ce2744ce891c7a3ef26f5cdeb10c948ee032914ea47300f4237905ea46f126c84552359f8e00f4738523396c22dd2918ca650b0e299a684d07d20be42846848dfea45f316c3df8c5ca45b41f4684905ea45701941558ef6a453299409f8a66a44f2f3c15c8bd0a44b37fc8a780372321488e61e8c4ea4432a3c54b52039fb2480a90fc77524294876453835aa437215c3b292198c1e1f6c8db521783960d5290ac6032105484e1dd884ea42307dc0f98dfaa41f11f434a520d82f603a40b7520b98923bcc87e8c5318ca4742904cb1d1dfe2c7a903cbf705d62fe28e7c365239d48163078790a4071524821502b91f640aa900cfa91d8e11f442651dda1ea44dc87b8bef21f239b48ee51ed8b7a47b28ffc8c720d547f62aa87b1204d464e42985bf232547ee42a860f1c8547e603384ab20bd47de4f289e3015e02cc6ff51f583963d328f9cdc71f3947c60c883b71c3947be7ba8f8ea3db170c43251eb978e2f728f4cb1d03762c7a8f3c0fd02d547966cc8d912031478e2e0908aa3c3182c81651df8a9e37f28eed0fd185e47448edcc4123b3314c63251d78c521fc434d51d5858637fa8e9cc850776321a8e8d0d321a2386486a8e911e223a6a8e7c36310c547366cb8d9f2031472e31186050ece420a8e4c5c11c01471e2e09074a38b064443151c383ee07cc71651c1952e2ab28dfd00311ca40b28dec8551d8a38043058e42a377232c7b551b9893a40828dbcf5d1b8e40c28dac16b112605c28d9c4611c7146c66e48dc3212146be42a87db235b183c8d5d02f1b3641b28d4c46b0a363daa8d3c8570fb61d748cd51a5909a146425c9022a3470e3c7ed51a1897e408283dc84b0e7a11bc42584ab0bba41ea8cfc17903123b3a6d7d0291b5e3e728cec84b0a32129475e519b90ae458c8ba5169a2d2214a8ccc72d0e723c3a7cccf990b9a173c8cc4f998b96173c2e885cd1f3221928ccc6b11c01465e42a8393007641628cac5550f7e409a8c9c55d2121464608a88890235463e0db82a70511463605b80b510c5462e2328e38a313212c7ad916308d2427a8c3ce1f20394616300861b2105460e25b85c7210946062338e38a2ff0c341858dfaa2fb1de41908858a2f7383c76651799b5236c48114f0390a6157478151779c023b14310869aa2eb215c81890350c1645ce2aa8e00a2e340d46ed8f5ca2df1cac3998f0e9ccb15548455161a2c239928b6c7610ec637f28b5c60521053eb67d68854a2d312dc2e091679e2e237c84350af8ec242ba8b2c141028e3b32703c14f1c0d458e3d787b11c0145860338e259c4a212a7bfc853207e22047bf4f45909e3d1476550af8c0e42ba805c3112015457e68c8dfea2bb45548a780651ded456e0d69072a2b300c404480eb20ad455e0e590729e6b3cd442c4d239a4a348c84a514d90aa00d48a65155826e04ec7665153863e0c746fd515182222244089514f826e04ec6ff514d90aa06e41cd9058a2970c5c8a4c3f107cd451e33686711eb945167b883f910ad450e019810120ad45062729020a27f07ec0fe8dfaa27b1dac89dc623210544e6173873710a944de7918bdca26b212c830887d20b944ce42580af2263019483e4e6b98be) (ReplayFast.packedGroup 6 0x391672291e9241239c48634e859d0a47a473e8b6aa7573a145b352e99d0a2d9278ecf1d25d139b65f88e6ca703023c9c053a989be21329d3c4eb10994e9642885e3030a212a9bfcd7f26fd4e0e6759382a6cf35e49b3538d8e7a4e3295bd2b710a548563229214a50f4a1c428521d824a049c90e9278a4d30c2c93452638baa498a9d1c5d50bc603cc0b7521f8c9e487a92fc1ad10aa06cc0d8925f20d948061799200a4bb06c492e51cb8c9e472a89ec6d1227945062cc84a12281450e0f891429e131db442c875d0ee63c2442b4fe7880a3f9a755ceab10ad4a566bd9294a6830c749a053a183d60c6c97b51a18d9e4682924c6ab1f061ad4924533598b631746df9334a55b021c956539f8b22126c25a9020a37f46fc42a4d439a86352c1ab50af8d8a42ba7bec41f1efa20047bd4e5d9c4a39729ceceff108a184a865d0d921954e6e71f85ed1d9d44c6898884aa537092494d53438b224d0a9cccf0f1eb6176475e5085a10a214a9cbc6650cc637f2884d109074d4e563ef8f2ea727183c3ed902ea72311a48b1538d89564e329c7c46b20d54e3630788110dd14e2e30788549eab1ca47aa816f09c60234425538997de39b29bfd37f10ad4e1e0239056a70b0e7c70d5383a2a64982815c8590d86202c2c9902aa2ff45fc9348dfaa70302446fd537fa2c61554840537d8a9e410a9bdc859083a3dea853c49f214d36a60a88da8a0534a546fe505ba0b6220c831514b862a0c5c6fd5149a292452c18a8dfaa6a721449a99028a6ab4d5442b534389424d0a94acd771ae6163c94a5379a1ee43e29bbcb5916c14da69b2936910c54dd65ec9373a5d22fac78e53718f6e31729b7c29517754db64258ebd11863daa9b5ccf719ea47dc42592d510994da65c08f8b17054d9e7ba860721054d965c18b81047e4d8e7f78854a6c32e044558b82a25744ac7224f498ca63d229afcc351879425e42c90251162425a9aec84d0e9e40729adc11b10f204629acc4e1093a16449a1535781e203cc6fd53558aae1f747ae535391c63e126a4cd491bfd4d464298aa31ff62ab4561534fa1a2476e97391daa69b31948684fbf9f7e213a9a5c74f10994d261aa8d4506b93fe642885dd1ff14d1e42885bf1c794d1636686cf1bf94d0e36784c120414d0612c81ad03c24982969c85710124b4a99fc10319c607c40199336a67b00cc82c4ff195923fc45518aaca67705cc441816aa673212c2ee9332a66f37ec7b29056a66b0dd4431533390961cd42379076a5bb2ae496e8abaa66305ec08a503990aa3fac4509038a65f0b84431532da5ce3102995c8a105094ca61d88354a64f0ec41ae5325836e4c7a991d1390e5e0a12858c8572162409a990c29d114a0a6a77fc1bb1dfe215298fc28910fa0a0a98ece1510c94c5e98b88569c4b019c712531b87264c5298cd2a71c1637fa98bd08111b640c298ac03b02254c4e0698354a623382c700530f8c4e420a986c1bb0c0e0a02681c7db2521342e6858d0320a94c2e89c872f05014c2671f9090a60f045c982c0c32162215a981cb6d17162e347f78b591c454c0642a803b072e416297fc8550c1e1f6c83691af1bba38028d0c4e723414ae695c815310a5347682f8d1d20b94bf642c81511d594bee124808b05e64a7a7b6c5191ed934a60898d2902294be6426901711a2406a97bc24b0396456a97acd4d1bfd4bce4e98e88a5e311fc8c051dd90ae1814719523584fe22b414051d1909e033c09b9054a493383c70051d3a38e3802966d2cd23a64922966c85723a6315488192cd23a1481e8e99207246a2e445d18b8b23b93a367388a53109e28fc9148e8d14b629ba905d1d324154bbe8e991d09f93481c91a920923d239c47e450f7a40e43da722d235240e3912735d1d31cd5433e8e990ce9e3b481c78e50d99ce243627e8d1e91fa13f3673891e924123f345bb4e87a3d23a1a85cce71241242e456c4e85a3d23a12873d1e921cd38d67388e34a5db39c47464e8ba41239c474550db9ce2436a85fd20923d239c485f8bbe9f8b39c48f492091f893a5690491e91ce23a52890d2091ce247a48904e939ce2482474950b79ce2482485b50c3a41247a473890c29fe7482473891e91fe62e72864d2091ce2432285dce71241242ea975d2091ce242e45694e7b9ce2482473d4e839ce248247414e899ce2482474450b39ce248248598aaea1bb39fc86e4e819cfe3a02894ce7123d2482489450d3a3a6434a795d1d31e55435e8e990d69fa7474c7e950d1a3a6434287dd23521f543e691a90f89cdb481c7364e29a40e2fd471452e9a46a30b2973d235185d4b966fd8e5903960a62971c0f701f637ea970c0d5207d4b7e7f88a8d152d4b762e785cd1c014b6e2e08e74a42b189490a52d997023ecc5c152d783d207bc6fd52d593ca14844f1523d974e3c8c91e52d38ebe458c81a52d181fa4b3e0c58172a59b31946338f571892313a965c60d1c014b2662d92a718b94b1e9048e7114a639ea962d13905ba1ca2961c233046a218a960c47908be38e295fc84f031603547f052bd9ffa2dd45ab8b60a10b42144718feca57719143258dfca573165442852b78b8212dc847525b85e6092414c4fc789d6137489a4fd58c0e3d7273fce711cfe3f549148a509fab38d47ea5235984645f46124e71940a39c450280c3140d39c642b90b1140d)) (q (ReplayFast.packedGroup 6 0x4ceaa48c55726a5523e26e884ca91b181c818548b8cb652263a78728a90f21442558e769c43204471051d39d6e474aa42c8590806455ca41ce2d212952068d791a6a277181c3b3913aa8ff181c89d547d8e7a183c817547ba44e37fc5e782b517a151e639e8ec523f551de9419284a8eb36049425275893e49d2a13c8570c1a509a6ebcdd728cd44f6303913ca4031ad4900501f9b0a360c7b6901f11924a0a8d4c8570eba1f6c30791a91eba466c2ce919ca37f46fc2358faca8e738347005471a6da3dac23881129b83157c6e08f911bfa3db4a37c47f25f1513ea278e00a8db05dc0c38172a8d751648914f3f8e9e3cfaa34d3050231493e762924ea8cf1a5c464869aa8cb2044943546382ee06240b9518b88fe462aa30c59124e9517e3558e00a8bb05dc0c4816ea8b71afc3a587289bd721549d88863207a353c1684de59bca37aa78ec5c10b7e47b43548e00a7b73a9c7d750d5a1aa3c42905c8f1259b1cc435f9014a2430fa41f68862a02b13743a68728a86750cc80a89bd109621344e992d522414bce80a92f2a1f743ec73e92cd24164f6a9e3d3c72866405478e4e45a78e4054a198e449f9343ec9665207a78e43ec90352c7a866405496352efa1f64bba9e4d433202a4f1c9e48fc8a2474f1c8914fcda86640549e48fcca1734054a1990b8a1df4f1c8774f1fa78e3c7a745d0151d1542fe9e3901528664f2485f4e95a866405474a5459a02a50cc8904e93a02a50cc74950b7a02a50cc85b50c3a78e50cc80a93c921853fce80a93c728663fca864d015219142ee80a943321754bae80a943325d539ee80a94331cf53a0e80a8e829d1340547444f3ba8663cea859d433202a42ca86ed43321b939fea198e7f15122a82894d3c7286640549e491289c3343ec70c4f11a1f63c42a2bd3c717415156a198a86a8a750cc5425451a78e2e8aa27c62122ee232434b544d9e6e408aa25c751289311fc34850b190b20fa41fe9092a39316fc8e44fc5a8664f1c80a8fc5224650ec7f94dbda3ce38349534db99b7236f47ae5081a60a420447c90b0a88f2b145478e8ea88b4fec08a54439d9a4a9298ac7db10aa4fec3ee9314a36711e48d954419d1e42f685e8e96a87b00eca1e543f9152414aa1ec0bf1a930e6c0894d0f8fba5002690cd211a1e352270ec2f71c393dfe42980d51efd34b66988d2d023550ee9b08b6ca1f732ac2058cac9d0350cc5438e809fe32acc7f85165a2ca43ec71354399d7a231475a51f39b9247caa1bc5c502c6214aa1ac0ef109d50ce53d92b914f94b7e4298aa515624b7aa18c85907e20954812540790b2501c84a542f9a1a37faa16cbdd281950ae9968c52a853195c32e8dfc9eb321642038f58a67b0b9499e542790ae1ebc8185333a516176c99954259c46508e85a8fd0a8434494895541f853e2204150541d9572058455d541b8182045aa0cc9e513c614c4a0bc52f10c950566fe93452105504e80a884d13a64b547415411a5e6405680a884ca7bb2a6455693dc9e43101c790540fa5d22de2a06d389269d502e32786551bf9502642b87db2061501e45b8f7aa80b130c37c5403a7020bcc9f2540191e21f4a989d153039a4c4a854d15321514ec616993b0a7ff2e047c18b82a7fb2e3c7dd8b8117064f7c5b086ab25ba431674b8ac315ad48265c09249170547a66978dfea47b48f49b94e718e6239c286fcfcf21bd4ed680093b49a3f0a0468f82889ce312ac3744f1da7923c7473891e9241243145f64e97a7923a5a722d3c91c893f469e48fd09d334f2474c50e5a7924392726d3c91c993f169e48fc4a2434f248904ff3a7923fca9fdd26d074221529fcc1bf20e5402e805838d07114fde0e7869aa7eb3f9402392a10d294fce7ab8c64a7e3062c0b5523b85120a140da923aa7df0fac1f793b89a4f07347f48d2706a94fb601b814d26614fae1f78e1aa5a3106c96853e9909600dc89a4d13a2e237247004d119a22344c7e153e78abe38ac994884e9a370a8468d8298a7cb0b5412482d0a49f3b1c92791769e271d3c7895221958e3fc47fd9220a61305bc7949308a7c721547628fad08da46fa8f3c37706f237fa968d2d11106479a9f0ca650b1a299a9efcb810d6a2e0a9eecac5151a3a3a9edcc3318794c661bc9318a7b34a5c6fe86530e514f5e39793cea7ab389484553d39c22380298cc37726314f469d28e3f02e54f3e3a58f24a65f0bb499753cda08638ac2af884f07720d529e5c82f10b14f2657293a515c5436e86d8a5314b54f1e5cc8251172d4f1681388f71eb94f0e293852d1c014f0631193bf88fe37f26a6cd4d1a8e0a1a9dec1c120e53b4e2028ed2a777215c84088e720694ee609e813910c54ede51f90cb14de29c49148a5121993ca6794816ea76b3714700527f8b8216fc93f4eed8e0a3bb29d9c84d0bd6147480f4f939aea3e4a9d8c2db10c54ebe6308fd2a75b21343a89252a1f7050c0a48ecc9f273f647c950df97163ff498150e3a1c6437c55c8abb15622a9444e8aa29d0f215c4048f5c9bdf3d746f79036a5cf21344e990151d1139566cf8d9720353dc68cd885722c63dc446e8811206e39543088e0122f60a228c1c79710a63c3c8b1879b230543de87b92e69c5338a497350f99c5243e274bce971d0d38d671a8a72a1b7436c53a52e7a5ce43ea73ed2e71885431e78e8bd517d9) (ReplayFast.packedGroup 6 0x4ff4a2890ef26a22b5c74b8b61137e41345f18bbb18da213c52994db24523a3c42689d3216a3f4486f8e2328ae54cc5da94b3178e4dcc87a9137271238a420f90fb105e3262a6fc9e513c6537c8fb4deba98a2132924cff3224627944f1936b17022e0c29b9248aa630ee4427504da09a54c41a4841d04be20bc97e5531a09a0544a98841f1bd6099413193572a2937ae1a4904d083e20bc97e5531909a5314425504da09a54c420e885306a20d141a4840310a2484c4268deb0772213a6f5c649109e0eac1db80e91bd6022c0bd94ff241a467c9cd92b902aa055c09091690e5e1d3ca888857209e490c890803105de4b9470f952e9bd7097c2018deb109a214442584ab10a6518439e92150c921d74408938d2a3622cc15092a51f5249fc8d4884d10a621442c988191b82423a8d4cefb0e4e46a26f5c85707e2413aa88c7db0c1e1d74a914db385de218a826d53110aa4134045841d0692213c074920d024e20bc825504d90a2212c25588552a62107412f8853068a0d24826885310962154a988349242636cc1dc884e9b67214440884ab109a107412f84030e621374417874f0cb64254a8d884f105a20ac95c81551f4e4a1ca75908d1b6651da826c857209e0e6c8a283e907da413498280bf26a653ac9d2884f07560edc074945d213a54446f5504b883a097c201909502aa055ca7592d724ae5212a98d5311099413e42b904f1112412aa98c853151a21445dd921329ca54c40bd841f105a20ac478882f2a6a0ee44275535a98a1d3c4df92f31f4e213c07495350e5e4854a4f948b27b24e6c2c7855f1e2e424428487a50d2154d690988530e9e213c4e980e9245228fc97690db1d02515454d90e3159e39345518ab11ff62b1c56d8e991d0a4edca298a9726a22b5c74b93ab16da2de48748aad02f62f8c1a4840310aa2d6401d8b6127fa5144877953504c6547471f8121022a464408d93fb10ae4c143ae8811215e3e1c3ce879f0f321ec4a338691210a12dc7ca553596b221545b68c9915462b3c51f8c6d2132294ca6d8e8f216a3f4486f8e2328ae2ed45e390f5226e4e24a998e2929664dcc73e8fc9187a30cc61a83352a0154ce5ac885522463fcc5c08b8313ca278c9b58527249154c6a62884aa903215c4089480aa5f3c0c927552ba2d2464c7004df38fb6183c2a78790aa0f234471751a990ae1f6c8d4520796c6481c7dd8b7b28a243a4877520797762d8c5bd8fef240e2dd47e78b6d2a0e2d5a6d9ce3f24c546a6425873d251e12ac8d48db31be650e42f0952aa48703a40b29242aa5b4c249d2908caa57212c255873d10ae183c408938d20621eac7ad94391ed617642359009295946a6425873d251e12ac42b94ad102246a48b455299ff62a926d9c857295a36cc9c655278fb654963ae9400aa17542c7e85523a9b254868c8951f1022215a708ce112785547e8c8811b260a3d72a8ed33b1d9e021c7165507844e08b492b9506aa371884a338ddd1bb21ba2a8cd35702d93e6655c8f99157545ce8b98f86aa2f21640a8841d280d441e88383c0aa2b05ec0b9818b109d52c609c94b0aa2739f462954ab85e6078ca55551182ae4b5aa87d1ed0e923e9aa86cb810d5e2e0aa85cf11216954260a88f20aa0f055c0aa8e2d2296541aa6bc0e9007605eca6b933aa95f163ca57545f97022e0c9ef945ea98b1cc4a6255079d4e40ea86fcb5921be2152a82c47d25f1540e4278a53245242daa6dca3f109e294c91494daaa0305ec6a453039eca39e29b0d45726c24c0aa7fc08b1cf153f65ba94e2a9f72f3c5e882b1056e218a885cb6d1fde442a6a4c03b1a91429685283bea9f3092471382a09baf377c6eb54f79c1e37faa7ac0f301e23964a749356a9e72b6c74c54f181223964a7554ef98b6479c62e4f37a8ee3db479b54ed94de514aa75c08f270253a696b9156a9cf3b649c154e589424ad29c1cea7270637eaa71cb8b28ad538601d9330a9bf383c9e154dd9cae458aa6dd0cd1e75536601e803b205d535e0908114a56b164495a51bf8e7a46faa6ac55d0f6215542df9064a9a74de49c491d8a9a33cec54c4f119e763a3a80fc4b7203d401e8038f10a84b509489154cfa16a3f447119209224553365b18b74a9973a3ca1154c99716515c5d754c78c1e5022a62c4dd2915530e5dd8ab124422b6c74c92e9155a2b0c8758b7915ae2e3c74b945116c243bc885cb75240d511e54c9446a14b429488583c0a88f2a8c9a88aad288d3e06150829d03863e02a60cad71d2d4bd61508d1b25e93a4e4de884b109a274c96a8e92a07b40f442a503b838e41ca6aec3fd1aba0a8281ed03d10f240ea85dd0bb1fa1476687e932d23b24bbaa5fc75d1f1d46fe76291bea97b11ac80154bba2fa52e67c78856a96f0ec442754b598b636f462e54b397622f0c7918bd8a963060408a54af8abe4df290ac76f242951a6846908b274a51a2a4ec60f0fb65272a56c8571022469a9edd3db1bf552ae12f82dd01160b42a54cdfd228312fc8a054a790ae529630787db10223d72a51d4591f8a448c7fe8b56a943153ca05549f81164e9ca455481a902215aa4ec5550f21526e7119122a933163c2c88dfca92f3da4a254fc190a220447e05437957250dc55d4d3582d634d40b65495909a1d4426190229cd73c447359006a13f11a428d909e9d5b097c75654939c7e)))) (q (q (q (ReplayFast.packedGroup 6 0xec16e905ea39f21349e191c908fa40626aed1c9211553d64f2918d13c544f632c913ca9d721442cb8e20a603100c84a50cfa9c6515c9ef8e2325ba508aa65c851151a3feca655007a00e433c6308c631de630cc89650a596ae37e2746cbc917b934d60e78f4c9bf33f3c7f794e2a1df319412194b4a85b2f24a164e85a6ae3b3a989cc5b26323172955c84b05ca4aac82f827d213141962aa9064a4770b9491d4ce999d23394989501fa03e2132854c15519d242a28c5c64b09b6462a99fcce719ca4cfa872d0e51d0939367268e84a1cf43948734e919c9a439a70cce191d215146a2890eea6cf51445da5455a8a22eca71ace3528a9436e86d94549d332b7474c545394e2514aa38d47110953cde79b884ca807078ca0151bfa37e215279fc7351e7d51a671e9468a13f427c425547f8d8251fa99ed33d10a93c8679088589f2735c47c9537f9b064dfa6bacd7526cd37d618380ed071e49eaa54c66703fd3f469d285e4a9cb1b24a7254af8ec652baa30c49d28c142068408856a87350e44254e61a60a39828ddd1bb1fa1512ea2594a89c2327944f18e1123ed38867108850a5d74bac7e84e679f86346481f5117a60a4d6a74bcac3217937866f093dca17342e474b511590ae1f6c3078f5ca2271cbc819c74d28b941ae83588ef2065443e429855f0b1e423aa62c74b23ad525e31494969ac7363c6fe4db5897241d2853c4bf214d3cee79d90c0a3772a349755399a732212a827c74d252e51727c4d3a92369487e2918f0e9db7078481d545d91e21ca27decfbd1cd93a0608c8877022d4ede9db9452a8af2e34a2b5531906654c2a55c41d295550f60bd80f128793786a948ac2a09b50d4a004e69839e39a2979c84f14a648a47e24deba5ae495aa98d531105e2162a98d5311bd64bcc20e8151063a0c7c9c091b50316213a979c41d04be20bc97e4debaa621074428921310a637ac979904d1096022c0bd884f01d24274906884d02421d3ca728de1039e072c7708e4108fe00c4921811510ae4fec3078f752a413786a98841d25e64134425808b109e48340bd909d10a203a40ab81211bc2049c4178403083a097c84c827305420b248ac94849bc345f4184915310ae00c43ed860f1022547a826c84d209a54c46f592f31bc22144255864910a6484ca308e81257205540ab884f28ba073c1a181cb28ce4e046fd8fab1c063b6c1e6921f1f12477c8274edb9c06214c42892130c92519c7d5869d0d4603a439e84ab083a097c2019099228a4ed484593a524c64c149cd81270242412ca34811b27f600c42388edb0e9e37f477091bb1b69517642884032a624bcc8268de11d02213c07483b7075610747a6945d02aa097c9c082cf20e55176a2e882f04be42646ac8d6304be531415083ef1b65358e77d88569bc3214425588530806484c8be8347067a0c2418e831f10ae4e043ed860f10223e3ca62938d28123d74a1a8de11be2153c2aa884d1ac64ae41eb8e2d1c0615dc2bc910f2226445488b8e670f8237d46fc8821256e1c426b1c25f08060a841778d63109a107442891b502da34d471f93a502fa3a3423e884f276a0eac2c9886307d64dea979c84d25e62154a988deb04be484c85292f310a654c46f5885504be484c980815502ae53aca7a92d722ae1d3c71692571fca35740e7865b0d21357642a953104be0554a75815725ae53d48ab8e2d24ae00d470192b910a212aca30841d209a100c42783ab076e517409381231e9a05bc9d1817d1aba0bbc8e7886310ae0dd46ac88111eea424c9a98e77260e37f49fd948c9abb097c1688d5d27614c069799531083a097c201882f21294296425808b02f60b7401d905d214a05540ab94f525ae3b3c8ab9301266e35940938d36a14b1074425808b02f642744274d379a6e4292740c41d0806097c4179094a5e7213418e9531063e4e0442a8deb083a4134624921325e62144184885710220c7418f938122fa2154429841d242612aca308e812572055c716935725ae380c398874f24ae3f944278127274648349a9854f1ed237f434a918524aa4ed2740d2d510a20c24619833d18b628fc97690db1d0251545468a9b21c62b3c72688531ff62a8c5588ac715b63a647428b5925d22db45bc90e9083a2eec6368a5313a64b9c42793b7219a48a407494531e7653fc54b9447218226f456b93fd1d2a3fcc74b945116c6437c8779457176a52cc5e390f5226e43e473690fd265a314c63292ef105e3262979c84b02f60b7401d905d25e6055c716935725ae4ab4a8e93011fca34146b28127077e441c72d52f3883a0c7418f938102f642744274e8d85424a947d48eea9bd70ee442754c591664e32a98d53102a2213c074818b083e4cec42594c5109954c65f1904d189228fc97690db1d0251545468a9b21c62b3c726885118da214c5518ffb15622b1c56d8e991d0a54c43978deb10ae30d4779884f1d1a03a4a298a9726a22b5c74b93ab083e4bcca62884ca5e7212c97994db109a3a3c417949f216a326473c8fd1240d37aea9886510e5e214c42887db0c1e204442780e91bd653144264deb909605eca6c884d29ca1d3ca45841f1eaa13a40908f752a3d54c651f92ed21b63a04a2a8a8d1536438c5678e4d10a2214c7fd8aa315622b1c56d8e991d0a2d64974953116da2de48748deb25e64edca298a97155a) (ReplayFast.packedGroup 6 0x36de79a8856a05f2154328885111e61d7440891af0fb6183c8178d8d1c6e163c6db8df30f5e458c8e484a921153bd69438ef4a9a72db45ba8fbb16f643a4a288bbb22162d6486793671e462f1c878913729a54836045920ca6874d0c42b882f286144f61d8884e9c4321545ab8fef16c22e3ca28910aa2af367c97c538ba71640ba75cc60f0cfd45665b68fef293552763538f1c9f1b2154307873d10aa1f6c3e9902f08ca3dd2a5cd17d297136e695c94071ef6425442b914522fa183c3ed8db91f1952eea0394bb212952e618494b89cef2a5c9a85113a6e6388c5ec9123224d46fe42a8649237d3e36a058f8ca68752dc9e5543190b20c242018efaa9972a8ca658852a17312dc78b55298e62522285ed0bd2a5242e292ac1cf0dde0a8275dc335212545de762917708fa3b1a794d1ed1f39545e5ec8e6ca4374e0477451498fc61eac81853a9a96639b2a37d46f1bf9477e8ef93529d0f4eac5bc54a197b639b2702c18327d54f6e7b193daa6f7234c78b5519894e1c043744da98f2e4c229a5d3a7269545b66fe916d260f153c7ae548989ba52229a5d34b0e5152dea5b93069d3743046f04e199c323a6a77ad2d9026e51a26e2d28728ed4c1e4199306a09b4d44a60525793ca4f0c4f15307a60e1f6c9099531083e495c429904d1b8a022c0bd86511de9371692b8853083e54c4983904d109a054420287db2426212c39e885110224e3412a8dc504aa2044425873d0c1e1f2c6d483f1222a1c9c2aa95189b53054420287db1b524dec1848e0529423a1a6e2cdc5274a3bd4048808f2752454c8a4928f212a486c75b4dc5909612ac408873d0c1e3b8c2358eb70aaa37147c288051b92545c8134ef59dea3ca2a8cd28f1d6d3bd60a8943501e21f4c77a951922fa3aea826c15124262134905904d1095495e9839531083e495c92a9431109a130c42892b902f6022c30787db0e4e1c7c38d872526865364889884d09862144408860f271a4a1c75b846b1caa19fa889d1352226389473b902f109e03a4906812127365274a915113909a130c42888110c1e1ba473286fd1d6e4f0c72a92f91b2219faa18d25524ae4c1c20f94ff286a1f6c90986511dea1f4c8be9300a93b362c7ba5255a4ae4c1ca98841f24a93f761a783492129409645c9024a4ab212c39e87db105e1c9c392882b105a4954426884b0e7a183c3ed885110224e34255928f1d6e15549a985d91fba1ed4a4e902722fa50c292bd3070c1e1f6c9099531083e23c4397925729b205ec4288811109a444ca7293a709d23dd4a00943502de547c090884ea09b1f6c88993a709d2139c73c8f752099495e425920b10994956425860f25722144408938d09564a1c75b846b0cfe1af492a85d91fb94c1e4199306a8ff1d9ca3f53b19d124332983c855260e4ec420f925702ae055496b808b0076213c074920d024e456499b8eb922a6455a92bc17b01164274427504b96f2429e5c79454a7634ec495c884b260e2154a98841f02ae055442892d709562134853884f01d2412c18e91532702380c92b812724c63882825d5312762212c20f9307109e03a495c884d214e21540aa815725ae214482583d9227a53c4a43504baa624ec4428884b083e4c1c426884f01d24ae485384ab10aa05540ab92d704be53c48259485024e380c9d18e20a90f455c7168e0324ae37f40939263290d38867108f69227637f29d8c84b260e54c4909841f276221343a891d310a212ac92c88310baa4504a75884f1ed2223c89d944b1bfa4f04701930122a61bdc9d68eaea4b3474c4299307083e496418e831f270246d40c5884ea4b3107c983882f26014eb671f8eeaaa3309a413593812a31474ea98884d10964c1c20f885128c2474c8be831d063e20cc9d651d3a3a620c498051d390962134428881109861d44980880510064a1c8e9861f24b14eb642884ab1022213c4269381236a427471f93a5275a4d4c23f854f1a6d496637e86f8a3a712ac42684c31eda474c426875124b211f471f8f8925f14c0612f93009a6f37f47b4947ea00f30fc6278c6721a23cac70c90071d354ec61dc884ea60f2154a98841f106623c4983803b02f644ec3a593b122fa0c74184831f1eca34dc95c815102ae38b4428885326ae380c408951d1c7e2134427920b0986539409081271bfa4cc499b854f27f608348b8905d23f239948e7908a9a6f20cc18f831d1eca05ec84e884ea76354c49d8874b16da28fca0890cb10664c1c0bd885500762b3c4178c9911e22f8c5ac8ff718da107c97690db1cfe21344e9920b137e34dc95c815102aa21445468853154620447fd8a9b109e4384558922907560edc0748e91158e53b4a798a9725d22ab49a88b79298243a49fe8b6128a22dd495593a7010e527c7b28a5329b63a3ca118e232a66515c5d89367179243cc5ee93891c52359487d937317b21b9c74f840323ea39948498d591a5a4b641f794f522514aae0bd885500764aaa69bd531083e4c1c419817b1a6e21343a588f1227620cc0bd88550076130c42780e902e638fc090935b26624c149fd909d232221449d3949f102253949ae8d9308fe37f47ba858f2a3e45c43718d5c9a6f214c967884e9acb213442984c3103e18a48eb8e2f0df2395475b52cf81d24b3a955c40325554ec61dc884ea91b482c4df5307aa62212c905884c9cef)) (q (ReplayFast.packedGroup 6 0x47fc42a4d499c56392275dd22929d9349e2018d26a86350c442a5189a3123d6c253936ca86308bc32386a520d94dc69b88c5aa2f3364c8bc92a6a5834b046fe53fd8802218a957c403255d53763d587ad29b93f762008e1ca6a33f9480e516d902245b27e1c853080a03547e152e190a6101497052e787263f6a674c40319d136e607c8dfa9d372a3454b8e9b10a137e65618e98a9d353a46fd54b78b823e7a825d2e9209538865bc8e20a0ef212c235851b20ed38865dd8e20a68700ec16e905ca2cf459c429502ba42620cc815841f268540ae4298851109e0ec4815534390a6214442783b907624d0c32d902b296e1b2c36386bf0d8a1b2447984031bf236e4a5b87231bf2214c42783b110a252dc35f8bbb0d8e326436583b9159e3fec5518a3f25da436c5468a9b15622b1ca79922925ce432ca768a9726a253049d58e7f21c243945b68b7921d22ab4636934317c63f749fe94b72686213c1d883b90cb6214c428902b0d961b1c35f8df918922f8c7ee871d0e42100c36486c501d22a8c0bd803b109a50c41848ebb1a9150c6619943129ae196c36487210e3a2134a188b59105a20ac42888110d8e326435f8c6d095652bc71b8f750b1e50049fd9287109a00ec0bd8a8d245228fc97390cb29da2a5c4288ffb25da436c54d8ab1158e39fc8708acf29e643945b680e929c2044c9ef813b260a530c8458c5b18ba52d42e085c30b7a1edc7d286ad10c9535ea6b93fb28023dd423f86910d2a38e497c8dd51b3e446473154d7807605ec20183b7077203a4a6b94e1022634a40aa813b02423984a8e80c9063a072c8fa910525ea3bf41708d4f20a54ff64258f3518664ff436491ef231621329fecb5916c24ff45ba945121f6388ca6d94ca9b732154a5c8db92976424c8a294b31f1a47ec8d791ef0fb6183c390871d10561a747018eef1c5a362442691f51dc24be419791951cd236c431684a92002148c8868fd0a9671b2c3638f3510ad43ee624945726ce2f1c87a913726f24e2487d932d26e6314ca59910321de448a88cce69223211d2a57c84d08fe38e427a92f8a86347bc23f86950cd638e27eecf3510ad37e642794b70d7e1b1c64c93431bf252dc7ee872317c53f76429884f0762214481594b70d961b1c35f84030692424c8a28fdd25720d445dd8c9907722b3c7fd8aa3147e4bb486d8a8d15362ac456394f324524b9c86594ed152e4d44a6093ab1cfe43848728b6d16f243a45568c6d268603a4a1894b70d8e213c1d886cb2686549c79a8856a8632d645b093fd16ea5144a18875d295e500471b87210e3a20ac41693fb1f921d7432d8851109a11fc7d38e390d2a447497c4fc9909612ac9ef94e326ce2f1c87a9137271238a479a8c33265a3f2461e93732966448c71194db299550c63658f3510ad37e66fc872317c537e6567885310a23fec5518a3f25da436c5468a9b15622b1ca79922925ce432ca768a9726a253049d58e7f21c243941dc8b6d16f243a45568b5727fa51441d888552a4e30d45b08bbb18da37e4a6d94caa96f214c42783b110a240aca5b8857105e50c2815c85920561b1ca98531585e24ee288ecd99007a13d40bd80e90cd6398c88e85e9262a05ec0748381070a3ddc83981212a394c56a0093fb0fb24c54a6b930525723e746e68fd0a44b33c46778cf324493c765c794509d273a4ca86d4231ff621429efc85117064f7ca868f1d1de937e642a8b571bf245649b394b3178e4dcc87a9137187a4de49c4932d1f914d0e9a1885310a24f74363841f10b144f67f78b58a7bb0e0c20f902b2a614d0e567884f245228fca0890cb29da214c55192ed21b62a74558922129e64d0ca6d93dd29824eac35f8bbb227a31b473f90e321ca532c5b18fbb16f643a4a2883b91cda4d0c3918acf109e48a451f9411219653b4551934329b64f74a6094cb16c60ee45b68b7510a64bb486d8a9d15624884a7993ab1f7639fc87190e516f643a4a288a8d1d1e21447fd8a530d8e326435f8bbb0d9644f46368be329a62f8c567884f245228fca0890cb29da2a8c9a186c90d8a536c9ee94c129962d8c1dc8b6d16ea1afc363885325da436c54e8ab1244253cc9d58fbb1cfe438c8728b7b21d251444288ffb151a294c64c8bbb11e61b2c89e8c6d1fde538c9b38bc721ea44dc9c48e291b6e50cc36386cb1e6950ce619932d1f9230f49b994b3224650cc1dc8fef17762db45ba94e317c630cc64c8acf245228fca0890cb29da4bb486d8a9d15624884a7994db27ba53049d58fbb26ce2f1c89b8e7f21c643945bd90e928a243d49c48e29265a3f2461e93732966448c30787db1022196c42c84031ff6294c074817b109a274c3a78d8f1892442c62d8c5d245e0cf41a1837906ee1ef484991f728b209cc4df92a509ba3db480d87cd08fa548c09d94b4a9a72d64711945726ce2f1c87a9137271238a46db8f3518664cb47e48c3d26e652cc8918b8117064f7c3558243296a534c6248fdd25724924428912317062e0435593df239220447fd8a8d01d22b3c9148a3f02f621344e99533137e12ac943908b25b24c146f95249909626f44e992489cdb21545ab8df922b24d9ca598bc721ea44dc7368e29205e4dcc3918be2a05f1b1c64c90fb1cfa40bc9af8fc8a1df2e045c193df21de4bba6f9c13726b5363e3ed875d22da50246c7879d0d21) (ReplayFast.packedGroup 6 0x389484450b590b2101478c4f499bfa3d2485a4db5894e36d2a3ed47d10a954d69fd902f20b13706426851f0e8e408a8d4d03111ba40da680c5570b0534fe69f8d011bf549fe766932a9d7f0fc475f551b871a49ea90ac14710c53d168b28f44aa5f213c09d8f5c9b6b14643808db4a5cb11949c94e398cca38e2890c6a5047a2152681cd0310ad48ae1f8922aa6bf01949af53319bfe453c01b9330a89f239c8014d358d323b1c69a51efa3de214aa69d4d302295026a1d94e2a5bb2dd4a7ad4e329ea2e0aa1bd43725b937a63488de90d313d9e7b391e728113ce6293852d23c150761d783191fd141e68a58dfb1d4e06bc81d4ebf88063afa78dc4031e3541ee425907b0bba12ac46a9078a5bb3fec96e88531c1650746ff549390ae1d749aa4fbb9f76524c842542f895241d2698cd31285d464e8b491931e72513aa88c087006654c27f0c84f1fc221ec7734f419fb23d04a005473a46251cc9225515898640627ffce2d07cd35ae20c8fdc9adb35b46b58fff1fb939de0a88851151a39da70dc17f1c3535866fe86232829356e07494e09e8f3d1c70591d49a7334e46ad8d6110c547a68f480cf1bfd481e399872b23d942d69a2930e9cb74724428544190a62a8c7fd9440a20f1fb43f991ec9a0b216471690249e873d0c42c52ad87263acc8544fdba0263f6a86fc6a31d8d3fce8a293ba9e870c6420d81fb03fa38b4980520f8d46483a77bc855205e00f470680651dee0a1c2aa8f42a7172154397938a9d2b215c2ab87dd22e1511e425817b20f94bbe22f847b1c71492675792d8a1eb2ebc5e490f526f243f492492eea987213471f818b298640729aec34d1c9153d6a7190cf0d562e026b2d3731e462f62a3fc65928fd409642c90251ef53fb671580d51fd9527e04b809d05014aae7f292a10d21521e42a948720d94d5e01f8854a7fb0ff49fe4f81880e3e027c4c0c1026e3a02a7cc49b09664082854c0ed24f537866c28d8324ae2132901c5530f7e1e427afc41b1ebd49de9d285d502d938d671a8a6521b64bb451f889714cd53a6425885505ca1d026e3c2510db149b642a926d074546ae8d58dc69e8b3d1442751819e92460285ed0bd10a1396672c94e8a3ff47fc93b4d779aee480a73dce7b1bc154c667395309b1f39ec6c754979ae2525a7c6cf8d109d35063b08d40a61f1d84987538fa71e21528d8cdc323614d0e9a1884aa9730c64a5c52e783ca4b9a702c2e91c0945268a48856a3fb47f442b5301a60221629a5c08b26953c6642c8f19212948fe0c1923ea6f7214c9bd90909f5f098c7d74ce599ca42a28ead1d5179d51b60a8946c9b6736cca7c4d3799e633bc9224eaf99f233d49225471909e03a495f51b98dae46e275ecebd274a51c269ecd3d1a7e0d529d6d19d234d42968528854a783383c7a35189a312212aa25cd931c0147a67f08d0723d14fe60d493f8a2ff06c442b914524ba153c4284e479c8e1d94701917f10ad41c635190709ac736ec6b154eb9dfe0a028eacbd1244e47528a0c84d1eda380425c901aa4b306b414051d390a220249435001a002214289dd3c320313d760228ecaa39f16fc8e74f439dfe3d0a77bc2851dee0a1c8a288571dfe40bc7ae52038ab6480a7b4c8551d8a1924a5e91bca74706ac9de5487918a40b2882cfe524a540062529000a92f1fc4a4b4f459e8a3f840229104a9e33bfc1434d079fc2341c7244d499a92411e4489046a6bf0aac142502f8fb600ec42a4df387265382a99cdfb25c6011c09a524998ca314c99693891e462f72a91c24b035a0a1a987c605261d51664258735251d47de0e786290535363e6f094c0a8671e440e7836b1e9936de9168ecca9a7455491d4e6da60a155c08c4fbb90a617b48424daf9b5e47cc7004f0b90aa1f6c785518da31a4be291fc2e9247d4f8e42a864727c5418e13b827d20c5392e42c840322a6426287dd0fb0d6e392a7d7c3231f5d4f7642582e51a393bd6074884e9d0b3d948da81571d093d460bd8f509eef37ec76c9531a5c64e1a731c84f01d2398a995d32b05053aee86c884f14a6296c75d5221952e4b7c55992209d0b05ec742549190a21774a48511d8e96196c31486909a1f38c4687503389ba40ca8c0cdfd252e46027a9cf530fbe04627e4c2f3039a346aa63d4c710ad3786a0890d914b653b454c90b31bc22142891c46f0fce160aa8cc73d2a3143be09d924ca20704ec01b951ea02f21348b194dd08fa405a6e3cf5d2062371c7d64e2196da4eac710538f8d464e3a85ed0b721794bae55292eaa2172eec885515996ae45627e8d17d061244526a0c62522d54ca618c9328a48b2994533884f248a3502886ce9d20713b86766931e9ddf0a747d486909f1b04ec0228f44a8373b348aa941aa47f0e6491f54b387264acaa65d40b1aea37f287dd1ed0d72392a83cc84b0e7a11bc83c4f3190aa19247984d499c7e35228f7c06f1f85446642b87dd0eba44626a7cf1f21e13bf67558e00a20b03346ff4e63a7723f828d8cdc926f646c288cc8570aa61ec47c351c5831247126cfc9e50a5e278a8d6d1ad10a937563039354a987130c4294fc189563f0277cc85722c640d4a138ef89bdb37b494553df81fa10841c44d41828a37fa6a3cd471a8152be1ba837110c535066a08356a9af050443152a9a55237fa841c1cf210536e60808db8a3ff))) (q (q (ReplayFast.packedGroup 6 0x569642c84030632424aad1c1b907e20a22ad0c35106a6411aacfc84f01d24554799559d90662b3a68cc851102239d471e8d192115515642a87350fb63da2a12ce8f28462d6442a949b24923f12a1bd43728494dce9b98c3ca57b429c95e9454ab372ab4abe55998c4a54da88ec7f122393d3e1848f4eab2f1484059884aa08b04ec0229044ab2b0ff41f590989ebf09347af55939c4a13dcab25591a28a2024aa1513fa27e37d2ac7c0fd24f53f3e5b18fce9b233644816558d9c7e17b40b5551b83e20404a8d4fff87e23ffa6a4c35711720d6a9ded13905aa1ca2a6dd14529b53a8e6fd8ea32779421e8438d49211d4d8e62d87bb18b94ffe9ff9362ab173c74a1d9450ab13429ca2a943ba8762dd2ac3d5111bf53fae42a92c31fd556169d285d302d9405639a9014ab07215c2ab880f0fca4f12836c68b0d0a41b29abc47126ad514e7189054a8235044a298a532199411e823884eaafb2a34abe8850ab034c141079150aaff3c4452993b0aafb4314a608ffb154a3c4268cd3a51a313e5ea03909510ae45f47cb4f7ba28a20247bd4f459e8a213a9b9d3731e8e2f62abdc84d13a64b548645579a45253b27a2c2ab054e3d12abbd2291e2148163f39204aaeb453c15782b3277151260da8f6b20a150a66b8942928913fd67fa9350aae7430496f5571a19a3c42a4ed49d239142f6307872f20d945ae42884ab1022524295dd2bb22d535b642a846f0e6a400a744ce8928a6294c9d8555daaba5342970d0dd25c1393673f90c121c6551472655559cfe430487192df1c99340e6818854a97b1704a5e4e8b9a8e3a2aa2acb9128a94d9e5c89366a8a32e44a2850e9971e4d9a9d5d3ab21d150fe9d58b7aa5d34ba48744e99958a3a62a60cac5298138d671a8a9aa1b7436c54d50c1a1b62a7273fd0db1cfd4b1e96390c09d1f4b1c74750cba58e2a62a08d41121954366a0890d89d133a248655415a82a37f26aec77d1ab933ae675943ea66303a49984d7b9af65552a8dc3072a35359e6b38d6ca557011c9554d61a852358283cced920f139ee73d90bc9f833f044284ec38c423b0aab3c73b2acd3f9e7f38852aa4b1fc4a9254f989ce53e275fc24d1d7d54460f395109aef35ec6bb50ad81ce42b282dd05b10955136a26884caabf12ecaaf4f3d9e7a2152946d28d10954fae17193eaa92f35cca4b4d418c8a35028d8d1b110a552962ab94a4a61f1934366930ea5c3438c9704e4da9e63932970d2e11c993aee75d8a531c693aee73f8a8d1536438c8738ebb24413e4e32f8f929d77504475d4d479d1243627c9c47f1f2542a618c90a8aa8b214c5518ffb2a89456e125915a9a87350c6a39052aadf47bc8a9556d823a3b7aa83d50723254bae9678852a15b034c85650b7a16e4baa8acd15910a955ae5b68b7526c155a64f2853113c5559e34f853520dd559642582eb20f935264278e3f1c563522ab1c46d20054baea8692eaa0d741ac42a55618a1614243485325854e4c92709c5db1c2537de6fb8f0e9fcf213c0c5815101fa3f9a6e4cdc31b923c5a770c24d1dc13de62018f78a907520c42c5537aa6e1a42aafc4a90b821c0483a555da452213a9b0d36129c5388e32386d51a81515ea7194572876388a9c2c2ed03064e1292cc2e524b1556e425928d1b22406aaaccdfb006a3ddaaabc75d1f2d501640f94049c2f1eac70b51e190aa1f9c8f04e9b8f421e9434d54db901240927b5c2c105764ee2792c74f1e494abe18c92aea51b4a347b54fe7909e214c1d88fe69f3721442ee8f9aa6570f541e5932aa08f411c72455319eca37ec80980312a614e4e9c98854a1d723d4a4452e1a44253ca689cd131f0d521e42780e9290d3cf63ed86051e79351697193f0a9f31b5ca7c4ea999da339c42c831d1d513b4e6a5837aa7834f048ea4fe7909e3f9c7698d4525c14fae0be8417073e4faa874d0e921d650ec5bc53b793a63a249db94db1d3555563a7862528521a42866d41121995546aa88854a97b21542df8fab29793a0619583311d01554e03282bd05be0a1aaa8cec5297b52f46d84cf399f233cc770544f90ae182c3d791a8a71f4e3c351846b289d39de5678e772981553e52d94eca88339dc74c51a9a352215a74dc851151a3a6c0a89440aa9b389c98f533d90aa07c499e554b82a24b3a76ec863295e3b728c3c2a105363ea48c34f0d90963db478652fda2fa1d7c97e53c5a78a215a9cac85508de4e52674c3b919d1552642c840306123beaa04cfcf2811505630e86012829551e398945a9fa33f442a78e36aa8b2ac4563554390b2100c1269098aa831ed43dc8864aa7f21641268e4aa05f1f6c8174d5d90a2182c3bf8d5ca19f2db47f794fca81350248674f3590b2093479a553d90b2054485a53d7a74e1afc9eb541f85e20a94a0f5473a7c251caa3acd7d28e9465e42a80851eca3acc0d69196a8eb35fca3a535d86924d726fbcdf70a46537278dcf1b10b154ee42c84031e3154e642c92fd11623c628adc1c722b5521e06681371fc147a632491769a334c148a8543f835a396293ac6c924e93ab67568858a1bf11f486f502fa05e4feca1f8854a5c3214c06a8d0725c23f0c68c91e8a06300e409d8114a62f420498b903127f645426efcddf290d54d6a9a884ea79f1cd49e755379b2e1a6a7cacd851b02469aa9ac3b91c9150fea1f9534a7b3) (ReplayFast.packedGroup 6 0xcc75093529b83380472a8fa4aad3274cab490c9137e13746e05611a39e417282fd05f015613742909494a3433f7c8d054c38ea213a423f94c2ac1f1b3c95a52c1a52e4b029fac2dd27e95836715921306b94fd696b82d0a6ef03dc0aa933aa3ef3a1c5b095eb16ea4de4a7190fd226e47da874d0e926ee50eaac5cf1d2b164dde7f79376ac1342641978f4ca9433124a50942b2202434c70c90d521a231946338c5b18ba48bc62783792c113a8e62494ef1bfe475487e8ea32a2e434c5f1942b1c324dcc9fa560ba1f2545c8ec5609987a3d1c863560785760b044315605a1fa359a9b9cc4918ca319c62d8c5d245e313c1bc9372a48f30d4923534faa2e4d3aaf4cbaf285b50b486a54d7a452553a90ad2151c16535a675d0d319d553b686a8e189d1748a47454ed79fca3b5a923cc3d248d574e87891eb26f2574a6b3d0d328533194675d3f51c3147de8699389269e38629a6d34d21a94fd686890d4a69f4d3c86a540da3d6503486a5247986a215c870924721a2435470c8f2b1de64cb287fcc3d21c139ae5b690ed227a4ba2a6bcbcf17a2475416382bf29ad4f1e5ec93c6a18f2f6486353c9a79239aa896d12d18c539f673e90fe9b7339f462a532da65a43fa870d32d18a939fe73f90e0a1bb437487050e39cfe438a869cc9921a5435e64c90d6a1ab326486a50219c4a4082673cce719c636e43f893f520ad57de76c95f6a9d73e1ca754f8d9f1a213a990d32123ed5726ae488569a47348c42c52bb9af24aea676cced19d5433e8678856a0234044427538fa71e215285cd0b910a556561269594a247177489155a9ab5221628dcc4e1237156aead5884e9ae735cca144d7b9af235ea6b4cd691acd42ce86590b29c0b105470252c7a1964b1aa7cc59b29f1456e0f0915aaa23338ca8852bda57a5772865d411219544ce899944c9d474b5c7514e8b9d1653b28dbd1b7252153d6a7194f52bc2537caf44f6b9e3e43ca9dcd3b927de3daaa1bc3770f7a0de4a1b5603a9ea2a347884dfb90aa2d5c6fd50cf8c1a1ef481355c1894a39d287acc9910b2312487a953b2b82433ab00ca8d2185554639a9550a63b4dc49b1931d266957fe9a291cb1bf957f62a7908aa9d753ac81a50ad82aa42b27c6c3b901d23e32afdcf3510ad57e60198ea0abef456cac355f584fa09dc397860f2be944c60569130a143428489855f5a9b2417a9f1c8550fbe4f8aaf9c2ab263157c609c81812a3d3a6e7728e9a9ca3188434e8e50aa834dc49b18e572ba9412e5ab885516da3fbc8254d9f90ae55a46cf95411c214f8e42a872f27c53dc63a788570fce191c86f8f709bf72d848674ed59fca3b5293fceff27b538868268a8d152d38161c88e04a5db21547f78b6d16ae28fc9768e7f2182438c74890ed1932216484a8a8d276e4884a798e20a903520442a517390b209347934f999f32508aa13c8571022509c8b19172a4e3577c904945f19ea49c48a2927ea02333a442990110316054418e926523de37ea9e9d51120f148c691893e127a557be4f289e31bc214b40598f70a26f2eec89b55ed819e34b46a453e585e6078c9f25137a26e50ec5e355eb97763c8c87855e99d0655daa1dd0e928764d9aaf3caa516da2eecacd8f1116c24b745ba9367178e44daa85ca532a15506e074817b2835579662d8c5d26e24c4c3dd85c1095212dc8048eefa4a241d2aa0c5552a82409aa12cb6d284a3fbca3555dd96da3a1caee51f7a3ee3bba67bcf1128464d82a22d4452a3d4d865b18b7526c1527e89e946aa9a700eca695087a392421a8aed15d293d33e667c8cf727fd578e6be8d7f28bd57866c28d8728bd577e6778cf127fd527e91a949f01324642aeed0a7227a56227b5cf6b247542f685e8854a7a74f4c92255dba9ca42bc6fe55d985ca4ae4904945f26be16fc8a28f9cabaf3b840da9244a2173264624910b1e6a30caa10cba71e4650829dcd3b927de453c03282c50509506e12682e500760e6cad1922528353cb6796908aabab316c62e93712592533e3dd9250a6d7294c4df90cd25e63c449b58de1299d44864df884b29c653d45c08b831e22448435594df219142e62e090b8aba74e248eccc9923b1574618c92acab9f4d04ac355cd94a64ec268cc4a90b82346270bc7eb0faa385aae5d4d51c0156d6ada8aac9b231eb43d59250ab7b4d14ade4d979b2e3642ae4d2a722e9571e8be87651e3157169dd91711b5d570e9e1902299cb49448114deb9bd6454aa04d423281155669a095589a47348c67255c1a76e2d82adfcfe51c564152a85d3b12a1556f69cf8dfcab773cecabe55b9a8ae2ebaabcca5b2af156de6bf8d832335566e552959aab6b48a4a6855a79a8e55cc91495a69f3f47247cf54fd8d061a3ca7e55b3897a459aad8d5a71ff637e2ad3d4d12b4d559e70087052acd3e7e7cf8e00ab5f538c9b3516d90ae183c8b654eba3524514a754e9996c2347aa7ecb8329f950de96c9436ab4f2a9455695a71d314af674392bc9a3f2d6468f558996c2562268fd24925ba48c4788524996b221545ba92dd29c649247885215979e2f449e082c7057e48529b2cb8126ca4ffc10193ef1a3d566ea68959aab5b534479d55ab81aa0ee482354fd96da53f2ad4c4030612424aac4d43f2b11569e5468f10a1eb2e9c87a530790ae20443648e371eea4c1a891c5572245)) (q (ReplayFast.packedGroup 6 0x4ae47ec8605230a3b048e4817b27b21c6c79e51bda37a215c406815722a6380c18e92e322fa0c64426874f10aa20ac045865102a2214c95c94b91f4220b4393871b1c8621543ee815110a64ae46bb817b273633946d88ec52ac5390e72184bd28c24ac2721c8551bfa4aec30286811c8546f69aa8e95206a05ec302939b2379582e0a8874f10a64ae425e9461256148c65468151154643745678b571d2221547f78b6d21da3c7c879889b262648c4aa78e771e2237eca118baf22b23a34893960aa7b315f49ec92389a13434c61e8e19189e435463390d099cb12dc67254af8e4652ba6a6c46d1e61370e0ab8e2d25c6380c7ba92fb8aae054442992b9109a12f46d1817b21164e6c6c98e5aa423484497d54af91363cd404594ab05b2093420180e9295e370c6a6884d11363cd442b815110a652ac42a874f0ca24ae47018f75097a51849584d4da906072c8fa87cd109a215c3b38769252e1d3c42a8651049a054442992b9080653b47ba84bd28c240849cf8d4d02f64e6c91c8d091b26383c8f04dc3a95e20cc04580e9233e093444d840321260fbc79a88572b225654a5588550fba155c71990351dfe370c0e591f520e60dc416491f11b65370e126889b0806424c79a88570aae52ac42a8e331dfe1f74ac8903523ba03a41f782d90116054442992b9109a38b46e185731fb24a5c25e92b520424e7c14382ab2632492c94f91f119f633fc8b28fdf02ca3cca92ed2c92851370e7168e0311363cd442b85570fba564481a8e9529562154126840321264774045865102a2214c426817b273646f63a788550fba155c0a8885325721c9c38d8f2d237a370c76295631c0146f60a8885325724df46fe84bd1b2646f2796c5c11e5952be074889b1e6a215ca55824d080652bca4191f524ba1f34426885523961da494b815110a6130c045865105b21f7412692b929da3dd49ac90211a9a511c0bd939b245a48e4a26913329ee3ce292ec24d0806226ca579483039603a479a88572b22424ca55855724ba41cc7a191a10aea3c02a57c833011603a48cf824d1136100c84983ef1e6a215cac894ab05b21f742ab8e03295e380c42a885702a2214c42684c30e9e194495c8f7526b24ac2a57d03523423d0c168918f05ea0a5ca578f4cac371cac88351a190aa215c8e5815110a62134261959105b21f742ab824d2572100c71990351dfe3c042b98fd9252e56f4810828705560a4498c8f4c9e03215c2ab87dd206a3a540a88853109a130c3a7808b10aa194495c87d30e4e1c6c0bd939b203a46c47809477007a1c9c419815110a62134261808b273651348e592b92342586c2939134a9570b64419808b11363cd442b8557186609347918ba702a2214c7fd8a8d154643740ab81551892213456794ab25ae4fd45b6874f13a6351c86d954529e643947358f1f2c6a45f418c83cb063a454c636935f25c600cc9408a53266e53bc7f28d5702ae454c70183cb063245f432d88570fba155c126815110a6213414b828f263e4cac77f81b51c4a40dc6ff960f23ce033c6b08d490ae635526abcbbb21e2355c71f8127024a047c532954f1cee57748f590f921fa434c70c90d521a23194a15951717862ebc9b094231e223f8c406880f2c6615fc8908b590e4620cc44d8f3510ae203c406815702aa58d418e92d725c6454c01993371fca093416c83cb26be022c94094ef233e52ac18c87dd22fa294c6368ba702a22a344e98d4721b655144298ffb1546437456794f321ca39ac78f93f505ea463c426874f16da30cc7918c492bb209341e5935f063245f432d88570fba155c0a88853113621348e58297051e4c7c9958eff036a084c71290371bfe386cb0794af019e3f646aa8d48abb32eec8788d57024e049408f8a652a9e39dcaee91eb21f243f48698e1921aa4344632942b2a2e2f0c5d7936128463c449f596332bb2073c6a494af1fae46a46ff8eff06de5532aecc65b0f8e4aaa890c9d316c22dd4a7191212bb213749444fe390ae1f742ab9355206a3bfc8f38fe305163522b19c7dd14a6196c4e987d31f421fcc393941925f2432494589be9aaf20cc44d920c9aab484c3e956359066055444d8157011609349fa82f505b24b5c8c78f3510ae1f742ab840325ee424caca94832b224b8c1f78033233e4cdc43196351aaa52bc6ab9633204d58d693c920cac673bfc11056319e36435cb17cc6d21a152968be8309294a215aa78ce2529e14b069cb92c0ac5b4a549cb8fd925813fce429855d1c5e4ae47dd4fd398ca3f4a842c853274e4a5c9cd855f210953fe20e94fea75f30f48978db918ce4ebaad1c259035a568c7f9931eac5717ac2f788649fab215c3b38fd4ac533f4c86b51a3a026468ab13c85509ba1cd481184f51e154ac6273902125264ac2b12c15110a6130c95c8f0526f642e47688e010b3e583ca0a56239866488ab10c3fb212635647a651d990ae30d477991d8a37b4ae478290b923794ebe9d790d6ac3f2a8cae68f10a9db13a497851818b22163ca4c8fd908fe46029e7c4dd279d435e86b94eca9eb5264ae24cf9a9c633e4a7a561d9d4244d48e7908aac3345ac408884d09861d441729618ac37130c3a8808b0e4e3b3c9cd94c31b2637f47ba8d771c0158669cd905d23f2473c71e56178fe21d74687841f26754f568a293d4ac2b53bc0589334ac27) (ReplayFast.packedGroup 6 0x1d3c32d87670ed24a5c126939d0c2a446c88887431b6e059ca7493451b4639a48458e5b08fa395434c54e9897a1d3c32d87670ed24a5c9a59461204220ac3e294e9050e378c34a8fe52b3d36de0aa81572b9e21343a7889b1e6a215c99387670ed24a5cac894af049a054442992b91b6e03a497d4db78e9e196c6db948b28c24e7c707882b0f8a3804a74847d0d5a1a52918c85529da182c7ba9231077207347f48d27228e4d146d18d5d1c164bd4112903b1eca370a918c85510561d3c32d87dd0aae054442992b92462368c8458d5d1f5611b4907961b200548c60a88853097a21543058eff0e9e196c3b38769252e09347918ba71ff62a3495c8acf25265184810939f0f9e26fc1438c6d21b20aac1538a5321b6537caa294f32096274c9185147877221340a88853097a093495c9293204236dc143816702d23b346b5804522c345947995231a19248c288fc74f0cb6215c3b38769252e1f742ab8f7525823e4c23f911f1bb2374c34c511fa73a472430c908b223e45846d692f8a8bb1d3c32d87670ed24a5c33694ed28ba3dd43e28da3241e357268dcdb7273e3ea43a68d1b26314c9e419889b1e6a215cac885570fba40d474a9595049a100c849815110a64ae4426874f264e21343a7889b1e6a215cac893550aae1f7481a8e95049a100c849815110a6055495c91471ba246f471885731fb24a6425e8da325f63a948458f650bbe170c72d91f508fa364c3db8dc0a37b226c79a88572b224d548a38dd1109a100c95c815110a609342ab8e950fba40d432d874f02aa424c8de93a71eca4e848fa87d31f421eec90987f31056485c715937d295637f46d18ea521163b249fb8e5aa37b213420192b902a2214c126889b1e6a215c2ab9591206a1d3c172817b237a139c25e86cf1b46564c8459491039647d42e090a0a37b3744426840325720544429824d11363cd442b85572b2240d43a7817b237a05540ab95cf109a1d3cac88557257219a4a768dfd208638ac6e3921307623e3a6e3c15110a64ae4201921706aa38b40e780330d3211f4b0951bda73a46f488d87d30db6484c3908dc709861bccac992171c564df495b92ef26894c9e42a882b23ba4c9c71885731fb24a5c25e817b1b9238fc2f585ef273654748fa87b70f762194794872b1b463cc42be8ea4a64f215c2ab885523ba20ac426874f0cb656449aa8eff0fba40d474a83ef02a2214c0aa92b9080605eca769327274e3d940e591f50f6e1eec79491790aae054442992b90806410c71593e71b9d45e66fe84bd1b46422c72d917908fa3702993c84d0cb62154a76882b0e9e0fbcac887dd0aae09340a8885325724c9c71580cf26fa4a5c6fe8db71b463a9484585d70b86396c41687171a994c9e41995910aae09340a888532572100c6e780fd264e467c7678371032247148308e272aa60a1c98c8e2523c537264298f2d1b92512a794c65b269620b43958ec91e5136de25e929328c240846db82869b9f196c41995910fba0544429815711364ae420187d324261fcc90b8edf1b9e4b8ca8e83711c2a47126e7c7dd0aae1f4c7d09213220e3b7c7ce87bb1d91370697c85ef1cad42868509318ab27054442981572572213471692e300664e6c6c99612a28f2134201815110a6226c79a88570aae564474a87dd206a196c3a7815502ae573c0bd94af228e15d42b99593274e3d943e38e0923ea37f43df84bd273e3702ac9c89b1c6215cc2ba8f3502aa055cae7884d0e9e215c2ab87dd2b2240d474a935502a2214c95c939b2b260544429874f0cb6155c95c8e091b9e38b401996130f8e54daac9d2991bfa517425e92b52b263724ae1514791363cd4126840305ca215cac893551dfe155c3ee903502a2214c0aa92b9109a05ec8de914709ce12f495a946120424e7c14382ab263247d47b295f91c59451e426874f0cb6226c79a88570aae1f74ac89035049a054442981552572100c3e98fa124261fcc4159147274e3d9470491f5242e1eec715937d295637f28a3cba7106605540ab95cf11363cd4a57824d0806424caca914716b23aec5678151151a215c3ee8a531c6a5514a798e6b1e3e196c3e987f31f4231b495c85572b223a5481a817b16da21343a7935507de2f8c619885318924a147048dcf1c5a4b8c019919f27363b3c0c889d326d2351cb098d7f27c211f4aa786991afa39dc6d091cd1f46366c68084c31d924d8c8fb528591363cd442b87dd0cb61f4c3f992b90aae564481a817b049a100c84983ef2b2a52bc4269285252e1c648218e2b29114a1644d8f3510ae564474a9355295e093420190932b2a451c9ce911b0e861f7441592b90aae40d40bd884d0e9e196c0a8885328ba03a49cd8f2d25de37f46bb92851c024fdca7451bd82ae055444d95d0a95711fc977925125f1584e6d791c90bba3a8484553f788fa14ac97c52ef9c064bbca4192a723e9451e0aa81572b9e21343a7865b10ae155c3ee9591206a4d541f792b9080647748a3866928ba139c94b882d1fb2410c0bd8e2b29124ca43e493f6a9132134a44934b0e9e56442ab815110a6055c44d84030fa63e8490992171dbe38b497183710f76584c7aa91c51c2a3b22a57c7231136055ca57917d1e6a215c3ee91531c060c74971808b29562154328855702a2214c426960b237a054442988550fba022c32882d90aae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ec3a7865b257249043ee84032286100c1b587832a36420c7a651439faa450c3df87b70f764a9c23e92c1208638ac6d081cf06aa4ca46cd514382ae055444d92b9080647d47b28e2d25c6547470192791bfa450c82194011c563b7a9f1c85527c6183ca7692031aee3d3471b8de6a0db47d4a414de7839e532a6cdd213280136863ee85572a6e1a643f98da11f46366c76485829dbf484c76f50838d8a420a775ceeb22fa1d949184eeb905e1f74918831911363bac0aa8157063a561c42a8651105a20aca1694011bce4b8c7b283cb295e2f8c79a824d0aae054442992b9109a1d3c34786851ada05ec9cd906d1dfe376c3c08cf3263e51cc6d294df05564c4c5d3883302a22a3497790db2a8a214c7fd8aa321ba2b3ca7990e516ae4ba478f8c6d11363cd46198f2318921a145298d6d2a9e26fc73b958916c243cc9bc90fd21a6386486a90d118ca50ac9c48e8d175e50246b88f10a0db1a14347874f10aa37bc836902d22721c64395803d20ba505c97c4eeb9066055c918831d25c605547b2919f285a1f7418c94011bce484c636889b1e6a30cc8a983cb295e2f8c1268f23174e054454692ef21b655144298ffb1546437456794f321ca31244268e6b0e9e1fcc78f882b14a63bac3ee9231063220aca0087f3109a1d3c32d942d1bce055c18e81551eca454c1e594af17c609342ab815110a64ae4172803302f6506477f8ddb0f024c7c91a9613055a38946bf8d7d08fa422c2e191071cae3e8c837871925f15066419889b1e6a30cc7918ba7159e054454692ef21b65514a7988531ff62a8c86e90e51cd63c7c18c8a5302ae0c7497195791cee57748799379109a05547b2939b049a0f2c172935f22a600cc3a78b6d2802379c9098e0318da155c95c8c491bde506498c8c5b21fa434c70c90d521a23194a15938923d63a345dd8baf098646c482f8e252c1e35848218e2b1a920a44a7e931f220a082c6c08d851dae4cda882c9d31e6a30cc1268f23174e31245678c5b21fa434c70c90d521a23194a15938923d63a345dd8baf1ac24d8482194231c5635240e2829128e64c7c788820b21924cdc88289be9dd7412c879937902f654749cd81912af239dc6fd8baf1d1a4e24a15910121a6386486a90d118ca316c6df936306ea41849af9319005e53baa7ec9d316b22d8468f94fd21923bac4df531986824c648f38ce500823f1c6869054a85b20bca16881110660544429884d29ca1f742ab815702aa226c95c8403240a45f43b387691eea4b0494b8e031d4e520c0e591f52c12433c81391c91dfe422c36f86e31c06196ca7688551cb2522a902d2b902a2214c920916b0fba055c0aa889b080648147c3879110aa3d3c306860702f6546c1b4832f06c60d94ad482631d4e3d94971951d1c0600cc6fe8d771c02382c6ff8d1d05c20bb48e2551b8612226c95c840323ea38b4701951b1bfa5004b069042a85b20bc12687dd0aae0544429815702aa226c4268f35246245f418c83cb063a454c8d494011eca4b8c77f9213263e50b4ac3804710aa18143058dd7113605fc0b28d6922c1375e9cd8dd7097a3c1482a824d22aa4c7aa16c24d24620f2c419889b1e6a45f48d48eff19e64c7c1559245063231b4a578be318663c8c5d38c5d02a22a3497790db2a8a214c7fd8aa321ba2b3ca7990e5189250b45d3883302a22a34918831922fa226c79a88570fba294c71a954510a63fec55190dd159e53cc8728e6b1e3e50043f687f3109a2db412683cb23523bfc679931f055649142ab9035101e203462e8157063a4b8c0aa8f6518da52bc5f18c331e464ae462482e529d638940bd939b13a6351caa78e77257a43cc9bc90fd21a6386486a90d118ca50ac9c491eb1d1a2eec5d784c326c2508c7889569220e4d1aa16ce6b20963c7c52990f32a9e4de473b90fd1bf650b2782c1512572213471580cf1e0a42e49888ee09baf093498f8e03257237f48218e2b22aa41526b8c9d3219150b68698baf285a3862977c9d31a8d4d1e7648e74a4634c9c3e6865b264e226c79a88572b221f742ab815110a64ae442692310ef64d1c918865b109a226c79a8857264e1d9c3b49297049a100c849815702aa573c0bd92ef1ae21f146eb52ef909a1d3c32d889b1e6a215c3b38769252e56442ab824d02a2214c95c84031eea11fc97785c1211636b497c534790aa3b04a768f75268e0ee47f487bd254e472491b5347909a054442988570cb62154a768f75097a1dec3ee8fb51d821d3cac885572572100c9a3849b1b464a9c8fa92b11c5935c6426815110a612f46b8874f2b22155c0aa92b90806346c9a28da31d4a422ca4885df0b86170472d847d2b263d946e492f923ea17bc3db8e56ab270b94ac88557049a100cac981cb214247d268dc84d02a2214c25e82e502aa4ae42019021273e346c7b291f52be6548a68dc84d02a2214c25e95910aae093495c84032b26072c8fa81ad06f2346a9a3d08b268e17047d587c51f4948c6426874f0cb620cc44d8f3510ae4c9c3b38769252e0934201909307de56443ee8557186605444298155257231248138eff02f648c444d8f3510ae56442ab87dd204e21343a7865b264e055c0aa95cf28ba37646e987c50d355176426815110a64ae444d8f3510ae564499385570fba409c0bd815502ae573c17294af28ba447c25e8d711dfe) (ReplayFast.packedGroup 6 0x55c20195f72422426442a914523ba38cc328882b27764a5c77f87ab0f5a423c6878ec9010e4f6caab8fd9097a3e748b1846d1d42459c71e85eb2c56368c8b787450e513e762e0849b1c793b2642a882b0ca21f74429882d2866458c236962d1d4212f4918c8532462459a750cea110a9423e42a882b0ca21f7442987ef0f261e5495b916308da58b425e908f1d4316f487d916f2005408625e90209a1f03f46874f9b883e50b43f88853049a20cc426874f0cb63cd442b875d0aae3e6c42a90df1d424e9c0438ec910a6215c3ee875d10aa155c12692b91c5a38242019099228a40d4adb87ab0f5a3e72764d097212a3b248ee840b1c7e46048c94ea190663a84429942d1e6a215c3ee875d1f362154a27865b109a1d3c86f91c90aae093495c8403213245148ee91a702f650cc07e92f09d4305ec84e4f9b9e6a50b44268f9b2a76021c9d388570fba155c3ae8853049a4ae47168e09080642648a290350f561ec43d68f9c9f3754ec79a88570fba155ca16875d049a4ae42019099228a40d41269099228a155c32d884d0e9e50b43f88853252a20ac4168fa7211605ec7cd8ea10066520c704929725e203f49cd9169202d3b26b0b80fd267533963d687ab19ca405a7cec65b0e9e1fc494a882b105a3e9c8458f9d1d923e8c24d8dad28dd3e8e7d18fa4a867214c8b4923182f64e6a978c7dd0eba1fc442995251a1e3f649cd95b2a4b34ae4172885710a6093442685c122d24adc9cd93a51cea389492c94eb1c5a1e6c955933ea73f196c39387231a824e7c8148fd925e13d768b28f5d1d9938760c88e1ca3b7476cb18542d906650b420f9231063e0c747b2817b213941867139061050d35d6a15932d18ca58c2918c82f2461444e8898c3ca46350b41268403083e425299ad1f506ba034c7b25131a62644c499a4e3988fe38e29e9c15702aa4f4aa16c82f285a215c44d8f349d5f4b5c8c7542d82a2214c426942d0aea3abc8be87651eea53949184eafa85a15cc2ba87dd0aae05444298403109a3abca7288111c6e3f649cb8fd50c0e35d418494329af3139c6bc9345209e40849914eaf82aa055c75795cf10aa4c9c18e8f6507ae52bc1e58309049a50b42b98e3102a2214c95c884d0e9e4bec5d3883302a22a3497790db2a8a214c7fd8aa321ba2b3ca7990e502aa055c75795cf16ae4ba478f88550ca24c9c8a98047039a0ee4679942d1c620c747b2919f07ae52bc5f1831918da0c246198f2314a615d43ee884d0f023b047da817b27363b3c0c895791cee562487993792c4a0dd41a083711b7a418468594531a1a417297dd3551d2a3bfc3028fd9252e12f497d930b2915589644d8c4918b6352487e8e2b21a6589470c8bbb28193abe679932707ae52bc5f1883302aa0c747b283091866055c8a98f23174e50b42b98e3102a22a3497790db2a8a214c7fd8aa321ba2b3ca7990e5109a39ac32d874f1e3e3abc5d38833159e054454692ef21b65514a7988531ff62a8c86e90e51cd63c7c679932707ae52bc5f18155063a3d9418c8c6d061230cc0ab915307960934791942d14a638c42ab889b25723124172803326be34dcaa78e772bba43cc9bc8d0710662b3c0a88a8d25de436caa294f314a6553c73b95dd00660b94426874f0cb6093479185730aea38c42ab8853257247ac5dd84c3268a4ac47ec8d61282a4c343c08e2502f6422ca48939b2c21341e9c4942b2202434c70c90d521a2319462d931329de0d0419e83770b820104683945302ca34c475891350bba4222757c855209643cc9bc8eaf1bb61e043028fd9252e4becb054eaf8cb6055418e8f65063231b41848c3302ae454c1eb8a530fba226c62492ef1d823ed40bd95791cee37ec5d78e8d271250ac88090d31c3243548688c6518b64b24a5a8341067a0ddc706802f0082514c6989134a563130c9ac92b09a6f0934172935f1a6e3abcaeb4cf3a64e0f5ca578be3063231b41848c33079609347918ba7285a294c2b985750fba155c4198151151a4bbc86d954510a63fec55190dd159e53cc872815702aa226c95c8c49109a31748d48eff19e64c7c15682ab248a553c73b93ab1e3e4ad4ae7885516ae1814ac48fd9252e43cc25e937921fa434c70c90d521a23194a15938923d62eec9a2904f2617408498552b5a06a203c4068c5d18662db4aee90f326f243f48698e1921aa4344632942b271247ac7468bbb175e130c41693451bf60b94a758e25256a57fc5ac8b6116ea538c5c08b832bc64824359949d1ddd4c9e4179326a85b0544429815511364ae4201884d285a3baca7288112482426c8be87670eca1da47ba92c11c064a9c753906ca13720cc0a888531dd645ac4df92b9102249042ab909b109a53943ee8a8d25de436caa28ffb1546437456794f321ca055c0aa889b080631249f1830906320f5418e94a522a630cc7ea8e9518da50047b292e310aa2d64701803302f6561c9748dfd14a6274c5b68d772af21fcca07925728be39dc4158f2321923c745b096192aee347c89b8bbb2bd6508c87c949b17622f0ca8b942b22024f3462d95e5067e34529e6c3d71acd4f8e95c815110a63bac4089241109a5394a1687dd0aae100c9f183b9039a3fa49e6836b254e3f5496053e3a57205444298eeb1022490442694e50fba100c32d93e31066155ca168eeb02a2214c42694e51022)) (q (ReplayFast.packedGroup 6 0x47d45f193b11a5a4de4788960328462ebc7469389285644048698e1921aa43446328c67245e313c96c91129f8f2d5c6368a5327623c44a1190a5175e3a349c4942b2202434c70c90d521a2319c6278c3d26ea449c9799455137d4fa68809006aa17449ca859158ac2b12dc6c28e0d1b0652d4b0a93e91f8e3cda6dfcb572a860fbc63695491866215c201824d1a4605ec074951d241a47d45f190f518ba36fca5a837706f233bc09d80372662046c93691091cc14ee65d38833159e4bbc8478a3f13a63a24860817b2a965514a798e4d08062a3454b904d27563c7c79195dd21e62db4743884d18da1d3caa48c3310a63fec551824d01d248a401d93b91afe35f46c08e0b08fa1a8c92b8d350d32294c69681cf27623b349528f1128462d8cab58baf1d1a43e46ae8ba7175e3b341728fef16da54ec0ab8403151a55246198857049a348c0bd954b1546214c4e980e924522b3c71f939b2a3a483404381ad2a462f8c032809b262626fc885946b224e3a8a6aed5531b254ee6a9d92b91066550c1f7954910ae5644aca8403049a348c847817b2a96214c07493b905ca00ec42b8403049a47d40d692f71a5a083c81891511b7a3b3498290812b460a1c7128d5ca77338b47428f65032206249dc8d9d2502487408f8dbd1ab64d6c8408397260a4ddaaa9d01927863f1a9dcc19105ca100c126817b01d2083c105903129c2047409093b92aa64932842d0851b254b4686f950722ed53e64298819096e53e42e0910f1bf94a4e47a9292a6ef3bfc30591c927ab55349ea906099f32db44198acf19f133de9d88cf6a11f196c20f8833211e062c0a8933b01f64ddc75380ff25a2101ca16882f0fe23e5a847d08f105e5522847d42d10a6423c42688570eba155c40887dd1faa3e1c3d587ad29ca58b477c84b720523f6494a92970e9e38e423f8d8b25f220ac292962a9fe7214c261881f1fe5541ea8388529c734a5481492971c71423e4178833049a423c0a892d1080e062ca1681512c2e215c0a8841f280d423e417908e9c3b0ef470e508fa11e0c647cd508f9066423ca1687f11f3645f469b88571a1e107c719933b1c7e21348c088552a2242ac0429152a1572134a168f9b22fa20cc8478d370fe2215c687841f1c664cec71f918110aa54443ee855710ae45f412694db22a640d4855879f0f32387c7dd4e339f360c648478e33285a34dc42b908f1f3645f44269181285a1fc47cd917d1a1e055c1e58e3f2a7d38ce0aa81572b9e21528c0c8570fba513ca9285750fe220ac2ab874f10a620b494a91811c6647247a09297097a364aa9fd53f008e4d7269bc3091f35423e7cd8319106650b43f8908f10ae3e6c8be8d0f0cb6107c69b933b1c7e21343a78853105a1f74a92882b0aea3e9cad9942d0fe2423c42b8f9b22fa343c20f8d371d9221341268d7b1fca5614043808522a5561642a88332676064417288570aae214cac2909d02fe536c783949326a64594a7855b39e825264ad94f6390a645a442b91c922c639d471294ea9a6f3b2442a942d211e215c32d884d10a620b43ee85570fe23e6c8be815502ae34dc1c3832306fe3d8c7b2933d00664cfc77f8ce720724aacac190371bde1abc35986b52c56460a69bcf9b2572196c426874f285a214c416908f10ae1fc44158fa71a6e055c04391529a6f34dcacc817b25e134dea16884d10a61fc43a7865b105a423c42b87dd1f3645f44158fa725723b2442a82e51a1e093469b8e090c4a38b434d92ab1af250b43f8908f10ae3e6c8be8d0f1c7e4d726bcd16922c646a47838dd91af134de42b87dd2a4a15d42ab87f11e824bc49d28e751c4a126c8b194ea9af338042c394d49d9320cca16908f10ae196c20f87f11f3645f4687884d0e9e214c3ee944f21be47247648ba71fde2db441992ef10a63fec5518e7f159e423c20f8d7910a650b484788570fba3e6c8be944f0cb621343a790df239220cc3f88d0f1d920b94a1687f1211e215c7cd917d1a1e196c3ee8557049a21340ab83cb1a6e0e1c7b1933f010e00cc67392ab008219a47b890370f2e496269bcf9b02ae34dc04391529a6f3c8c5d3883325de2a3486d954510a63fec5518e7f159e53cc8728e6b1e3e3e6c1e58d3722fa423c42b87dd14a6553c73b95dd21e630cc426942d049a196c3a790df05ca4ae49cf8be326f2549463695ef289e47243f88d0f1eae2db48108bbb23d64e2499690d31c3243548688c6521c230f49ba89d317862ebc9b094231e2243244df817b0af613749cd94d528ed35e65ab8e9121da3c7c7cd8f23151a436caa294f3209643cc18c8f9b07964ae442b865b109a1d3ca1690df083e45f43ee8c33252a093463695250aea35e416c88570fba54942ba8723273e3504a4c4d7997c655e45dd84c32bfe4d143149405055a35e2abcca531eae3c8c5d3883325de47ac87c9389265a434c70c90d521a231948708c3d26ea2f0cabc8baf1cee37ea764d33b1c7e0c648c0c8571056214c41687dd0aae1fc494a95250aea38cc8c095b31e8138ce3a788570c4a181495d8e33206d408695c8853098605ec9cd9166a73f215c3ee95250aea155c3f887230e4e4e7c6a091631e824084a75508f86123e6a719c72119c93e6e4178f9b02a2107ca9c4f9b905e107ca9d8f3510ae1f742ab942d0eba21344298f9b105a4a5412692b902aa) (ReplayFast.packedGroup 6 0xc4ae7908f106603a412684031a46444c18e93030796055c742818903222e9c56792ef147e274c74490c102f6552caa294f31c9a2a3454b904d27563c7caa48c3310ae214c7fd8aa318923c8c914884d27722d5c5b0958921e6542c6bf8d7d1b02495c907921117c64de47e3520faa16382c6c08d7f211e20cc074824d0806348c889831d1eca39040188e851c7e05ecaa58853109a1d3c677847d0d46483c89a8699242614b40e795ed28864062ae7c85516b24fac17294d32b9e4d7c9fd839716da389caa6874f265648ec77f81b504120844712935b2352511499b92811702479c407880d1fca049c09294ef1bfe352469581cf1dba4aac6f48e15231e1fcc883886517c639d46e6951523ed542e5d38833159e4bbc8478a3f13a63a24860817b2a965514a798e4d08062a3454b904d27563c7c791824d1a46444c18e8e8503220624074930307964ee45ab958921e62d847b28e410062055c95c8e3f18da5524619885710a63fec5518c4924522134a85921117c64de4ae688531b06361425b90b922fa1d3c677913527864064a26868d0d1e139ca5c87211ac636ec95d55cda59243f48698e1921aa4344632942b27123a345d790a528465734788550b974e20cc56792ef211e28fc4e98e89218205ecaa5954529e639342018a8d152e41349d58f1f1e4609346919113063a3a140c8818901d24c0c1e593b916ae56248798e3f18da5524619885710a63fec5518c49245237ec7f78baf1d1a43e4a85884d174e20cc56792ef211e28fc4e98e89218205ecaa5954529e639345468a97209a4eac78f8f2316ae56248799549186637ec5d78e8d21f22db442b88531ff62a8c62492291b0636146f08cef137e3a0cabb942322b2449c5299517218650aca5090c722022eec7229006aa174b2487e90d31c3243548688c652856542ca8b53b9849a05ec07493eb29a6084c1cb954ca22731b45d38833159e4bbc8478a3f13a63a24860817b2a965514a798e4d08062a3454b904d27563c7caa48c3310ae093469188531ff62a8c6248f23109a550ca9d83ef02ae444c419953b02ae4ae4aa488572b222e9c56792ef211e28fc4e98e89218205ecaa5954529e639342018a8d152e41349d58f1f1866093469188531ff62a8c6248f2301d248a442693b924220ee471d95cf17c6349c7f48b5716c25624879937926f635fc6be8e111f8d4dee6198be31e4643cc9bc8e89152e41345ab8b611c560ee442b87db18da214c7fd8aa318922e9c914937b1c7e54bc52994b5276243f478890d32846386485295e8a6f742e496495c9254e574c3b487671776130c9bd8fed23921bd437986f1103a182c827907f0e6643ea9dccc6d174e20cc56792ef211e28fc4e98e89218205ecaa5954529e639345468a97209a4eac78f95491866215c4298ffb154631247919229109a2db4aee8fef21e64ee45ab8dfb175e3a3487c8dbf1afe35f46c0945524ae26fc52990c322525284a8b90c7177650ac72293e89b7f2e9c4198acf25de423c51f89d31d1243040bd954b2a8a53cc7268403151a2a5c82693ab1e3e3c8caee90f32a9230cc9dc8dfb175e3a3487c8b57109a31b43a7953b2572550c1f788572b2a214c12680e9245236fc71f81910312059c88b84b7217243d4419953b211e2e9c56792ef147e274c74490c102f6552caa294f31c9a100c5468a97209a4eac78f95dd277236fc0b38189032238fc6fd8baf109a1d3c95c954307de5654aa48c3310ae2a8c429824d1e4603a491484b70b8242e47158d3b21e63a3487c8c6d1ff631245d389d302f628fc67d961521fa434c70c90d521a23194a15950b2a2d34ee7208e09039634ec69e83ab02424f542a78e6d252e49b480e83a508fe39bcade8db3295143d671590f51b0a360c0188d9d1fca554c6d350f59c82521490b8275075647148c78be321ea52d401b9614a22f3a245468a97209a37ec5d78c6d10a63fec62492c921fa434c70c90d521a23194a159517224e4564b0f9422a22721545ac803b05ca57dc5b0958916da43cc3a78b752226445c6bf8d7d1b02578c92b94e3175e3a3487c90ef032206240b38cef137e44c4741957721fa508c869949b1c32449c9a75117a22620cc567908f02f6552c51f89d31d12100c5468a97209a2d841268d232a76055cafb8b6d16ea2e9c97790c12a8a53cc72693ab1e3e3c8cac490f305ca00ec95c954307de552442b95912b2a30cc62480e9109a445c0c8818902ce4da4a718baf1d1a43e475892c921fa434c70c90d521a23194a15938917c64b5c8c791c527de0e5c6ad5117a22620cc567908f02f6552c51f89d31d12100c5468a97209a2d841268d232a76055cafb8b6d16ea21343a78ba725de4304aa294f31c9a4eac78f8f232b1243cc95c954910ae56446198aa310a6312407492291d9e48349d38be314a64de49d89603175e3a349c4942b2202434c70c90d521a23194a5a92c90276445c7964cef8e9e1374a3b50ef9c1605ecaa58853080609340748ecf2a3a4e9c8fa81cb1b2634b4a214eb190a638342e090b91d6238ac845930526b60484877511390662b3c847817b2a9628fc4e98e8908062a3454b904d16c20934691953b02ae57dc5b68b75174e4bbc860954529e639349d58f1f1e465624879803b2a9230cc42b88531ff62a8c62480e9245238fca8e920d14a6))) (q (q (ReplayFast.packedGroup 6 0x46a477f8ee127da0dfc636957917c60b647b18dcb1d354896912824d075a0e5409e8f891d0246449158ee1209200f489c8eff1f1641aab0fc41f105e587c2018e1d211e05ec1dc81cd264a382c42b959122261d7412680e9109a4254aa1959502ce0fbc678952f1d9a4a8cb0f91131066423c1dc81cd264a382c42b95910eba03a43ed817b049a100c70e9595010a348c84a81672a860fbc678954b10a6021ca4193a71d9a388488988570eba0ee40748e2b0f3e3f847248e63235204f47f282f105be3bfc8c690672705388671081391ade07347668f331fca08a4115918d27460a8c8af90409c430934b0f81cd211e05ec20180e907724c94705885722261d74ac88e1d2b2a021484a81672a860fbc67887db2b6e30cc0458be3010e3e54426824d039a20cc847817b2a96100c7668ba7159e4bbc51f89d31d124304aa294f31c9a38849d58f1f1e46348cafb8b572b1243cc9bc8b61212a4ae454694832b2a550c70e91130eba48a4529925718da3f6c80993db1ec24e8c13a827905e237fc1518e0d1a2e3bdca2a905aa4af2d5c4298ffb24ae2a8c7ab93b11e2250245d78e8d27124cb48698e1921aa434463290e1187a4dd48938bc31f8a2eec4df881f256e51529a8ce3f26a1419e1119066aaff214c7fd8aa3224e526cabf942299eb58ac6724cf199e233d409b80cf06c234b47b3836f1a66025c04a8eff20824182705c40302f603a491283f1215a466c7b281b11dc14c9620f8403049a4c941f7882f21254c96419961f02f642748898f5103164ae4992884d1c7e45a442b9591234e382c0c880e9233e07341dc8403049a4eec9518ecd1c4e033c1b78360a77720ccb0f817b213a444c7a8818b25720554992884d1c7e45a442b9591234e382c07487db10a620b412684031e1257dc0c8919f039a0ee49dd8ecd254a48c46ca91e5239a385c9039002a777382c42b8cf5019e0d843d98f6706de4eec3028e270a9e4a9494b8d92a64b20bcaa4519b819e0da41b0561f883e444c42688332c3e022c3a790df010e423c0bd954b10a6466c9d3874f010e100c12680e907e255249928fff252606c48ae519b90ae30cc3ae95910fb6513cadb919b239244ac40c85931c464adca7c87a70f4635ca895c84d1066423c0bd954b10a612dc706925722261d747ab8ba716da3fbc56792ef147e274c7448e4d21da3c7c860954529e63fec5518be30806093479192292906388454695dd21e64de452993b11e22508c5b1956b175e3a349c4932d2256072c0bd80e900760b9497b81ad041e081c8188d2922a24cc4766930520a20ddcad1512b96ae45648939375187a36e4632962918c244bc8959601224a26fc5dd93cf1eda12943759074ac3f107c4198f51031638fc889817b109a427495c91690e9e437cb0f88532a9220643f892d0ac3f215c3ae95910fb6466a889c41f22253a069128e811dc1444e32d9112a66b3d947204e0587ae0c7c18e9302abef03a4afb915b2a2202147205113905e444a91dc24d01d205eca69839700764fac8cf8f51032255347138eff2476547a889c83302f6552c4298403049a2134aa48d2310ae444c70283b106323c6cad295952b224ae40ab95d110aa1f6c99a961f1fb6073470e95311c76404ca0e8faf071638ac3a78eff04ea09c413c90b9254a589c9d38d930f9e5722b13c17b01d2467c7a8962710c6049483e82f11aa608bab0fd3351066552442b9113049a100c6918f1b02ae574442a87db25720c641d8817b2a96214c426874f2c3e093441984031a4605ecaa5885301d221346c18e0d1b0a12dc85c8cef1c56485c9a494831eca453c01891352b7e44eab0fd61f18b6317491792c926261ef4aa88ec508fa0aac032900d039e4ca49528e2b203a3c5c8f293a7239e5592b0fcba710662b3c977908f147e274c74490c102f6552caa294f31c9a100c5468a97209a4eac78f8f23049a348c78d81572ba22d5cac490f32a9230cc6fd8baf1d1a43e495c83190762215c4298ffb154631240749229109a43f4b0f808b02ce3d945f18a531f7e485c9c493b11c5650ac78894231d09587e5d38833159e4bbc8478a3f13a63a24860817b2a965514a798e4d08062a3454b904d27563c7c791824d1a463c6c0ab95d116ae56248799549186637ec5d78e8d21f2312487e83192b2a214c7fd80e92452467c7a881912c3e0ec47a182d927be463c7b0561f97c64e24a158c652c5231846278c3d26ea449c8ac961f28455596ab29002a66b2e9c4198acf25de423c51f89d31d1243040bd954b2a8a53cc7268403151a2a5c82693ab1e3e3c8c889824d1a463c6c0ab95d116ae56248798b612a92215c07488550fb64ae418c9591076230cc4298ffb15463124914884d1c7e23449cd951d241a3efc5298087274e4cd490b8be3276238ac9bc8f11284642945d78e8d271250ac8808e8520264f6ca97874f27463bfc6ff8e0d2b9e365c72a92f91b3240b2ae7c7cf2b913a165f18b5710aa214c7fd8aa318923c8c5d38b6d22b23fbc8939375187a313c633962918c244b4917912b1c22580489289bf17764f3ca2a86f3256d444e5d38833159e4bbc8478a3f13a63a24860817b2a965514a798e4d08062a3454b904d27563c7caa48c3310ae09346918853189203a44268c6d222645f418e8e8526063d947208e3f0322062495c81570796) (ReplayFast.packedGroup 6 0x46bca6c927910ae100c0e68e3b1e9a38ac08e90b902364a9c84055a987e256a2afad3d31066423c0bd954b10a6464c51f89d31d122134afa808b010e4f5c5f1872f0e9e4e9c9a5882b105a552442b88110c1e1f6c8fd93070d3e11fc97c95d50eba37dca6355d590ae46bcaea91fb0d421f6c3078c33159e312420192ed290631b48fa87cf2356533ca6355f5aa922134419817b2a96214c074939b1cf24ae442b919310221cbc9e991fb0d3a37143ed84032bea424a93cd169290137163a784dd1b895886b108d59039649e499b4ceba1e64dd49bc8c3d2202313c6338ceaa7a7464c419908f02f603a4426872f27a637643a78c6d1be64c6c365825f04c64d2c7aa8e41023e4cfa98dc833211e05ec07493d31bb231b498d93052326552c75d91452486021c04287cf222a50f41998eb32056402a9e9c24d106654448c9908f02f6552c429884d01d2539401d93d3010a539caa088571022183c3ed875d278a5484982915104263b6ca8e8f651c5a41a2a73c84d211e03a48c993a7010a544401d817b19d2100c72581cd29ce41e48a28f4d1dfe084c42b903122a24c1484094a71b7a3dd43e691b2a7a720cca88908f0076464c0bd80e91ea239e472093d31db6215c77f821310221f6ca7091510242047498293c51ef141a608e9068aa8350f483c4dd99fde20cc56792ef211e28fc4e98e89218205ecaa5954529e639347358b6d10a63fec551919324522134791824d2b2a2a34397874f152e41347438f1d2a8645141f888571866183c3ed8dd901164f5c9d3934b17c62eec983882b105a11fc97c954119ee437c3ae8ec7295a531c34f921e99ef2db45678c492ba6294c67b90e89bb30fc442b827d04e603a43a782e527d600ec0bd954b10a6467cafa8f511cf24e6c055905f09ba14840c883c92046376470f8d510539490e8a2884d1066423c074874f007605ecaa588532326467c7a88e792736064495c92430fe2437c8b49177295a16fc858950123224c1409e908b265e47e2921d08f106603a473c83c902ae055495c817b109a552c429939b1ea245143a7919329ca00ec758924310ae183c3ed956d1eea380c23f8e4123ea465476287c50d2955b642b87db2326183c847803b02f603a4a9091150242047c08e9305242e45441079336a48700ec0bd80e92a024644921832d2ad93aee2019092a327196c417841f23263aec42691131066093484780e92c3e21540bd954b10a620b48be941b10ae0b9401d93eb233e3d4473c939b03224ae40aa815707960f448b494d327f60e5c91d8e272a9a203c7dc8eff04123ddc8d4933729ba3f9495087f1203244749904ebb810a021c8a953219c3e4c828c9d61f2326107c42a82e5049a3aec636919702aa3c6a75dc855049a021c75d915b0806520a75dc08b17c63aec0b3953a9d772d644198acf211e05ecaa58a3f13a63a245468a97209a2d845b68b7510aa506c6198ba71d764bbc860954529e64ba478f8f232b1243cc9bc8aa32226215c7ab922929624ee45dd91eb27124cb48698e1921aa434463290e1187a4dd45e18baf2c06294c9d854b19066423c074817b2a3a2d64567954b147e274c7448a8d152e41345b08b6d16ea2154a0d8c33174e3aec97790c12a8a53cc9748f1f1e46562487993792b2a444c42b8f5700764faca588833211e03a40bd951d16da2154a0d8c33174e2d6475d8acf25de28fc4e98e892182552caa294f325d23c7c7918a8d152e4134ac490f326f22d84551911310ae3d5c172824d2452213488e8ff31fca294c9d89249175e3a349c4932d21a6386486a90d118ca438461e8f3325ee4dd409b93652afd52c65dd91eb27124cb497b90d31c3243548688c6521c230f49ba8bc3175e538c5c09369040a52c29dccb6d1066423c42a941b18662e9c5ac8ebb159e4bbc51f89d31d1243040bd954b2a8a53cc9748f1f1e462a5c826958921e64de45b08aa32226215c7ab80e92452213488e8ff31fca294c9d89249175e3a349c4932d21a6386486a90d118ca438461e83b726ea474496c957ea327587c20f8ba710aa2d6475d8833159e4bbc8478a3f13a63a248608f5103165514a7992e91e3e56549f580e9233e06449b491132836215c7ab8c3305ca00ec1268f2302f648a484e8a8d02aa055c9db95f72bba2d845b690f316ea538c5d78e8d2afe43e4a8b932d2a8637647578be326ea30f46dc8c6521ae4344ae88c6c9bb34fbc4318397022954ae8b4885310ae1d7488e94c5103e11f48b1952b1bb24c5a6b3cc6d1acd587e417841f2c3e464c043808522a5464e419908f02f6464cb0f917d222603a48cf8f51213a06440ab83cb27724c3c126923f244a452caa68031064e0ca48a8530f90ae1f6ca278833211e587c0bd909d2226552c7a8819101d2467c1e593b902ae2134429939b257245a41e8874f261e21343a7911302f6214c074939b22d2587c126834b22a600c49c382250532387c78191672aa2473c89a530f90a63fcc987881f098642147005193ac3e107c8c98087010a454a8c9cba716da3fbc4198acf25de423c51f89d31d123d440c58e4d21da3c7c860954529e621348898853105a064471f80e9233e1d3c86f87f12c3e45f41268f2302f6427495c93b7079645a48c995dd2772493c40f881521e6361c7078bbb0612215c61991a70fb6458c2aa94d5101e)) (q (ReplayFast.packedGroup 6 0x37145b0958b26d626fc5ba8cf921d22ec47469389285633ac5e18bbb09865872906d1932bee20cc84780e900763bec8be817b109a1074045825f241a53fc16e919f213a064495c815502ae0f2c75791f927ea4b5c9c2902b023e37aa815c8532736215c4088115023651141d08397260a3bfc307860d206a422c815903d1b8a17042e28d1326863b749008d21051657b2afbc3091df542761e883cf21393bee20f865b105e3beaa14d0d31b7250a277dcefb10ae57dc3ae884d1066423c07493d310aa05ecaa58853105a3b1ca889193102200ec3a7933b01d2215c3a7875d105a544401d817b257205540ab8e2d1d4e3b640e38edb27f23bfc98b94450f5e1ecc8a78e0d22c611f468e93a725f220aca6e4d1d827a04e4074803b02f63d449cd811d0242371468e82e105da4ff41b0533ba676427471f93a71056339498b8eff1d621b2c75392c5205e40d4982906926b53ac62019094abef20cc9e988551d8e33a4afb4ec7849a3b1c426883302f6552c42993d310aa1d3c75893a723ea455c8c9882b105a1fc47d38efb10ae1d7440892b929c20e84a1384a92116153caed8d730f4a1e9c95b54e1a572464c42b8811211e00ec0bd80e929c2454468c813f260a535477e4ec7880642528abc47d22ae3b1a8fac24d080631244198eb101162f8c84780e927a621549d38085010e2d6456792ef147e274c74490c102f6552caa294f316da503c426874f23263bec42b88111866214ca728e4d25d200ec84a94831a464ae49db8e0923ea4ab4ac58d2d18da424c7968ff7211e4f4c42a8d5907422db45ac8403212a4edc4198eb1010a348c9568c6d02f600ec0748087290647d46968acf25de28fc4e98e892a963934860954529e64ba4a07958b151a21348c993a7105a20ac77d88531ff62a8c9148b6116ea022c56792f714a608145c094e321d2367a796cf2d1b4e153c9df5093a7a6215484788331d6202142018d23255a31b40bd803b01d2021ca4191f51a5a2b3c9778a3f13a63a24aa58e4d21825514a798b5925d22db4a079095276e562c8498c49109a022c8c9882d10562f8c77d8c3310ae214c2f58d831fee423c2019095276e4f4c5ac8833159e4bbc51f89d31d1243040bd954b2a8a53cc5b6940f16c22a34551922910a6213452993b11e224b7487488551ab20e8475880851a464ab4636803b01d2021ca4191f51a5a3934974958b0116464c9d3882d10563bec7fd8d9e9fef489c7fb931327fe47da6cfd3b11e22508c6248be310ae204461992f7040a2e04a4d8bb11d1a4e24a158ceb178644a45dd8d9f0dca516a6c1cbe31b0638346c285c125b257948fb8db52abe4f0c8314d5996da4f4c5ac908f080642549db885510663ac40428d23255a31b40bd803b01d2021ca4191f51a5a424c6ac8acf25de28fc4e98e892a963934860954529e64ba4a07958b02ce4ae4624884d0e9e022c8c993a7105a20ac77d8853154648a481894e122a251ec09e8e610192031c7788fcb1d5603a442a94e1027a05ec818803b1a5a356442b82e504f643bc8298dbd1da53aae5b08a8d17c62db442b881118663fec2f58a5327623c44a1192dd21d23aac42b8d4b06f61efc3dd87b71f66219470a82449d572e04a4d8bb11d1a4e24a158ceb178644a45dd8e1128b61b9c7324eb1909a20cc0bd8efb01d24f4c42a919310ae552c429939b1cf24ae475891690fe21d74416874f1d560e84a13882b2a6e3e9c3d287a721213aae4268833211e05ec77d80e927a6215401d919310ae2044aa58853273639e495c8eb122d21fc43ae882d0e9e53848a8813f260a53547558e0108fa54dc76387a50f4e1e743589309206a1f64a874eb196da4f4c5ac908f106603a473c93b7159e4bbc51f89d31d1205ecaa58e4d21825514a7992e9281e562c95c8f51109a214c9cd91931df6215c40888550076100c758824d01d239e40aa885502ae4ab46368403276e4ae40bd954b10a64e6c7a8919f1866215c01d8b59212634a42019093007605ec07482dd25ae3abc90b8115073e0e5cb1091c49a5334a41cb839f0806424c62492b903224e6c8cf932f08060fac849532fa65e4da482f8c5b18ba4c4c3de95f4a0bf2db45f191f704fa417a694c19110ae00ec0bd80e9206253846949151027a048408e8e61249a0d740638d591f964cbc7b995f59b8a347290bc121023e047490b93369df7100c77d548d9d1a44a49c4942b19d544a65e19129291a2eea9e9c82f049a4f4c419908f02f6552c429919301d22134afa95a910ae204430787db24f2021ca72872f274e4e2ca6c8f4d105a52043ae93c51c1a531ca8f9305229e45440e18d5f2bea56a48c9883327a649e43978f4d2902423c42b881102f603a430787db29b21d749e2930522a257c48fe938b010e552c429884d081610041fe90bd10ae20443ae94c70f5a183c8a4885329ca1f6c95c8e2d22d24adc704879522da3634a938f611056465285ed0bd212d357e8498e1d2906357c704957522da4a8c6c492f9105636428cace152c553d36426883327a657d4ad492792326215c30787db0e5e53640428087102205ecaa58853080607347258f4d232a42f642b872f235e1f6c85e938b274e183c3a7934b0d0e3eb498392f90a4e1194831527990ae1f6c8c9860f102220cc847817b2a96214c074884d1ea239e49cd92b90e5e) (ReplayFast.packedGroup 6 0x4fc4aa38ba701d248a4a2c8fef1ff6294cabd8f3b2afa45f420f953b18662f8c5ab90d9151a440c74890db28523fc4a7992e91e3e48a4529957b1e7655f4ac491ff26f22d8442b8851154639fcabb8b6d28460ee48528baf2866316ca6c94b4a51f214c552917d155a53045299576a7a34f448d2517d98664fc45f1884b10a221543248acf16ae436420f8735109a13741268a8d22063a4486d94291fe253cc97493f32a8e2e9c78f958923fe4de442b94db28b21d44967917d274a37ec8ce8baf259250ca980c84b109a4b544e98bbb16ae21544de8a532aee508c852913721f243f48698e1921aa4344632942b1f7a4ea45d792f326022e9a9f9c85110aa4fcc20f87f11096213426e8735251e3cfc3a7902508064514a0394bb234e50d48ce93a502e638fc94192eb109d4fce4278acf16ae436420f84031096214442a8649109a3cfca038a8d22063a4486d94291fe253cc974873509ba4fc47929307174e3c7c5f18f231866215ca9d8c49251e2eec636922901d24fcc96793a5233a294c964957b2ba656ecac453f3974e30cc42b8bbb16ae4134ac493f32ba637ec62d94b507720d0482a530790aa215c3ed87352726183c2329306a7e3107c201884b10aa19244268f3f280e215c3ed84dd2a760c7c81291451d521cd4416882b2702213c42a8851251e107c07493f12a32214a8bec855083e42d418488570fb621348be840510a2212c074818b259e035477493a5233a56ac9328d031fca390493e8d110b5e494a73fcc3317c62a8c86c88531ff639fc74890db2a8a53cc9748f1f281e429c8ff9379285241345b08b7529c62ebca5393891b72526ca118a532aed36e66198857224e359461e8db91d9e35228d7c6bf235d4fce8f59389186643c49bc8ba710ae2ebc91e8bc3187a36e46758ecf18924fccb1854ad8eba212c2558811298e4e34a56870d27314c0683d8a3eaa33212c42a88512a32107c9808ea922fa0c7c9c09277233a4a448ba9287253a1ee43da9499251611949464d49a6e658c2838c46b20e13d465469220aa330c2420e93009f7b2eec7918fbca35f215439e88571022183c3ed91af25ca54648db50098bc240229e8d3d1233939e642a8f1310953b8e70084a51dc539068a990b4a4e72154425846f24e63cf424e8fd8a867529c9c48c49204a43f41f88c3323b53d9671f8f5ca9b30d0482a4d65a24e3592a53cf231d1947fe79190f2a0ab415442752e590aa1cf43b387691bfa502c972501fa03e51e282ac13b008a4152a14c84b109a4b544e989bd152e3a2c42751a5909a1d348d24e7d987e39f4a14536398b631749b19371245e1ef4b158f36aaef55ecabb4f5390aa1cf432491bf1d8a3d4c8ff813f0c1219bc70090718a3641c2a82c51b2a0941c623e90709ccf214c06a818b080a399a6b6c8550ca21f7c6b653339096137499988649b7b294c85b50458072411285fd0bf1e46431a881d0db21c53af6425873d094e146475e508f937a212c42689d3211d55ee4de957b109546b661e8db91d9e33ac8698c491c323d5c9a6551198ce58a2702d361175d51e6a3c8854a11f4b547e2537398ca3d5c9b9549f96da527c7e24ecfa65a44047ab8c48a8731464a1c4efb9df620bc42c558b9d0e562a8c9c82f10b13bee32d8efb106605ec074919303163b3c043808522a5464e20f91931066423c77d8e0510aa544442b87db0e5e46b48be88110c1e05ec0749103298e36f4a53930529b2046c8db8e0d229e3d944269433010e3902a19d433257239e27b2c31f063a07147b28f51024204746a4551186123bea702c83302f6381420f954a9c0b107c70295111c833bec720808522a5390677d883301d20c747204e05883e3bec7028efb1be6021c04291529be7423c6f98137027e57dc42b885329aa4b644198acf25de28fc4e98e8921825514a798e4d1cd62db442691931df645f4074920d29ca2d64a078f1d1c2220bc7ab813b28f62f8c4088c331ff62a8c01d817b24524e6c73c8a8d25724edc529952b16c24ec4af592491e224de489b94232712526c9968bb122524dd461e8db918ca435c868831918d9381618f908f1be604ec09b947b109a20cc074874f159e4bbc51f89d31d124304aa294f31c9a39ac5b6920d17c6464cafb8857102230cc4298ffb154600ec77d917d02f648a4624840306320c747028c6d1eca4cd4981951d2736338c95c93b7023e2a34743958b14a64cdc9d88f1128462d8cab590e92b022d649ee8ffb151a4ec4788942317c62044102820d170247e4a4d8e6517623844a4653dda7ba13749669475177651129eec11d024200ec0bd82e527ba350c8a754e590ae42bc3f8882d0e9e2044a7294c7222a1f6c8bb87ad0f56153c8b684b7252e11fc415925120355116a5a95d2ab03560488a4df3909a20cc84780e90e9e2b3c9778a3f13a63a24860954529e639347358b6d241a2f8c8c995f710ae20446198aa310a600ec77d917d02f637cc08a811b288a31b41d0839f072e4c14692860f0c1a181c81a8b59281e467c41687f10f5a1eac415950f22ce4e9c8ab8ce519ea509c468870d0a4a50ba8b3c74f10a605ec9cd8e7919ca4ae494b91670abe36a4ab0519f909a20cc84780e90e9e2db48c988111ff600ec77d89d302f648a451f8acf18920c747028f65260654748cf939b25724edc0c894fb151a)))) (q (q (q (ReplayFast.packedGroup 6 0x212c417889b1e7e42648a28f271dc64ae4732815110a6212c426927509ba215439e882f11362144972928728f247ec80f9173298e49f425b91c70bde37c49354f279e4e215a9c9c8550e7a21343249287272651e48fd8d85200a12dc8e3870d0d4217842778f370e1e58aa767ce650632100c6248b571cf22db456788511dc6054486c8a8d21b65514a79940f285241345b08dfb226e21547f791031d2243b478e95eb105e214c44d92b910962e9c8b98f232a862ebc42b8c33228a3ef494390f928563b3c896cbbb1cf221447718e6502a22b3c5469429209a37ec5d78bc31096213496a89d3105e214c7fd8aa3113621547f78b6d16ae26f49ca8a3f109e294c9148e45278e30fc897912d2a213c2e427922914a6212c42692d513a628fc56789bd151a42da732c82f10b14f2e25b91c69cf339e47718151105e216273cce79105e552273cc85110a6212c73c84ab10aa1cf477192b910ae204430787db2796399478591af10a53c2e78586511f6e4c1c126938d055a4bfc80285c11b5613bc8458e4f0e52153c7d494cb080649528d7c84b10a239e49e5885510ae1c8c8d7938d055a100c94d51af90aa19449ac91ae9cf339e4771889b105e216273cc8331cf2470c425884d27e6215439a8ee321ce05444298ba718da2b3c5468a531546377c5ab884f21b2535c73b8b6110a23feca1190a5175e20bc9148be309ba436caa294f32b12529c9c491031d224ba478f91ff1c523cd442888531ff62a8c42b8c3326e630cc42b8853109a130c4288ffb15463b8c95c942b21c2312461e881f1c5e423c6b253739d9e434c70c90d521a231949b9922f211e449a8e1d1c3105e3cd28e1c85110aa213442584dd28b239e477190e702a2214c9ac91c304aa213c417815710ae1f6c1dc92672386095442780e902a2214c0aa815702ce0244165938110aa215c3ed884d0e9a13749ac86510e6a130c42783b922a649840e493a32a5e3efc77f925f1bfe50c47db8e0d1fca3fd47ba91b727664be42f791a9101e20346f25267a4ce38b48a98e0924c23bfc7db8f751bfa45fc725526790aa1f6c428884b09ba516442993590ca21cd477192b91c06011c9338f0b251a3cf479790031bfa421c7b691c9103a205c943855b101e1e046f690649cf34fcc6368ba7159e2d5c86c8ee321ce2a348818e9110a2054486d954529e64ba478f884f14a6535c73b958916c2214c7fd8aa31bbe508c8528e79247a2f8c4288855109a212c26e94591cf25524179884f01d239e45d38b5721ce3b8c86c8a5329ae39dc5b0885102a2214c7fd8acf15462a34426824d22063a4486d954529e64ba478f958923fe50fc0ab93f318da4ae442a884b10ae30cc3ed8403077207348f8929b1f92496c1568e1f1cbe471c03a92c91ce64c0472e8c491e12513c8d391631c022374a758e0f1e060b5c7b2523da51e47fc5d38baf1f7a38a45dd8bc31e4648f48d69549186546b68d692469cf3439c426885110aa212c26e9459109e03a47718e79039a0ee432d83d707a609340a8885302aa055c95c91c325363f2492d82ad054e387c8dc8e47238e45d4934919b1c5a4e04954517590aa215c3ed880923a645d2847c84d10a22d5c42a884b211e3da451f85dd28713da642a87db1ed149f642a88570fb6214477192b924fa41da873c82f10b149a612c9268a7e74fcc771815502ae226c873830f2346213a873d3f321ce0c644258ee302ae055442a88570fb649fc428815110a64d6432d8f75109a212c771815702aa49fc428815110a64d6442b92b910aa1374a2c84c3255e207c7a4944f221d4abe42984c310ae4abcac88e2b250e45d425285c10a324adc3789074a10f214c4288ee32572215442584dd28b2130c843510fa392443a873d3f321ce3b8c0ab815511360c3c8d1884ea1cf4fcc8738ee31136213c1d98fdd105e03d442b824d10aa212c39a815502ae404c0a8885310a24ae418c8403039a4accaca9591109a0e447ca928709ba51649ca8f6d1c02472494684a5200245a49ab908b274a38fc9828fbf1eba046c98a82a0a1cf214477193f302a2436454690db2a8a213c52994d728822d5c5d388331cee56249478c331e462eec88190e725d23c7c87890f916c22b3c91483b3105e03d442b88531ff62a8c44d92b910aa212c62483192b2221346ef928709ba51649ca9423147e42948478baf224e4ea4892942b218e440461e8c4f18ce58a46778c60a4ff380c93f8fb6a51f2eec79191eaa7e720bc42c4cef909a316c62e922f296a1ef46778e3f2a5d3a3e4de884b109a274c96a8e8e9bbf294cabb884eac473bccb115571a45255c2a10cbbb284133aea5393891892449c6b295131e463cd46198cea9f6321543f386051f613b8e771882f10b14e5642a884b09ba516439a8651272945c626e884ca81713744265505aa0a2132681c1cd07720d5aa1cd439109541de42a88570fb6467483b8d031c02502c2a791709eff062c7bf51c7894a14648e34ee3906620bc7715439894a50e28bac85710aa45d4700860b1bbd3b8e20f8ee327e53f760c88fdc9dc70c64a9d539590aa212c23785dd272a3b8a9f9d3f3083e0c24a9d53f3909e214420f88571096215439a884d09ba0934a6d945927e603a494793d1234d4a3e5469429159e4a3c567884b10a22154324884d09ba0934546942927e6) (ReplayFast.packedGroup 6 0x2eec4de90d913a6212c42692d51d16430452990c92aba3fc48718851109e20cc56794f321ca39ac636865b09ba1d3c7fd92711ff22e9c78f90f126c6100c546824d1a46536cae38ea9204a5524619950516da312491480e91e764314aee928f21f248f451f8f930fba52442ee85571d2a129481a8daf2592574c87e8be32c623194a4c921b285647745518e991f7948f64de90d913a6212c42692d51d16430452990c92aba3fc44278833159e53cc5d38f3b218a57745dd90e321ca39ac78f90f116da4d8c62490b726c22ebc91e8ef317c6486c5514ff9a6c62a344de90d913a6212c42692d51d16430452990c92aba3fc4871884f10662b3ca7990e51cd655246198f23049a2eec7fd84dd0e9e54145b68c490e6245ac51f922901d242dc6c78b6326c23a1cac590e9226e43c487c8ff916da26f45298acf13a6212c42692d51b1e42dc9b0884f26c6100c6918ea918924e0490d927715464674a4f92c9275235d27fccbe32a52574c36e93cb259149c620f93629a1348a479d4ef394a62eec4198bc3159e545ca4f8e29224a431ca898ef3220230cc6845353a9b64d4a8edd0fd2a2e476a7e0c84b1f8239e4938945f1c4a3fe2a59c3192965563e1c68eb32b1d3ae62358eb8a6c720bc42c4e9996b23a645d7556798b631743de922f109a130c3a895052ace4d8a8e8c84f077247449a88fbea86f316c62e922f286d3a2e745884ea9670794a594f6f9ede45ec8c3558b96da562a85dca8d217539e64198e7910aa19244288ee31cca05444298d851afe57ac95c95fb103e1fc4a83884cabf73b8c732882f113657ec6b68be3105e5514ad28c32aa8b31246c2922f16ae39e45b68acf10a23b8c732815121b22a3486d954529e6503c4278a5329ae39dc6fd8b612876215442592b910a651945d38baf294e3fbc8818e9121da3c748ff93891c5243f49439145113650ac63290d721a231b418c95429adb35b44179548ab4b3b8c732889b1e6935b66c295eb1dc639940a8885310ae49bc42a8e791fde2db45678b5721b23b8c7328a8d22063a44876885102a2436caa294f3281e3c744278a5329ae39dc6fd8b61287657ac425885723fe30cc95c88531b0a51945d38baf294e43e4943922f105e3fec551889b189243f46b68ee31cca054442588572572214c6c29287228a0954417889b2b4935b663690d31c3243548688c6528564d646b68a3f2ae2508c8ac91271e46545a937c55d103e1ec43f8875d24dd35b6406880f10aa35b47d88fd9105a448c2c28ee49b0b361441795489b0b215caf58ee31cca054442988512572215442586490fb63614408947d237e4004279955e9b0b36146368e79159e43647718e65151a21440a890db2a8a53cc5d3904b10a63fec551884d13a650a46ef884f14a64134a1192291bf645645d79127294e215473c8fef16da2b3c5ab89bd21b23b8c7328a8d22063a44876885102a2436caa294f3281e3c74af5884b10ae2e9c82591ff186643e442984c325aa20bc3248ffb1546226c95c9455272a52f441691c7147e17642f08eed21861a84a6294a0a5b7129496d4d8590ae21444258ee3257239e4732815110a652f42f085d910aa57ac4279455097636143248735271e1d2c42684dd105a471c8a08eed1fca1a843f694670dda0ec484354bd90aa1f6c324873528aa52f4ae04ef3aa263bccb025571909e294cab855eb9cf221544178bbb1fde2db45678b57137a43647718e65151a440c74890ed10a2054486d954529e6503c78e88531ff62a8c44d92b9109621344e9942925aa41345b08dfb2bd644dcadb8c6d1d9e41ec9c98a3f186a3a3c87c942322b22ec49d48bc3248e213c914913e9d9f56dc73c8ecf16ae2db456788511dc639940a890d9151a436caa294f3281e50a48268b611bf644dc42a8fef22063a448768f1d2bd6274c426882f1776226c5d38f23175e2f0c7de884f1c5248a479f884b10aa1cd46368e790fe24b544178bbb10a23b8c732815110a63fec5518a8d11362b3c7f78b6d16ae26f47ab94bf24e628fc5298e45278e39f279fcf3510ad56de73c88511dc639940a8885310aa2134adb884b25724e4c42b8ecf0fe21924416884f10561d3c7d38f3ea27f294c85f4f3f9096137442a8e651e7e0e3c42884ab0e7a03d44178ee302aa055c44d92b92b4a44fc8a28f25211642343e89305274a462c75e8f530a9638daadbcee31cca20bc44d95b71e6a215aadbcecf0eba21543ed8f5710a23b8c732882f11360c6479a95912b6e2d5c73c8b6d159e21447718e6502a226f486c8a8d21b65514a79940f285241345b08dfb226e2e9c5d78fbd10aa3fbc8818e9121da3c74af58e2918664cb45dd8bc31e46212c42692d513a620bc4298ffb1546226c427939514a648a451f8e45217e4eba767cb571cf22db456788511dc639940a890d9151a436caa294f3281e50a48268b611bf644dc42a8fef22063a448768f1d2bd621344178bbb10a63fec551889b2572212c6248ecf18da44b483d8a3f1d1e508c8ac93a91c524e4c8ec512d9d9e31b46248b571cf22db456788511dc639940a890d9151a436caa294f3281e50a48268b611bf644dc42a8fef22063a448768f1d2bd620bc44d8ba71e6a3c8c5d7885718663ef487c942b2202434c8968e19245e4d329c9c81127253b3e7718e6510aa213476783190806)) (q (ReplayFast.packedGroup 6 0x474442894db204a30cc6748be314a655ec4de92d513a63a2c86c90c1245253448718833159e53cc8728ffb151a56b486293ab1cf20ee47a3920b174e3ff48598aa31bbe508ca1f90a71ed64de42ab87dd0bba4d8c9f58c4908063874ae3922f21fa434c70c90d521e250ac9c48e8d29923f3c5ac945923ba3e4ca7a55b1aa92215a859c84f28e2042c9674ce9909e4d9c9e08e7919d24d8a8b5d16b137a4364425884d25aa274c74590c1147e432c8718e8310a2213c9148a53216656c48728a8d1cf64eac73c936709ba0ee479a84c301d21d348e88f471ff637e49058ba717c63ff49b18d0302a2055c0aa8aa32ab242ecace8167287e3f3485390f32992529c9c48e29220255246194d03a6c609349b193c1204a0fc46198df917c626f486c884b109a4b544e98e8b218228fc86590e31d062144427922914a642ccad890e5151a39ec9d58e7926ce13741dc8f35098603a43a691d11e8e482c5d38ffd29b620cc56790b7287e429c7b593791ff64fac62484031c3a571c91790fd21a6386486a90f128564e2474694c91f9e3f345ac8aa328b21f6c96780d5274a340ca1c95c8a2d7552442b5101a94e4e249b3884f077203a479a884d0e9a39e49b193eb09864f04624942b2202434c70c90d521e235ac9174df9a6c639e49b393c1109e33a69a08ce928053cd69e08f351866212c73c93671bf24d8c9a0884f19d2500c5f18f231776215c8b58ba7151a26f486c884d25aa274c74590c110a220cc56792e11ea253cc7fd90c9218a4eac6a793790772544c7fe8c49283e03a45518ddf284650fc853928f0e9e4e2467752db90a2129496d92b926a533bea82942b19de359a6fcd3c126c62a344de90d91096213496a89d31d16430473c936710a220cc56792e11ff628fc86592c71bf243149d5948317c63cd461988572a263c8c5dd8ffd1892213c52983b9245203a485b943f1e3a4de4a0f8aa31f9a56bc9479389285644048698e1921aa43c4b17922326ea2f0ca7192f316b25164677541f8806213c70e83b9039a09340a88f2128e2507c9f75483a6c609342018e7926ce4d049e093e52806024418f9482aa27213426e884a9acf44046b351eba87e429c8f593891c525334a648bc326ea544c88090d32c463862917c84f0772212c42684dd18b6317491787bd1eda408c80d8e3f0bde17ac7f2952f1d9652d409c955b0e724c727a3c84f109a3d1c8ea8d7f2a5e489c71f959720454f0620f9362a44f489c9e08e9d2089588e86a90f12c4658ba9b3d36726c63fe418c953b02ae05549b183191cf24ab44275367a6c6106c7fc4f9f9d2a3e7a7f8d0f121a93f3673d90b716c63f32b17cc672c5d3cae6328f2aa1e33194b17512f987a44baa1fcb63287d434e63690d29e3b3c748785451a8a243c2879d45121e5432e8658ff0a9a353447f85457a8ae4d9aaaed4571761538ea718bb0a947528ca4f4e419c822162ad3ce8b2b4d52ce20d94b2a5b74b6c4284f7f9efe214aabbd577109d3fe64178ff8a1933a2c52990c92aba34244274ceda702454c67650e996da26f486c89d31096213496a8e8b2182294c864955d1fe22b3ca798e872bba43a45d3936122d63c2aa20d0e51cd53fe67fc954910ad3fe6425884d09ba1d3ca828ff925724d8c636889b02a22a8c5b689bd21b2274c96a8e8b2182294c864955d1fe2510455688511ff62a3442795771d2e3a1c87190e51cd6562c89b9465174e57744198acf28464d845d794a723fe48a4425884d09ba1d3ca82882d26e220cc5679465174e21449ac8ffb151a196c6368b6d25aa274c9b18c49137a09347919549186643e487e90d31c3243548688c652856545c893949f147e3e4c3ee85dd0aae3dd496d8fc129362d6441595ff267257142b9851f101a3e84999537190a221349b892c925064f2c96d85eb0bc23bb2a32c8510d7e2044a328eb71ce24f2c9655137937a274c425884d25aa3a2c52990c92aba2ab44288ffb151a213cabb8e9716da2eec4198f232a9243c45678c3328462d8c9b09137245243e45b689bd13a6212c42692d51d16294c864955d155a21447fd8a8d109e55dc74b8833159e508c9b08f23177613743a7950518923bcc4288ffb151a212c42684dd0e9e541496a89d3189226f4398916b28ca28fca1293a9285644048698e1921aa4344632937125924a0c8ce93cb0bd617bc8044ef3974e2ebc7de8ef3285628fc88085dd21a64b6c92e4ff9a6c609349b18ff9204a0fc442894db109e49c40749547109a20b442584dd0e9e541432d8e790806571c79d8a3f1f261f74a48882b0bba155c9aa8e95206a38942528eff1c0247cc3da87b90b1e4a2c9a292f9292a4ef47f28e3f2b3e0a1a79dcf2326c63fe481283f1186626f486c89d31096213496a8e8b2182294c864955d1fe2438c427922910a22a3479d95b121ca39ac93880e92a8e2e9c78f8ffb10662b3c86295dd23fe13746368b6d1cf2540c85b9361175e529c87c8ceb16da26f44e9884b109a4b547458a532192557479d8acf218a42dc9b08baf109e4d8c2018d231d5213743a795051892486c9c08aa32b1a527c8d291272592476a675cbe3105633aca1994372ace2d62aa3c84d1096137432d93632a8e20cca3f84ab10220954812827b24ee0b3c047809122a6521293bd35902d649dca6191de9ff3107c9b152719e46) (ReplayFast.packedGroup 6 0x26f486c89d31096213496a8e8b2182438c1269363236a213c26e874f2a0a20bc7a88acf29e6510491480e90cb61fc45b68f23177620b47fd885718663d5c415871b0e463e9c7628ee9151a2a8c8e090c51d0e518451f8e8f236a213442584dd0cb61d3ca8288570e361c8ca308a3f159e26f486c89d325aa3a2c8609363109e20bc7a894f316da3fec0748ec5151a3ba455191c1218a3a1c41687f110563e9c7ab8c3321c651049148f231776294c6ef90e928464a3ca66945121f2528c3d294e31ae62f0c7de90af265a2e9c86991251f32431c7f84e8f9d1e508ca66945728a24a3c87c8a532946538c5e18fbd265a434c2018f9921aa43c487f90c7224a2e9c2558811295a42bc5ac8d7308fe42fc0e786210f4e577ca968f6f25725632a30c84b28c24d8c3ae87f10bba555c7ec919d0af64614ae550afa6c6212c25590af1022576ca4c95fc9d8b213c4178ced1cf14b4e9e58e0099db0244047824d0806348c67654b790ae4d8c4258593101252dc9695071a6c6212ca6a90711c0139469b1884b0e7a1b749e58e511d8a3ae47005589909621347c991b522322e9c42b93631eae30cc4de89d325aa3a2c7918bbb1ff62b3c54691c1218a56249479389265a434c70c90d521e243fc9ba8bc31c0a377ca1151b5905e214c8c98151106a46d41f88f20a36b21348da884b09ba213c8c98853105e20d4aa593a502a251648a28f20a36b20d48da518990ae4d8c425873123123e1a8dac853109e062c8c98151236a552c67e8e79105e214c0a8818b0772101406a8e67268242d4688831f1c8234fca998035026e04248864cfda6c633f432d94c5223a3f948c9884f2b42106480755a190a6213c0c58cfd26c6464c074911d1fca0544417935ca01f214c0c580e9201e39e49f5815126c6035473395a11e66411c7c1914f068a51229aed35d21694166aa5810d021e416267eccfd105e216267ec853080e09340a88cfd109e062c42580e9105e20d47be940702e645c49d2884d28b3212c39a936328b24eb267eccfd105e216267ec84f10a633f4784818b02a220bc41a92652a713c2642585dd10a64d8c3f8882f0cb621640a8824d080e20d4415882d1efa3c24a038f971d2a215c4708557291e40d43d88f5b2b3211a470084a51f0a4db42e49198ab334d8c415884b105a3d6c32d87f10bba4a3475a8715094a12748b195991fb133f667e882f10b133f673c8cfd109e214c9f5818b290e093407483b92b563e346b58f4504563e0267eccfd159e436451f94112ae653cc5ac8b6d281e454c5f1884f2aaa4e24af38a532199579e9148acf151a579aaaacb5922a6555267ec82f10b1428e86990f121aa3e62aaac82f17c62134aaa884b10a6054432d884f01d2062ca94841f214633f48da5555974e552456789bd21b228fca08957329e62db4a078f2317765554974884f2452212c42692d513a63a0c919945121ee4d8c42b8c331eae4cb48698f9921aa43c45468dbc9f3320d470c4dbd9866212c42692d513a62b3c4de90ff26ea2f0c6de95b8a2a7454c4178858a2a7214c20e884f01d23ba4048808f105e454aaf0d4c91c0a2e0caf08f989fe343fc7f85265a4ca55ba67ec859109e4d8c8f7935d19fa3d6288cd363252a212c42b91190eba20446ea8f912932427c7cf515382a210748a98eac9eb321648a9953a9c0b2db47024dd59baa215a9b1d3631eb20c64ad88fe69ad70ed46b54e839d063a2cacd8833159d35ae0c68d6aaabb10741668091011e454c84a509f9096177484f5457ab5e44f4a2b54e3a9c644f4aae4f59ab62214c9b1882f02a23d6442693632b6254f44278851106640444de90d910964b544e98e8b2182438c96f8a532af6569ca20885302a2062c8f78f7f1cce2b3c4178aa52b6a03542028c492702107ca9d8ea922a635149718e0319fa3924773833d1a5e2a3462d93ff2aee53045b68e87083e54ec1848c3317c6196c5dd824d1e463df478e937921fa434c70c90d521e250ac9c4928f2bba56bc5d392332a523f445ac4f5990ae0c247ac5381883a4e02a9ed363083e4d8cad88853109e20bca9e8833270154f6419882f2b62214c426884b241654f45d38be3137a436496a89d31d16430487192df109e294cabd95a7278251045b6936302a2062c7e180d5080a40fc7338aa52b6a312473c8acf151a55dca6093eb01d248a48da9463259e57746888e4119fa3924799900f068e0eac1db833d229e042c90a93ff036a581c51f8f6b20a246ec11d91eb1a724dbc812538182a24e041358269059a35129c0c18b02a2101484a8d23063a4e048da53c1a6c656c48084f9f8bba155c7cf55b59d1656d2ad8c82f2b6239e49e0936726c60c64973884eab6356c4426884b1e6a33a49058ba717c6294cabd89bd25aa274c74590d92182213c91494d121c645ac9b384c30e9a137407491d110a220cc56794f321ca4d647fd8e7907723d1c9b193411ffa536c95c81511cee055c0aa8e2d151a2a8c9d595591db2380c7298ddf02ce3dd4a119535287e38ac8538ed11ed64e5c9a29015277a2d648a68fcf186653249bc9100a9b733a4426936727823cd4427884b01d220cc73c936327d6518ca6d83f103720c241cd90ad204a3c6474f825107fe0fec0f3803520661cd47f554dba6c609349b393c11e6a2134261916b109e1d3442584dd01d2))) (q (q (ReplayFast.packedGroup 5 0x212c9a0840325b6458c81a91451efa5644682834d03ce00d4729905702ce54d29acd36323260934425875d26b24e5c426949724de505496d8e00a7cb4f944179548a7cb46d47fd8d2310964d8c8c98857186620bc41a93e517c621349058ba7223a23c47ab92d513a61d3426e884f2a0a49bc5469015080638741dc8f23159e26f486c8e8b218228fc86594f321c6439452992291b1e4eac73c8ffd216e50fc8538f6b26f203a49f5936316b23f3cadc94a72712428c6b28fc5154605440c595092a9651b4a38935d07d64b0c0838109045240e280ad36310ae1d7442590150fb61baca2792d2a23b3c8c9b18f57159e212c42692d513a626f486c8e8b218228fc86594f321c6447442794411fca03a49148a531b1e2a34aee90b71ed638149bc94a72712428c6b2949f154605440c5935ca7cb23c441a8d23236a215c4178e7923261c6c39193e5105e21343a693632326212c26e8e79109e475c314950524de50146ee8e0128ee467471f8ced24c5348e691882f10b1348e41a8d22a5b34b64a2f8137094a51a2691cd23105e5522691c85726c6348c529957b109e48a42ab875d0fba212c2ee882b109a13748da882d23122e9c12689bd21b2274c96a8e8b218220bc7a890e3159e53cc8728f57186639e47628ffd1e462eec7fd93e5283e2f8c5518a8d25b656d478890c528464eaca1f8d4f214e4de49479389265a434c7cc90d521e243fc9ba8bc329923f3c5ac9525289e15ec8384d7f90ae155c42585dd09ba4d8c6bf8d8108d2146c7868eb50e5a44e471294eb0f561eb4787962b23da3d2c70953e588064d049f2940302aa5572691ca3f049a26f486c89d31096213496a8e8b218220bc7a890e3159e53cc87291b51d8a215c427922914a6363c9d5865b26c61d747ab8c331cf23ff47918bbb1ff6507c9a084031a462a8ca018e93151a2f8ca1f8fcd1e3a56bc9bc928f27124cb48698f9921aa43c487f93751786538ca6492f3174e2d6440895290fb648647284ec59d8a20bcaa44ec5a6c6215c3ae8c331d8a2f8c425884d09ba46d43a7865b0fe2213c5b6824d1e462eec4de90d913a64b5474590c121c620b47fd8acf245220bc7a894f3288220ac7d38a53151a43248628e87299a28fc2ee8f932232555c3ee8557174e16042bd8d4f2b3253549bc9035228a409496d815123d22a8c5ac9588a99b212c42692d513a626f45678d8f26c6215c3ae8f5718662f8c26e91b50e9e541432d87f116da3c8c5dd8a8d216e5334a2b9451251e4de49c4932d21a63e6486a90f121fe4dd45e18e05174e2044a9490af0dba1b846b993cb26fe3c52851d32d21fe428a762c82f2a92) (ReplayFast.packedGroup 4 0x106c8544f7b849a46d420d8853080e3dec8da8387105e42527bdc85710a246d442788330836093442984071ef64d8c97e884d2966212c26e88570aae17748da841b26c61f7474a949328b240d477f87b120b23db489c928d233a4e42a59c403236a39e4a5991b51cf247bc6fa81f103d638b47af4df5a36a213c20d8df523df46d48f78387236a214420d8e7923de07ac0f88e2d26c61fc41268ffd10ae3dec78c885718664d8c7ab8e79236a07b45f18851109e20cc56789bd21b22a3486d8a3f28224884a7992e11cd6212c42692d513a64b1c91494132afa2db4743945126f2199c8758731174e57749479389265a3c4c5ac92330e7203f420d940b0e9e54142c991d31e463fec1c98bbb105a3e9c529950325b25434af0949b2842359489790ff18c23f4c7958e1927922a8c0c5954b1daa4e9497c8ec309e24ed28f7c84f236a39e41c9841b21513ff68da8ffd070e213c4198853236a106c07e8e791ffa552c0c58151070a47bc95f8eb3020a381a7fed1b5109e106c73c8393215146d68da8850a8a32eec79194511ffa3c728dac833236951465b694511e3a44f491952d99cf24b6442551b5a36a20bcaa451b5a36a348c42593e50bba4d8c94a88570aae20d4426882d0fba1d744159193049a35fc9ac882f1dea093442b93631cf2)) (q (ReplayFast.packedGroup 2 0x3c641498f1aa4f746d442780f51cf20e4c93d54b3a96620bc42c54b3a36a213c20d94b3061e39e475f815702aa563a75fd1b52966106c75f54b3909e52cc73c91b50836055c0aa95d0a96752cc8da841b1ef642a442591b5109a13743a7950510a2215c2ab85dd0fba0e1ca5b953aa153213c8da8e790726) (ReplayFast.packedGroup 1 0x21448da8efb109d46d68da8e790836464a73cd1931cf20c648da4e79a36a39e493d81f103d638b4a5991b5105e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008000800800000004000000000000000008000a000000810200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008000800800000004000000000000000008000a000000810200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008000800800000004000000000000000008000a000000810200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 59, 85, 87, 103, 174, 207, 219, 235, 251] 0x80008000800800000004000000000000000008000a000000810200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
