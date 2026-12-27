import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1111d9)) (.fork (leaf 0xda1942682d) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15e2444788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd1d9c244)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf21dc39857) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe95cb252)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61d439853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdf5b724c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043f841) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc2d7e23c)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e891) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xf8dea25a)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f636c6585b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762bc568ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c4748b1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb9d6c236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7)) (.fork (leaf 0x1be2844f81f) (leaf 0x148860))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf0dda256)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689510))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d638c6586b)) (.fork (leaf 0x19623445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc9d8c240)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x15629451883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xff5f725e)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6585b)) (.fork (leaf 0xde1ac3382f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd55a3246)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da39452865)) (.fork (leaf 0x106a0b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb5d64234)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd219431825) (leaf 0xed5d3254)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x116a2b)) (.fork (leaf 0x1e61dc39863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1da2b45282d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c54869)) (.fork (leaf 0x15224444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844e899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfbdf03de)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437869) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc558a3) (leaf 0x1766e55c8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11d88a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x6a054)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xf4de2258)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe6dc6250)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b452825) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1025fd260)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63746d85b)) (.fork (leaf 0xe21bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1722dc1c837)) (.fork (leaf 0x15229c52889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1161ed)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x123816)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239462865)) (.fork (leaf 0xee1cc33857) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11a804)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61dc39863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1da2c45688d) (leaf 0x17d6f32a6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x12222408809)) (.fork (leaf 0x1822844f899) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfadee25c)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x108a0f) (leaf 0x133836))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12589a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1f61ec3983b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbcd722e2)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x5a034)) (.fork (leaf 0x13e25c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12c828)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1288a0)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d632c5586b)) (.fork (leaf 0x13a2444688b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1005f93f0)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10b13f) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x16eed629e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de39c5786f)) (.fork (leaf 0x16228448889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021e434839) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb7d68236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023e478881)) (.fork (leaf 0x1be2844f88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd219422825) (leaf 0xeedd63aa)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61ec39853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe37a)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e891) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12f82e)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10e615266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x2402803004003004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12d8aa)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13783e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe7dc8250)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x11218d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x122814)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1035ff260)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1b42682d) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15e27c4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd259d338)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3a472865)) (.fork (leaf 0xfe1dc39857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1622bc54831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xea5cd252)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xea1cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b45288d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f89d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12e82c)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1726dd2a0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3d479873)) (.fork (leaf 0x16a2644a893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd9dac248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x4f01e)) (.fork (leaf 0x1be27c4d897) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1de2fc588af) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe45c1380)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1962ac45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcad8e240)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xffdf825e)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c4d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd5da4346)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a869) (leaf 0x139842))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb6d66234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f897) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xee5d5254)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61cc31853) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe25bd24e)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f63b47586b)) (.fork (leaf 0x15226444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc758723e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xda1341680d)) (.fork (leaf 0x1422744c821) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfcdf225c)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c437831) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc5588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdcdb224a)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xf5de4258)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac728e3)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b62744d81b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe75c7250)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x10e18d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xced96242)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda19416825)) (.fork (leaf 0x1161a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x102dfe260)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21bc2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x16b6cf29c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23bc758af)) (.fork (leaf 0x12223c46889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd45a1246)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea3b472865)) (.fork (leaf 0xee1cc2b837) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb4d62234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11161b434))) (.fork (.fork (leaf 0x105147) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1da2b45288d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x114197) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23a473869)) (.fork (leaf 0x18628c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11f80e)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfb5ef3dc)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x10c16f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61cc35863)) (.fork (leaf 0x1762b45582b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f61ec3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbdd742e6)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x6604c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf3de0258)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b62744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5250)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1308b0)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb215c2a853)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x2023c4768e9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb8d6a236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12b8a6)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b22844c889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf37c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13623445883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x120810)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x10c169) (leaf 0xfedf625e)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 5 (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1d439833) (leaf 0x134838))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12681c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043f879) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11e80c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf7de825a)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1d432855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63cc758db)) (.fork (leaf 0x1422744d895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0x129822)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11718d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd0d9a244)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x103e00260)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 23 7 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1151d9)) (.fork (leaf 0x1da1b43284d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da3ac5686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd1d9c336)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3a472865)) (.fork (leaf 0xf21dc39837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb255d2b8)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe9dcc252)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x110619268))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1da2b45582d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdf5b736c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12622c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc357f23c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf95eb25a)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2b45588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13a2644a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba56d236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x87)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf15db256)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c124e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13623c45883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xca58d240)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xff5f73ec)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x132834))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1942a845)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3ac738af)) (.fork (leaf 0x14224446889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd5da4246)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43b869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb6565234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4b88f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xeddd4254)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1181df)) (.fork (leaf 0x1e61dc39833) (leaf 0x13583a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1da2b44682d) (leaf 0x180efa2a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12789e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc6d8623e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfc5f13e0)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c437851) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdc5b1360)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x79072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf55e3258)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1d439865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1d239c728e3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762744d81b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe6dc638a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xce595242)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x14227c1081f)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1025fd3f8)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11318f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x123896)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239452865)) (.fork (leaf 0xee1cc33837) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb4561234)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x110a1f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12a824)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61dc39833) (leaf 0x11161b268))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1da2c45682d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe05b9370)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18624c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc4d82302)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xfb5ef25c)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10a16f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdb5af24a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61ac2d83b) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5d03a)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c8a8)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e2744d81b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe5dc4250)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x130830)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c6989b)) (.fork (leaf 0xde19c2782f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10ca17) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x114a27)) (.fork (leaf 0x1a228448889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb8569236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c470881)) (.fork (leaf 0x14227c4781f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea19422825) (leaf 0x12b826)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61ec39833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf24e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63ac718ab)) (.fork (leaf 0x11e23445883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc8589310)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xba1540e815)) (.fork (leaf 0x14227448821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xfe5f525e)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62bc5582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043f87d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc157b2f4)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xf75e725a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d432855) (leaf 0x1378be))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f63cc758e3)) (.fork (leaf 0x1622bc56891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe7dc838e)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x11518d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x122894)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x167ec829a))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1035ff3fc)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1da1b42682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x10e1ed)) (.fork (leaf 0x15e27c4780f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x138840))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xeadce252)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61d439833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdfdb836e)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc3d802fe)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12e8ac)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x10616f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd219c32863)) (.fork (leaf 0x15e2b45582b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63d479873)) (.fork (leaf 0x1aa2644a893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12581a)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbc5712e0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x5602c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf25dd256)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x128820)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xffdf83ee)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b634c6589b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10a13f) (leaf 0xde19c27847)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a224446889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd65a5348)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1021e43a859) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x11b806)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc7c881)) (.fork (leaf 0x14227c4b81f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xee5d53a8)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec39863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19226444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc758730c)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e891) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfcdf23e2)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c434831) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744a815) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdcdb2362)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3783f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc05792f0)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12d82a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x10f18d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xcf597242)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x15a29416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x102dfe3fa)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6589b)) (.fork (leaf 0xde1ac3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xba15426845)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd4da2246)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da39462865)) (.fork (leaf 0xee19c2b837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb5563234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x2023f4768dd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xecdd2254)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1101df)) (.fork (leaf 0xee1cc31833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x109147) (leaf 0x17a2d4568a5)) (.fork (leaf 0x15a2944682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x117197) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe0dba372)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c64869)) (.fork (leaf 0x13224444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11f88e)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f891) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfbdf025c)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c440871)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2744c895) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d80a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x6704e)) (.fork (leaf 0x1be27c4781f) (leaf 0x149862))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf45e1258)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x112a23)) (.fork (leaf 0x1b62744d88b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe65c5388)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x101dfc260)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a62cc49883) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb956b236)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x85)) (.fork (leaf 0x17e2844f81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf05d9256)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc29833) (leaf 0x114621440))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1622bc5588f) (leaf 0x184f02602)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc024e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1d638c658ab)) (.fork (leaf 0x15623445883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x120890)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf63ea)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec5588b) (leaf 0x179eec2a4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdedb624c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043f861) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11e88c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb155b2b4)) (.fork (leaf 0x1622bc56831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17a2844e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1298a2)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2444788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x103e003fe)) (leaf 0x1101d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x410e7eb8b9e9fab3f545c450419faa2e1a81fcfd5170940f67ea8b82a0773f545c050399ff62de281bcfe3164540d67f18b20a0673f8c58f50319fc62c72817cfef16013fa67f48af0a05b3fa45774feb9fd62b8a7efcfeb15c13fd65698ff51fbe2b12815cff5158140a64d18778a04f267c3b45025933e17ca811c9a30a1140864cf84f2a03f2684125501d933a04ba80dc9490a6a1b5280cc9a50116405e1af80e8a02b17ec33850138cee17ac32c50118b9a173c4df500f9f7614b43cd8520a01b03b44d2500b996632d4804c249135d401e64a8fbf192d40165c585f117193a8e4d280e91d4603ba801c06d00cd400643c887b1f653ffe4be88ea9d5b26b41408ead05113ff657c8afb1fb714dc4d44fd596fa3ef45bf4fd79736181c5ce4fe5971627dc5c64fe1976e2ee47eec15d0c4e269a7eccba91f8a2eaa7f3c573016a26aa7fccb6916ce27c459e4ff396a203845a94ffb9ff62d8c5a88b531fda3fec7f88fe316c63fcc5898b23166a3fec7f18fef16c63fcc5b28b4916962cf45988b211ff22c427f6cb2713da2ca27f9cb5316a22c244f08b0a9ff73fec7f98fe3164a3fc458b8fed160e3fa457b8fe71fb23f747f08fe51fae3f547418e81150d3f567ea8a949faf3f5c5514fe59fca2ab27f0cfe115753f767ee8aca9fb33f6456d4fe79fce2ba27f9cfe31fe23fbc7f48feb16722cec5938b2916462c4c58a8b0916162c0c5788ae31fe63f7c7ed8ac3158a2afc5598f3515613fce5698acd159e03947f94ffb9fc63fc47f78b4d169e2cf47fb8b3516462c547fccb0115f2277457d4ff7967a2c9c4f48b289feb3fd45578fb915613fd67ed8ab29fe7168c4d24fe396323f0c58d4ff19fde3fb45824fef9fde3fc47f18fdf1fb62b5456b8acf15862b1455f8ab31e662ac27f8cfeb15c93fbe7f48af29fdb3fb47f58fe715cd3fb67f48af49fd72b747e08ade9fd32bac7dd8aec9fcf3f647f18ad89fb33f747ec8ac89fbb3f847ee8ab89fc33f947f08aaa9fcb3f947f38e811cfe2a127f3cfd515253f967eb8aa09fc73f647ef8ac69fb33f747ec8ab69fbb3f847ee8aa89fc33f847f18e7f1cfa2a0a7f1cfd515213f867eb8a9e9fbf3f647ed8ab49fb33f747ec8aa69fbb3f747ef8e7d1cf62a027efcfd5151d3f767eb8a9c9fb73f645528fdb1fba39e473b8a7c9fbb3f545454fdb9fae2a627eccfd91fb639ec73c8a7e9fb73f545464fd995363f5e4d08a969fab26745444fd3801228d40054fd1801228cc0054fcf801228c40054fcd801228bc0054fcb801228940054fc9801228340054fc7800a273c0034fc5800a27340034fc3800a272c0034fc1800a27240034fbf8002271c0014fbd800227140014fbb8002270c0014fb9800227040014fb79346267c4dd4fb5934226744dc4fb3933e268c4db4fb1933a26844da4faf8016266c0044fad801626640044fab8016265c0044fa99322002a7d3c98f00153e964c6800a9f4725d40054fa192e6002a7cfc97100153e76490800a9f37247c0054f99923a002a7cbc85b00153e5642c800a9f27215c0054f9190aa002a7c7c789000d3e363c380069f171e140034f898f06001a7c3c781000d3e163bf80069f071d7c0014f818eba000a7bfc75b00053df63ac80029ef71d5c0014f798eaa000a7bbc75300053dd630d80069ee718640034f718c2e001a7b7c615000d3db630980069ed718440034f698c1e001a7b3c60d000d3d9630580069ec718240034f618bc2000a7afc55f000d3d762ae80069eb7156c0034f598ab2001a7abc557000d3d562aa80069ea7154c0034f518aa2001a7a7c51f00053d3628d80069e9714640034f498a2e001a7a3c515000d3d1628980069e8714440034f418a1e001a79fc50d000d3cf627280029e77138c0014f3989c2000a79bc4df00053cd626e80029e67136c0014f31800e13640024f2f800e135c0024f2d800e13540024f2b800e134c0024f29800e13440024f27800e133c0024f25800613340004f238006132c0004f21800613240004f1f8006131c0004f1d800613140004f1b8006130c0004f19801213040054f17801212fc0054f15801212f40054f13801212ec0054f11896e0022787c4b500113c3625980089e1712640044f09892e0022783c49500113c1624980089e0710dc0044f01886a002277fc43300113bf621880089df710bc0044ef986e2002277bc36f00113bd61b680089de70dac0044ef186d20022777c36700113bb612f80049dd709740024ee984b60012773c25900093b9612b80049dc709540024ee184a6001276fc25100093b7611280009db7088c0004ed98442002276bc21f00113b5610e80089da7053c0024ed1829a0012767c14b00093b360a480049d97051c0024ec9828a0012763c12100013b1608f80009d8702640024ec1812e001275fc09500093af604980049d7702440024eb9811e001275bc06500013ad603180009d67017c0024eb180ba0012757c05b00093ab602c80049d57015c0024ea980aa0012753c05300093a9602880049d47013c0024ea1809a001274fc02500013a760028023000d3a6e0028021000d3a66002801f000d3a5e002801d000d3a56002801b000d3a4e0028019000d3a46000801700053a3e000801500053a36000801300053a2e000801100053a26000800f00053a1e000800d0005) (ReplayFast.packedGroup 6 0x1d2c4d251c5935607cc88d51c3935607cc0f191c1838e07147d84ff58a8e16ca81cc6050cd13fce15189ae9fef18f431f8fb29fc70dec1f983a29fe33ee42734fef8c7218cc7d94ffb93521b4c52886cea06b17f438186f6a06f1e6c3cb8fb29fab269480689df01e53f5e18a831113793f6668482bb1a153f964158a6d104d46f68de8fe51fb23f5c8208b991faa40dc81a8ffb1fde3fc47f18b7916ce2dec5938ff71fe62ca45b4857d15f53fce5808b151fe62ca45938b6916ce2c2458580dd0b2226927f9cb2316222c8459b8b491fe62d7a81ad035166240e47fc8b44a06f40e47fc903716922d847fd8b7a9fcb3f845e151bd97ae2f548de8bc51fca2f1a8ded041172a41248288feb9fc22f02820d0411fd63fa45b091bd206e2d2a7f5cb771fd22d6c5a88b5316ea2da44f98b669fd346f45a38b451fee46fe8198b2ca37b40cc81a8b32a06740cc8de91bf1fd23fac8dd8ff4a37f3ff457f51bda3522c3a8ddd1bb134a2b3c2838acca3772b3489d8acea373321c7e48c88a36f33047e38cc2a36b333c3c78cd0a367364c8758d94a36338248a68e0aa19f433c71e84791c75433e86789b2a05f39947e88e66a35f39b47e98e6ea06f40d459b903723523fc45895035a06a46bc7fe902ea35f46a45884fe1976e3f844d58641177146b64d489470bde1b2a8d5d0ab126546a658490fd1615469e5b38b690bb617547db51a59f863ed28d1c9b3128e1a7449d51a1847e09d4113517393661e648b9519f9d3e02ea8cec4ef0cb5466e2fd866ea33311e4492846aa32f3efc135822b044d465636889a8a327379c1e78de8a32323fc478518f8aca13b4273518d8ac615947d95093a1263eca8c5c9a91ece3d8c36651898f6e26c28c3c6c9135146163348f650cd9460e3a185ff0cd146060418fb4a2ff35646ad91090ff226c27d3c7311f4e42e28bec8ed14be23d28bdc467136545e64d7905d1f6a00fc8544ee186063b84184517790ce21a47d951758cae269a7eecfdd0c5a26aa8b3c9a50b6a459c8b8c5c11f6d3ab64d682891d5a0eac1d18eeb22e145ce4a2885f127945c67688fb4a2df0f141e38fb4a2db02940538fb0a2d70e341c58fb0a2d326c43de8a670f7d459e4d285b51ea616ca8b2c1e303da282c38f51638f7226c28b0c47706f611b28afc903046a0a028aec5d70bb226fa8adc8bf117622e445e8fb70ba245662e989bea2af379c4608de8a2ab1fd43fd8fb6a2a720bc5268830a2a321cc475514f8fea1fc43fd8fb70d0e26fa8a6c4031359452e1e3812b074d45261e3812b0751451e4d689b11f161ee411b9026a28b26ac105914382a6423a8a0c64b02f627ec0ba513f888a1104857513d934a021c05680eea1b30b0486c513b809626ba89cc5dd0bbe26fa89bcecb1f6942ae3d690aaa26b00a44d65133919623144df50cf9c7638f4867894b136144c63388a390cdd44be46188c9137d44b6438886f1f6544ae15089aea2532fc460351278b86171487351258b2a16942c5512381e22692890c9ab0c421c7288fc7c11361447629190aca237078c4d5511987aa26f288bc5c30d221d4288ac6011155444e2c985a30b0d44467108fcd1c45443e50281e2a1673d5c859510d93560814860510b86f611aa884cd590632356a883cde71bd2233c4688fb6a20b03cc4d251038e861d1c80651018582119a87fc62511e143f60468549134943ee6968d40a1f336847e58da2a1df392c87750f7934a082c07650f5943e11a2879c37b08c543c68658e56a1df432c72a50d7a1ae26c2876c8bb117226fa875c361135d43a630f86012131439e4af8959137d439623b846aa1c716dc51c85b8a1c307244d490df8e061bf286ed0dd1156232c4af89bea1bb22b453c88b0a1b7158c29050d988ee1192862c96b2189435e1758a1305d9435633c8670a1a719e433e89bea1a3379c1e48de8a19f38ec23f8e3ca19b1fb44df50cb9c9e3f3c72850c9a10624ca863c963218b181437950c38ada1612860c9ab037e42ba85fc62511ed42f639689a89eb73d6c7b68fb6a17719a452c866aa17316145228582a16f1cb44d450b59eba3eda859cf8f1f6d42c60f289aaa0eb41d44d850af83c226aa856c7ad0d6a15b429050ab8f563eca854c9af214e285c15050a7854a26ba852cfcf0935428e4d5820b03d542860f589aaa13f11944d9509d84d2098c7d8509b87460eac76883c51f6941c61389070a1333ef435385e70bc5425e4a48934a12b1a4434a9072a127180433450919f7a179c31485e2a11f07ac50381e4a11b0c5c1898fb4a117422c4de81af032e19aa845c19b036a19aa844c9b31282256484250878e4e1cbc4df5085936624ec5388936a10721d443b8fb2a1030ddc236507f8916118283ec843108e26fa839c7e320e541ee41c8835137d41e616a82d71f6141de4ad8775119222b283acf8b0f7a41ce3f38fb6a0e309b47d8506f8c0221dc2f1506d8ce62954336506b81ee03e47da506992ae25242345067891a1182832c46120c70b441678fb09f1726c43dc8f8b0f79418616482c71f61417e3c8882ca0bb0aac1588fb4a0b739d47425007a00e328282cd007193d415e8038c9ca0ab401c64d5053a00e32627eccfd9176941467ec8bb2a09f3f645d8504d9fb22eba825cfd917593f5e7eb8ba6a0933f5c5d250479fae2e8a822cfd71741)) (q (ReplayFast.packedGroup 6 0x41048198b2ea0832cac5a153079cb64c1a81fce59260d412672d8e60a0a33964730530ba6162f9a7f5d30b17c946f698591bd17d141368268bcea6174c2c7f59051209240fc8208b96a61741345e95309a09a2f42983ce5d20b543c672690f0a40f38e490353059c6e481a902ce3524094c0e7199204a5bb381c96e53019c0a4b728ddce0323754bfe70091baa05737fc81552fd9bfa40aa97dcdc123674be46d94fdf9b223f7a816cd8f205943e66c690f92366366a87cd0f91b514be697b92f91b0e46cc6cb52f9a1f2369297bcd7125eb3574979cd4725e334cc977cd2325db34348f4ccf7201746d4670503d996240f2822ccaf2089411e6569046a36f32a482751b5a0a646d48db8ca7201632da8dbd1b7198946d68da8cd2a00f31dc803505998ea416282bcc7320ad46e66379054a0a74bac82991b918da47a463e51b9a372322a975cc5725d33104973cc2b25cb305c971cc0525c32fbc81dcbdb20873f845e4504b96da46a27f0d2df1fc2412c8218b8f16d640ea7f0cfe117754b7e5aa902f96562cfa818cabf206146be55e9030a0b7416c8d7902f1cd546be8d78e72a0b7416c96f902f1cd14b7e8d78e70a5bb4b7470f91b11c254b768888e2aa37746ec70e91b11c2146ee8888e28a05740ac70d91b11c1d40ae8888e269fbf3f7c8d98d9e9fbf43e46d6502da05a46cc6ce502da1f236aa7fecffd236636627fed0f91b4d40f681e8ffd201632fa7fed1b7199940f68da8cdaa08b411481e900b197940f68db8ccaa08b46d466c5047a08e41148058cbaa08b46dc6645047a36a335a827d04f208e402c65c5047a36e331a827d1b519a9401e803904f23d23212827d1b91925416682c904f23d2320a827d1b91921415e82b904f23d23202827d1b9191d415682a904f23d231fa827d1b919194136826904f207e2e4c823504d9fc22efa8d4d1a9209a411481e8b90a3533f845de5031a06246a47fe902d1fbe40ac8dd52db90d617a4353925ea29f1fe48a750659366122483252d99366123483251e59ab2356c8bf91e4a5af26ac0ad91c4a5ab3eec2938520a33719dc8cd52d38db21b5c45551d9928e25344a491d9075546867df91a0a5a33ef41bc8129024546764d3867b23394b3e7dd809d010a019a8eac94723a9442e4d98477221543664d982c108ee4364503846aa2b743644d9518f9f72463a8aec8b9117645748ad52cd9f7a058409d8122a5973eec86d50ad9f7642b2870c1bf21c14b2647d890b11e1404e80989a6a58f471c10a52c593660b4c833506f9f7a41ba961c30914320c2a960cec11d720c1a95fc30d13be0c1a95ec587147a163295dc829149620c295cc9ab223627f40f352b793521b4c51f86d09dd73b9477583a6a56b26cc2358a0708c943a643b90e8a5673f0c04d52b188d226ca957c46113654ab623589b2a5571b3c4d452a98d9a26a2953c6d313514a967e48750a547196c4d352a185ce26c294fcfbf0ec14a767e68922a5373f3c4bb4fd19fa212c294cc71913554a5e38b89aaa52b3f0c2b052938f7e26c2948c7bb13614a3e30389a102814a367df8226a51743f44d1854aa5131ef44d852879f821472942cfbd02454a0e17289b0a5030ba44d8527f85d626c293ec2ef136149ee7e58372a4f33f1430e52779f76019a93ac281135949ce7dc8026a4e309fc4d6526f9f8e0982936cfcd087149ae0bf89a6a4d305e44d352679f820182932c175134d498e0bd89a6a4c305f44d3525f9f7a178a92ec29f135d496e14489aca4b30a1c4d65257850626b292ac659134d494e32a89a6a4a33f444c9524f854e26ba926c29d135d492e49b89b2a49324ec4d94fd39fa62652923c9331365491638d89aaa4871b2c4d45241927a26ca91fc939136548f649a89b2a47703ac4d2523981d2269291bc463136548d60f389aaa46707a44d5508fa11e26aa918c5b7134948be7dd8520a45b16ec4d2522b8b662692914c5b91349489e38e89aaa44b16d44d24fed8e2a26aa8dfcfd30971480e7de86a90bfe178a81fd03f24062dc47fc8b6716d22dcc2e389a516a62d5c5a091bf164e3f9c5944fe9964e15ec5945203a4063fa45a98b511fda3fa45a89203244a46fc5a18b2b206246a47fe902d1fbe46ec8158abd13a62afa7f6cb3d16823fb48df5225964e028c5945223840e07b2910c9ab0e2e297438c521f935214d44a485f10d9548760bb89a6a43709d413b8fb0a4331c8c29a8588a42f2fac33f8beca42b0dfc7d852139fa6128425c521181de2692907c6772029483683691850cf63eda905c7ef0fee26fa904c9af053a0a8411c8eb11f6946ee8dd8ad09fd33fa45ad5207a19e390a902d0cf1c81480e7f48b5c9ffb3ff457e51a9a3522c32900c90b11e547fe4d4853323fb26a438286cea3f7106420589bca3f3385448a8e16a3ef34241598d0aa3eb30f43848c3ea3e726a438185eb0da547c66ac87e91ab547be4148f7922c547b634681b31f6e47ae7e38fb4a3d331ec8e38c78a3cf312c61e8a09187d47963f889bea3c7418c21d8302a3c30a144d651df882e26ba8eec9ad0512274414251db846a0b9a8ecc2351361475e4a18941137d47564a4894d136208d41d151d38fca1f844df507fa0fe26ca8e8c231078a0e9a8e7c23508ee0e8a8e6c41502aa0fba8e5c6290c5e3eca8e4c98909e9471e3a089ab0422) (ReplayFast.packedGroup 6 0x259491f4f498b823d242c5546d9476161aa35c5c30b8a26faa34c9b126e6519e29a9162a8cb28f488f5195a32a28ec9d15463934a16fc29d9230a8c310441f752cb8a824b2a9d1c9a90e064e8a8cac9a90e0617b48ca51138b861ca42c653d58b26168c9ea9112a81b3ecc7f785f72819517e4d587330e5a42c40a989a69edb490c7b692aaa7b326a439693d8a8bb0904946545ba8b60d2c4d6545b908226c29e6c02f24e5462e4d4918b27993d367a68f490b05500e03e9402a8b33e2445554578b9617244df54559da63ed29f8cd291a7e35449f8545392c64ed2a28c2b51f69513e245846ca59f01b496753fd935608149fe544d8cee3edaa25cde126724fb4a24cdf11be643446e98ddaa88f1d8c94f5445830e4ec2a21c3ff2885429623d90a4a88711f47e854419a7246a66a68d629ff326a49548a4f255541068208ff9235150fe689943d99ce33f2a1bc9a702a650da80dc72d2035435e4d8806f062e435aa1dcbeb033a2fb2a1ccd590652356aa1bc9a71f6a4dfc01893b0a86b4fdc8ba540da0025032a19c5fb11663dcc33854319b8e376aa17c9a5011648e2a16d051207d504e81c8605282550ae5f5868d17d950a660a8c1ca6bb4d7442954279ea21bf2a12d34d09ed45566ac91551ab53d467ab8f5125113dc62fc86fd1ee219aaa11c1bb037a3ec2a10c2032161507e2f38fb2a83b26ac0f98153216150464d487032821506e5f5868517d9506665193731949505e0fb81f1137948fe91f8a7b2495505630289132072504e7a18670a7e34cac9b8932d1af64cbc81693f0a80f1c04a0353b58e064ed2a08c9a903f207cc8ca85eb134d5026a0489a4a81f0694936540d9f66179492f540b9f724702a04c20b2471501e38389bea80b35446b3540380d249daa00cd671af54ffe4d5820b27fb059485753fb84864a32860c20721814fe677e89bca7ef23ec48089bea7eb151437953f3922640e29f8d3331b764fb46e593ef9bbe37c29f6d33b25fe43c4981905121de40fa9f4d3e913554fae48b8fd2a7d307cc8a253e78e0a3eda9f2c70525294f8e10689bca7c3081c4d253df8c3e188c7d953dd983a30c29edc52d245d4f662f59242a7af3efc8e053d59476162a9e9c529245d4f464d590af13f648d29e7c5f9279b1c0c37d4f699eea3da437d53cba45a290c91253c988120fba9e3c5350e5a16129e2c6250c7647144d353c3935607c40ff9234a1c317e487053c18c0a151c4b586f2a7671c949d953bf92ae11fc4d853bd8b7e14bc2c451218e4244829ddc837107e43b29dcc415135d4ede4d683f7006e49d29dac5fd0df54ece310871ea72b11dc9ca53b1934e49a44fa926aa75f26c4119831324f94eb608c811713794eae31a86311f654ea629d870b0de94e9e7ae8f5f25494e9629885bf0b11437e2fe90dea74717b495453a190c2218c7d9539f936214cc9558f5f25114e7629d870527371bf452b86f8a733067c0d1908ca72f22f445f8fb6a72b11fc91e521586fa48529aad35512114e4e114928ca7230914946538f825649829c6c1c303823ec29c5c9ad005e4dea9c4c22d25194e1e0ca819921194e1609c9284a7070e241c38fb0a70349944fc921ca6ff06540cc8fb4a6fb02cc1ab8338a6f726b411a840124e94de61c1937788ee11b29bac9a7006a06649314f7f935a20f41a589b09f073e0c7bf88aaa6e708dc4d653719ace35a48848d4d1a5e34e29b7c9ab0c421c84922536d856626b29b5cdc31bad3ff66da8d891ff94da66af8d72a6cf34d46a753659a6a35229b1cd0f1a494b8e8da8cf8a5d3338c67c51b799c633fa8dcd1b9236d4bae6218c58a0a7310c62f504fa5c230b282acc1918594bce60c8c32a07740ec6034fe19fc22f8a97bcbcb17c54be67f08bdca5f72f2c5ee52f5a5ea37ac97d8dd4a5eb46cc97d8dd8a36746cc97a92f91b6d46ce8d98dc4a5eb4bd47fe92f71b154bd697892f51ae94bc697892f31ac14bc697792f11a954bbe97692ef1a6d4bb68f492ed1a4d47a680591e91a21402e8da900b19f546d68da9055209e414c65551b5a36a339282ad2e720aa4bac63852e7a5ce4ba462d52e7a5ca4b9c62252e5a5c24b9461752e1a5c24b8c60d52e1a0764b84604503ba08640ec5f950439fc2410c5ef50039f763a3483090029fc3412c7f08bcca6c33a247438fb9008a427401351178e563f2488b535fa1d621328f6c685035647b286dc7a90a523eec355854321b544767dd853922394d763a7854ea6b71d3c27e535990a2200a9abc85109f54d56428876ea6a7246c285535192de20029a7c96f0ed94d364c5884ea697262c3ff534993161df29a3c989120d4d1610d8218a687086c098534186ca093a99fc365017d4cf61b28078a40f10a40dc502f8922093296fc49100ed40ce257811ca083410481951a9a0822d5c8d492df16dd412e820904b205e2d6296ed2dd240d4c069809206a60b4b74982533ba6024c1299ccde51bed4cde6f18df6a66b37946fa53339bc637d2998cdbd1ba14cbe6de8dcea65b35fc7ef532b9aae35b2994cd551ad94c9e6ab8d6aa64b35546b553239a5a350a990cd051a354c7e6838d1aa63b341c68e531ba07a33ba803cc65200d4c666339006a62f30ec62753159872313a989cc3b18a14c466078c24a61f304461351bda37a2ffa986d1bd17f940ce5ab904aa083))) (q (q (ReplayFast.packedGroup 6 0x2da45b38105298e2692a00d4012059566e684959b1a15567e8bb8765253d56766858d09056e26baacdc2b9135d4da69b48ffcab331e7416089b09fef1e2c7fb5597936648dc51092b0ab2b22641ed55938952261c4d5526b934e49ac4ea9260ab231be452986f6a77f4efc4d4558f8c66244c43888f2ab1b55bc7d9878b104d562e34d854527a556262ba8b2920822d4c5a894c701422cf48255587934a081c908556d8ada14a434d956cab0b055c0ac8fb0ab07244c7f788eaab03261c4d5557f94c6461a774cee91f6955f661491f52af730c462355799062291c41354679292519aabbd467136155d64d4872d23e555ce33b85f90ce155c64d487031ff155be3d187a71f6555b63d38545245d55ae163822904c65172aafc16b1d0e09c4016955eaad300b493a51e7989a479c6148c30aacf0b042469160aacb48cc4f390aeaac74e5c459512b935e3fcc50a912aa1c7438c4d25561847e0afc9c4555f9f6245b4939555d8c4613b47f8555b8f32556641d8828aaaf188c8c755558156552aaa9c69d219144666f38de923264462aa8c9a703e649a292bc9ad23c2283c92b51db9efe20ec4d691db1361553e0d681b11379553609685f1134d552e0439276aa3b0f5c7da88cf2a3955261a289bcaa8f3dfc41655459af6377c8169543a9da372aaa0c247257d54fe87e9530aa7b496c8f084f11efe161293fca0f24fd54ee2988fb6aa7348e44f2923aaa6f259449f5535a0124afaa99c52b0eca3ecaa98c309142a0c1a89bd2611d5644daa97c9b124fa276c940552d916a2954457552b81160c22a94c5350b09548e4d383f72a45477e89590a723be402445555278d4a252449f55259f820c8c7da5523806e4872a90c7f51f6d547e4a49242aa3b3f047db551b8eee4a7aa8cceed0755545e87e9122a6df4dbc4d55515a38e1beaa89ceaf1d52498a9b7c73b26dd54464d3812d24c5543e09583c707595436a858ea31dc23ed2a85c9a501ee0204908550987e24f22a83c9b3037e419aa82cbeb17da06ac0d98fb4aa070d7c0458302a2e316fc8b85229935a08d41f992749d9f48747679268a44b26949128a412451540607d80fd137953fe7768fb4a1e726cc23b90f2a9fb15ac2c454fb805e53e60ac921ca19326cc4b190c8a50726c49418a1d254153de7bf90eb065620c2a7acfc51f6d51964d89465252153ce4d5857113024882a25d1f9289553c62b39226a7e347e4a5290051a3234ac68993f0a7db47e49f65301a3f24c02996d4a526593ff680294a51ff94bf68fc92fca36740c480294a5294e50648d98ddca1f3529487c5309a0624c228dcd419237146d68189419294e46d467f5047a832411a822d41920894c6ea0c931a9fd740c47f5504da06241327f0d4a720623f82985d03126154bbea53941920624bbc6a4500ba0625064a53900aa5c7529c818941925c54bb68189419294e4bb2827d031294e413a972d031294e4b928f4d4a7206250648f48d24a5f3529c81892f8a5cf40c4a5392e6a07740c4a53903aa08740c4a539042a09740c4a53904aa08340c4a539040a5c340c4a5392e118654c469869310a61f4c34987533ba3f24cea96ed1f925b94c168fc9304a37747e48dd52ffa3f24bfa998d00526614cbe802932ea05b52948164fdfa94a36047ef54efa00a36e2a76d0051b753aae90e8eab24c153ae0b081631f6153a64d5923313de4282a73c5650c723fc2a72c16902d63ec2a71c8f911fa26faa70c9a51e56140c8b354df8e221c3c7db54dda1d621244d782470605536e3828ffaa9b326941af9211201a021c0228fb0a9af52dc93d89bca9ab1cfc31b871ea9a71e7c3d08fb29dcf53447738fb4a8cf20eca3354d1863a0c944de54cf935a0ac40199258a99b09ac1378fb0a99726ac0ab91c4a993258c30286faa98f2da42e38b66a88326c46989109288153164d581652987081491954c1934e13b43969252a97f26ac10380a1246952f6a5390312086485c89454bb907615bc41454b99efe0d0441754b7855a0abc4de54b589fe13ac7f854b3806e10040c054b199ea26bc68b8d19295f47dc67e8cdd19cd52b680294a51b7e33d44d78ce919fa34646958d3d1aa2359c6bd902d1b76372c8de8dc71b7243e46bb8d631a9a34e469494ab9a2634548fb8cdd25d146f68fc8de128924ce498292ff294743c498190ef2945528637a8a630de5453e34f89a89f3b3e748a754a9a1d64932986d031261a52a45ec91af294246f2a54cfeb237946bea1d8bc4a00b36bc4398db0a0632e2c5c69031200a26a2818c12d134d529ea53903109e246baa53c9a7135a46bc01c9030a94b3614a2d8d82a947398c98354a1a09a4c2aa4fc5770a8248baa4ec9ab0142082ca0e549b81420564a3a54999366258c4369084a92f056ca4ac40f07dd524e90b8bc6a92317e43428670a4570564915548f8ff646229c7c195271d4fa64d580a127d1523686b93af1f69522e4b1886d127d52267d98fef2909521e8758849061952162bc85051fe1520e11e8313257d52063b9929ea8ff269487589ab28fa082c93990f7019a42c2a2cd459116551f602389aea8f7091c1aa830ca8f315dc2bc8fb2a7eb505430293f51fdd4fae4bd93eaa8ef3ecc8968603212151d6022922aa8e725f4432893ea45700ac9394f359e6a3ccc9155471a4623d04915546f9366) (ReplayFast.packedGroup 6 0xddc1d556b392c658a2b58c9b11292458ab57ca65248153d6a7a8fb4ad5b269405080ff24215aae95592430b063d047ad4ecb9d963b2493056a99ba640f46ef944b2672371c9f68dbf22ae37c2af3c9a90a6a579ab53c0b1008649cab52c5f724be3dac33a4fd188ea3f42a62c9ab094a5312b51d28520c6427ab50c7430c0a14eca50569f934a022cac3569d85861e744d8569ba1d6521cb4b8ee8ad3304fc1e15697861a3af41815695867a0af419c56939a0652c284bc9b30f32425aa04c9a500925022b48c5670e461c7ab47c8692ba550a662591e723ea50a2b46c9a500923f52a8ad0b1221e54529fed43922aa3f048b754dfa9be26a2a62c9ab298a279c9fe5121915629cc456536f8d2e26ac39d936f149a4482b45c3b31ba54bf69858dd325e6311c62e905719ce33f46898d291a7235346b18fed207a377c99c905525d646e4974936326ca4da46e48ddb25f95a263a186050dfd4bf66f992ff25ba43c4a1690ef240a4bf4a28cded1bde455c6df936aacb7379c6f488d12cb53f666848d0b1fb25142b43d54d07455a168ef8584ad07477c989554daa9a26a2a9dd53b13615a0633c867d20f959fe05089a4acfb3f8c1f98ed19da20eaaa9dd53b20e959ee282961eac4b26c43f19624a20b01fc8825679a0d259dc49f4ff3935e493c4eb8ff2acef1a9c3558fb2aa930d34aa456758bfe497ab39c60324bd4f869f093d0ace31a74a45566f9366589c923566da77e11dc924566bac3a28dc9d2566981160d5c181566782b24d82b32c9b32b2e26a49df84772aed598e2e885d7220d4c2e63591df18d14cc6998930b2cc22f82985d30b17f159865f58bed14062f62b2fcfb9225959766908d1f05861e744d8565b9bce54746f4564d8e761d0cb2689aaacb326b401c8f3923c2101c1fb88ecacaf4efc21f9248acab151ca385153a2a6594e535882caca343f480487dd06be0c0ab27c19b032e26f2917c52b245d593605989a4ac9723d452d88eaac9326a44a4869d1ff1579e4d489490e5a1a9caf35647a38256ec942564597ea485cb2056439a7a37c46a88ddf1ace578caa15641978e4bdc4d38bf517ee50ec5ec92faa21f26ac88790b0ac7f26c441e9288aab340dcaac563d85825664aac89b0ac77259c7e9563992c61a744a39472a18343044d551ffa3fe58de7b68fb6ac6b25b424488aaac670b047eb830aaaa7258c34e93b527ce1bea791cfbf1e464704aa989b2ac633fbc334562f9ac635948f88d4526c943363f590ccac5b244ca2686250ce944ee283913b134958ae7ed858cac53181448988aaac2b58547f8562785861e644d856258ece5192b0ccf1f2c31588e7ae8582ac430cfc4de561f8e8640e2b0ec5310b7e162ab0dc1a1034a4232b0cd1cb231d585e68991f7135d585601c89aca62726ac88d89eb24654c5e98b9313187a30fc61a8a091851584eadd84772569411e3c688ec9eb3161c7ac8584a97f06fca5f54ed934a2d447f49040a2cb459494b4fdf9fbe53b2997cfdf265d415e82b90469fd73fac5fc5331a6162feaa76d4ed266140f6a768dcca1f343e46af8d78a08b4114a0c903d19e158468228ceca9df411467550f9a1f253ba816cd7d2059575e05b95d6ac1f44244d891550d161a1c8f2560d9fce15ac4d2560b883a26baaedcfe70af626928efc7331351569e8e395a6a15342a48ef5177a2ee576aaecce8f2bb1568e53595a2ab3f3c8cacf56099e3e3c6c3c69582aac3486c7d892152ac13e767b98f9ca73f4e7c4d455b586aa43ac1af95ff1349573679195ccab831e54ae054f193561cfca78538fa71e269aa70cf2929c151d604f9474a32b46544d4545f8e46517a9e2c6372789439643689b310e64392801ce8720053c9679295b4aad70e1cab555578a0a555aa8ec3d92a39581e1be82bf045a4682ab2d565135548ae053922aac0b1a6c2928539245d510e1a39442ac073f6c4ce8070a04f4dcc81356019fb6267403952f7a6124bdaaffc83b0ad220b2afec9a500fe4842afdd0ed22ba1ca42c455f9a38e081ca5055f78f1a1e2c7d955f592c24902af9c9a5224627ac91d55f187fe0fe44de546f838e51bc4d455ef9dfe26f2af6c1f5137957ae4d984a5246d57a68b5928cabcf179c92155e58ae21cec35893b2a35b26a429a872d2359454e41791530aea42c2af1cd7b20595786439886d246d577e0b195dd808e49ca82fc0b320bd576e7d98fef0bfe1a64ae9505f9fce417aaecd38328b951be4d9879512921a74a3755d781723ec2aeac4f124e9574e2f4925ea9cf1414a7355d1917a1dd445755cfa8b23edaae6cf1f0f261ddcacf55cba96e496aae4c9b3094e45ea91fd23f1365571e4a99250ab8b1dd4a0a8fb6ab87471ca0a5253874a0eacaa6914d24a5513e0df944eab832524a9bc69d2a6d56feac984a72af156f6ada8fb2ab770e041c18fb0ab734ddc9bc83811f6155fe4d4957f248556de1ad8338ab6b3c8478e869928ed417e41d905eab6702ac0578fb0ab3745dc8be532da65a4cbaad1c9ab0e761e3431b95a2ab3b5674acd89bcab63410c81d912928762f62ad7c83b105944164d2921113ae4412ad6cd631fdb53bc6bb90f8ab47568c7f655ab820a171c4d250f7934a012487b55a98b1228dc2c5544d8cf65132ad3c5af04164fcaad2c9ad0f1e496ca5b89aeab471abc3568fb2ab43)) (q (ReplayFast.packedGroup 6 0x11cc78793c70b0a477c91992611dae535c4d756ffa7a2446c7888ed523be5bfcbb88584a5e335bc97887911076453c4d6960d105e21244d289af2daa0284a4a85850b123d14b8292752eba58fc7c5953b0f8a3d9a978d1c527a2446c59e91c71e223b548ef81f520964c24998976d18424c5cb5b931b2eea26945a993ff21822f646148be123ea55fc34c869b186a5914625976b18c23074b5c957d29de317482b8ce71a065a4c98e976926464bc42b78fb32eee478492d816d02e65d74b1f8beb178e34bcabb87e71a7a224c9938dbf074e4fe4996968b1dee2d9c80591e9236a3454bb78d391aa64d9c6b38d632bc63fb4aa18dc71bbe51246ed9339260a43c4a1690ef260646ec6f69413220d4bc63c8883b135a5b4c2c28f452e0a193c93a92632eba52447c5953a9e0f1e441f283df07c626a41f383e91e0e1a6434d95f729763ecc4d79495225a25ac9785777935e0f8c1ef82ad2b9a4fe2bbac569109220ba978c7772c5156963c888492bfd3c1e3c883e507be0f8cbb289a90a6a453c4d689ab07ce0fa4ba1971d2aee3c1c3c8883b0a6a26b44d989ab2c1a02cc1988335134a49d491b92af109200e423784731e1e20cc9e385852b4a477c97892329e0f4f4488d8f111daa477c0fa957f11260e9c7838efd2c42496ca5b89aeaee75d0c4d689b30ad242e4b7f9771ae0a3bfc93a832d2c4211bc91b52f19dae4982b7ad71f2de95aa6b9496a8a5fb5ca4b2e92fcab635c7c7f495b09ffb59747f4971f26163ff4a0c94a720624bc46b95007acba5ca4803544bae52512a8ded72923794fc6b2e972927e152b6b94965d295952f6b8f8fe929794fb6b9493eca0575974b8f8fe9261647e48189005294a5064a5392f5205546ceb2e971f1fd24c2c8d95363acba4d8a8dad71f1fd24c2c8da5323acba4c8a87dd65d21f53f867f48fe0a5df59747f4971f26164bba805cfe92e3e402a971cfe92e3e4b8a976cfe92e3e4c2c976504f9fd25c7c82752e59fd25c7c97252f99fd24be2973cfe92e3e4b9a81dcfe92e3e40ea821cfe9208541067f49040a2535c7c89452e1ae3e3fa49705311ae3e4c42986d71f261a303c61350f1ae5243c2877d72921dd5dbeb2e8d28aedb5c7c606576bae3e302abb4d65d1a555d5e4d6975724b55bfe4d697432dfe4782bb3d12d0c0622aabb2c9a90d2e1c8c4c185710c6e1cec38f5763a77e4ad2bb0cffb1edd5d7e4d9846f09024ab2baec2d921e55d6e01d9272ae473e2cb9157598a0a58c2babd45b2dfd5d562fd88bf1d41572eb1095caa7cf1c0c9f35753805e4d82ba8d45b24e95d3e09492849ec725acb144f6fa5564adc9df9686ad4f00bcb534f679ece461c7b78f631d415d3641d8f8aae9755349215749826a4a12ba3c5fb1ece22c47b79186ae8b260c2b8871e9ecf3d9c7ba88b0a7f30e9c9fc8f0787463c1c1d35743935a0d049db5741936611bc9568f05075547a6b8f965d1fd233d48f454a3ae524c14a51573f9f9226f2b9ec2c12cdd5cee8299056ae73269c01b9737934e04a4b9ac40124395cce47f96d8a40f481c0db573186ba46fab97c39707855cb609b812525095cae4d6840124e15ca6722896d1c8d4c3eb8f8c0d261d586e61b91e6a7334e64b0d8fd6ae4f5b8cb92c48912da58a27adcf451eb5507e276941eae47490c7ad92aaa70b04a49c2572193621e4441d9288ae3f30048a78c02ae3b26cc23b82c5246d5c6e4d982cd091a5b8a9b6cd0926da342ab71c9b32dc64abab8cc10b24755c5e7578fb4ad8b37b46a68ddb1ac65b12b8ac23f1f615c4e01a82b124ad5c46331866528b15c3eaa18ddeae1b26cc1bd970b936612348ad511fa0f6447ab84c6391fde40dca405569869255a2b7dc3492df53f8e11a8fe2ae0f4bac8dc5701846a5c02b82c4f10072269aa21c1f528855c0e4d582072b664f42b80c47707555bfe01c8584adfb08d492d56fb80660a2ab7cc30b13c60c32b7bc23507415bd67f49217134e5414ad095b0ade726ac10380b327a15bc6103815b03e6028425281ecaddf212c9f5556f9f6655bc94f56edabee23aa7f3cfe9134a2d44a639042a097412c7f4cb2716523fa47f389a4a203123488056eb891a0b04b0956e9a06e4aeab73d4ef1a015b960448302adc728a48bd56e18d421a8c7d95189936246245369290a097412c82094c716a55b7e4d984a5229e566487989b113521a6481b56dd9356453caf556dbabae0d54b4a56d991e629ac478553393625194a999168adaf244c42e88f0adab477c3899312a59b4e0c9664ea1916229a445953c18e864f02a33d373046a519a758cea91d624782753cea71d424782b69c58b0b1256a401c91df2439588619d9620a9f3269c01594f8a9eb0c8c3fa94f4a15b43f485656d19f6a08cc84d56cf848e123ca8152c3862e020496156cd93561c8c91056cbaa9a55fab64d057188e3172b63c9a703aa127424f954f24d15b167f68dc6ad870c0c50e8304ad5f5abc92356bb90765aeab60c605116d519ea3389b0ac6f47f4b1b56bf82520e8ab5ed2a11d8249f2b5dc5350f85590e342866aa0b304f49685057a616415a803d30b262e30dc8038c4b26363184990905921f653bc9928d01265a345c9998d2b2c864fb28dcd30b23715ae69859058a6334c2c98c56b7a616401a805d30b20154b8e98592e2a3d34c2c8f456b588ee) (q (ReplayFast.packedGroup 6 0x5ddc978976d2b3a490c7b68c21262e5adc98d975d07c60f94bb28f5b135214d41f483df07ce4094978883b07d20f9488d91df27a23b5478889b307c6565c23989ad13560f7c1f38913059a5dcc95789a512da1224abf937d067618149fc885d2ef15d766b7883b2bde00e40b681730b0a42e42c18beb178e59042b789a516a65dac9ff90c1183a2f64614961b2afa4bec8fa8c6118ba44a4b5c905720aa53bc67392eb263e5a4c8dc9769236e4c8c689976f1a7e5d747b389aeaebb496cbae8d2f1a72354c9958ef312261e4483a8f411e9618143354ef39a8a35349b895e31fbe3bcc9fc85e9112640dcb324ef39dee3bcc5b38d5923d2358c9b28fed26d240f46e48de128924ce498290f1285a43bc98191bb28a2103c8688cf3236637b2a28cdd31bb651427add60d1e0e26b44d9976513560f8c1ef83e907ca244c41d8f5b1f2e07bc9899233134a471c1008ed703fe565c4d493bf08ee14d4a59954d0252490c954872d0e0649a401b8039005e162c8319171255e3e2c4b686050f361e5c37993d52c613d6e4d98f111e1e559491996e3256226a48ef879d277e11dc29a85890b0a5d847c58f5b24853e5e7cb976513565624b0683e307be0f9c1f297572a9a26a429a8f7b19be5d9462a930926624c3cbb68c1318424c5cb5b931b135214d4094954d1ade20ec78389ad1c5e26cc1f183df07ce0fa41f29313134a2d44a6395a51a8a565c9df846f08ee11cc1cf83972552490c697959d1b7e379c3968bc72c825dac60e961b18c25ae4a77931f21f65d0c8f091dd007200bc59e858b25b24194ad885c1185255f46e991f50e06415462e92eb22aa415c8dc932519ce4cb4b4991b726665da46898d3d2ede354469c93711e095d5e41d960d135a5d944d583e307be0f9c1f297772eae477c0fa81f3135214d42c297052bdd5d5e1f283df07c65ddc7cb883b2c1a3c1c4d689b32eca0f9c1f48913262648cc4d291c72b4a565c4d493bf08ee11cc29a94b31e02061c4de8fcb2e86478492d91dd006a00e401797571dde3bccb6991130e62481c9638217267e467c7468eb71d6a4194957830b12da4024302918b2dde5b7c4564f059a9a578c6b195431fda377c6e38df11bb64c146f690f1237650b477ad30321dd5b7e8979170ae873d9c4d755a5ab4a29acba14f97935a26cc1f183df07ce0f9419a8331246e496c23784731ece26ba783d76507c60f7c1f383e907ca453c78389a90a6a409441d8f07135214d4094954d229e26b4bb289ab07c60f7c1f383e907ca244cb068f9703de4c4c91989a504023b5c34c869b2bee5b7cafb89ad2bae0cc47df927500725222b6fd597277e55fc3969269006e00e42c594e72ab25b7c473882f0b32587a7cbcf07135214d4aa6914f13665d944d583e307be0f9c1f28f9723be05bc0fa927523c23bd477f8f05137a3c3c834957e9f2f337cbb28c551e0e304c98889ab2b124c24998976d18424c5cb5b931b2c1a20ec4d485350252453c4d68e2f13660f8c1ef83e707d20f949899233134a2d4478894c71f2e5d941f4914f07ca4c4c4d2883b1e0e04a44d587912eea0f8c1f383e5066a575c95782ff25195dd6ad28a6b2ee93e5e6a29597073e11bc23b8473072e36fc697959d1bce3e5c6b7900b23c2477401a8039005e5d5c0b88b3d0b16587496c90650d6e2f1cb2085c11852374c61f95b12ed630d460f9055189655f4975905318c246e482b96b92c22339c98f9693236e43ecbb48d131a7a5dbc6a88d3926564dc46a6932d2bc64cccaa18ddf1be24c14878942d21de4c0c8dd8ded1bb646146e35025aa9a26ac9e8911b1e223b547bdd1df02de07d478295efa4ea478477a95eeae8720ec3c897749e0b26a44d9846f25623c14abf8955075546167f68d631ab2356ca1c94f49f2f0f8c19a95d7234226ba783c9b307ca453c1f18f072b2e11cc23b83df2eca26a49788535135a26ac1f383e9122620ec7cb883b13660f948a783e32b2e11cc1ef97772eca26a429a89ad13560f9cb06918523be07bc0f985852e0a47847b389aea30b583441d89b307ca453c1f1959708ee0f7cbbb976513524bc429a89ad07ce0fa44899313246626948e3918513660f948a783e32b2e11cc1ef9777135a0f9c1f497430662496c93a8039278e498476b8f67135d4616a598ed7030e402c8f091dd00725b4c34c869b2bee539c81b95591f1620bc47391849f2f47149e8911b1e223b548ef8f97229e0fa41f2911b27a23b544d983e32b2e11cc1ef9777135a3d9c4d74f97a3c2496c01c802f2eae05cc2c1856d0ade1a64abf96df1f6658fc7c591631eee3d747cb8f7b11265c941d393f92dc63bcc83192850c0e0ec445597471f3e40943fe93590be95de644588b2a30b45c42cc9184a40f2694b0692c525b23e2c7469285026a45c48cf8685240e02f2a59d4b324c2060427893c6a01726cc1f2914f07c6565c2398f67135d3c1e1ef83e313524bc47835777936611bc1d68f0525613d9e20994b6aee326cc237848325615bfe237847313794bc69df895507453c1e3c8883b23e2304c98883e507be0f8cbb289a90a6a453c66f89ad1c5e26cc62a89ab07ce0fa44898f0714d6239c46e92f1107614d44d689b32e865c7441297210fd25bfc41d89ad0a6a5b4c4d989ab01660cc41998335134a496c93a9237255e171c77f803908de) (ReplayFast.packedGroup 6 0x48f2aeacf8b1f6d5d6ebad95d4a8ef17f44595221935625fc910553d8bfe497a906d20f1f6e140c906574b87560e9c9df974aad9b233c4565067859a419ab70c9ab2dc25b3285bc9a70cee17ac95153b3aeca269c9d9872d13514ece9d9914f13665d944d383e3216e26a4a9e879d0f361e5ca3b8fb9238246844d7553daeca269c4d993b3229e42dc4d485352ee60f7c1f197611076244c312953d081e26baa9ec6052a7a235446e917527ce51644b686df21b248bc7c593bf0d860eaca6088cf28ee1dcc458553d92265d948a789a907be0f8c29a97612a7a18144d38f250c4a238446b95f722ea4f6cbbf93e6aa7b26bc41d883321d65d944d3914f216e26a429a83df07c620a416681c507ce0fa41f291a12382575c19c89ad06824f1ca9e84f1052a49cabc1c9830e761c7a85bc9ab130618ac94b53b3aeca269c9d9872d13514ece41d89b32eca269c1f183df07d20f949d989ab216e26a429a97732f061e743cd8797255e48dcba08f0f12da4efc239957f1e4a1814aa6941f206e0e9c9e3858f2912557477e9565275a26944d7913b13d657e41af9516af0726a4bb289a70a6a0f941f19597277e55fc2f5883b136611dc9448f8b2f06189485b93b32f0a0f7c1f383e9122618148ff86052b2e4efc4d982cd255e25b4b1e9415238e593485751ff905223548ba91ff1f6e58f47ae86e32f0d58f629a92891f163edc9f38f511eba1bd4a5995a3a38e5592bb9d77313515e0e20a89aea16f5d944d383e307be0f9c1f483e51226238447488d70f1a26bca4a91750c0a42dcbb283e507c6269cacb93bf2f0542de4d485351e4a404cafb90370d3658147b7922f1f6e5dfe36f9458a7675d944d389830e764ecc34b89a8af0b26ccbb289a72f0a06fc4d489ab0e5a260c315977eaf0b5d944d397850e5a26a2bc2d7852eca269c85b83e507c64b14ad18625135620ec4d989132b2e541cb8d970b277e58f44d488d50a6a45d480992892afe3e2c7db91ff1eba1b9437397878b1e19143385785882a26babb9c9552f01568ebb289a713061cec9d98697135142debb289a7216e5d944d3878b2b460f941f188d711d24b1441d89b322ea565ca8393bf143e26a429a8f251f165dccafb5783935214d4bc0c5ef2afd45d64d3867b09de45d2bbfd14f037e4a5a9aed35d26bd5df68bb89a8aef75d648bb5359935214d4a5985851e8a47fa8c2cf872d75414e4d680392bdd4be65ec92f8ac3b3d142c4543f99ea26bc4d68cdf23ee50fa805c56f22ed5a3e31985ff2d1d5dd64d9848927225b7e8e092ae9d6f20ec2c252f9a5f23ada8c5d4391f6a3ad66ac83231ab53ade89494932b6152ae67a89af19d233f4a5555259ab2356ca1c952522a94b2e29592caa33f477c919553bac4a54eaa47c531291d4cfe1948fb4a40f1d948b151138d0a1a347db54b3a96626b2777d17129c2140c521922c9e0b57dc4248832ae873dec2c58f3f1e8e19b27bdcf411e9619b2babd6d31f1645c2a48d4912ae64982a59d2bd2e0a5d46ba885889f2f45c4b6951b38e621ca44df523f8d3a258c91f575b867a3e2abb2c9a92eca25244be87992ce13c1e78389aa9de73bcc4d55135a26a5d6a779c1ef03fe48cabbcd2e326c54a76345929caee71a6c8ff57099ab20c7c6ad4f719e82160aa16c8c7119a26fabb3d7671f65597eaa69260a1bf150486f4e9f8ada562ab22c7d32e413c1e0f7820124653db634d92ca9eb74efc83483af07555d964d9976513560f7c1f383e91eb607147b68f0720c651444d7515392aa2224abb575d8eca55da783cf6d13665d944d58f5b07c60f7c1f383e91e0e26ba8e6c8cf1f6d3c1ea2891a123815dde4d581ef040242c27fed54d074d3bc64d69621137a496c7788338a84326ac0f79420a8a326b40179273052a47827b6cf6d135d51269778d651fda371ca2494a3237651449b4d3691ffa40968848d2e9d632d9cad08eb11f693db67b6902502560f9cbbb976513563d6c4d98f0707c60f7c1f291cd2eba0b3c7ad9765135607647b6883b07ca074c1f4960d13663c1c1f39777204a04ac1f183df239a5d743ce915319be31546099311135206fc8fa8c29262a5adc98d8b3d20964c24998976d184230d46258c612d7253bc4d691f7263e2f645f096452ed63074abe8c5d20ae339cb499769264652546e98d6f0a6a07147178913238256cc74f89a516a249d48f094c72b4a527c16c905d1a8a33d4b2f8d2f28724c9467e8d3d1a263544bb78d671a72578c6a68fdf1ac63fb481e8ddf267250b43a186050b2a16647b8961f2c6245c447486330ec65c22a16d5a9178e56c482a92eb23724ba49b1936526d23724a28944923764c1498190f121de50b2baec3e3234206fc1f483e507c60f9c1ef94950c0a20ecb0689a90a6a07144d68913238256cc74f89a523c256943a18293051e41749ce969712da4ed4a5085412cbe51648b88fb70b163cfc7a3866a9edb5d944d58f5b136607141f180b92bae41e48d089aea04b26ccbb289ab1eb626b41f397771e0e4092bbbc0c5276d409641d83df07c626a497881d32c1a14d41f49025038a0f8c01791c120c646844d75025a43a1cb49e3864f24853d6e7838cdf135a38bc4d9976518aa26ac1f183df07ce0fa41f28f5b238a4f4488d8b3d238e3c4476a89a91826477c0fa904b0a6a4c4498490252662))))) (q (q (q (ReplayFast.packedGroup 6 0x4ba48dc92eb20aa56c45a880b326264df476a91df03ea588485c8efb20a55fbe319883b0a6a4aec7b695f6ab1359048259589278a2cf2bf6ccfd2f815fae08189bcaf5f0d5cbd757e99ab2356cbf3c31f064e26f2b9ac9a7006e5cd2bf2c19317b15f8e7e28fb4afc3080c85057df934e1004a7d57dd98c25ae294cc6970e464a62774c32929e94ffe4d6803727fd3ace7598ee8afb72fd4bb557bdaf7a49d2becc8ef14ea23aabebc1ab22815f5605397b8afa72cf45e389a7225256c4a0d91a6afa3055c82c57c3a13a5f0abe7c9ab257620a44d295db040e423abe6c2d12f5d5f2e040832906095f26afb94baaf8f02e4bdc57c5a3da2fb2b72c2d12dc95ed629697b4af87418caec8fb0af83344cbb75551806e5542bdfc21320315ef61469270a5ab14e496a5011a0224e5abd6cc472f595eee97d9128af7326b41349450af6f47841478293135a06ac0d7905d2bde3c3cb4b563d87460e84224963caab315b4aac57b58d36527abd9c69b201d5ec66ac8d5b23160c9c18f954ea95b0aac93754ab9b7e52c4bb48d3d1a8a3544995932d1ba652aca56976f1ab2356ca1c91ff0ff6596abd7c08706055eb667e8c5d20ae339abd5d5e71bd15ea63819278af4f44a460f5341a682407abd2c88f111a458abd1d12920a95e868469180af3f0d544d7579d9ab2356ca1c94f4a40b4814877579ba3723fb4974936320495e666748cfca9eb1feca7a50939fde424abcbd0552e0d5e567f68ce71ac633f4bc9cd4d2f23344cbb78d38af1f439c49f4f51934a16fc7a8922ca803500497e578d8a0619aabc5d41328653b5e78889131dad5e262d08588af0f26bc11c82ab214d3b7624695b301160b3cba68edd06055756aea8fb4a68b2fac5f695051f86444a963cd45186a50a463096b929de30c4623931f1a02317468b90572ed2339c9918cfd27e13b5e7808ed708464b1c9a2842cac7b3b4c9d654fba9f6269a8ffcd451a7e528a8c0c30d061208e48c0578598ba415aa8bd129183e30c29d6c30d2d2e53fa939d13b2c3e2692bbfc23f060553064d6803505624782a69cb3d134a2d44a63904ea94735449959371265a578c99995431bbe37c497f94a2abab08e48535395a29a5b6284bc9b32cee425a8b2c10f1379496692c89acae9b08fc94655cb935a0994ae55377ad2e4172910c85d14ae259cbad55cf935a0994a28802f066249d292cd25b13aa4962badc8fd29c643b44ae88b2a5cf2f1c4d38d632c5e50e475a93632a0a4ba497391b89e8726942b482cd0c0a587c3a186711e865d6c4089463286625b44b196e2a86750ccae7575badb23e6c4d287430ad20b344758fff102625e44bd94632eb63dcc7db8f892e4d5d6e30289a5116622c44b6895d20120c0ca3590fd21c54fbe999954327de4fb29f5c96727d553561c195bb299a5a9aaf3c3d707b23ed2812cd3b1a9a58bc8128d62acbf180cae952aba5564aa48ef965ea34307049c2555b8bfa2344456521f8bd64ada763c44520c63b1c1d15671929259c28d6c02d26c1588e166834101520ce2a9cc08b2a714ee69df92f1246e04a483c51e992a6253c4df52e3a5c647a49b192d3a3ee3372a93c86d12fe2584a9354278e0a509ab55d2e926c53e164598f8d116225b47c390d925253e367c68f85116151fe34c8f6f8d363eca9ffc9ad068249d2bb2c76711294ece9d985712ec94e7e61e8709187d5d96bb2840f135d3b568578ed522355d964d493b32eca269c9cf8f250ade40da85ecf1d2ecd4e7ebb289a70c4a26ac4d48535276658349cf89b3217a0f8c1ef97730c0a3c9441d85690ada15bcafb912d1f663efc9ff914f23823dbca3f83e507ce26cc4d489a707c63c942b6856f1f6644b42b489a52bee181431290bd1226209416688f726fa26b419e83412d564efc36192b5233a58d43b993e6ad571894489957f1f16458c323864d1eee5aac96993b920d951fea3f86c3233a511c9f3547f93521c1430289a70c4a0f941f490bd07c60f7c1f389132afe55341d184771f16458c9f38f7709de45d496988d52c5a5054abc947f2d554ffe9d9856d13525d944d383e507d20f9c1f1939f13563c942b78fb30ad2269441d85352c1a26cc85e83df122642bc88d95972cca4ffc8e38f1104064efc237847708e61d8c90794150ce257bcabf92891f6e191406b9622ad9b1dd4b66539f93521e649cf53db9e96160a9cfc94912fa59c29ecc9a90e5a4f649cf8fb6a76720ec9d95435934e434ca1a53b3aeca269c9d9872d13514ece9d99765134e0f8c1ef89a90a6a25249ed91ad243e0e8caad9765134e4ecc9ed91ad07c60f7c90f83a313520f9c1f483e5234226bcaf39765134e4ecc9ed91ad07c60f7c90f83a31352252443694d5088e25f491e54d5a7660fa41f283e707be10549ed89a9129214d4bb289a70c4a244ca6a897f2eb5535631294d52eb546864d2879923424884059879906ae26a44a4853527b2189422382cd087e4ddc19c974d273e25f47db916509de03649e351a190da4682aadc79912fa556c4d393d90c4a238447288d7272a45d49cf95d4abcf5d944d393b32bce1e84a6994c12aad4f6e4d4869d27655d6e4d589ad2eb602a41a0911b01ae49d2badd66b2eb64af49068fb71472466aa60d3b32eca269caf395f6a57b13bc2e092bcaeb75d6c2c254478ee6511a8d0c94912fa) (ReplayFast.packedGroup 6 0x4c6cb0d8c612d7253bc4d689af23ee4c7c67a8d011a2e5da49918e2f1366269c6fc95b125e6311c62e9057287e5dbc69f8d5126564dc4af18fdf2d523fb4812936325d246e4975905518521234b7182c12aee1d947f75341a5e636fc6238c5d20ae339c67e93f11bce37a47cb88cf11a2565c8b883972da54bb64d68037238a0314bde561dac3a1612bf7c9a70c7626cc4d589ad1352244cbf792ed059a129cacb92af277e3c3c240896d0a6a1004b8e847326825fbc4d589b325da129cacb8473134e26b420089a90c765fc429a82cd255e1204787930301664c4c76a91df1e7a3df2981c9a90c764bb44d589b3094e14d47b68c132fde0b34a83971d255e25b4acb89ad1bf24c0c42e863b12260e7c7b091df29d23b5c93553039b7e15a44d389ad080226ac4d984a72fe214d49df8dd31df6379c6f4839711a220ecbab5341934a0d5c05993131daa4f448ef883b2cca082cabf92892a9a224c30283a727f257e477e831f21fa3bc4ae58421061609ac21590091dc64d0279ec265135d3b5e0c38ed6a5db4bb44d289a7135a100431d89b3135620ec79e88292bb615b4981803703e65cdc7f78fbf135e26b401b97b92f7a418c7d880d52aa94c0e48997ef25da26a429a883b1e7a20a4a5d856d225a23d4981863b23ea304c6fc8b3d2f9d54d64d68037080226ccbdc97bd20c60d14b7f89bd0902427aac3c12b27f13e16468951ca27f5f2c7da57cf9b7e20ec41495db16a626944d389ad080235bc71789b318aa26ac4d7979b091a5f3c1039019052a0a6c14c91e12a0605bc89f83a2af37337c5e3904d26624c3cbb68c21262e5adc98d90412c825dac60e961b18c25ae4a7789ad135e47dc98f8cf51a02345cbb493231ba635144d38c292afa317482b943f2ede34fc8ff8d511bce37a4995937111a2233c99695e3234e5e6a981c9ab11065e9486c896d2b9318144594f3da5da35bcbf7863b122637e43c788df1e7a1e2cae4878b0f1e35144898df921de5df2ae4cfef1b7e26bcada89a90a6a2d4c4d289a7135a100471789b318aa26ac8fa8dd318261a6c2b6922f21fa57244d5848d0dde081c37886e111565d84b2891df059e4c4c85095b308825afaae4d5c919be2f1c8269331261e5db461093172d6e4c6c82096412ed63074b0d8c612d7253bc4d689af23ee4c7c67a8d011a2e5da499189a708023514614957d18ba415ca1f976f1a7e47fc6a88de71bd24cac9b883d707b24cb4af18eb12f37550cad891bd20aa371c975979aa1df455c4d4895519be2f1c8269331261e5db46098c21262e3154b5b931b16a64104b20976b183a586c63096b929de26b44d791f7263e33d46808d172ed24c8cada883b0a6a269c2008e2f135647d46e9869b0ada48bc8ca90fd21de5c2c37786f122a622ca877cc292afa317482b943f2ede34fc6a8932b26e2578c7ef9333267643c4824930721de4c0c97f8df11bbe40f47f6902526c64ba48dc92eb20aa57245e389a72b6218148d388bd1f09572659e803723ba49d414a80d12be54bb64d497b510764aec3c58feeafdf269c31d89b3135626b448988732fde269497682cd094e02cc9898ed5215e07d47888605080228a4ae496e311ea12044b688b3110626bc13295cb2bde3bf40b783a0a5db5fbc4d28873134e18ec4d989ab135a244c976848d0116081c41d840114520e041c195c92e0656cc47a94bb2af220a4786845521d615b41818ee10612561c91c8ea32a6a402414d901f1d8640bc7da84270256109477e83a0a5db337c5e3904d26624c3cbb68c1318424c5c62a96b726365fbc5a990412c825dac60e961b18c25ae4a7789a92afa317482b8ce71a064c74b499769264635bc4d28873134e18ec71789b3135626b46e989131bf220ecae488f5297620a42b695351b7e4bb4bfa83911bce47fca1f976ea5db269c4d9863b2fde269462a89a918262d4c82096412ed63074abe8c5d20ae26acae4891310e623d4a5d883b105215b4a9a8dbf2af243ac6148d6f23ea37e459e89b3070626ac4d283812b66269c4d6840119be2f1c8269331261e5db4610931718aa5adc98d8b5320825904bb58c1d2c363184b5c94ef19ce340c98e96932ed24c8c7178dd31a8a26bc67a943f23ee5ee4bb795bb1a7e47fc0438d511bce37a4a04932b26e20f5c46888cf17b24cb4af19345234e550c9769338a89300bcaf753399bbe34ec99c8d4d289154d641d89a90a6a21cc4aa97a51122223cbbe82c12afe5aec94f91df14464c4c2249534ab930e0c4d283812b6626b4200863b0f1626bcbdc95bb1f763fbabf7c9a70c7626cc4d589a9135a1004514838107065fbc16684a72bae5724bf88ed522363c3c24091df03ea14d47be8265135d5fbebf789a8a96714d42e1872929655fdea76904b27d22cf27bec83b20a642e27b0c9a912aa55fc448888b1ec223d445a8f3d1efa3eca7cbc9a70802379c6f4839111a2233cbfa8535107615a47cb57f5934e07ccb9a57f3935645b48e257f1935602a48e24efb9366120478789ab094e0b3466f8c5523ea2f1c82693312eda30846148c3518963184b5c94ef1c5e4c3c98b96b7263626b46a289a7135e33d41aa91f704ca4c8468096231a2e2cf4bb494c70a6a412c99196412ed63074abe8c5d20ae20eca1f976f1a7e35449959371265e4ccc9f68df11bbe550c816902526c6)) (q (ReplayFast.packedGroup 6 0x501c4df95bb2b114bb64d68401006e5ef406289ab03e626cc97694cb25724f440ac961f238e418c30285a72dc612344b694a0abdb2174bd296d8afcb337c5e3904d26624c3cbb68c21262e3154b5b931b19ea26b44d791f72642586c63096b929de340468b9769264638bc4d989ab134e56c49798c4718ba415ca1f976f1a7e354499593712bc63f7cb548fed204a46148dc92eb20aa30a424681bf2dc60b0416882cf1a5e561469c8ef31a9a358c6ac8d5b28723ad4b8483272a0a4b945ec97e5083e1034af69232ac7b26bc4d389ad08025fbc4d989ab1352244c7869593140e1274ada963d23fe3ea43c78f7b006e07cca4d91dd01425ef477f829501a23f54af981db0406021cb9b95bb2a693dee48997ef1366564c7d48f7b134e26a44d689b32fde1004ac9963d23fe26ac503883b0a6a26bc6b78d45122637e442e89552fb25b64b2f878f0f16223cbd295f721de53f4b5d82c10d3648bc2248a232a7d3dee6df89a7135226b4200963d23fe2d4c4d78d6f1c5e31544d591f5182637e459e979b13661234ac995b5140e20ec29a89ad0802244c3c794c11dba3ef47468e891d22055c09483832c8e57dc8ad938507464bc409a869b0ada48bc220928923025b4c3758f7a9f5320ec4758829297615b48964f7b86523deca7a4edd840e123476e9019008a0a6c8319502a3ff20ec29a89ab2f6a15a495d95ff0f1a57dc2d785a10b6244b434c967327e655340a993e92da558f64d789b32b2656d44d5849d1076269c4d684011ade5fbc7178c55135247d460989131bf226945a894ed2f6a15a495d95ff2c821e3c3c695f710962114bb594c1225a3ef434c96730c063074b6c965f2a9a17946df94b3006e07ccbfa91dd29f25ef4932815303be0a3c14a906301a258f4881846f2f6e19c2a59ccdf178e4134998930f2eda308498b96b7263633d44d689af23ee4c84b0d8c612d7253bc6808d172ed24c8ca6385351ba6269c59e94b32b624bcc6238c5d20ae50fcbb791ff1bce37a446688cf118e45c44df8fa90b1153f62b6856f2ef9569e4d58569105e569c2d785a10b624f449f980a129fa054c8cf565f8d32597a9ebc12b07b25bd61d38a2907415f4e59e8bc72fa644a47e396f4afdf26cc4d597ef134e4f5c31d9153135d461666f89ad135e33d48fb96aaa2a726b40e281c7299a0b3420095cf238256ecba653d7936626acbf789a727ae18ec76a89aeab131ca4bb04ed5935a10040e281c7213a3b5416783812e993b560e291c12b665ee29ebc9a7135a10044d491f52fde26945a894ed2f6a337c5e3904d26624c3cbb68c1318424c5c62a96b7263626cc4d581bf185230d46258c612d7253bc4d496412ed63074abe8c5d20ae339c681931d2d265da49918d6f140e269c31d8e2f135a35146fc94c7135e33d4a1f91f72ede34fc6a8932b26e2578c7ef96a91fda40949b192e923724bac82a95b1167a3fbcbea93d6ac2f07140e389ad213a5f548e09341a0c65d32bf7c9a70c7626cc4d589ad13525fbc46d959326820b34bf8853508025b8c78784812c2e02cc9898ed523be07d440488250b0a414c13289aeac2f337c5e3904d26624c3cbb68c1318424c5c62a96b72636269c4d995932fe22cf482596412ed63074b0d8c612d7253bc4d4971b2afa317482b8ce71a064c74b499769264630a48fa89ad1a8a26945a894c72b62415497591b9236e585cbb78d3f1aa24cac9b889b32b260b34b71896d09023c3c4d684012fe214d471789ab19be374c4898df9101225e44bd88252b1226cc16696e312da100429a895522a60e4cb69915d0b7e170445988b50bfa3edc3b39184a2a725544d982cd2dc625b420085352b2e5c741cf915328ee5d5aac4cdbf265e562476a911b23be07d42c28589274a3df4ace8f4504ca441c679933325d24fb49b18df1204a377c8169542ab1326b42008535136602dc05c8337066256ec93a971d27725c147c592890b1645c42fe88b31f425726462946aa68326ac4d997ef2b2625ec47188db134e18ec4d489130a6a20ec9a0931323be07ccbc495c92b12269cbf789b32b26238c9a0863b2626477c4d48535107626ac0f99789135a25ec78d856d105e16142c480391f2a3d1481084f7269a4d7aac4cdbf16a6269c4d5863b262607cc59e904b03de07d48ef89ad0802337c62a8bc7209a4cc4bb68c1318425624bb58c1d2c363184b5c94ef1ade26cc98793172d6e4c6c4d491f51ba635146fc89af19ea47dc680931f1a2e5da49919425135e0d7c4d691f719ea26ac31d931303de07d42008e2f1366315466f8df907020e0cad9970327a25ee46148f112b76418c96380872dc6464c88c8fef2e4a40247bb830b2c660c7c9495425ab2e4efc23b957f1a5e3e2c944954d1a7a3544995932d284a576c86093d118523c44bf293f925f65c24be99400a84b26b44d3882f0b0a16247c98f3700723d149af942520413e367c69026ab9326a429a89b312aa55fc449888b2aee0b04b71896d2b915e262b49789105d4d064d389ad2fde26ccac98401107626a429a8cdf18aa2f1c82693312eda304c61089ab2b125dac60e961b18c25ae4a778d6f0c7638bc98793172d6e4c6c8fa8dd31a8a37e44d28b51298e3db42b489af19ea47dc680931f1a2e5da499192ed167a56c49a0895519be2f1c8269331261e5db461093172d6e) (ReplayFast.packedGroup 6 0x5f0c8e0928520d24c3e989954d25d9599e4d580a1006e599cbe181c529955d4e0579752a8a351444d754bbaa9e3ed2a28d0572c7a0efc24489a506be5f34ac989ab140e0f044d389131076514441494bb1f5258342b6863b225a3fbc47a8fbf229a4b44bdc8fb0a8a30f041dc878f135a4d0420092d12f8602bca285057935e58f482b930f2e8625f44d389ab03e60ee44d697d505a20b3cac29616afab26b44d389ab0772122495781c5038e4274be1934108025f52bacc86f2eb244b2b0bc4012e725f54b0b9064ae87269c4d4963d2e8626ba987c9a7135258f4ac989af2e875ed41d983b91ffa3dfc4d6803708025ef282bc9a92f6a47d4614963d077e0ecc1dc848918aa26ac6098d45122637e459e85351076531c2b4904b135e590420d976b17b23074302957d18ba415c7fe959314d625f44178e2f2e860b04bbd8dbf05a2269c4d582cf2b0a0b046978bc7209a4cc4987976d18424c5c62a96b7186a312c63096b9208a584467a8d01263a52c4bb49323135e20ec59e8d6f135a337ca1f91f72ede34fc6a8932b26e2578c7ef8d391a9a1004aa183ab289611146e3968325cd5d0e422897d12f225ec3a186050ad220ec29a92b529ba521c95793bf05be43f48a78f8b0de61bf4451974327ce501c469929ca5cf4b9c7f6577b8e865ed44aa95770eca5dea94ecf4925393ff695d878d2bee44b434c968f2b1e18ccb39914d1ff948869df847722c53f2e7e5964ea70b05449c2558781f603f4ac3906a9f1f3e3c456579baa3a22cababcb6722cb04348b25723a77e11dcb91571da7ce1b6436b9458a44f1c8c94c8a61244d3cee7d98f3b2c614ed69ce93b51f6d3e5e5209034a47f26cc4a4923eab9f25b44b18efaa88b269c0a981cf28893bee4d982cd2dc53d068e38670ae871b64ba193e69e973d2c7a0866aaf7f5efc4d251a59bce37a488383d907ae4692badd1390b053d0e4d59565211e029c8e0571b815602bcad981292c8d53d622a84412d7e418aa9cd5391349465e8cb95d6ab7300d4b9552fd9fbe4bf29ffc9ad080209949ff85691076129c16694c106aa0cc405b80b92f7a4964adc9705051e4a242c5830d2d2e53d29dccb3d178e269c4d28b51298e56c2a7ac5c129e942ce0a891a0ae4f26cc0df84a72dc54d060ab815926825612bc4c02f23c15a0e5a98b512d065e22af7c323251157b681e8ddeac470d541329622ad775c142c2563dac7a26a439186970ae218dcbc157ef83de07b2b1ec9a92c7a25f4b3855d38c06497cae99686ac7b26ac4d9963d094e0b34bf789ad1352269c48989af06aa099429a84012d7657b4059937d1076454c19f96e327a23c3c240896d238e082c1019039282a52dcaf7913b0c0a429c01795f90ce24024b9388ad10e63dcc85993b9251157b64d389ab2c7a26bcb5d8c131366129c1aa89a90a6a5fbc4898df9134a3db441d85692bda36fc8a9971b02a63d0cbad961eae3726cc16696e32e36269c4d684012fe214d44d58dd3135e3becae78de71bd23e5c9dc88d12b2e5c741cb9756aeb714148965153935a09948a9815923fd5aee4d6826506aa26cc253833d2d2a4e2c05b91ff25d756ecb8e51b9a3724d14bd192eaa20306fc88057e58ade44b28ffc1c7038a4704add9340a5db477cabf563d99be2f1c8269331261e5db46098c21262e3154b5b931b19ea26b44d791f72642269c2008d6f2fde38bc4d989ab135247d46e98d45122637e429a883b2c7a4bb48ff8b5320825904bb58c1d2c363184b5c94ef1a02345cbb493232fca2cf401b81f327d25ef4a5f8bd9069230a4abe92fb1a5e57b462e8d3d1b7e415c6a892c7287e4cac6f38de92ede4cb446788d107ae0f649b893452a4a578cb5d57e59826269c4d489b32fde26bcb1e92ed23fe2d4c82096412ed630744d691f719ea35bc7178cdf178e4134998930f2eda308498b8c552d6e4c6c4d591f51ba635144898df92fca2da45b385d50216176c883975b1bf2351460989a923ea35bcb1e89a713665fbc4d792ed23fe2d4c82096412ed63074bf28b6706be26b42008e2f18aa26ac489878f14d65e6c3c58b6916ce176c2ea85dd0bbe26a429a885d12aa4e5cb6c965f29fa224491095f711661a6c91786dd25515e6e6df979b037e081c76e93d11d1a3a2474881570252037cb239787026a3ac2badcfa912f65d6c6df92c7185212340df82072dc64f4416082d1059e02bcad98d2f2b0a56ec094900729c64a12b5dd12925f9538e09a918aaeb72d9c5b485dd0bbe21744aa96d9111e5d6ca7196bb0bfa1fcc8d351ff907614d44d68401135615a48ff8a6b2b4e20bc76a85af0b62054c9f952edac7a20ec4d48535135a26bc8fb8cf5134e10046b797ef1c5e26cc66f8bc7209a4cc4987976d1826308498b8c552d6e4c6c4d591f51ba635144898df9134a2d44a7694c70ad25904bb58c1d25da304ca7696412ed630744d2856913525ed45a8883b135e269c4d684011ade5fbc71789b318aa26ac8fa89131bf21e3c535878d2bee5304ada95ff225a3ef434c96730c06212c42296d92cbe55342f28dbf296600dc0f991dd29f25fd4bde9265051e0a548318153069a034406291030ce25edc0d584812d354bb695d882f12f225ec42297e5167a00dcbde83492bda36fc976914f037e071c0e28c29213a4b1c8ee8de71bd20a5446688c72456))) (q (q (ReplayFast.packedGroup 6 0x1dd48b85057a0ae465c86289ab094e269cbbd8153102625ec4bc88252bde082c8578ed5135d57beb1e89132bdd415eb1e90c5135602cca2489a4ab835c1485c5197934e26b4489963d2ef643148cb84011356129c0a997772b8214d482b8ffb134a082c8a290af28be07d48a781c5038e5334a6a96a72e9641e477e97411de2107c4d74ffb92aa14d44d584a702a620ec74f9057134a082c857945f229e55fc7fd85e90e0e1c04afb88f52b9a23e447e94fd20fa20ca82bce9f107614d44b585690a8e3c1430186992942516481a91c722e2517c2c45197ac7a43144d389ab016e02e4b06958b2b7602cc4d289ad066e0cd41988f0524b226bc7de828f232d497e2b6856f1f654316b1e90c510da25f4ae089a8aaa711dcacb50c5935a269c4d5977b02a6063486281f3006e4ec2862d63d2b4a43144d452db8c024b6a9fad3f52aa553d67f7908f0a8a57e29adc47720c257827a2cf7311594d563f39292aa3b44a497957c990e25f248964ec7ab0a470a82fd58f2bee23d281ecfed2079574eb2990bd2b7d3e364d58207037e4f4285ec56d2bed5bce4d584a72de557be4d2896b0c0a1d0c2a394592bde48c2805c84928f2594aaf7c5c322e217142fd91331d413c1641d85691e095deebbd963d10da25f4ae089a8aef726a44d989ad13565decaf79623135d57bebbd95ef134a26b44d589132c7a26cc8059739107614d44d386051d3e5ebc85e8f8d2b26574c4d68401006e0d24bde89aeaba75c849df95d310e644b4acb8fb92382418c82f4f8d9fde269c4d68401006e3ea43c7878d2bee49d4896958f06923e32bbdc9b32c7a269caf789a52ef64312b79c1bf2de55dee4d589ad01660d5c25382cd0a6a244c74f97af1fde5decb4a8265135d5deebbd9153135d5dee302896b13564f448e395f9282a591429f9433277e5782862d63d2f5e26cc4d590c5037e1234489963d134a402c41d8535134e5dec4d28207136606fc24689ad08020b0486c96e310e60e0c1c095932b663b1c4d6840113663eecb0995852a393b1eac1878f135e4ffc80c802f052a584c92c82e32a955deebbd82cf1d8e26ac4d382cf05a256140df848d135a100441d85351e3615b49aa970326260e0c09491df20d25b4c2c291471e8a00e49ad90209d8f3b1c16782d12b0a26b420094f5015e5ee44d74ec7ae063ef41c18ec724bd5dee4d981bf091a402cb7195931d3e3fbc7d4878d2bee44b4300958f1f1a1f3c3e888aa9d8f41a43e59720a6b74d6c3b85355859e0b44ac289ad080253d4057951c9f1b3a847cc89a7135a100441d85352e424a4c4a98f8d26aa2412a8ed7b9135d43164d389ad122658f44d589b3134a402c200883b0a6a3a7cbd790bd218a58f4bd782c108ee5472862d721277e547486295d310e644b4acb8fb91d8d42f64b587cb0f9e42f492f57af92d61ddc4379628aa3b58f474f89ab134a26b44d390c52ba621ccaf0912d28de07147dc8fb120bf26bc131974caba73a7c7f7860512d626b4200883b135658a43ec87dd135e57e492f8fbd0d32574c1c095b327a251bcac28ed4a4bf57dc7d9856f105d4316b1e8e9f1fde18144b589a7135a244c4d2900b080220ec29a8f0d2b2612747d4878f0f1a57dc8969767135e3ef434c95d31d421f643ee90c50dee497c1c0905f2bf240d4b8e87052a9a1afca6c83a10bb654741ea85830202414a805c83b10ba25ac74f962928a21f643bb900b105d594eb29882eabdf26cc4d5963d2b4a0b34a24848d2e4d51264b585470e861814a5051a9a35240b27b7c8a9114e5282b9fd7092e7e4792b20d6412ed55dbe68a976ea07b371c81e91bcac47129cb11563dac7a5a8c4d45739934e07cc0ab9738ad471a5c39185712f0718dcbc15743a3ea311a9ffd019052a0a648f0549d96a6410291fd4cd279958f64d4963d247d46368b8918d0b154dde1239376a9db53b4825949d16793c2677f9270a8f72da40858b66a0b30ddc200975320b25f0a9b6c9af1a8a4db49f8544fab2625f4832566986be5f3282cd2d102520ec41d354518f1a1e2c8bb563dac7a269ca289059135226bc4d683bf09120b34b3489a5077226ac0df84a720d2513c205841906aa0994a3d96e526823c2429a8ef32c424ffc19c5059935651440df963d077e0f041dc89a7135a4164103974328a258f482c89ad134e26bc4d581bf078212244d495932ce2081c04581cd14120efc1d983b906be5b3cbe696c3059e1104ac297d52ea621744aa97c32d4658247de954d0a6a55dc95487651edd5d0e9e880ab2e8626ba82cc9a528a258f44d489a720b22694b1e883b13520ecc1dc95931ff941664d78419107626b44d581bf07660ee42448ffd12fa541c95882d1059e5614779905908de11cc2009063213a51227fed7b51ff951464d689ab28a2129c166963d077e0f041dc8489134e57bcbd79743135d57be4d48535135a5144166963d077e0ecc1dc8489134e57bc4d489a513565144b1e89af059a0efc1dc84891226106c1aa947b060618143a190fd2942258c95a82df2ef557bebea8401277e11dc8a589af135a0d54a3d8265298220ecb4b95ef1f695146a2889aeaab33c84aac52eda4d254449765451a8a2415c4d2963d077e0f041dc8489134e0d7cbe6974313595f561d589f507495d0eba182cf04c64a32ba1c9a90a6a12244d595852ea6) (ReplayFast.packedGroup 6 0x19aab33c03f24cd528eb2c94a2a997354c6b357b997d606bc5f656e18ae21e343c596e0a97352e4b5189a8a97349044d757c5af8a2faa8dcd1b925d15176ac2908ea8e72594a3957c997d6444c5f65045aea62692920d0c5077a0ecc1dc840b083258f44d689a7248241144be8a6b2b261004be480372f7a0d14a2e89ad080200dcbde89ab03e60ee41d99241037e52fc4d288492972576cbdc94cb20c951764d489ad134e26aca2489a5014251740e39666a8bb26ac95893d104065bfabe4c9a7135a4314be49045080225f4b1e83b907664904ac989ab28ba06fc83f89a91076564c86283bd07820ecc1dc963d134e574c29a95c0a8bb43144d389ad2f924114200897d2c7a0ee41d992411352564c86283bd07820ecc1dc963d135a26ac4d395d328920994be389a5016651744d597c7255e0b5c19682d520f25ef4ac2928502de446aa2ec1c5238241e4a2e50459352269c86289ab208a26b4b5384011f524ffc4d680372f7a20f41a083b307723ff29ffc9ad0802081c4d6803701424ffa7d4d0c5134e5a9c4d6803708025ef41dc83b3068220f47fe89a4a08b26a4862841b2c7a5a9c4d689a7006e5f2420097bd07720ecc9208913289241144d589ad006e1004bde834107720ecc4898fa924821e3c7918fbb268141164d589a5014218144b589a703e649a484791c72bf240e433890fd0a7e151489d91ed1e4603dca7b95f2ac8f3a447469646a59b071474692ccaab33c6caac555f9d163a24aaf5319a6324112b5bd6b720894c6e98c931aa6475adc98d5049a1e24122828d0f120a15da6bb49322acb35da469f576daed234f27f5cfeb2ed94cc6998976cad73318cb5c576b97ee5daa9eccf8b27b15b1e0ef96c6adb70994b6d4f379e6e5962929d7d524a54bae97589b29ff33fe49555613ac2626caa44d5f729115036b3b940ca5334a644d553eb8e8a4faa913d22713555c4eb8989acaad355a44d656f1837e5bc2a5fd4bf1355586678d9618ab3f3c7cacf5441a3be07eabdac79b2f6942ce1c190b2acbf218cb2f568f8d325a3a7b6c5291ed946b604f91acaddf1d34b7756d5a29e5b529b7d36f1355408e89d9022a03b553480e5029a01240a2812d0252881574e4d389ad135656944d297530a6a29ac4bc897b248220ecae9914f28de07148e0909d1f7e55acaec84452faa53f44aa96252dae45a447c914d23a61ca49ac55d3ab4a269429a89ab20d2574c0ab944eaba74c4c8ef957f2a9a4a14a2756a793525a9c4d389ad2f921004b1e90c507720ecc92095d3107626ac1de89130a6a3a7c0df96f3134a15a442488330f161e34ae092af12c221b4b3c4e9f84ca4904a2496711d3e2694ba98f232fb25bd409490792dc651748e057c782b25f1aae0d6f3134a26b44d582d705aa0cd41969585221e5ef48ef95c09e471e2c3c68efda25a3bf2b53c9a912265f247d4878d0f1658f44d389ad080243141dc83b324823a7cb5357c9934e58f486283b907664904ae989ad077a18ec31986392f9225f45358f23135218e4319863b135a49044d592592ea6573292cc9ab134a51240df82cd20fd3c8e53589a9135656944d2975307720ecc1de95cd8a6a49044d58e9f1f663efcae691c120d24c4c20091df2d975b2cb7a57c9934e26b4b1e90c52f9226a44d682650c6618ec20c83b9076649044d583bd07823c8c0df8ef32de6269478290db20fe0cd4196910f24b207d4bb894b69e4718e4319863b289259c474f89a51f665d4c79192d122e55f264d3963d135656944d29753135214d4b1e95a5134a18e431989a70c7643141dc83b3248226ac4898e9f2f92417c7d995f7229a573479196f51eb64c3a8b9d079255d49064d9896110da25f4920917320ad5d4e0ac9752aba726b4b1e89ab218a129cac983b30772269c48995d31f5210043c5878d2b1615b4be48efd13515ee60ac97b89dfb3ecc8bb8efcab17244c7d4878d0f16269c4d68401218a0eccb1e89a92b165a9e8bb97c91f663bf6b7a86992e975534b3955d38c0a25ac4d584a72b4a269441d89a70c7618cc31c95d32e9658342b6880f1f661004ae696f507565c044d4954d277e14d4944957f0f92477cafc908eae9720ec2539593105257dcac589a8a343579cb7a510d87a20f4c83557f18fd249ea94dd1d30e1a232c94d50c5a18a15c4bf8542da85a37a2bf8d0c513065fc2806c03f02164032bf8d0c50c6e26a439197f0af575eac6f35777918e37a2a22cc532f095fc639d86970e3d45666f38de9119a37a48839663118e4562777c9a51e563bbab12c9552c49489e34b9226a0af4efcbea577bab7648da862d0c5136621b4b1e8961135225244be9240a18b43144d689a713565dec0a984a720ae07cc05480372fe251148475057a18a26ac25389ad134e5dec0a9905710e621b44d484010a6a5ddc10281bf2de644348d097711e0e48cc4d280b7017253348ef81f520f25c9c7879053107642e2bbbc9a7135a415c4d4853510ba10044368873218a26ac253977b02a65ddc4d494492c795dde4d2820b01664514857945f2eee07d48a781c5038e5d2ca668efd2d4e41e4ba08ef1083e26ba82bd0c51356129c4d3977b02a6415c10281bf2de64434a7489a51352477c29a89ad10760cdc19890b90072100493a5057a0ae26a2918c9a50a8e25aca31923128e24e5c75088b50bfa)) (q (ReplayFast.packedGroup 6 0x35bc6fc879d1ba62f645f09039135e33d48fb932123ce26a48fa8c29178e41349988c13184230d4625930d262a3154bee931926c65f1c9bb95931356129425392410f2e1e6c48c960b207233d44d689af23ee4c8489d9413207a36fc3cc8e2f0f2235144d384011ade37e424e8f0d0f3a374c5ec8be106be3bf4439912d0a0a2d4c82092fb2ed63074abe97852c22340468b976929ba225c6f494a32fda337c67354dd935247d46148bc7209a4cc46098c21186a312c98693152fba4c6467a89af23ee4c84b088d011a2e5da45a9835f1b7e18144d386f30df643f438293e72be6441c7e3958729465f4ca6e97eca3cf26945a88505208244b497d88eb1dfa5dac3c78cdf052630748ee957d167a5e14a6391e6ac4b337c67397ed2cb2528c6a88de71bd24cac46888cf265a469cb1291e71a5e2cf401b83492f793bf681c89af23ee33d489d9413207a36fc6a28df90c0a374c9ca88eb2c1225b43c78efd19be5e1ca6094ef234a340468b976929465fb467397852afa3074bed93452a0a233cb4b900911614dde9d992410f3626b4be3960b135624644d39377238e1d0c4d294c92e7e35bc40c881d2c9a23ac0e2912d299a3ee48ff89aeae7f4ddc3a18b532f8e471c4d28745276626b4b0589af295726a48fa8c29178e41349988c13184230d4625930d262a3154bee931917b22f8482092fb2ed63074abe97852c2247dc98f89ab134e5d4ca648df924821e6471787911a8a1e6c3ce93631232374cadd97892ebe5b8cacb93d112da12142398477014234bcbe990fb2f2e33a4b498d032eda354499596d71b7e4cb467a94ab2fda33f44bc8d3926e24db46a695e31bce37a48c996a9118e5cfcad656d78c0a2174a2896d7110622ca9bbc9a927664904536879b135a5f1cb0589ab1232181481c867122764ddc6b78819101a207c40e979f27d623ac477912d1f363ee42828f33135e0994b11962f0de61bec29a90fd0e0e162c2c295f30e6244e29bbd3631232582c81c913b282626a49d992410f321e6c4d697c70f3a26ac30289a7135e4ddc9209363123226ac62a960b2f8e26b49d989af20721e643c8879d134e5d4c963850520b14b1e4d39753135247d46148bc7209a4cc46098c21186a312c98693152fba4c646fc8bd917c22d4c82092fb2ed6307466f8919282647d471786051ba630a4bc496e312da4e5437d885d0e0a36fc88392c6a6ef2694282939d225a4ddca1996d92a9a25b48a690592dc6056413494fb03a64f32a6ed79719d15e260e29788a0b31e643cd879d206e44b47de939512da5b8cbc4c1c7213a47fa9bbc79b206e44b4a9e53958c0a504c7b4c6f31ed21beabbac2732e995f1e92087991365582e92086390c6640dab17c4a723fe573aa64c9ab038e02ac9e850c792c6181486394c928263da67aa8f68a07b5144bec5363a6c640f434b89a8a07b26a4b519362ac4b47d4614976b2c4a33f4be08d3926e23534af1903d2c5e358c7988f2b22a94d8e4d59241134e4d8c4d6960b094e26bc1bb84012f8e1e743cc9774ac17269c92089ab26c626b49d98df919be1e7462a960b178e41345ec8be118524cc49868d6f0f221e5c3cd87991a8a3fbc7178489272a36fc8688377080243644d48c13229634bc8fa8c21262a30d49918c4b2fba53bc4d78cf523ee34049908d1721f64ddcbc497752b26281c82c89a516a215a482092fb2ed63074abe978529ba339c3c697ed2d16528aa6ec7432c1623ac7f294dd21fa3dba82cca17091259a482c5789935a09a4bc4537785264dda9cad36324821e5c3cd8fef2766582c9ca95932fb251444d45395935226bc9b192410f321e5c4d589ad0f361e748bb8fb907725dd624492af2eea071c0e2909cac9b471cb2693d0a25333a48949796a0b341640ab97c2ad173fbcb45912d272a3bf2a74d7851de33074abe5363a4821e644d957ed935e33d48fb97eca37341cc34591d2ad471cec31b97449fa7211c4b487451fa5490692096a3135149069d99241135d3da645994591ed23edabcbcc292f2d58be6b1962f1d6a46e49b157418a761bf2824d049260d589660e9624ae8b1c8cba2558b8102448aa78d4f113555d5ebab8b68ae7747d4b9d4eef9e523bbaa5dc3232975415e6b1902ca5fb578c97e530f914a19aa7add6111a01417e6b2902ca2e7418caa552d19ebe3d5c37a86fd12da453c8bd4fc99f9226fa9aac53126a9573630294130ce257647db525996d244e45b35679a1fa0c2aa95c48d2a55574e4d2809d2ba55bcea238fb6a6a34d4427c4e9f8bda42d2a27c60528b14146828903ea58f26bc67a91f7258d53ce4d586a50e4653ca9acc5fb11595b9624696e4a46326944249230ac4b339cabe9784abb31a0434189bea8df44ec33752ab8a6614fc94a4f23945648daadbc2652b6d3ff6ba9956b238153c68208b530e4653c2784c9ad07fa3c229ffd04125f53ea668096a79a2e5db283cc2cd20f1530e4d5815329854a16ad28b52ad231a5cb48507989124ababcbc9a9182647d4bcb54bb86520c7ca5d54b987ca52e2ae0c3e52971479e5e3904d2662308482592f717b24becbb58c1d186e479c98693172fba4c6499096111a02345cbb489a719ce33f4be09659294635446f38de926564dc41eb88cf265a578c9a2954325ca46f4b838dc725d23fb49b19024aba7021c891507fa276) (q (ReplayFast.packedGroup 6 0x5e26114909d2e994eae8ef81f30b0940b631d92fd92265b6275dc9ab22da4f440e3945c9d733b0475c83089d873b0c75d8308a96357dcb745143935607cc8a1541d9f624274aee53b990e6244cb2552818d3254f2aeed4eb2bb949fe4d8927f250150a660e8c37285151764d581f328b93af675c8ebd25015e064d4872d2f015e5e29a883b0b115cce4d8883b0f225c843e296529fbb3f74b995025846a0bc2ba1c2472d2d4b86825930917c25f6c60f92e12e8626a27e4c7f12fce1fe47e4573ba5ca5ceaa16d42d1bcd48f64d990ab12fa48f2a82d505242e269a8dec9630a761bfaa4bc3f7292d3b8e771925c9d933b3476496f4a6e304acb7a4ed19da20e8a841d0832ce5484e1ac848724254cae8b895a8aeeb0b2cbba569385565a4aa51d0fb26495da629595a8a7c708049f156938472493ab4cc48f048e5a62bc9cfed2f26358a98fc1270266591aabec3cd24d950ee2a390730eea25ac3ef54b5a96a3ecab2fc4851379404645c88bb20213b962429730aaf73074abd9784a20b269407b91049dbf3b7c772925cad0b26941af9538aeef5ddc6f3524580820ac48955297a52e292492253478e4615c494b56b9988e5ae2ae0c87311d54d8e45a8a57116153c631b94f09f5353bc7d457c792265f1c4d486972d45489e2b39226a483412c92057c7af8e4d8c20d89aea18b453c9e85363935a4d8c4d489ab218a57043cd8a6d134e5f1c0a98401031a554429a93470f1a57dc40b912d0d3254f4aa695112d0a49829a3c9ab134e5f1c0a99347218a564c25293630802129c4d495c10f36597c0c69551167a1814a1d8bc72fee4bdcbed8c29209a4cc46118c3528524c3498b8c552fba4c646098c1d2afa5e14b0889af23ee4c7c6df87911a8a1e647178d6f1bf2374c475912d0ade3f9466f8ce72d265da4bf69659294635446f38de926564dc446888cf112e4cb4af191a72a8646f46e38fed204a4614bcb93b92b622d4c3a185ab29415a16b829684acbf597cafb97d8a18b4ecc6fc9347218a1e7462a89a72f8e50ec5e397f725ee5f6c614904d2662308c61a94292fba26a46098c1d2afa5e14b0891f5261a4c5c98c93631356054c3cc879114da38bc6a2941d167a14d44d7840d083e33d4680931d29625da44d68cdf0802339cbf696591aa24cac9b892fd205a269c4d68401083e26ac0a993b9032606449d597532992477c0f781f52f1256ec85c974f2ebe4274829502daf2e4614812902d1fbe5aa47f68d6f103220748a991511e0e48dcbaf84732b954bf68fb89a728762f1cbfb92f72fb630744d5815318aa26945a9820b27565d4ca6481ef03ea5e24add93d1246e5d7c05984772dfe5d5c6b78d2f2e1256c497e541d934e5f1c4d5815303e6064c0c6941d01864ec2b12cd172ed14d1e4d987992189534ea699369ae0e47d44d452efa5de4da2862d3b321893d3e4d983770912427a827c9a9209e47d4b835363a6c61e6c3cb8feea75726acba9978926254d8e9d997c7218a106c4d75241a5ee5f6aaa8d551134d5f1ebe392410d2e26a2920cbd924824d8cbe393ab0f221e647a787971fde4d1c6df89ab1366129c6b795931c5e351462a83e51bf224646e98bc7209a2f846149331261a269c4d48c1323ea1a6461093152bee40dc61a88ef2cf6312c8a68b532fba410498c92fb2ed63074abe97852c2226b44d78cf523ee34049908d172ed258929a3c9b32b260f947a78919207a26a29d5d7c727561a5c4d456d7a8b240a29d5d2412f8e3d3c3cb8fef123226a434c90372cf626944d4936312324904be38f4f0f2e3fbc34c90372cf6453c9d995f70f3a1e643c889b30c0a4eac43991512db225e48a696d72dc625b4b1a9459116640a47cc877b268e24129d5d2412f8e453c3cc89b3134e3d3c9d987971fde26bc5a993ab238e1d14b268d6f295626b29d5d2410f3a5f1c8a78799246e26cc4d3936312323d3c9d989a90f2e3fbc34c95f7206e26bc957896d27562d4c2398f0f06be3ee453689ab0c0a58c4a098f3b294244ec79990fd2a5257cc0ab93411ade2074bba80b311de3ec49e8954b229a080c7ed8ebf26fa09944d6537da6fa3bdc06496ff27f2162c77f812b021657529a0c9a713565f1c9208a6d135254a40ab879d229e1e6491b89b3178e41345ec8be126c624647a793b318aa304c8fa8c292662308461a8c4b2fba4c3498a93191bf21e446a289af19ea4abc4b693ab08ee34bc82092fb2ed63074abe97852c22340498e90fb08e636fc787835f1c5e374c4d6840123ee4d04239835f19ea31544d58297213a0c2ca648ef904064464b7f936d1e0233f45f59128a6835e1c9a095872aaa5f4c7ed97970b1633a40858cfd234a4fc2b6bd6e312da5b5a9d5c7971fde5b5aa94c9ab229e4c4cb6a81f32a515276a4e92faaf8f5f1c39d92410f361e5c9d5974513515f1e92097c713564ddc25387991c5e1e446a2879b2b26269c9b189ad2c1612942008d6f1bf2315448c8dd3178e41345ec8be118524cc498689a9182647d481e8c21262a36fc61a8c4b2fba4c648f3874316a6410497d976b183a55f4bc29611135e47dc98f8cf51a0252c4bb49624a3cf26a48fa8c29178e41349988c13184230d4625930d262a3154bee931926c6246492097c713564ddc253879b2b26582c252903d1b7e1e6471787911a8a1e5c4d389ad0802) (ReplayFast.packedGroup 6 0x40e489d85a901ea5e7c0eb977f235a26b2bbfcfb120c65dfa913c743037e489c4d44ef786be022c11f8ef6a5f7412c97d52f1a5264dcc97852998ae24a62ba2c637229e5d144d44ef181ee020407a5445a01259a44d754f18cce19845ec8bed1e214b1e4d58c55258e5e129c6d14f23824e344d489ab29e259029c6d1c1271a5112bf1d5a128f65f8c8d3538da71a3bc2788cbe12fb554be4d88fd72a5d5da641d856d2ed15096160969aad8743f42a08545134a0d7cb6151298dca1b9c334528d84da4a3274ec9ad04e255a274dc9af1d363a7489452bb8f3a0b3495d57b79d3a3a5cbdb4f9592c21e5449f53ed83fe08244de559d915e29dc4564f7d936612241bb90d8a92b099ca4a4f359e3e26943a1948910923cd2a3bcc351895467e4d9848905824ad2a9fc5810b793fd64d287431fe943be4b6949aaa6b2fac5f686890d1e26faa4dc85d122622ca7bdc5fb121e1a0c33a512986aa44a29dbc9ad014a45b48388229276d41e64d9907921ea12244d892af10765a74b29549f8a52527aac4cfe510761e3481b9652ad83244cb60522bad3a0b04aff89b0ad3726c48468fb51d7249fabdbd08d045e52b2bfac8372ca55f663c782672fb143d64d9848921e94e4e11f9392a70355349c052cb8f364b2a833d067136548de9df9236a9f300d40cc9268abeb57d44d954b3ad4626a2ad3cfb727ce14fc37f54e3abee3ac2803c90d11f25b62758c82b14de20a276ec5ef0cb94f2e9e589a4a45f17ecb165129935e0994894565792da595a9c7c9a708024e3c4d353879362423493f538fa71e4e1c846803527614a76437964aae33269401e9718aaa7554c4d9521d88ee4202a4ac3f3292951861f99460a5cf45341f988f2a6f726b41a4803726f5516e1f9841507dd496e92d945b25cd5d467ab9750ae0b5c14326921ca5cf26b48f0970523ba161ab39d12d2ce55a0e1f993b307dd5b4eb6989acae93049cba44ff18f1a3fc2a25c9ad07ee099cb89543f82563ed2b0bd009048e5aca83ec9b108ee5232a9ec9ad046a56e29efd3df2a7953564d893bf046a4a0a7fdd5bb1f62418c76ac22b2e9942062449080ae6b55342f397349fe73a6c74e89af04ce417411d840f1fe5568e0af827127993d5637d8f550de55eee37e97bb0de941b6281867b20d9484e104841324254d664689358a2a34544ad194a0a557453c0df93c0af5317acbd45073a7ce41cc9558fb6abdf14cc94a5197a38e082ca0a57179da65c5aa38c53f0fce1f7a7b7d3311fd641349848bd92fee2f12aeec0a7005a5772b45c86f0f1623d2a19d1c108d9411e4be87ab0f5a42ac8e590469dcb127c77250978f161e3484b4f178c4a21b448988f29e333c6478b91fb1dc9416631289132db144368869500a58f06fc778c9a918263bc287fc401229a43fc4d3562f82520de41d35539840e54e2858d1c70e7642c2bcfc96d0c0a5282ba7c1c52e9d47fe4b59394a90712241609482a1e726cc8e090f2a99b01ac03d9276ae7f4efc49592acaf7b06540958180a9bb4efc22192489dfb244c90751c5935656148e25547867a551aafac9612bea29949234f358a8e3cd28d1c9b310ca468a791c9b31e4645ea786c24706be0c3a8f3c62525f9582eb31942ca56756ac959512192da12248904f578b1a56c6b8289acacbf1204b2f5181891a460297cd04b25f152f6a5e95b1134d3d7e7af8f570de949d6b1f937324e94dde4d3802f1d9d4fc64d285691092438a9a3d5b3268d45867839160a237477c391911a9fd73fac5f59331209a2f1c5e28a0117d94b868a68904a04326b4b829020a23f447c4d8573bae7626a2782c7911e09508ea1189aaa07740ec97055dd9d165772841cf1d21053cee81d8f3aa8e71e94a3950b7a16e269a816c15b20595b7634e86972db95a6620d9698ad275a4c4d7531f9d124c7a9a3d3471355491692289aea6ab4d544d85079a0f226cab51c6972d455a4639e9690aa4f1e54a9356479d12591a87ac9b321ea4abaa01c2d1038e0294a01549f8f5a527a966ce89259957d6afa89b2aeeb3a5c7499504adc33a7474c9504a52f26ac3528723252d49863d693d2adef4efc4a491d51362289cb7b545587525154930578fa3ae5e3abe9d7d313562084b7089a8a7034e044d357d3935e26b4be995f71f7a575c1159774afa702cc4d288191eda26a2ac3d14f277e24b491b519992da4662bddd14f12da24c495752f9a5f25eea894d05d135e429c4ec924e9e031cd4928536d8a5e1632a2aceab28a947f64d4852f23f9508e1039423215d5b4692491a3277e5b42913d227135542e685c88eeabab14bc9cb52df80da5552759d6bd1d6649f2a20d44125be07f2af4d5e91f613bfe4d2835f24755bf64d683f32df94fe64d982cd2e4d3bde7488e8b20c61234181537d87160e3422e97f2af772f644d38bc5242e5eea9a0d59312fa48da88ac8711226445297ec85d25f956e64d682b12b7142de39690b6a93f1ad4a4f508593661a744b19084aa53269407e83512421426e7da823121353cee97097849e1f35947f6567d846a59f2a8fd51f13513c1e78389a8a16b587485a54ab8f3257faa43c3130472521aa5dc3272975572e85596389e0f1294a79558b934a03dcac54eadad7a3ab28a8c73d2941447e8e9911ea2a706340c5924cad531234a8150539436497285cca7711d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x604ebb68cf519f95aeeaee8fb0a4af26940458ea2adfb26b41f996fd24ae3dfcb5d5441934a011480c56158f1a585284cc9ad0556426276ccebf1db251028f0c9ad055608c48f05441a882580ac08cfb7289a13bc7a685db250d603e02280f4b01b044493d53f9936612349fc580b807e0aa2783c1bf1e0d5986252837b07dd59e64d782ad069e493ab39c78d2ce657da9e5d54d0bde11dc7f1522da45a4f2cb3c51cdaf56040c88c5359915a4d648e6504ba0965f6cbb5966125f5426e4d580b3041642ba8a4d149213560264d491f52d915d967db93972ec9439ebed91af2081475e8eb90e72491601ebd191af20a94dfe9bf831b0642593ac02c0490cd1600e24482472cd146e63f295d923716006905944ca52f4becbd150178092405abc0c9a90a6a2554bc054ab846252b298ec3a914220e9284fc2f305f2427aa7fd7011da253fa820d0412fb65dacb3093fea6075f4c5f0976b1e7a2f1c9ff5241934e2f1490b9240a6234c449815091a5e63b5c98b8ff721215096a1289b09fc35f4c7f0576d9a325db2b2ccd192cb15846b08931cae1b584468154efa9de4c72b9dd4ef1a055e1662497849fd73fac6104f199fd6308a986cfeb26194cc69988c209daf4cc461152f3a6624c32a5ed4bd25e54156a5e9054a5ef52f460f504ba0964bda984d04b2611410682092f69edf3dbc4d956f9adf23b5a8d5c97d23554e467479390a7a709e49e953dfa8fe4f7abc4ce8f2f11516e133945aa8c30dd4a304f139e263c627fdd09d1ff540ee81d973aabcb2604af2501f8f4a407abfdc7992ff55a763d2969c9e0f3c1cb8650a3a14626aaa22c77728894a6694c89aaae0b5534b8254d59292535276ac2631da94876160921ca4570b34915574f87065d3a84bca6b212d54e6a9c89a4abbb09a4aee50ff87e643fabcfc48d2f3d420e3599082ad5f5abc4d955678a7e559a89ac0af04e205ac89a53c1a78226ca7e8c3471fa15ede11c97b69e0324044bc883f1e014c7e0b0931ea9bf3ca4a6f567590be4212b48cc1327b94c0e98b9302a21f07cc88754eda9da3154b488c232d6e5f746099428a1235f74b5b5303a6065adabe9d0412611463e8c796a313513fde61491f528ed480e07b806f01b5426611891dca31f463c826933118aa4c8c986931718263082b48d30d18464c5a8c7d18f2d4626a2bdec4012f79463e8c7930926624c3462a9323262e304c6104f6f9ee246aa9c9c2bf2725463e8c78f6f20822d4c4c18bc70c565a444d44f6f9ede315484c9322ac5b140cb16518f978e26a4312918f136625f48d55099a61a426498b518fa0822d4c282878d231d42666098c20aca344b44754f7190da5822921d5f711ed5ec6bd881a703525fa2937c32124dd4e469c19390a6d31ca4905551f935214d4a8f52e5a5ca4da2a0fc9a90e5a14d49e3941f24853cfe79f8f70a7a7417413d8ed0aad326b411a9568a40323ec90051ebab4251ec8f591a6af7f269402497bea0cf21cc4369066a20b2694050820722094a8ea2692a2adbf5b7c4d955678a661c143f39294aee726a429997729e0f3c1cab3500193660b3425192acab335664b1389b2a5d3576c2b890aea7bf3ecc2f393deaedf5dbc67a92e8a37f0d8c20c91beaeff0d7cbbf57ff93525ffc22f8453229e40042b687ad2ada4f4c87e835f2ca20c0c12389630c0a244c43688aaa00353ccbff845d088e1e343c591771fde57dc80089ad2132480c4d3954d2ea610048e0822b07455ffe4d297ff1fee5f4c3a189a9037e1174223914f0f1a1e2cafb900122ee26b47f785ff2132480c37989a72a9a24bc200946707455f4e4d297ff0a8e43f44d497d308be114c22e914f12fa1e343c595f7200245dcb0b89ad1fde17fc84883032cea269c20090eb2a9a52ac8e789b09fef26ac4c08ff7252d5ffe4d285410f5a26942b4914f27a626a294bd29713515f4e22e97d3135a20643c789a908b60d54b4a97fb13615ff693281ab0ce150767d8802f28395fd642197f4a32321748c854eda6623fac826930917b253b45e257fb92fa59c2bfcc26702ca516a987c89d261d51b6a36858aa13317fc84c54df9e62537a99ccd590fe2356a969ccf5135e4c7499092d329dd40be0da94d0a2c726c48b193b2af0703e401f80f4a19342ac8645163a6e6458a851c15321455a76b4e87992f065be280fd69d0f320c2c18b89b0a21f056c88757cfa382129496b4ed786164afc87e896d0de53d869df92889e7b2f6490b8f10a60750a4bee53c1a2f628b484f54f184065fba8a5c375229546ae4b1869d10da3c948d550c1a77e251cacb52f9a5f24152bc1c313136153e6a7c89a6afef3a4474589b3070e41929c6c78f229a0f848be57458eee55ba7e8c1f5093a10147e85641af6a20eca5852df85823ec48e092dea63b4c7467a8d00a44f489c5a890412c824b1c4d2873f2e89489e9138b5320825904963873b2e89489e9138e871d1e4e32913d2271d123a449c652279352453c9138743178e41344d3939d2fee453c2b387232f055fde4d592c72c82412cbfb8b3d17b207cc0508be12fb62fac5f691ed218218eca78908f01ce26bc5f6865f0c76453c9e08743273a2fac8f6808120962cf431c9303235a26b2981c7431f625dfc7df979f0a82424a860c913218150062a0912ca18302848a793c1135e0d7c07b80810e86) (ReplayFast.packedGroup 6 0x51e4afb963b1bf21c14bb98dbf2bde3f9485c8849108a24046a293ef1bce37a4a1688cd0b92434cb9753a7a20e3edca1d8d4527de36fc42e85ef12aa5d9647f9764a87721243c8943aabdf41ac8aa96a327d24cc47fb91f518524bcc62a97dd26324b4c87d8d6f1b7e1c14ac0853b135e409495c91df2c7637e44bc95a51a8a4fbc6f38de92eee2334a2b95ef241619e49d35025ad4626acc2d89acae5f1ce4952500385825dec80196e2a59b122420d824706ee4194966813b2e5e4ac2801c34908ee0b04036900305f24092823c8ff208e58e28f3c8ff23cd5cc620f9730ad8b5b14878506bad4626ac4d7906b07060e04c1e89aca0d741ac43689b105825a8c4d589af12fa26b4950907d069208d4983938d299d41aeb5189ab20d6127424f89af13620b0423b89ad254241f41a4823500820ac40199307305e0fe49cc952f0226499ab1dc749109658ea835d6a3136226ac4d7955330b626b27eec1651fb943dea5e96c8ae630834b984ef1afd23f348f2585b838e0714c2d53a78fde25e44bd920b2cba4e9a9f4d04d2fa62f149f48b50ad1b169c2d686fca5ff37e497f557d881a0684abe5095934e17ac85c925512f225ec3499094a96b3c94afb91cb296940d62fe9035229e4542983d30713595dee23b977aacbb1ce43a489bea1e346ec98290f0a96b51e4a5a5581935a5a8c4d289af1356082c050985d010e5774ac0965d211e5a3406680cf093a127c07d8ef121ee3fec98f905d20d608c411c927107f257c4886926eacbb05847fd5581ad4626ac4d795dd134a0284105985d010e3fecb94c9ab02c20714ab255c790721cbcae35095934e474c393909524a93b8e9df97209dd7374cb87521f8e06487a87bc9a501420d4c07e90f69dbf3b7c7758ee32de94a6e8f4929b137d45262009148b07b57744d89061307940febb59048a1e35dac82856bba63e5aea983c033056249c27f0cd4d302e5e428d7d041235e3f829f7d325280a4cb49f75335a66e550c8688dd2a5bb371c96e50f99ac643e29b5d36b1bdd550eaa19334a5bb550c6f0531b9aa635a2994cd5126514c566a88d68a5e74bcc98a530da61a4c5298bd2f3262d48169869316a67738b499d4ef59c5a3bd27f6ce2f26754c167179304aed738bc77a4f91904e3e44414502ba0563fac8268be125f65dac60e961b2fba5b9cb538d511ace578caa18ddf18625b246738cfd2f8234e46a68d631fda371c6ed8df3237648149869317263653bc87d9325265a4cdc96e930721e2398a983d307207e5ca46fc84ad2b015ca6b94965d1fd25c7c98594a5200a529ca0c903123f24bd46fd91111c3246c47065111a2223892b94d7291c62433c71f5729ae52392482d8e5f2196394ac33d09d30cd5d16ba28fb29d0f3a1c91f51739d0e45cab0ac56f2c2946e63f091b8a35746ac4d957bd82a65ef2a39c69d28e560961609824b07360e44d952618ada498276cc0c71db14e4616793909e373c6c78e8f34a92b0dd4a4a4f159e2a3c4ab7bc9472ded3a6e74d89aea46b0fec91a54bda5ee52f29c9c26327255d3e0ab974eabbb3a1caee4f219e42420aa57d4af135d4bde82592f69fc33f84bed5327a1f64c9a817c401205d5276a4e97a2ac17582c2e996629d3b26b411a8e9cb0cf4e4cb5d586583de3f5aa46ced129193bc61af80491de1405e0439016b0c7470490e5211934a02040829210a37b4f9c8de58618102456ac2fc9b30582442ac2ed0171349616eaee8ffab0b3129cb4a5857848e374ab4ac35504ca5a52c2ac5952735614e489944eac1f45fc99c960eae5b0e24b96585190de23aac27cb6916ce51ec2ed979cac1f5764b07584d81060c5ca98507dabba26c41a482c11ff64c7c83e5827a0ba609c7da4e9b84723a6ac25d0b320c55fb667497ecaf7b07cc01b97bca9533eecafb54df987e537c61e4fd99d263a547ec57418e0a5d029f7d5e31c5e4fba829c9af21d6414ca545849935a00dc1a4823526f6611e50d972aaf7714ecbdd5845a15620a28ebc9b30b8a170c8eb5843ab624ec2a8ed51d30113d16bb78d38a1cf2f848734f659eca3d12c20d11727ed5e264d889ad305e54f48464e9185823a441c09788a4fb56e493e4eed9dda5f52c1fd7c12cb158aeb1591daa8e7251ca3955b9935a10044d88477046a56e4b5e94feb07b5aec950c9b1069201b495054af9eb652bac09cce7302560eebd3951cb07312241bb92aca477269404095ab2475604eb869812b06f4c7c7fd583585ea0be491c583384625f1ac18c3832d7d5446a8892a6b05f26c411a847724f94a864d8823508ee4a82c16d397112960a6a6098292b713d467c58f511f6d60ae3cc893eaedb0b1419e95b6acc7598c88385d9285952beb5394af2ed940be11a828aaf732fac5f697b9205e5412c14c78f1efe0cbc4145827833201049335825890211c495a58239fee3054a14573b99ce5ceac02d13b300960861bd945aa2b70c14510830a9da73b4cb8b8fb4a2c30b041bd916122b5426e4d584a72135607e0e394e4a3a355348e851b799d246da840d063210160761a494d4a86711dca19581b8f3a1e6495758199efe0cf4417563b92f62444b1d4ea5a0aa5e8cad097c4a46b06a4abe50a1935642844ff9234ae2f5c5c7529122ae871224ba15817935a47dc4d74fd99fb226bac0ad04b1e7a2f1a981cbd92605)) (q (ReplayFast.packedGroup 6 0x3ef4b0490aaadf70ac4b7d51a3936226cc436869d12c6468cb36948cb03b4fa44d9897d10da258cb575867a7d226ccb5189ab135e619c036981d0d3a5262afac9b30f4a25f443695f49deb3bd482453e9935a26bcb5189ab27d2269c0a981f330b6127424f97bd08025544aee906b014a500c8a1943720ba4dfc0c38185047208c4a5683d12c9e0d3c92e585b935a5a8c4d593e9134e07ccb9c89af30b6577495c80a51ff541aeb9c8ffaa7d35a8c9f48f2520d65604bda95f7135606fca6297292b26521443789132c955216b5193e920d626ac0df94c51e4a5604bda95f72e52564c8e595bd290a42e2b94d6a327d241acbfd89ab037e123410295652e52058c83196e2a7d341acbfd93e8ab8f25e4ae353e9ad4626ac4d793e902ca1294c1089aca7d341ac9f495932b025ed479295f7274e21bc489964aa74f41ac9f495932b025ed479295f7239656f485c94858e86181448994850a0a192433a5025822a499a9f4ccf51bf226bcb5193e923ea30a4979906b2b0231544d597b5204a4e9c7948f27302e52d44d68fbf2bba588c9668d6f1ba6304c9988ff72fba4c6496991e71b7e400c05080a52bb645b4add96bb2e52554cacb9525238e08341008d2f08e611bc87d911927de554c69796a318aa4fa49988ff72fba5a9c66f96e6a7df4fbcb2a8d44a0075a8c9f489ab2bba304c9988ff723ea30a49798c552fba4c6496992cd1ba6588c6b795811f823c9c67a92b9200607dc0f88d2f21f660346ac8d5b2e12462c193931f20c65b8c242957d2cbd6036c0689ab03e207dcaee8de71bd2464cb2d83d528063fecb94820d27c65524a5b94d0b01b60349988ff72fba605cb538cdf2dcd60369f795a51a8959564249654a23352dc8c9965b22325524a68d4d1069e6032abed4b72be255f29d3c9ad274e21bc7df89af204a3c9483595812f6a57dcb1d8cf51bf25a8c9f491f518524bcc62a89ab2bba47dcb1192cd1ade374c60993311fee5f7498c92d31fba3cb42f59107305a36fcc2080a52bb645b4add94eb2e52554cacb9035041a080469793bf08e6351487d8fa10f2e356c8bf93392f3a5fa40208fcd081a421cabf87b50f624a7c417900920a53e869f796a719be5b9ac20d06b274e3f74c168dbf1e5a441cb518c5527d226bc81289ab2bba304c9988ff72fba4b346e996231ade47dc43787971e4a5604bda95f7288e4f9cb1d8cf51bf24ae48018d2f30825a8c4d581f323be17f443787971e4a5ed4afb963b1092151c4b590350eee1bd40b387df115e1ce47d09471212961066a298412d4e337cb735841ad464fa49988ff723ea30a49798c552fba4c6496990fb13564ae40f991df20d656049f7917f26721d0c9e29841202551c63f093f6b05b17ac796886f12aa23fc3b2982c9fbb5a8c9f489af204a26acaee8c1326623fdc8fa8c2925e63154bee931925a64b346e996231ade41ac9d3886f0f2e3c94ac097b52bee511c7df8cf51bf245547db853b1fba36fca388d452bde0284052916d16a256ecaa995971a5e43ec92a83970252379c5e293ef208253a4a5755efad4631549f489af204a26acaee8c1326623fdcbee91f719ea400c69795ef2d4e337cb7355efad464fa44d790251356577460993311fee47d461492f318aa5f7498c92d3200634bc87d958120d64e9c43787971e4a5ed4afb94471f6e51c46a2853b1fba36fc8aa92cd1ba6588c6b78f1f2c7637e49f78de71bd25ddc46695ef2962592c41a883920f6226c44f965d275151c63cb884912d61ddca384fdd90de1e5c79297b52bee5a8c4d585ef12aa23fc3b2959f112a228444e88a51fba45429d3c9ad2d4626ac4d796231ade47dc812906b2b025ed4ade8fb9259a374c8e58f252bee33d46fc93e923ea30a49798c5518264cc47fb97dd26324b4c9d380a51ff656ec0b097292aa6565c10682011a5e11cc23790fb296e445c8058f2d220e503c4899190a81f36fc81a8d4527de5c24bce97e92be20104019840d034a503c933839501824c1a805d6a318aa56049f48cf520d65ed4ade89af23ee304c4d593a7204a3ee405295bb2aa634bc88b93311fee47d461492f32fba4c6496990fb2b2e4efcb118d6f259a374c6fc915520165604b5189ab20d65ed4ade8fb9135e4e9c05290252b76565c9df853324aa5534396957ea017441c7db900b10ba5d92805d43b1b7e402a81ac54712d640d2805cd4527dd445e9988ff72fba5a9c66f96e6aecb17bcbb25255ad4626ac7fd972902c2063cb2353a7ad464fa460993311fee47d461492f318aa5f7498c92d3135626bcb118d6f23ee409483595812f6a56f47dc92cd1ba658ec67a8df91e4a4ae480191df03e634bc87d93a71e5a1c0c8838cdf2dce5a9cbc08dbf24aa240447d91170bfa58ec3c8854712d6402ca5088350e724a6a88bcd4527de45fc99c91e52cba445a92ac5eb1ade5ed48e58f252bee58ec6fc90b924aa25e4348869323ca4fbc6a2879112d64a6c41a900aa74f5a8c9f48c1326623fdc8fa8c2925e63154bee931925a626bc812906b2b025ed4ade8fb9200634bc87d89ab2c4635bc8fb92cd1ba633d46fc915519be5b9cb5393a7135e47dc812906b2b025ed4ade8fb9200634bc67a96a318aa4fa460993311fee5f7466f96e72d4e45548fa8c2925e64c6496990fb13564ae48ef96231ade4b346e991cb1e4a) (ReplayFast.packedGroup 6 0x60e48a79722a90f2f649725659a65a5962743d4a31d0d59669999658af5b5b9cb539405265e4ccc7f690512ed64ca4b8790571a9a260cbc88c552f593a1e99696a71d0d3a4eb8696a7280a578c7ef97992f223534ad695ed266e3fb474990509e5f304ca519429265a5f7499996e71fda5a9c79757c5af8a5414a439462aa9f5cecc1f8cf52879586e99695e32c353cbea028f2eae2f57b499b8fed20923a4ebb59157265140fe99994051fda3cbeaf18f2f2091586eb8795432c364ca481f4e87a6665014b2ccfed21cf578c8288f2fae1e46d6994976aa07740ec9728ce923693c9e7938f2ea8773cac798943aafa74c0cbe990e6a60b37cc98252ff9be64bfa8ddcdf32375586e6f89304a65337c497f570d99d25c327f6cdf91fd94cee6fc933aa60337e49805625ac4a4ca287dd0fb26514c96b129324a5ef4bdcb0d57a7af4e586abb7d76f2cb15f06be08d3aafdb5fb44d652e3a5c626ba7a0c6431e8157f6afe89a4a9d753ac4d5577baef626ca78ac49f1e2949464bc9250afc35f844d55497894a525aa6dd4db13513c361688f0ca7c315c49f0564d8e765932bb6c4a72ed9487e90f89a8b00f601c97c4e899d123a1a8b9ce8d22e53a5e74b8e932e2d3f4e4bd8fd2afa306ecbe855c79202571ac12d825136549863559260a7233a2c9c854dd92fa5372aa0d753080260c47d84f15841e3c52a41c9af2ea655aca4198032a820d7c12395851f620c5c18883152e5a41747da954f007e00d4933925d020e47ea7e9c9171fa543d616090f51e460e249c1917305ba3c32928c83f11fa4942a9fc23508ee1004c18975320c15636b47956d28a221243a185690a8e3ac4ac685052a7e539abf0c1ef2fc1481e4d88955240d4a66ac984a52531552627485011fe1507e4d4872d107614d43ce87970f36606cb9f914f283d3d864d8879109123fec8318f0d256a1fa47b05497870a525abaec9b112aa1e5cbae53e3b0065d4c7fd539f98262cf45e3904b183a269c9cf89a8aa4347047dc977ca91f26c441d9189291e548274fc83b135214d4abf97972c3a3a7aa0fd57f283e179c92f57c3aea65f0a9edcf4727b540be2eb9286a2eb269c4d888ff12aa45d2759ceb3205d3b763968edca2eb26c429a901322ea41d2abed4e529294c7e2eb92a4b0174fdc8095291a4be603293ad27525215f2e12397cb20ba602c7da580d89da4f1ac00c6790cfa60028d7d1af30295956ad89360a92f099ca4b4edd8cf613bc76e5779985247d4bbc54db8a5e536a9f7cc13292554463449510a7cb14ec9f25441a88226929c4c2c1038e4704add823f271144668049358ad770c2c8049724abb718144b387451ed13aa6b0791e50e6e19c2757ceaf1d51572eb4795caab4f35148849404ad131d0cb4456f9a38e080c7eb96f8ad8b5c3cb62568992c21a7430285472d12513c38195a69d6f14d475b521596a62694bba9214a73f2cf49cf551d8a5e17542c457efab6603d2864d0c91365492e4d98799129221b4925539fa73e5fbca8e5003a5ee30c28dec91312c6614c3029415237a5e2a96dc63325b54f864d5960d0ad24f82b3ac9b3128e59d2797cf2f237b1a748de53e58a5e16fc9f252b99362474c95c52cd92264e52786c489010e3c32a5ad79f1df5605e9c190f4a74f2214445957ea9d7082ca7590aea8a7379cb05838f07225b4aa62d4c5135543de2d4979ea73f547490b939f178e43daac8c53f0e0a56427cbc69d12c63e5ca2950b9982650a2a42d5970fae1f4c7b057299fde5e2aa62d5b304164f428d4cd45221246a2ac0c15b07ea4eccb3052b9a3d24a22bf7cb6916ce56842ea97c4a37b18143a191bca7834f0416e9530a7db4fb4bf789bca53326ac39d9298a18714a4861564fa212532aa47d48f13614dfe118937eab9345c446595c8a95b08ac1be9682a6ff0f5cb7a55c9ab9245c2bf5d5e707aa0f3cbf554df87963ed2754cea927615e1691a8fb4a79b054c132804701724f32b16c6050e8658b2bdecde71bd2464cbd583d5020e5ef2bfcc4a52ff141068208c1d167a30c4b64978529be6072b4ec2392d3950de7fd9017934a082c0559016aff30decbfc5441815e5102806d331262d468e15891a2a1771d0c30290bb0a063da292dc2b12cb616fc92d55fdabfa40347da50e38a7a438a77fc9a5007e042c77f51ffa38e47faafec9a5020a57f28a1c03f056242a2bc6c68d2f195db6059976cabbb47ec93657bd821226f2c2dd1c7300952667f7967aa52f2f6494b548d97b22cf44d38bc725f6524a8d1c035205d3d063258f4127a15acead89264a02b4554b079014adaf5b5cb594ea5876e0eec1d456c59be25b12a49d7a329263a9294bc9a7178a485c94b56fbac162da2c27c2e106115fb65a989a5167a501498a8d4d1a725fb4c2792e4ac8717ecb215215a8f64b92752cb3d2f46506c82a8ea51e5e469a924c8ff217d60768d39054b02b4c24c0a586790be60aa9f4d3e9136621b44d79867303a60acc2489b0b03b4fa44be89b2b0cf4fa44d99867129260744399084b057252434e89633055619e4d89867303a21cc4d393e913661a744b1924923563ee44d6834929aa01b490a8f6eb0cf4fa44be89b29f53337c7d4581da7d226ccbfd89af303a26b49f489b32c4e26c44be8349046a619c13383f32df6468ac33d3e9136626c4436897d30ce))) (q (q (ReplayFast.packedGroup 6 0x4f92797d1551e5d428e67a89ad135e47dc66f8b3d26122f1c8258ed7262e4c8c99089b1107615a4a6385351a5e2d447f392f72fba5b9cb5390fb2146244c81e50a39b7e4cb48518d2f19ea26b44d791f719be2cf49848bc720963b5c98b932326424bdcbee96e72d4e43ec99689a7136243441bb8c13273e50f4bc88d4d262a578caa18fed20925dac99492dd2b5a3c3c6ac8eb527fa4d94bdc9699290d428e6e990a323be58749d29155220e40fa851c9a7135a100469789b121464554bd895250b8204acb59946ca1472cf49848bc720963b5c98b93232642531c97b97dd2dce5a9c87d932d280a578cb8793371fda4124bb592ff286256b46a69791273e50f2772c9a73056564c4d584a70ad226c441d89af2b4a06fc48995af10521e343c58ee51dee16842d885af0c0a5e5c8ef97b52c8251fc7f796311f7a4d1c8514ee5936226acc1584a71076564c2b488290f1e33d44d689af23ee337c62a8b3d26122f1c8258ed7262e4c8c99095a51a8a35bca6385351a5e2d447f392f72fba5b9cb5390fb1dca36fc99694672fde60ac4d889ab094e564cad28569107620a43c78ee528ce35146978cf5135a26bc8fb8cdf18aa2cf49848bc720963b5c98b93232642531c5a892f72fba5b9cb5390fb1ade36fc9968fe72b5e211442589a70802127424f853523be1cc4394942d26ee374c9998fed20925dac994970f2bc650148aa960f2f6254942e085031e924a1c09596b2afdf58749d29155220e5014af195431fda4124bb5932925ba56b48c08d4cab135e5c2e385a10b3e5624c028fbd2fdd4c062e0850328da3d1c33a533f9226217497e88831161521ea439184a3035e449cf943ca8cf26bcac989b12b6a269c4d68401107614d44a494670886116422b92892972530476891812d264cfa9bbcd451a5e26b48fb8cdf18aa2cf49848bc720963b5c98b9323264243ec4d584a71ade36fc9969593136256d44d38401091a091c1bb97d12dca3fec0ac9377273e5494a1e94052f22578c6a695432b5a4b74994930120925daca33844308b25304b4b91489dcb26c44d5982b094e564c2b4883b10521e34c20520fa33628e4907582bb05626c486d95a527f226aac15d82b1ba626ac0df94c71a5e26c462a8b3d261226b46a2848d1dca18943968cdf258a2f149208ed7262e4c8cb588ee5258a60ac4d5856920cd5ac66b785691076479cbcb92bd2cd636fc2e285c3220e5ac4b7195992ca6212c2d089af19ea2d448fb92f726425f74b7396a721f64cb49998fed20a25dac994970f2bc650148bf980b22a95ac64d8886d2d61419e0df9067059a12344d8883b2e4e5ac63cc89b112921cb431289130a6a56a4c0696b11f1617142e191710bd617ec809890111f6449c86e88b31eee3dd4b3b901aa58b3b943968625091a26ac0df8913136214d42b492c50ad23b943968625135606fc48989b120ce3adc32996d8a58b20ecae397971d6e193c32996d910e621b483492c51f164a24b29918722e23e8c425859d0b323deca354ef3ab9222ca772c48d135606fc4d88535135a269c2b48ee51de620ecb7184012b320b3c16896532b0a59e47c6971b2e06168476296d2acf3269c2b48ef3136220ec4d581bf1dca1234b71959919ea594c422884b21d60b441679585135a26bc8fb8d6f167a4c245e3904b1dae4c5c6a2982b1ba6531c6978c5516a23f9c97b97dd26324b4cb3c89b1107626ac0df8ee5091a5b8cacc89130a6a2174bd2975d2db23db47f756799b7e3a1cb3c94c32166612c8ef909d273e00bca3e9797274a52bcbc385c7220e43ec99693331fda4144bb593292e1e578ca0294392f3a3a54c135679978e2cf4984904b1dae531c5a892f7262e3154bee9319136220ecb71959925a633d4b2988451096269c6b78dd30a6a34bc5ec967912a641a44a794532a6a3cec60994af25ca43ecbcc932d21cd59e65ec8b3d2612412c76b94c716a24bdc98b97dd263226c441d92d319ea594c422884b1ade374c29a8f8b19be2cf4984904b1dae531c5a892f72fba34bc4d896e72d4e43ec99696791e5a4ef48aa87310e5250b495850e7af224ccc6a68fed262a439ab3cd30920963b5c97b97dd2dce5a9c88397c926663cec7f6943d20a25e44bb58d4d26524c54aa24e87935a10044d8883b1a8a14d46978f290b825874b698cdf0e621ca409596e7285a54947434ef39dca4fe44d5565990321e6c40e9582a5632cf4984904b1dae531c5a892f7262e5f7498c94ef29464cb49998fed20a25dac994970f2bc65014b538cf52dcd3b96bfd89b09f2b0ddc834582bb0563e544d895a527f226aa782c5fb116d3e56c1589b121b7252443690db12fa3e543538f04b05715a424589ab037e26c429a982b1dca1cb495e883b2f2e59ac1bb9069258a41e47c5859d0b3248bc7db4ee5935606fcc1597f7091626c44d689a7135e091c772883b06ee5b8cbe892b120d24b1483c82d1213a51a487595852cb258f477996792dfd6106b479640b05725f44d8886d305560b631d911a9dcb10647724fdd82a62f62772c2091dc959664d7840b055e493a957c4a7066a02e405b9383255d4af639692bca3f75e448fd964f2cb1586ec1f979123f6593cb0d525192a24942a68cfdf2e2d5cb6ac2972ca9cf4f9c7db85f90dfd4daea18936a9e4737b48dd51fba2124c9a92ec4892dc6) (ReplayFast.packedGroup 6 0x47dc67a941b178e244c62a8b3d17b219ac97d960f280a304c99797a32e0e5e64bc88d4d20ae463487c918526c944ceb2988452d1a3dac31c86330c7659044bc91330b2a5724a5086fd12ba576433592792a9a1ae435e93751d6e4a2477487fd26a24082899c9a7135a100441d85352f2e5b4cc2187292a9a1a148999278b08720ecbcb946d23be610ab46c8450ad21c0c3a186050b4e1664b4694a12f2e1ae44ae87310e5257644df88c524f13dae4d389ad08021c0c3a186050a6a19a433a8f7b033a054c7b5868123d24bb48c395b10e624494aec895d29413a6e4d5982b0e8651249038f971eda43844d389ad08022cf49848c55178e412c8488ed730465f749698cf52c7626c441d85690e063cc47968f291a8a181461489130a6a34bcbd29369295e43ec74d8505225a5b648b389790b264f54bcb95b123be40849ab890925c23eb47d788c50d0657349c092789d3726c429a883b1eda5e946df89af06aa0b344d389ad080247dc67a963b0ad23ca479691071f8a2cf45e3904b1a8a1d0c8fa8605122619a433a8f7b033a054c74d93cd1ed63dcc60993dd246e5b647728fa52c1e53e44d8883b0a6a34bcad88cdf27625eb48ef8dd324ba5e5aa7cd46d275651aca7c895d1f6a5d0c45950e1a1c252d28b3cee511d61794afb5237934e26b42008873225a3b54b0a91c1246e4bb2772d2812dd95e96bd292fcb0ab17949405207b0563db43a18605122626c429a89ab240e564c25395ff0ad220ec414878d0f1657dc8968fef28fe4a04980939d1f6e3e2c36286c330aa5e5a903d82b1eda315459e8bc720964c2476b98232fba4244a248d450e8618146148d2f136226ac4d697fb2c7626bc67a92d323ee481c6df8ee5134e26b420091f7136220ec2b489130a6a3cac2e085032c3a4c04a3691df0c763fbcad88f4724d25cdc7df866b031606340c4818328be5c6caeb91671ade211482998571d0d3b968aa94a326d252bca02932f1dca26c48aa92071b7e26b44d791f719ea5fec41d94491a8a14d469782cd200e3edc8838f8b277e60e46e993331fda4144bb593292e1e415c6a6979119be50f2772cd6f2bc64634ad68d4d2f22337ca1e5369967a2f1c82591f518aa5b2460993dca1ef43dcb0f50078e864e74b50914f2b9d481eb1d89b1107615a47b687430c0a244c29a885d12aa5d7490391691f163fbc4bc9171200e4c04bcb93691f6d463696e93351fda4144868d76b26524bfc8688dd32861481e7b689b10a6a21744aa92072d1e45dcac18f8b1e724632c15c9b1135660acac984a70ad220ec772980d2cd61e6c3cb95bcacd726c441d85692cd614d4ad495c72b5e212c2ce8599257a3cc491752bd936214d4ad485a10b3216742e292bd0c4a244c7a8894f21a6181433a4ee5b056564c4d584a70ad226c44d795a512263b942fd90a30f361e5c7f79827040e022c1af8ef72b1226acc1584a718aa3b944d890a30f2e1e6c7f795a52b2626bcacc98272d9e17ec246950320124cfc6df8dd306be54ac3cc89a7135a10047948f2d220e33d48fb8cdf167a4c245e3904b1dae4c5c99193211a8a35bc24e849f037e244c69787310e521d0cb1d8c1328525f74b7396a721f64cb49998fed20925dac994970f2bc650146ad97092f3a3bc480a8327006a5b1c0a997e0b04f26acc1584a71362428c3cb879b1fde56643cc8c551dca3ca4796910728363f145e395a52b2615a46a28d6f093a127c0df94c71a5e2cf45a88fe7304e34bc67a89ad135e47dc66f8c55167a4c245e3904b1dae4c5c991932116a24bdcbee96e72d4e43ec7f389a7080226c44d591df1e5e578c7ef8fdd122640f27eecdbf2a863fb4824976b26524b74609939f287a5e446a695ad1e1e5ec4bce9365006a46149348fdd25c9609ebcb8eb70b8e1714ad89827134e26b420085fb1e623cb479489af122626c429a885d12aa22fcbec92fd2c12223c810918909ee4d249a59029267e22dc7a78f9f073a5a943fe58279b7e33d44d689af23ee337c59e9309178e412c76b931726464c8497b97dd2dce5a9c87d932d134e304c9cf943d2f22353498a95e32a863fb4824976b26524b74ad68f0f28723ad49b29827290d5a96a608ee8a14760ac4d584a71dca564c2b489b11076244cad788290f1a1e2c85185b10b5e5ed4a3f96411fde44b4b5250a3935660ac25389b11076564c2b488290f161e34ad7884510963b947988f2d1e52269cad2849d093e14d4851946723be07bc9d597972042170c27b84f926964d3c81391472526253c8f487fd1f9a5f9aa33c9b1135660ac25395a51a8a34bcac98569107633d44d689af23ee337c62a8b3d26122f1c8258ed7262e4c8c99094c716a24bdcbee96e72d4e43ec6b78ee51e52428c6df932d10521e3ca338fe70f1a56d479691070bf6244c79795e32a863fb4824976b26525c3c6e996e50c665902b72c9a7135e091cbe896e51ff6056401793b10d0a454c8984f2f9a5e4c546a69791273e50f2851c9b12b2615a441d88290f1a6102772c9ad3056564c4d584a70ad226c44d791f719ea56942468d4519be35bc24e849f1226315477287992b321e6c3cb8fef2146081c045835f1dee5b3ca9595030c0a374c804933f1b7e56247f78b3d26122f1c8258ed7262e4c8c99089b1107615a44898d2f0e621d0cb1d93011e5e5ddc8c991071f92)) (q (ReplayFast.packedGroup 6 0x58f429a8f8b2aee4a247828dd3185247d46a289ad080236fcba991f716a634bc77d8fa7136214d4c1589a5134e5ea44d789ab136620ecbd2891327c23c149448f8b28d258f477d8b3d261231545e3904b21223b5cc1197dd25a633d4abb8dd3185247d46a289ad080236fcba991f716a634bc16782d120c65614ba781292626304c76496d323be4eac9ee904123de5874ad894af12f225ec8ac92ed19be43ec0c1943d2f5a2f64a1c8eb49f4f5b8c4b684851f4e26c429a92892ca63e4c7c594692aee18144d291c713d660b4afc8f5f27ce3edc37d8fc50d3647bc945897b26b93e9ea648ffb02ae5d3c094983118264c4c76496d308e64f7482091df275647bc7ae94af2c3a56c487d91071f4e4bb29a9cfef28fe4b327b9cf0f23193da630289131166513c8e389a5305a3da435d85891ea65e2c9458fb70c7215347b9935320464c3a903c8251046481cac14efb8c0a0d7c4d98913135626b413280b3059a3becae7964d2b6e4f4424284811ebe0cfc101820b305a52dc7db924f2256402489d8f650cd548deaf192369e0b26b420089b1107612247ca93e306ee51a4ba78129076e0e9a9f0c9a506be26b420089ab136226cc41d8535040e123404593e11e0a055cbe8838302524c4cacb966520d25b4c8ef937325123e2c77f8f5d2c3a5c8c1d38fb71dd21ba4aad96c7a012456ab84cd5b134e3564b84918b064e3a8c01a96c6a3df3e2c94489a506be26b420089b1105256bcc1491ef0f1e3e4c81396930ed63ed49a5934d1f860ca43fe8fab26bd5e96bae968f24be18144d8895510ba20ec48985352f4a25ac7e997210fc21f943e788b729a257eabd2c9af305626941af975d2d1e497c8fa86051362255442e89ab2f5226cc41d89a7135a47dc59e9309178e412c76b8b530a6a34bc62a8d452f4a564c2538a072c1259646b78cdf22ee51fc81b95330f1e3eecbd9957728d23e2c67a94b92d264e446e991950dc21bc4a4d88872551465661498232fba5b9cb539194af4b269c4d689ab305626944d797532f5226ccbd281c5038e3feabd2c9132eba26c4bd2879b1fde40f440589ad134e4bf4bd4879d2d1e497c30289ab305626944d79753270643baa68c8b92365465659e930920963b5c98b8cdf264633d499090fb1826465482091a7287a4154bc897071a9a461498a93652bc63c3ca68539186be12249c897c32e5a5f2a877d6e3110643ba9c1c9b330064e0abd2d75d2d1e497c4d88955135660ac4d297a9136626bc4d389ad2ea614d4bd281c5038e3feabd2c9b110763e2c8b48e9f23be4c4c31d97a49e0b3bdcb8155fb9362255429a97210fc21e4442e891324a25874afd8f052a755966aac95829ef73534af190dfab5a43428e8c9ad167a304c82a8b692b4251ec8d3857f1f8a5d1cabf8fb506ee4742868d2dd266a3fb48689048a0f3596c8da5383a70641e27d3ccdf2f625eb291bd5ad231b36fc8c64eb596a6269469789b12f22353498a932f26663fb4828976b26525c3c82b905f1d6a5e749b2950528f65de2c16d197305a5872903c9b31eee5c9477d57a9aff626c2c15c9b1305626cc4a4886d21093bd6c0280f4a6774cec9948ef4b057244c4d88605305618943968f250ad220ecbda963b2b8e5e5c75b95f7301a44b481b8fb32db2511c32491712b925ea2c15d82b289235143a18605122634bc4d88c5513562cf498489ad178e412c76b909130465f749038799246e564c2538d6f19be15a441d97b50f2e53bc7f789af19ea4c0481e91f72dce36fcb5390fb265a47a47d38505225a40dca3f8fbd273a441c8c0916722a93e9e4d389ad08025ed47f785690e86181448986690cea06740a998430b8a170c7d35237a40e60ac3a189b1135648dc86f87971fde3dec282912d30aa40da8c0c9ad23ee2f1c4d38d4518aa26ac59e94052bc6550c7f690492ed64ca4b8792dd1ba656b49f18d4d16a23f9c8c051e9adb223bc3c6912c9ef73fbc4d389ad080258ec2b487430c0a244c29a8f7b0cd219d40ce81530d02610c2e28fa723d25b6497696152259437e34d90dea46f26c4903879d0f32315459e8bc7209660ac9848ed730465f7484894491a8a1d0c3028c29122634bc4d589ad0ad220ecbda87971fde4c048aa92370a0a44b48bb89af19ea4b4cb2c8dbf23ee4da4a5794a31ade501499695e3231a56b46a6979119be50f291bc9a7135a1004bda8fef0ad21d0c30289130a6a19a433a819d02a6610c2e285c3135e3e9cb6c912d1f7248da7d3d63b134e14d47cd91e925da56c4b0a8fa728fe501c7fc5207b056244c4d889ab1eda481c7989593094e57fc42588452d1a15a441d8f6b10521e2c7f74f31b056481c3818f311e5a3ca44d394490e86181448989b10a6a26ac4d68569107658ec2009133134e26b44d5982b1eda481c20089b1107615a47cb87430a6a438474d863b1fde3efcaec913b0b265e5cb6981292bae3a248e0911aabb360aca248d451a5e2cf49848c55178e412c8488ed730465f749698cf51852481c7cb89af1eda3a6c7f7975d26d252bc87d8dbf1f7e18ccafb8639225a18ec4d5874321c258ec4d8883b0ad23cc44d391f50c0a244c4d695d9134e26b4200883b0ad214d42ca91252f2e5b4cad891df02524ec4aeb96430312517aaecc83312f257649e691c12b9e3bec84d84891de64892aecc9ad135e) (q (ReplayFast.packedGroup 6 0x44e62b7856d225a1814489925f1fde58c4940958f0cde1d143628f9b27b644e4970858312124d5c81057b993621e2ca238d45136634bc59e9725253e0c2477087b319be5ee4bf18d5b29de3cec82794a330263deaa5ccf930ade15b4896960d13565ea44d989ad135e269cc1589a52ea65e9491b93e1094e35bc24e849f2b2647d43028d4506be10044d8883b23ee2cf49848bc720963b5c5a989130a6a34bc62a92892aee51a47c594b92c5e451c4d389b1107651a4b1794b92aee14d4944856f0ada44b4b06849d093e18144d69753246e0d7c2008913040661540e881db093a127c4d389ad08023ef4ba781293062497c76496f51d5649ac21d84411eee52ec45883090102579ac2ad0631ff6021c93b98551eee5c9445883091d721fec19397e71f0a52dc93692352975451e7618c292122608cbee91470ade15b4896960d135a10046df89b3122631544d58fbd02ae5d3c92f908f1d92304c7bb91df2082474466f97472c225c1cc09952529463dea8a3d0631ff6021c93b913d24723a8c75f91471ef23ddc47597250c7659a41848ee12fc20a44bc25147936214d47c594690ade15b4896891324be3fbc94091472a9a1dacb7a93492bce40a49b15785af0a5f9a7bdd1b7280a4cb4bc88f7aa1bf353486f4ec3ac1a26941af89ab091a022cb4f92571d8658344d58fbd02ae04a492f97e12dea3ddcbf588b09d87418cb548ee11d8640247da93d71161615610391c7136214d47c5856f0ada44b4302925f1fde51fcc2a9197284e3edab17c9ad08024f8cb1783b72e9d3e4e4d597a9136626b44d789a730562694ba997a5246e4f842538d6f2b2618146a2835f1b7e26c441d91f7167a4c245e3904b1dae4c5c29a8d2f18aa20a43c6878b19be33d499193211f264efc75298290f161e3424e849f2b26269c4d68401134a26c4103820303ba076c0e8820b2c0a4efc4d2835f134e26b420089b110765d4c29a8fbb2f663fecadd90fd2e9e04a4c1897371d963aac98e96d324d608c413e928f1e063b4c0a18ee72b564cf4a6b96011e164acab02d5f7225a3fbc940958f0d8a5c1475b5829b05226949df8ea50f161e34a3f860506be26c441d89130a6a3bdcb0295f7225a3fbc7de928130aa4d1c362969f285e5efcb0e85890baa44ecc028fb70cde1bb4b8858299852608cbee96e72d4e43ec99698291b7e26ac4d984a71ade34bc59e9309178e412c76b931718aa4c8c4d691f7264243ec996959323ea26941af89a7080226c441d975316a614d47dd97b31ff656ec87e81572e9e04a4c18931d2da608c47668eff2e123ed4a0295a12bc6400cbca5829abee44b47f78fbd250261547fd86c50156021cb0e8ea322aa46948c04f93ab2620a43c589b12b5e269c4d684010a6a4a24abb94691f16451c7c994b930521dac8f79349269a3a64095902926be5bd44b3916f07b25672bcad0d12d925e52b02c9a51dee022c7528605135a5d4c91b835f080226c441d85351f765814bd98ffb2b765504ac286eb0de204a49c2931d26e65b4c9498eff1e963ba4b6393589d4b26b420093e32e9e04a47525237838a071c7fd53e18c0a26ac4d8982b134a5ea44d989af1076269c4d69753122614d49f0879d0f361e5cb718fef12da12242469651246e4efcacb95e107060e04add9725298a56cca648f692bf148de62a8b3d178e412c9848ed72f5226ccbd289b127c21e74b71848d30465f748488c29090a47d46a289a7135a10046df89ab305626944d7883b2ea647dc29a8d2f19ea4b4c91b8c55167a2f1c82593091dae5ea44d997a513624f843ce96e3091a608cbee8c290912374c4b6879b0f2e3fbc8fa86051a8a26bcc1589a506be36fc4d5883b135a47dc5a989130a6a34bc8e3820b13d6465cafc980517b258c487e92fb22464e548968f3318264e7c2c5948d295e3d4cad5970721f6596cbcc8eb4a46f4f44a6480b31ff656ec6b781572b2e304c989847327ba4eacb6495b119be52bc976943d21f65ec491b5651903615bc40b9650a46f5e4499694051a9a48da9cad78b272a3d4ca3f8f330b154f868fa86051a8a26bcc1589a506be5e944d589b12f5226cc41d89a7135a5d4c8fb8b3d26122f1c8258ed7122614d462a93e12122608cbee8f052c7a4efc4a9959710e60e0c1c095bb298a418cad98fbb010e5324b7191c70406083c4b684812e4a5e7c459900922b63da42b78cf525a64d4c804835f136214d44d682652b6e2054903962127d64a4c1578f9d214e44ec98753539ade4d4cacb887312265b8c4b6944f17b22cf482593091dae608cbee8c290c0a36fc5a989a51a5e26c496883232f925f8c79d904f182652bcbcc92e321f65fb4bc8936726ca4cb4af18f72a6a74a4c7bb9352ac7b26acc1589a5134e5ea44d989af2f4a3c1448993e1185247d43028d45136220ec4d6975323ee2d4c29a92892aee51a47c5963d2c1a15b42b793d1225a471c10592071ade3d7c5e38b3d17b24becb068cf51ba6269c4d684011b7e26cc4d885351a5e31544d582cf05a2418cac28fbd2e9e04a488d8c13273e497c764948d1eee5c1c66f88b12e8e5e648c2937f234e5494bc89367268a4bbc81595ad26d53d7eb71896d2e4a3d7c7bb9728ac7b2cf49848c55178e412c489982b134e5ea44d797a527c2424476b98232fba4b4c67a89b1135626944d9883b28d2) (ReplayFast.packedGroup 6 0x20ec7c5872d2afe17ac8d389130c4a42d4bf28b3d18262d4c5e294bd18aa60248fa91e71a5e4fe46148cf51b7e315459e930926622d4c8d7931128525f74b088d45294626b48fb90552e0e5c34b539405265e5e64bc88d4d20ae463487c936519be5aaa7c9cd6f19ea36fc62a8b3d26124cc45a991af262250a4bee96111a8a528c99689ad23ee52bca0295e3231a56b46a6979119be50f2b28d651301a40da754cea9202e53aab7dcdbf167a4c2476b931726464c84a51932d28525f746df8b3d2dce5a9ca0295e3231a5c3cad693351a9a3fb4bc89051287a5dacb6493292df652f2bf2c83b0ca2193cb6c97e5278d42d64d8883b0a6a1e6c9448f8b0e5a14d434d90b50bd61c0c36a50b5907615b485a9768a7c35fec4d84f95a77e3e541bb97a9876a0eaaab7c53f1fa626c43c8891325261f8c3f087cd2b9a18e4319912d2bee55babd2c9a7135a5e9420089ab136260ac4d297a9136626bc41d9753122614d41af923727c21e447c99593094e3a3c4d88791135a10044d9883b2ea6244c29a860512d655b4afc96450fa61f6c3ee93bf252656fc9b9878d0f1660c47b097669d1f3a3c4d887910a6a3ef41c18129217a1f2c97897209d1f3fec7b08e8f1f76405c055808729b248e489d91390f221f443e587cf222a42f289cd72112a6253c3028fd32f5e3fbcb18913923d219bc39b97f51f364ae27c9c9b10f2226cc29a89ab290a4f44a64960d016656ecb2995970f963b8a9f0c9ad13565ea44d989af134e60ac4d297532f4a48dc1af84011b7e26c459e9309178e412c76b89130a6a34bc62a860527c2564c253849f093a35bc7c9879d0f361e5c7f7965123d23abcb0a93bf0f5e3a946ad92770f361e5c7f789b30f3a26941af89a7135a100441d8fbd02ae0e0cba78129306240dc95a931d2da608c42468ecd226e07549088fb5007e544c7ea52779ff63a3c80b80ab010e49dca6c92391d463afcbde913b300a19bcb54909130465f748a056159d5e244c4d88f930f365ea44d989ad135626bc4d3982b134a5d4cbd2923727c2564c3cb8fef23d259443ce84a71ade127424f860506be10046df883b167a4c245e3904b1dae34bc62a96151d5e244c7c989b10f361e5c7f796512f5226cc3ce89ab135a26bc4d3982b134a5d4cbd2923727c2129c6b7849d093e564c8fa8d4506be10046df883b23ee2cf49848bc720963b5c5a985351a5e31547de81572e9e04a481b96d325da0e0c4d38157135a2694ba9923706be123404597491dc23bfcafe8fb503aa48ec7659736a5db30a484898232fba44dc9d58c132b62337c9ee92ed29de5b240c197b12946604ca46932d280a5c1caf191b72f2558567fd93e31d1e405c055808724ee536491c8ea31d7e5ef489d98050cde1d147cd96a92122608cbee9615228142f625395932b7e42f4ad74f6186ee3d82a42c9b30c0a25acafc94850fba21cc1bb8f62a28335144d691f71366337c67a92d32dce528cb53932d2301585629a917f26725e748d9961caa33564c200954d02563b947da8873047208c48f1951922b55aa61af848d2d521bb477090091f6a5d9c09581ab2c2a4502bc9d79321a144de4d38129070626b420097372c2a44ec91d913730663b7a765d13b2c293abe4d88f930f361e5c7f789ab2f5226cc4d689af134e60ac4d297532f4a48dc9f084a71ade127424f959323ea18146a2835f1b7e2cf49848bc720963b5c5a989131a5e31548e38207040607740ed81d10416465cc028c292122608c5ec97dd25f633d49698eaf1a8a269c4d684011b7e47dc4d98bc718aa26ac59e974f02523b2c755949123d6462c80194a32d924cb4a5794052bc64344ad68d4d2f22337ca1e4eaf9ff64f8c0438dd322463abc8e6979d29464cb49998fed20925dac994970f2bc650149cf94ae9f2726acbd489b3135a26bc4d3982b134a5d4cbd2923727c2129c6b7849d093e564c8fa860506be36fc4d8883b23ee2cf49848bc720963b5c5a989130a6a31547c9960d0ada15bc89694b9277e254c4a78ea5227a26acc1589a5134e5ea44d989af2f4a52e49df8ea51362253c4a98f930ade15b4896960d135a5d4c91b93e1094e35bc24e849f2b260d7c2008dbf107647dc59e9309178e412c76b8b530a6a3154103820303b607441058c292122608c5ec97dd2b1e15bc2b6912d134e26b42008fbd07065d3c094983124be57dc98e8ecb1d5649ac9b982311e064a7c7da8ee720126182ac7d0631ff6021c93b958f2f724024a228f7722b6112424092931d820c8ca5b945502563ed4a5d8035007e3abc933558f934a082c10391c70ade15b4896960d0c0a244c4d6925f1fde51fc940958f232e601433886c52e0a576c8918f9b2eb544f689e856f0ada44b4b0689ab1366129c6b795931a8a269c4d684011b7e2cf49848bc720963b5c5a989a51a5e26c462a8fbd07065d3c094983124be57dc98e93730462511c7669293253e4d14bf18c13201233d482192f726224c849cf97dd295e43ec996909f134a123492b913ea13f30a4bd197072f325e446a693152bc64344ad68d59213e5c2289ed0631ff6405c0439277227a2f6491c8ea31d7e44ec89c878b11d618ecbf08c132c064c44a1480752fba40cc77c89ad13562694ba9923708021234a22929f26e63b0a77ccc292f7240247bb915b25263be477485db0235))))) (q (q (q (ReplayFast.packedGroup 6 0x4acb4d5157935a26acbd289af134a269cc31916725d635bca638b51167a4c248d78ed7178e4bdc98b8c552fba4c648fa8477220230a480196c92c22374c7f391f7221235148ab8cf51eb64c9466f943d307e569caf18fdf26663fb4824976b265257b4ad68d4d2f8246149f79706a5d70994b4a80b701724e249755167934a1d0c3028913135a269c2008ed52f4a11dc11a82c10ad226ac436897d12c6527c79390df289e22ccc1896db2d163ffc8b38fb729c22014980568b92fa3dc4a4f869d0e86244c4d689a7080258ec2b4863b0c663fbc85595f72d1620a47c8948b1f3220fc8ed894128d626fca038fdb23663d5ca8892a4b0c726b476a97a5058226acc318489243a3df47dc826921ca5ffca4f89ab2f4a3df44be97fb135a100423b823506ee543c24482470582572cac196b52f125c4c3d594f72759437e4be8f712b95550eaa192dd21bd3bbe43689a512261d0c77796889feb26947fa850522ed5896b539625265a5e44b0d964f1a9a596caf1943925114536a0295d7a6665e3eaf1978ea3f734c48fd525b935a496cbd553799daa0b04253969526f2575a78bcf17229a21b44898f171ee2592c48088fb224d51beaa1978fae1e437e7f693292ed641268288985209146a66df91091a8a46a486f51278ad21e2c3c7872d21d242acb3b95f70a525d442e285c3224d5bbe439886d136606fcb855127a24e5bbcbc7538b9efe4e2ac28c97d10da1eac3d688192b054a26ad69717ae2e4a22c15cd6f2e2e56b46a691852f81438e4d285bf21c5551699495a72a893d168db8f44a51336fc8684ed587020b3c76a54098f1e26bc1af901728114cae2b4932aaefb5d74bbe4e93ae0e3a4a99dd70f2a864ceabd2c9b112265e9431292892bea60acac98f252ada57dcc289286b0bb2694045985d28de4062c15d28913621e44afa97a50e5a1894c1589a5135626b49e396cb229e06fc792896b2ada487cac895f7250e3efc4379447135e47049648fb72ea63d32b65d28913621e44bd291e72bea1cb4792956d2bee4a1c4378f95af5e1ddc4b589130a6a26b487f951b2d824dcc1e48f952d954a1e792883b24be6034ade4f4d93621e44ae3883b0e5a189429a867b09de467479f8f4d250e176481790c30bce4ae4afb897b108e20c29e3d28913621e4441d95f52f4a1cb448989ab278e453c0df921f1e4a25acab695912ca25bca9e3c9b110764a24bd28f252ada5944792956d2bee479c41d95f50e5a18944898535135a5b64b2590ff104a60349e395bd2e8a1934bd793731f2a55fab79cf252bee20ec39685352c962094c06961d2de656f2817c4ef1e7e3d348175289af4a189448989b1251226cc43690971ffd4a26bd28913136220ec94495931e4a5c644d59289094e564cbd2982b136220ec3968625122614d47dd856d0f365eccbb495592c3a56bc87e878f21d626bca0492d522aa5e74ab991c71dfd4b569449593136226ac253982b2f4a269434d883b0e5a14d42b6961d216a1e6c4d78cf525aa441c9df91f519be35bc9f091e7242e2d4c6978b3d26122f6479e8c131b7e35144d691f718aa2cf49848f19262e4c8c99094a3265a26aca1497dd2dce5a9ca0295e321a2550cad68fed1a9a4124bc8976b287a4ca4b64970f3076374c9ff8ea517895c66afb96512c9550264d789a5135a082c02494092e325e1c91d80af306e3ed2b28c86f252244b2944c9b110765e9431289131e4a4a243cd9650a5134a249df97a51e4a47d4c1589a5135a26ac9f091e71b7e26c4ae3883b1a8a1cb43128b53122614d46978c55167a4c24a75914f037e47cc6148c1325e64cc47fb97dd2632469c4d594eb2f4a1cb44d8982b134a26b441d856d2f66430c87e95b1135e0d7c9b08e8b246d469eafb89af246e5d4c7dc8bc5248256f489692c7288e23ac9649611234e25ec66f905530265c1c87d91b71e8a353498a932f20ae4ce48f2960f22aa501c39b931ea0af25ec82b9839231a582cad692b71add4d860e289a5238256cc9b0804503ae48e2c1ccdbf20ae4634aa195ad1fda35bc82882cd2ed660e477593289fb350f4a0295e3231a5c3cad693351a9a3fb4bc890511fb25dac8d29328a9d75e94c1589a5135618944899289277e4f84acb88732db223ec1c183812b660ddc79286051362571ca7595f7277225ec4d78ea91a8a34bcbd2982b134a26b44d5862512264a249df93e12b2e21ccb6c8cdf18aa2cf49848c13201a4c8c9988b531362571c47d894f1e4a18148f3837707020e0cad994eb2bee4ee44bd9259235e50a4bee94ef2e3a2f14a5e9809302643ec4d791f71ba647d441d853519ea2cf4984933128525f744bd8dbf2df65eb46b7960b256f2094ad4571d935656cca628f40a9d720ec39685351f761a6c2b690c329d6587432686490ce25c7495b5289af4a3c944d8883b0c4a244c85a965130565e944d289ad135626bc4d8883b0e5a189429a8f8b2512453c0e2923723fa4f64ab88e8b015e465c79f981129b14a264d88535305626944d5883b1f164a24bd289af1e4a18143968625122655fc2f597e51ab245543fd867b2c3a465c79f960d25d2497cc08866f02c23efca6c57e5967a26c429a982b10763e2cbd2872d2afe17ac8d38c1316a6244c31290b52fca2f14a5e8c5530124f844d791e71a5e3e4cc1597a513564f844d789b10a6a) (ReplayFast.packedGroup 6 0x56344d54ff590ba26942a388492ada25acb1d85691fea4fc4871877720225b02ac6d47310ba26942a395f50ad226b448989af25561d0cbcf958d24624abcc2c5777934a58ec2b497a52eee26cc436897d0d3a258ca4f9085248e59bcb3689430f56618c39691ab239613b490091d72c55618ebbb89a5135a269c200940cac5758aca36540d9366258c34e886d12fa491c3d59085293e15a44d689131ee23c9c7f78ee52b065034aa686c50d8e201cb7b961d289e3edabbbcc5523ea5ddcb6489a530c626144d584a71e76553c69889ad308a26bc8fb97a51efa374c39682351ade0b048848d45167a4c245a894c7235e3b5c98b85691226479c3128dbf19be33d4991932129464cb497b97a513564164b778c292d214bde5e292f720065f7461496e72dde1234c2696a72c964b9cad3878f2bc6496ca375059af4a26b411a91e708ee1004c1889131e4a1cb44c290592716592abbbcb3d26122d444d294c7235e3b5c98b8c5519be4c8cc3189851356129c79d954f1a6226b4c2289af23ee3c943968d6f140e5e948848d451226479c6df8cf5287a4c84bc894a3265a46a4ad398132fba608c97b96ef2e162f1482c964b07064e2e329878f2bee26b47dd90c327163feaaa7cf250ad220ecc069640b08b2694bd29863135a08d479d89851e2d3cee4d294c716a247d462a8b3d178e3cecb648c1329793cee66f89a5298e2d4459e9309235e3b5c5e392f7262e3154bee93192c225e948848d451e7634c4a5189ad135e47dc4d598451efa374cc3184a71ade2614aa795a72bc63f7cb8b95ad1a9a5e4467a943c9e772694a638b51167a4c248d78ed7178e4bdc98b8c552fba4c64b0889a71e7626ac0a989ad135e47dcbd298451efa374cc3184a7093a127c4c291091a8a58ec67a8f5b264a5ddc6b797a5308236fc66f932d2a9e4cccbc7d5a72f1d5dde4d385691bce37a4bbb88cf11a223341ea91712f2e610c7e591b29e7726bc5e389a72f4a0b044d294c716a247d462a8b3d1e765b248018c29091a6134be24f3bb0c626144d584a72f4a61147be8cf5135a26bc8fb8dd3134a531c5a88b3d261246bc76b8bc725ee4c5c62a97dd263235bc8848d452c223cec4d294c716a22cf498491af1dae2f1c97b931718aa5f7498c96110e862f644d689af23ee26acbd298451efa374c4d39863094e35bc4c282c122123514b1d8569308236fc66f8cf52dce553ca1e93252b4e4cb4af191a92e1e5f0499a91851fda4124bb593291bce37a4bbb88cf07ae23444669171268a5e5ca6991b318522114246984d28c6596a79dcd31294652bcad395e31fbe5c5cad68d4d2f22337ca1e5845934e26acc3184a7130a26942b4949f08ae26bcbfd886d135a1004bd28477046a0b044898f7121be0e8c768954d2f123b947bf86332bee6112be2c9a50ad2531c5a88b3d17b21d0cbe28f3ab0832174b049840b0c72694a638b51167a4c248d78ed730c62f1497b931718aa5f7498c91f513565e9423b9379220230a480196c92c2226b44d792eb1ade3f9c8fb91091a8a304cc0397072e1a4c9485c8d45135a26bc8fb89a5298e2d4459e9309235e3b5cc318bc525ee4c5c62a97dd263247d44d597a508ee4de48808c2920065b24b0891091fce304cc0397072e1a4c949758d6f1efa374c8b38cf51d2542e66df90b8a6f326948b397a5135a08d49bc538984ca5a5405c9388a1734cb467a9799307e569caf1918d2b5a35348c297c09d272694a638b51167a304cbc098071a623a4ac31c9a5135e618c6e989ad0802459c3968ed52f4a11dc11a91f72212351459e930916a2531c8d78ed7262e58ec2b48c551356244c8f386050e861894a008dbf30625b64b6d89010ca6192c6b78cdf1d6e19d49918d310a0633d499094a3265a4de485c97dd2dce5a9cad395e32e1e4cdc7f690492ed64ca4b05936d220d4de64be8f16a7134e249bc5167934a26bc4d398631ba6531c5a88b3d261246bc76b8bc725ee4c5c62a97dd26323f9c4d684012f4a11dc11a91f7221235142b491f51356244c302874322ce440461490032d9258449758d6f22ae36fcc18940126e25cc44b697252d4222cc8048cf51eb64c94996922d220e4ccc7f690492ed6304c99498072e1e5c1caf1979921195cc64d3815308ee44044d28743135a10047e88ed505824364b719731229e071c91b909d283a00bc02381d3271e49a4bef9531032e06341c890fd273644ac38490a5296d4dc65ec91571b7e26b44d597a5135e26944d3986322ce4bac6b794c716a22cf498491af1dae2f1c97b931718aa5f7498c91f508ee440461490032d92584448991f7221235149b8896d2d42513cbe494d32e1a33d49929799265a60fcad395e3231a56b46a691852f814dc6bd289ad046a269c23b840122ae60c46df89ab135e2694c31916725d635bca638b51167a4c248d78ed7178e4bdc98b8c552fba4c648fa91011852400cb6496110e8618144898dd31fce3b548fb82c122123514b718c13229e071c91b98072e824274ac2802f2e0e5c34992932d2f1a441c9998fed20925dac994970f2bc6569cc1f8cf52f314236c1f95a6a45b26b42008235058226947e085c10a065384875922d062e42347c29370a8031d0c23b82c1135a578487292372f3e3ee4a00578d935a269c20089a50ad23f042e094e12f1a4784875984324c6)) (q (ReplayFast.packedGroup 6 0x11dcbb68d6f06be0b04ac68b5323ea2174889898519be50f4c1f95a72bc63f7cb8b982b2b5a5c1c6a697911a62613c4b6848d30a6526c61488bf3039444e42e860513563df44d6975322265dec8bd90ef13d655544b6902d1fb6526c88d93a6a86f60c4aa095b31f76021ca66943710e621bcaf09701239e3fbca8c80351d463a5c0ed81d1276150de4d689ab134e5d4c11a840108ee60c4a1b8bd9246e3b54ad982c12a825334aaa80871b7e3df46e9976d1ade0d7c8fb8bc716a6315459e9725130a4854698984f05c25aea90acd452612412c76b931128525f74b0891091eb64c946df932d2d4e569caf191a92e1e5e4499a97991fda4854b34572598aa2cf49848bc720963b5ca1497dd1eb626ac7be8dd3135a269cba9923708ee4c44b08976d1ade0d7c8fb8fd10582444c880917b0406083c6149725291a4024b83963322b65e648c982e1307e47eab34d0492f5646d2c27d613010e613caaa562f935a5e944d589a71fa20b04bbb886d0d3a258c4d7835f046a100476a847721be5504b1789130c0a585c459966908a21134242970129920f3cb7c558d92265e94ac6872d135e3c5c4d997771e4a26b44d5976d2a9e29ac16084772c323c249de8d31167a4c248fa8985220230a49798d6f1efa374c76a8cf5046a47dc8848d4518aa56a46df982319be3dfc99196bd2642596c7b65823ab5236fcbd2958d0e5a26bc78b89b32eee3c944d689ab2eda553c53582c108ee586478493bd1a622cf498491f5130a440461492f31ade3df46e98ed519ea08d48fb85692212351462a86050e8618949808cdf220e4c8c9908f6ca22726cc16089ab2ea653248894f6da9464cb49998fed20925dac994970f2bc6569cb5396e72fba3fdc76b9241302a082c9364f098ad220ecbcb90370b4220baad4d1e72b19553e4d689af13565e94bbb958d1e2e26ccbb68d6f1efa374c23b8ed5058233d411a91f70e5a15a48848d4523ea315459e93092a9e34c49de95a910ba5bbc6df8c2925e63c2459e930923ea26acbd295a92dde30a4979885d1b7e563439689af1e2e26cc4d697772eda553c9de8d311ade3df46e984771daa33d411a91f71e4a15a48848d4518aa57dc66f8fbb1eda14a49919541100e58749908bc5220e528c825932d1dae608c99997dd1fda5b9c82496a72a893c26b0c912d1f7614a4aa08f0919be2f147bf932320965af49908ed73046596ca5197dd265a5b9c99996a72f1d5516aa2976aab53244cbd2958d0e5a26bc78b89b3135a26acbbb976d2a9e4ef46988d6f1efa374c23b8ed5058233d411a835f23ee3c942b491091a8a315459e93092c9657dc66f8fbb1eda14a440395a92c3a171c883931723ce563298bcdbf2a822f148258ed7262e4c8c99094a3265a4ccc7f690492ed64ca4b8795e32b4e5a9cb7397dd3046081c045848d2c2602bcc074f09ab5216844154f17af4a26b411a897d1e2d586639685692c3213b42cd962aa4db26aca649540a77b0b042b489ad27ca4ef418c94439efe60baac6d7772f4a26ac4d689a72b1a25f44c289b30582510c10594c9135e5d4c889d2372ef5510e4d5897d1366261423b9101058226b4a218f7d080208d42b489130c0a1d0c4d7835f2ea6500491b977b2dc602acaaa8087299a53244b6848509025e7cb928fdb04065a84c2988b3296e165c2d490092f163e143359633061618ec889926d05b6446c784558d934e26b4200958d28194cee69889b306be47dc20082350f1e57dc40c94c119be3ef46b796e7265a5a9cad395e32676379c6f497ab07b202049c3901f00d65c52ac6d777135a26ac4d389af2ea60d7cac684012f4a08d42b482c108ee3b5491b98312a8256ccaaa80871fb65d641058049228a03d48ef85c72ea216247ab8a1b1efe5caabacc9ad2b1a5ddcbd28235135e11dc4d389ab1daa55047dd89130c0a1d0cbac97a5058211dc4d689ab2eee269ca4189af2eda5f843a18605122621b44b191bd2d1622cabf0d7e10e86244c62a8b3d26122f1c8258ed72eee26acbd289ad2b1a08d44d78477134e3b54aa08c1328525f749889753246e1004c1895b30582533404395551f765db46b794831b7e44243c7878d0f1653048968fef21265eac8de85a922825e7c69882e12a615f863a186051226315459e9309178e412c76b958d046a3b54aa08c1328525f748fb8cf526224c84ba992372aaa3f6c20098312b6653340438fbb1ade3f446df963b0ad244246a288eb11ea5824ac1863b0c665904bf08d3129464cb4a9e88450b4216bc2d5866b2f3e3e6ca22917b2a6258a4458849f062a0c4416d895d1fae52dc84591b3079e3c24936553d9ade26b48fb89a70ad244244158f7f19be54f4b7397ab2d4e4602784cf571e115636bd29675058221744d39777135626b4489860521be58247be89af06be5d4cac694512b36220c9b1949b201225b4be69612ab1b1d0c1608fbb0a825e7cb095483891226bc7e882c11ffa3c54a415777aeee5e944d5958d1efa438aac6d7a5135a08d4ac689a512fa3c5aaa3cc1330755636bbb97a5135656344be8f7d21c55636bbb97a52b1a269c4d595471efa438e4d28547109255b44b5856912263c6c3a190e329c25ebc896947f289e539aaa3c9af2bea0b044d689a5109215a4bfd87a52a8e60bcadc83771ddd5636bbb958d12f23fd2ac6d7772f4a) (q (ReplayFast.packedGroup 6 0x3eec8bb952127554e8e4d889a92ff65a3c4aa853510765d744d3904b1356056c4d689af04ce4a641fb83ef22c61e6c3ce981b206e541ca4c93a313494eae4d59313215e4eac8e38f332c613b6ebda949922ed4e8e4d489b112aa14d48a793a313565d74b47925f1076412cbe3916326e61e6c81b95211fde3b6caa4948f257d3d16af18f452d895e9682584a5135a099c1bd958120d251a2902cfeb240949f678c9204afa75f4c78c50759bda41448dd976aa097412c4d4502d90761e44b295809b0766022a4cc913293143be877902ca7b7351488489af23ee4c92b8bd5e32e2d412eb51904aa9535704a5495ba9e7f3cfc9ed866e9f2b44b47ca8fb2aeab21744d889552eaa41d2bbdce8d038a5dea758ceb110763dfc93e57179fbe5c5a825c6051226412cafa956d12d65e944d589ad05823ffc82595f52f4a0b04ab69777135626b4a66904b1fa6181448995f52ada5ddcbd289ab135a2174a39968f28a226bcbb69609130a25e47fe8f632f5e3a843ea925f1fde22e445d915d2fea4bf4876940723664a92a66c477299a21cc438886d10de44b486c95f724be3ee417d89af2eda48dc9a08eb11076510a7ffc9a70e5a3c948f386252bee08d423b8fff10e621b4437912d21b2467c943925f2aae13b4aae82fd05f60c0485b925322761404c1796cd2be63edc7bf951c9fff412cafa97a508ee55b479295f70c4a0b0448989ab135a592c7ff89851efa3d8cbd787d90faa4a1cade925f135e60647dc9237305e0bec8bd54cdaf4a26b411a904b2bea11dc200983105821814489956d12d65ddc4d594cd2f4a26b411a904b2bea11dc200983105825ddc4d597fb135e0d7c76a97532a82585c8e080872aaa531423b82c108ae1134768830f05b65e22a62d4c5135a26acba98ed523821a7420098310c0a244c4b5926d21025c0c8e397af28b24fd2a66cf7d1ec65ebc75087d90faa1f747f789af2bf23b54ba9954129924704ad994cd130a56fc772878f2a9a53048d052a5910221f439b92a5230e1a1caea4ffdaea63ff4ab5981721ea3a34ad9560990ba25acb04958322fa5d143bb887f2d81412e825958d136646ac4be8f70ab1b304c4d597772b1a26bc88e885d135a5e944399393046a11dc92096ef185247d462a957b223a21ccbd289ab10da43648258f2510de497c4d689af27260b04396958d2eee4a5c1058049202e577c4d689af2f4a447443993932eee217423b82351356563494b90172a822f1462a96ef167a4c249988ff72fba47d461492f32632584443690d9090a36fcc12976d1ade47dc5a991091a8a565c24e8cdf2e764c9499690592e0e5d5c82a5241935a2cf49209815202e5502aefc1c5246e56cc84e8fb92bbe60d489695b11d6e510c8615757aeae0fe476895a12e014a5e62a89ab2f4a447442e96ef167a4c249988ff72fba47d461492f326325844439886d21b212147be8dd308ee26b411a904b1e4a21bc92f8dbf135e4e4cc1297772eda35bc8fb82c10e5a56345a98d45252e3f4420097532a825f5476891cf246e33d47dd80ab299a4174ad0817126823d6c943912d25f25cac66f8d3109da5c1c7bf91b71eb2589294bcc5513565e9488e885d2dde2cf498493311fee5f748fa8c2925e64c64b08886d10e643646df89ad2eee26bcbb68d6f23ee44246a292972e0e5c34992932d20b2112c66f91b72ede569caf1918d2b5a35348c297c0a0b35e9488e885d08ee21b443989ad13565ddc4d7976d1ade47dc160934119be46dcbb795a723524614be0511d98aa47d488e96c92eee412cac697a513562cf48f3905924822f149639047182611dc90b8b53167a4f74a5e983b18522da497d808b22025c2c5ec9409130a4ee2a20c207288160362b7980ca23b411c4d597a5223a3df46e98dbf167a4c246099331201a26b4bbb89af2eda35bc8fb82c1209656345a991091a8a47d462a921719be4c8c82c8bc5248250a4bee96112e764c949968cf5287a60fcad395e32e1e4cd47f690492ed64ca497f8de71bd250c41ec88d12b5a47ac6a690432f824614b8392e52f462f64614820b202e498282cc91320961894b6c8605135a26bc76a97a508ee08d4ac6977713565d4caa09059246e02ac80b8f40a23b479c8255261891a5104b095047af4a412c8238477135a08d44b1869d12fa5ddc4d7835f05823c9448986050c4a585cb2592e72bee14a4930911d215a55d4b61830b08a2122418b979b0755411e7929046ab435684a3d94df2ead412eac68b532eee47d4bd28c55167a2f1c825962f136621b44be869d12c65cf492389af06be304c76b96c9297a4f7461496cf2d3a614cbf14ed7ac5e26ccbd297fb1a622cf49848bc720963b5c8848d4518aa4c44a1497dd2c22528cbbb89ad1356269c4d797532c5e26cc4b1897d10da1a7492387ad0f565e94b3a966d08025cf48428dbf2ff6560c7f78cf52ce64cecaa696f71ba558beac6977723ea5e9462a89ab2c5e26bca1b96c9182626b44d3975306be0b0459e8bc720962d4ca5e93dd28f630a424697a12dc260ec97d8bd9202e584aa1bc9a72c5e26bc67a89ad13565ddcba992372f4a11dc76a8401046a304c1af82c12b1a47d448994370c0a351462a8b3d26122f1c8258ed718264c44a1497dd2c2226b44d791f72f4a44244d3962f19ea3d6c99289ab1efa374cbbb9753246e) (ReplayFast.packedGroup 6 0x71c0e290710c4a244c8a786050e5a26c441d8535283e252490f8f3f255a40041679063303e3ee4b4193731e4a4a4c4d7932b1076453c4d6856d2596403c861965321fa56c48759360a65757dc943932b225a5202bb0c9ad20960dec4d4936f038e071483886251226453c302872d136220ec29a921f1e7e5d848e0981f2d064dcc79294db252626bc9958f871f1d5d864d48535135a412c1f9860504560eacbb0928d0e0a4462995c9ad26563edc4d28f5d2b6659542c151fd935a412c1f9837b13524dbc0e381c520e21894489914f0c0a1cb48fe93d912da2884244843d216a4f2c11a97012cfa55fc7ed85350a5249fc9c382f7062e3f04af48f8526b23ee44598f812b794f668a789a90e5a47f44d6904b07e60dec9b781c70c4a244c30293d927960b0423b970121b255fc4b1951f1fb649fc18b8f85135e3b54abe886d11654f6630289a90e5a26c441d8535283e3cfc9ec5161935a412c89083f306f64e8c4d4936f0c0a1cb48b0896d091a288424489af1daa244c3128ea7277e561caf591d923aa5794494954d0732516445990c7217623448e389a524da4674abb4ea7935a412c1f9837b135e099c31289a914421cb485a93cb08ee08d4b3e957f1fb614d493f938705ea0bdc1588ea7214d45864d6904b06f64e8c4d4936f0c0a1cb48b089b1107614d4a0f906928d23e2c4d7826712261894b418f3f02d605a49f390632c925b8aabbd3e71f6e14bc95350b59352244c302872d136242d441d85351e7e55dc4d4872d136214d4abf85e7107612244b6963528b258dc7bb929128fd536e41d8797252240daabbc86f250d3dde4d887971eee55da890d3a3135218143969121229e536ca27896d0912217476e544f93524e8cbc089b12096513c4a3985ea89f26a49d1872d22425e044d885ef26de26b4abf8529135e513c43993a12726502aa27c9a927465e044d89121135e4dbc825985f229e412c4d681c713521cb4a6d97811362181422e8963272655f476e5121935244849d1936f0c0a412ca27896d09124c4c860887307160e349e495b3135e0d7c4d6904b04ce21cc302862512265a8cb1483e307da4024926985b215d4f264d489a52d423b72989d44f10ba4e8c4d4848912da1cb42f7957f0a5e181476ec625122623fc76e9562a89f4e8cbc089b122c2412a890d3a32f0226c44d4936f1e0e412a9d1c9a92d4626ac9d18a21135e412c4d49299134e26b48908ed506f6513cba99237262611dc9e490f32bc2585a989d04b13524a644d389ab02b644841bd89ad135e099ca8493a3289e5d4c91b931303ea07bcb2f84852fd2477c1af83f72cc236fc59e930918264cc4c0a9429201a47d42468c2927ba5ae498c8c552d92584448984891ba62884240896d23ee2f645e392fb1a8a26c46979499107614d4bfd93b329462d4caf5937329264efc1ca92212e0e46246f387970f365c34bf38fef2d4e5014997933329ae0cec6b78cdf1e89535ea6b810f2f2e15bc974947f225a471c966544fa096269c0ad89ad07ee099cb30837b2532244c2448a21091a25b430289a50ad21d0cb50949908ee5004b6e96351166513c9da9009245952663a185690c0a412c94c89b1107614d49d99373293221bc3c58f832902458cac393b50df61b04b0e54998c0a1d0ca508541293258c47f7912d272944864d389ad209626bc13389a9253226ac489815b274612242428481091a25b43029121293640247c4916b1fa245c44d2835f27920e2c1c683e32b665084a5b924ea2d726a4b47896d0c0a526c4d389ad2096099c94c89ab1226056c1fb89b12eba20ec29a8edb24be2694ba9916b13525a3cbae925f1362255429a883b117221744d3904b02b64a649d9916326e61e6c81b91891fde3a7caa487290e625b549cb95db241545ae1f7838b071a113c8b595b31f764eacbbe53c9935626b4ba9835f1fa2412c0ad84850902099c1fb939307de4f248e0931303de597c7b38fd72c660d0c93d80dd01c642ba8b8c8bf1f1258ec2b487432d4245c49cb8503261e3d1c34393bb28d94e8e4d496a3209626a494c89ad135e099c4d3837b12263b5430289ab02b6525c9d182c1221611dc78390e530ca50cc4b189a5005e614cb5087431f2e5e347db53a39356412c1bd89ad135e3b544d49299134e26c441d93a32ea64704c0d97a4a747412c4d4929927460dec4d789a7135a26ac0ad83f704ce59844d893b326e65fec29a883b1a5e525c6e98b3d2612304c998981528523154bee931112263b546df91f70c0a47d45ec8bc725f635144d28b51298e58ec2b487432f6a4e7cb0892b5059a1e746b791632ca659944a9894f19ea21148a781bf2a6a52bcba08c292ef240ec87d97c126ca4cb46a68f0f2636417c96e9431266e4c14828976b237637b4883942d0e52587295ad3731076412c1bd89ad134e0fdcb6f96e3256a0e6c91094fb0f2e074cb18913b2b454e8e4d496a327460b044d589af209626a494c89a7135a439478f835f2ea661941c5916b23825554be680872c2e4f0278fc9a92746412c94c89a51e3e617ac32c9ab135a5d4c16090e51fa2412c0ad826707ee4e4c1f793c92dbe470420996172626619495f4f1fab96527c78f9498a74726a44d8853510765d744d389ad209626bc94c89ab1226056c302968f24be4e8c1c5838d1db62694ba995b322d6)))) (q (q (ReplayFast.packedGroup 6 0x5a40b5906313663b541bd84a5091252540b596de9db33b648b957c784ce0dec1f984a5134e056c98a83ef04565f1a98ad7532f9d562eac589a49fc334bcc09943d1a5e3f8498a56ebadd626cabddcb5126054b5e3028fb727ce4b5cbdd967ea79f17e49e794110e8659fa907c6251226483aac9d59312fa26ca7ded7b52cf656f47d989a71f7a5fca942d28527fd562eac5985b2a1553d631d94f4ab2351244d2896b0c0a14fcac895f9218942c6bda967b22595eee3a197baa5af1c14302815b03e64b5c858914f038e071437e8f55273a486c87e896d134a51d4bbf4fc5935e3f1477e920f2336269489d80a106be440cac59208a1ab1cdc86a54118e065044a8a5423934a0284a209422aa2f4c0c5ec89a7178a485c9ff9516a20f596c883950b2b1619ec8e3907ea287450c82589a921b61294afa50dba1b626a4afa9142a1b7412c1bd89ad135e0fcc48986052286436c23b896b046a26a4783956d2ad64944bd7967d1fc60eac7f7954d2d9a3f0c86d8477135a412c4d489af22863c1ca2489a52ad649447f1954d2ada5ebc7f7823506f60fcc1d5976d04ce244c302896b2ea654fcb6e95912ce64fec8a1897d1e42497c75853fba1e64fec88a976726b2497caa44fc3934e1cb479295bd24be13b47e192a2aad7450c4d4904b135a436c4d7956d06f608d423b83f3292e55aca4a957d134e607c0b5816905923c949ad846d26825ea27e1c9ad2096099c7e1852f20ba5bf2783d0db1e0e412a928d68f1226450c7e9860524a22174ab6896b2f5e526cae8925f22ee3fbc45c915d2a92558c9f3852f0a7e1bd494a8737219949463989250a1b7450c86d95f51351436e82589ad094a436c0b29821135d436e82584a5136226a48a189ad135e20ec86d89a70e5a18943c8980d22ea55b479292872bee3efcbd78f95303e525286dc9b121b626bc41d89ad2096099c48984a5135214d48a1815b2ea6525c9aa89af135a412c86d975302b626c441d8267094a26a429a91430f2252b48a189b10166412c25289ad04ce0d6c3c8815b107614d40df92131f1a488ca78952703ea15c490c837b2b025dc4a849373296e58849f691652fe24a4aa56c96b0c0a55b4ac094ad26e651a48e08953129e5934ab794a0a6ab1e444b597af2d4655b47e98fef26aa26a48a197af29fa45a29aad581295a4dcca3491c125264d549108953129e1f843f195cd238e4ba49e8902d0f8a412c1bd815b135a0fdc25294b32e3656cc91986071d8a477c1d4961d26b145a68a189b1205a211c3c897f50a6a255442e91692eaa5ccc3f287c72c3a5344a965755922626c429a97552285436e4d489a5228626c4a2495a521b64fe28a1c9a92286492c4d692992cea08d482583f313661a743028963135e5edc1af826710da25f431291ab2c2e5abcb36856f09da47547f8913b2152493482e83e31da1450e4d3924b135a4a64b3a823520960fcc4d9869d12c626bcbdb835f04ce21b44be91432cde3fcc961914b22f1450e4d6904b253259d41f989b30d3a18144b1924b135e5edc1af826710da25f4489961711665abcb3691d52286579a925c9a9253226cc4d889630d3a492a8bfcd591ab645fc99c91e50ff61fd448795ccaf6f269494c89b313525edc4be97fb13621cb494c89b3293e1a744b1856910da3c048d5963b1e4a18bc844966d2e7a13b4b1585c50b86475c9fb890b24855ede4d489a5134e5edca79904b253226cc4d689af04ce21b44be8415248a412c94c89b312c65abc3d5869d135e492c4d8973d2cea59b484289ad046a0fcca4f826707d65d2cb5f8ed11f66522475693871f723cdc9e9806b2ac153ce94c89b3135253cc34e89af12c6269c92589b1134a5edc4d6904b04ce21b44be8415248a581c0ad946128b60dfcb6d963b253226cc4b196af0f5642144a1869d135e269c92589b12e7a59d4b3689ad046a412c1f9949f0ad218143a1891330a6585c86488b32dae5724af3877b1d7a5af48e4901f1efe43ac980946d10563ce481057b79352269c4d297b720964a644d9897d0e8618147939675135a1a744d78963249626c411a83f3293e21b4b0b83eb12264324a6e973d2d5e3b44a25967b2f164e1cb6892db25815ede4d287430c0a26a494c89b31e4e53cc34e89af12c6269c825815b293e26b4436949512265e2c864c9b312fa18cc31c90c8a95b412ca5689acb01b20ecc064f0192863c02af3c2352bce5edca1f83a0a3ab020480f574b8d3a412c4d683eb1fde5d2c8ea52db93661eb43d58fef10da4b6c855967720de595cb4352db936621b44a392db136659dc91e534191fe244c9a095f7217d4a6682589ad13524a64b5189ab2ff226ba94cc9a920964a644d493a30e5a412c4d6860526de44841bd9161229e06fc0e381c520e247f49df941f12da120451084892ec24f2c11a967d135e3b5491b981f2d06542495389ad1daa412c1bd967d07e65c0411a91cf13524f2c31289130c0a1cb43828fc7135a3cac8ce962d20893f1e9f393591f8e5164aca940107ba26949a1954120394a9e95386fb1fb61d0c9c391351349507e9d1912122c247f49df89a926de26b482581c7122606fc8a783f306f61814a0f82c12e024364b3e91992e7e25244948927135e3b5491b93892ffe55f4abc88b3217643ac1eb89a5226a5092a0fd3bf135a412c1bd89a926de) (ReplayFast.packedGroup 6 0x3a364d983771daa5d4c76392371d1a4192a8dc6251226181486a896b1e4a26cc1bb89b10f223f4cae3956d0a6a57dcbfa877710de546cb6092c921fe4dcc1e491d31dc60eaa94ecf252ada57dc94e94e2afeb3c944d887911fa6571c312872d2ada20ec29a925f2b7a5fd427692b91f5a50d2a71d56d1076497ca715091a3ea315484896c9135e26c47c6835f136653b45039593135a3b5498a93e90c4a485c5ec8f251dee5bb4a2e8c1330753e364d891f518aa4244b64931518524fa477b8c1327b95bb648997b521625bb2a2ec20701422d4cb4f93ff178a032c8b9945ca9db02849f48625242e26cc5ec94ed185206fc2468f8d2dc62f146099599209a3cf4c1d93ff16a620ec2b487432ca616bc9f954eda62a4fa477b8c1327b93bde30289130c4a485c5ec93031e222d4c82690b122622f1432596d8a1234c548f389b3212226bc77b820706be02844d691f7262a26c4ae393e90c4a485c62a8bd91b7e53b4ac9849f093a4f7cc0196cf28ba51345e2904d1e7a3c6493e92d32fba5e9c9ff8b53107648acbda92baa7bf53b4ac98dbf135e33d46a289ad23ee4c549f486251a5e26c462a8bd91ba63c9466f918f287a4c84bc8971730265f749ef891320f24c0a9efcf19182650a295dd2bb0b5e1e343c595f727be23648c154ed9b7e42444d98cf5135e0d7c6a280a1135a47dc98a89b12b8e4fa46978c551ade2f647c694bf178a07dc609904d1fd63cf4a76942926425f74a5790fb265a505478a944d280a578c8c695ad1a9a5e4466f943ca82b34bc4d691f727d25054bc88cdf287950563028dd31b7e35bc69794af21f64cb44d8941520a1424698a91e71366424424e9593220e26bc78a93e917b247d4614930d06be02844d691f7262a26c4ae38c551b7e513496997dd1fee304c7f552d399ea35146978d6f2d6e4b4ca5790fb265a5014af190d12b5a3534bc88cdf287951363128d591ab61fec3fa89130c0a513486a866f0ce244ec3a2910301f63bc2848d0912f0226c2848c9b3220e26bcc018c2919ea35144d691f7262a4fa46978c551ade2f646df8ed51d8e304c5e28feb209a3fdc79e90912fba4c84a5790fb265a337c312921723ea34bc4d88bd9287a5e446a6931b2bc64634ad68f0f1ab2356c9b287fb0fea244c30296ab289a5c1c898949ca20f33d46a289ad135e47dc98a93e90c4a34bc4d88c5517b2374c4898f2523ce36fc883959319be463ca1e93212f225c5cc0997dd1fee41e4be9510798264fa45ec8c2918aa3fac7fb97dd262a4fa48f38dbf1ade35146978c5517b247d498696b725a633d4a5790fb265a26b44d786051ba60d7c05091f713625054828979119be50f283ccb532cf65902b8bcd4d1a5e26c46b790fb26364cb4af1971728735c3cad693371ab2356ca1c8fed0ff641e482450519b7e244c6a6931b2bc64634b8795ad266e35646ad8fed0ff6414488391b4a82b1894489860521aa479c6e989b12b8e34bc6b787432c7650548bf8cdf1fb13b1e05097531d8d575e99695d69fb336fca578fd8a9935324a2e531593660dec98a566780660ac4b334e9d87e63a749bd826d2f9d4c5698a89b3094a26bc4d683f31d3a554c11a8267038a4704830974ca62b4c544d989b1135e4aac4d3815b135a07cca91954d292e5ebca2496f1134a3c6cbda912d1f663fbc9405449a892269405097c6a557304c9f48bd91fd64aac3028625136626b44d7891321aa3c9498a896b1362571c7e98cdf231e47dc67a932123ea485c3c891f11a5e129462a8d6f1daa565ca4a93bf1ba65ebc942891302b63d0a942cbc5209a4a1479e97a730125f74c09943d264e5e44a6595e31fbe4d9c4d984a527d2541c16894e51f7a508a9b3cc292f465c1c8c293672b5a57b499b9431223e526aa18cdbf27d22f64942879123e226cc2528d6f18525e8cb83918526ce56b4a18930520a25dac92f8f232fea50b288fc8bb111222e488f52ab936626b44d793152556269476a981f246d4c564d6931513660b044d79393136612941f98e9d21e54c564d789b313624c549f4891319be26b48c78c5517b259840ad8bc5209a3cf478c89b3094a05ac0b490632a0e47d461494772fba53bc4d7860507d2189469789b123ee099c6a28d6f292a3b5491b8ffb2ebe374c60996df22da565ca0193dd12da121423996c9302643ec67a8fc5287a3f84bc895e31fbe353476c941520725e7c8aa913b2b5a44acaf682af055a52dc99b941720ea42846df820310ba558c29d89a4a0eb244ca0a903922aa44ecad6912b28620ac498297ab20e94c564d693e91226269c0ad8ed52e7245b498a97cf134a3ee48d688e90c66239c41d96e89db3471c3a194d921423b644d25661935e26b41f989b304ce5984a4a8dd3094a4fa4489862523ee351466f918f18aa35bc67a93211e8646b491b95972aca11bc23991c7282655cc9d981ff03964b647b39647073647729d9c9b122aa2f148268f3d19ea47d45ec8c131fd634bc66f8c291fee5f74b7396a721f64f74b64943d2f22353498d95e31fbe56b4af693372f0226c44d984a51b7e50c498290512ed63c8c6f38395276546b68d692732abd3d0e3028ed507e612940f980371e86471c81c8671227619fcaaf8181246e04a4bf952d7894a4fa40f9815b25ae570c7a1581fb03e46b2b3fc67f0ce152564d984a5292a)) (q (ReplayFast.packedGroup 6 0x217430289ad241e5ce44d280a1134e26ccbae89af1daa5d4c91b906321de3ec4ac98fbb28a2560a877c85d136643bc8e15123a2464814ad289b0a40b47d462a92052d92483c4d396e322464fa44d897b5135a1004b9c81f3262a26cc5ec8913135e47dc76a8cf527ba26cc76a93c52ea60d7c7d89403010e478ca8253dd96a24c0cbe98c1327ba506c61492d92b26590485896ed11d63b943c7973521325614a019504a83735144d8941b285645546df8d2f18aa35bca1493112fba4c84a51932d1f525b82b20c6390c665902a57cd6f264252bcaeb52d9936606fc1bb92d92fee029c8e2520598264c544d8920f134e26b4b7193e928365ce44d989af19ea2f6490293e316a25f4c98191f72eea50ac8d28d4522aa36fc6978c551ade50a498897dd2c22528c99694af280a578caa195ad1a9a5e4466f943ca40b304c4d6920f13664fa498a9123136226bc30289132dc6506ca1591550e8634bc62a8bd91fd6481467a92272fba3fdca14916d2f75489e6a28dbf1ade5adcb0894af29464cb4b7056e393625b8cad29122adc74fa45ec920f178e448c4d389ad2e7247d462a89b32dc65b249138c13209a3c443a181f318aa60249ee93ff18522d4404580a1040e423c31d8159135e418c7fd835f2a96032c48986051de95b8e60989ad241e26cc9f493151b7e448cb71959318aa2f645e3904d1e223c64a1497dd262258444d791f7093a127c6a289b12f6a269c200803703e634bc6b7891319be604c87d932d19ea50f4bc88d4d2636578c86895ad2f625544932863b2a9a42c4772516d891a5ce476a916d134e100401b81f32ea60d7c103808b20c63fec770908f2f06500c7da863b02565ff2b71d3e9241e2f1c4d69739134e4c5462a89b32dc6304c4d791f727c63b545a8916d238a36fc6b78d451a5e2f648268f111e324c44a1497dd2c2247d49ff8c292f465c1cb8696a721f64cb46a28d2f1ade33d4bcc97911a9a4c6caf1918d1e1e46149b256e3a2464fa490789a7135a5ce45e391f5262a31544d989af23ee3b549e2916d16a247146148c131a8a2f648268f1124fa3c649ff97a72fba5adcb088dbf1a5e26c46b797a32e0e5c34b5390fb265a50e4bc88cf52f31575e87d94052bad47164d981bf091a471416896e2a78b4fa4489874313660284ba9923720c64f1487b96e2a24726b44d9920f134a26c489187910142269c2009739006e52fc50394f5135e5d4c8318ffb1e9e3c348b993bf0fd23f6cb1f946524ea4dccc2354f5936652fc503959327d226b490789a5224602844d384012e7200dc0f989b1262a5ebc302896b29ea26bcba98ed520c63fec7dd808722e63f6ca7193e90c0a244c4d280a106be562c4d381f31366081c246985d2a725ab489d98052ace44a436d91ed24ca5534b3992a92b825d8aa71c9132f5e26c4a7180cb0d3221c48ff94d8a97f26b490789a52246269ca5f8e8d135d52fe4d989a703e62694a5f80a1135a1004b9c803727d25ebc489860512d65644a7a89af2ea60d7c76a923720c63fecac58ebb2dc6471cafc919705fe0bec33898050fba4d648f695d32956499407c943ea24726b44d9920f134a5ce44d3912327c626ba891c9ad1366483c4d28c131a8a4fa45a99303134e1004b9c8037178e47d498a8c551ba618148919593135e47dcba9835f20c63fec7dd9403010e543461493dd23c65b24a829716a2471814489920f134a02844d69739134e26cc4d7975306be3b5491b8ffb1d764f140439173238e60140659122a3c7418c11882391dc2478c18584491dd9543648989a5014207cc103848d2a72423ca86913b0c7604ac33797d723d15c5e5ec97d326064c44a1497dd2c224ffc6df8d2f2f465c1cb8696a72e2e5e4467a9798adc3374c6a28dbf1ade5dd4b70942b234a462c8a654399ba636fc6b78d4d2636578ca1c918ca41f4fa490789b1134a4c549649593206d4b264d992c9091a06fc9f4920f134a26c4b7195992f6a1d0cae386251226181479290b12c76546c89895f7288e4834c0093e4a7cf5ebca8d50378c4a3c94b7652c9a7d2483c4d889a5262a59eebda87432b8e189448986051e4a42c4b3d963b20da546c89895f7259240dca239801241a4f9c29996a10a764a544ae9456a41f483cbc089b0a41f26cc907849d093e5fd44d8909127d23f4c4d795c70c4a244ca1d907727d2181486a896b040e1e4405089ad06be5a14045985d2d3e6014b56867b0cee46e407d86eb20e644143ba8fcf2d0141de9f489b1212250ec48997f51fa626bcae3862520ed483e4d8909127d250ec4d997f5037e483c1bb9771040e26bc24591bf0c0a244c05094bf03ee4f0c4d686252209483e9f489132fea42444d88fd3135e571c31297af2a3641daa1dc9130c4a1d0ca1d920f2c3e41b42cd9072a20b4414a5b820701420d7c045925730ba5a7ca94916f0cfe5404af895dca0ef4fa430290d512d6081c3c880a106be5a14045985d300a5ab433d867723721bac839877520ee5a06b4087deaa37244c31297b52cf656f2bfad091262a26c4bfa959312264a72bfad3e9212226b44d793152fea3a34a8d57f5935a26cc4d78ed527d242447e980a11362571c31289130c0a25ac86a97f52ea6564476394c9246e45cc8e391971fb63bf4ae294851f6e567441a912eafeb42449f486251226181486a97af2fe9) (q (ReplayFast.packedGroup 5 0x3ab64d88349046a11dc1608eaca1bf4c5486f95372492269c4d79315128e21b4914897d135a12940ad949726fa58e492489a7135a48a425289af221e0294053906aac731a74b1c986712c6572cc29962713624f3c31c939325ad54de98a894710da25f43d29536a4934c54489886d12fa49243c695caa4534c544be89af245261244d887992ce148a691489a7262a25f47b75229a62a25f491487992ce148a64d689af04ce4c544d8834910da48a406994d521094c56b5189af262a448cc2489a6a62b4c548f389ad224626ccb4789af21b25ce64d38401006e07ccb9c8477046a0d241608e912542561484e93b11d9e3aca86cc9ad2d1e448c98a90d9262a4fa431289ad135e47dcaa087432d1e34c489189b308ee08d46df834918aa35bc5ec8d45058244247be90d72506304cc178dd31fb63fac18c89130c0a587c836867119ea44ec33f8cdf3092463c5e29321209a528c79e932d28525f74b7396a72b4e578cb8793371fda4124bb59329234a596c01982b10e0a14ec8129294aa835a3c89189b308ee26b411a8349134a0284aa089a72e7207cc01b8401240626bcba9953f254260bc84e95bb234653faaa0d5412d1e448c4d6931521b318941a489b305824a84c1782fb12264364b098873005a5b644d7826922bd55064d2968f224626cc4d682c12542550462a93e917b22d4cbe993032d1e26b460994292fba448c7be8605262a244c988834913660b0486b8477275e54146e992a1221235144d280a11a6236fc3129217178a4ffcc0489af19ea47dc1af94af2f5603e401f9667220659faaa0c9a72a8226ba90bc9b3135e550623b82352a815a3e89193e92d1e269c90b929d1efa4f9a94ed217135a26bc94e9593134a5a3c4d3912313660b047be8e912f5e55b4ade8fb92ef64b7a94ed68f134e4c5490b89132539485eb4789a7224626cc23b931527d2485c81b967b2b26440290bd3e9262a5a3c4d391231efa44244d98d4517b22f1482692171e2249f478c84771b7e47d462a89ad1ade2d4c9ff97a72fba5adca7795932202551c61496c92c2226bc8fb8cf51eb64c949968cdf287a60fca1c97c12d565c1c60997a2a9df2f645e2904d134e485c788927d1e322d4c9ff97a72fba5adc6df8d6f19be53bc4d791f7259e30a4a8b96c92e764f6c9968cf5287a60fcad391a92f824614b838c132f454b3e4d289b3058206fc96794412dd55a3e8919849135d55067489540a24726c489189552d1e483cacf89b10a6a497cb9087cb2059567e4d887910f16567c3b287cf28c9483e9f491231362483cbae8edaa41f483c4d389ad2e7226944d98ed527c626ba76ad123262a) (ReplayFast.packedGroup 3 0x9a9262a5a8c8a189aaa62b4c54b5189aaa62b4c54b4a9593094e12ac4d9886d12c66144b575695935e4c54b4a962313595a564d989ad262a02a4b4a97fb13614c56b51931512fa43a486f878f26f626c43cc9670a1bf4c544be90df0f3259c286fd0df135a43a42009315245226c423b82353062592cb9c89aeac97244c436897d2c960d249db8e9ca1d3437c489931510da48a44be89ad134e189487492e72a6e1e3c3c690ab2ce225f44d88ead2ad20deca545537935e437c48989ad262a25f443689a70c4a4b9c914964b04ce0dec75687992ce1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88008005000008080002000000000000020008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88008005000008080002000000000000020008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88008005000008080002000000000000020008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 101, 157, 175, 183, 204, 206, 219, 231, 235] 0x88008005000008080002000000000000020008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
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
