import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x130830)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1776e72a2)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x134e6227c)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15226444809) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x11762726c)) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ea3946a8c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x14c69128a)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x10ce12266)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x63e)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1428d4)) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x126645274)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc32835) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x15deb4566)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722a453889) (leaf 0x12c8a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 23 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 29 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 44 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 26 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(finish h)⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 33 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x106605262)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x15687c)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x13a66d280)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19e27c4788b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x11ee36270)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61b43584b) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x153ea028e)) (leaf 0x1de3ac738af)) (.fork (leaf 0x15629c51883) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x11161b434)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1b21e42c855) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x145e84286)) (leaf 0x1ea3b472865)) (.fork (leaf 0x13e2744d81b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13d84a)) (leaf 0x1e635c698c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x168eca29a)) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec5588b) (leaf 0xfb5ef25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 24 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 31 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 46 6 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 27 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 42 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 52 6 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1035ff3fc)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17e6f52a6)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1376674cc)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744688b) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11ae2e26e)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1da3ac728e3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x14f69728c)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x134838)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x142e7e284)) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644b889) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12a64d276)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1626bd296)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62b45588b) (leaf 0xf75e725a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 23 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 58 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 38 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 30 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 41 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x109e0c416)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x18ff1862e)) (leaf 0x7e0dc0f817))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x141852)) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x122e3e272)) (leaf 0x1d636c658c3)) (.fork (leaf 0x10316d) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x149862)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x114621440)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xfa1742d84d) (leaf 0x1622bc568ab))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x148e8a288)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744d81d) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x13e8cc)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x16fed829e)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc5388f) (leaf 0xfe5f525e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 25 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 32 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 28 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 43 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 54 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1025fd3f8)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17aeee2a4)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13666527e)) (leaf 0x1b235c64859)) (.fork (leaf 0x13623445883) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x118e2a26c)) (leaf 0x1ca35462845)) (.fork (leaf 0x10218428821) (leaf 0x1de3ac678cb))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x14d69328a)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x10de14266)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1a616c2a853) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x141e7c284)) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x128649276)) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d42a835) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x15eeb656a)) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc568ab) (leaf 0xf55e3258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 23 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 38 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 29 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 44 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 26 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 34 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x108e0a264)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x15787e)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13b66f280)) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16224447889) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1398c2)) (leaf 0x1d63346588b)) (.fork (leaf 0xda1942682d) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1566a5290)) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x11361f26a)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1be33c4f88f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x144858)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13065927a)) (leaf 0x1e636c69893)) (.fork (leaf 0x1021f43d83d) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x16c6d129c)) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0xfc5f13e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 25 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 47 4 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 28 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 36 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 53 6 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1318b2)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x181efc2a8)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1386694d0)) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744680d) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x138840)) (leaf 0x1d232463889)) (.fork (leaf 0xee19c31847) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x14785e)) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844f89d) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x110619430)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b21842c855) (leaf 0xf61cc2d853))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x144e82286)) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13e2744d893) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x12c651278)) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc3583b) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1656c3298)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62ec578ab) (leaf 0xf95eb25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 27 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 42 4 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 35 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 51 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x10ae0e41a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xc214426811) (leaf 0x2b9)) (leaf 0xf616c1d81b))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x13de744e6)) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x124e42274)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021c436831) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x15aeae292)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x115623444)) (leaf 0x19631c61883)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x149e8c288)) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x133e6027c)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18624c41803) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x1736df2a0)) (leaf 0x7)) (.fork (leaf 0x1de2bc4782f) (leaf 0xff5f73ec))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 25 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(start h 4 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 33 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 48 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 28 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 37 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 55 6 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x101dfc260)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1528f4)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13f84e)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1922a444809) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x117e2826c)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f821) (leaf 0x1a233c668cb))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x14ce9228a)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x10d613266)) (leaf 0x1722dc54839)) (.fork (leaf 0xe616c2a853) (leaf 0xf61ac1d82b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x14167b284)) (leaf 0x1e6394718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13b846)) (leaf 0x1a233c66851)) (.fork (leaf 0x1ea1d439835) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15e6b5568)) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762bc568ab) (leaf 0xf45e1258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 23 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 29 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 44 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 26 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x107607262)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1887092ac)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x13ae6e280)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x11fe38270)) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x148860)) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x111e1c436)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf617c2d853) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x146685286)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62744d88b) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12f65727a)) (leaf 0x1e635c69853)) (.fork (leaf 0x104a07) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x14e86c)) (leaf 0x1f63cc758db)) (.fork (leaf 0x1da2f4588ad) (leaf 0xfbdf025c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 24 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 31 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 27 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 42 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x103e003fe)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1548f8)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x137e684ce)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x11be3026e)) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1f63cc758e3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x15069928c)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x10fe18268)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xa213c2684b))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x143856)) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x13c8c8)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x14c868)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62bc558a3) (leaf 0xf85e925a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 23 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 59 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 30 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 27 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x10a60d418)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xe214426849) (leaf 0x2b5)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x13d673282)) (leaf 0x1d639c728e3)) (.fork (leaf 0x16a2744a893) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x13a844)) (leaf 0x1ba3346584d)) (.fork (leaf 0xde1ac3384f) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x159eac292)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x114e22442)) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1de3ac578ab))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x14968b288)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2744a81d) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13365f27c)) (leaf 0x1b235c698c7)) (.fork (leaf 0x18622c41803) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x150870)) (leaf 0x5)) (.fork (leaf 0x1de2bc5388f) (leaf 0xfedf63ea))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 25 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(start h 2 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 48 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 28 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 37 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 55 0 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x102dfe3fa)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1538f6)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x136e664ca)) (leaf 0x1b235c4c859)) (.fork (leaf 0x19626c45883) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1378be)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xce19431843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x14685c)) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x10e615266)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xaa14c22815) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x14267d284)) (leaf 0x1d639c71863)) (.fork (leaf 0x1ae27c4b817) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12964b276)) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x161ebc296)) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x12d82a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 23 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 58 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 38 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 26 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 41 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 34 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x10960b414)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x18bf102ae)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13be70280)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a22c448889) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x121e3c272)) (leaf 0x1d636c678cb)) (.fork (leaf 0x1da1b42682d) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1576a7290)) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x113e2043e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2a84d) (leaf 0x14227c4e89b))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x148689288)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x13165b27a)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3d86f) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x14f86e)) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xfcdf23e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 25 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 32 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 47 6 (by decide))⟩,(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 28 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 43 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 36 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x105e04262)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x184f022aa)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1408d0)) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e27c4888f) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x11de34270)) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32829) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x152e9e28e)) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4e821) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x110e1a432)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1b21642a849) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x145683286)) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x17627c4e89b) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12d653278)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1f61ec3985b) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x165ec4586)) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d62bc5582b) (leaf 0x12e8ac))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 24 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 31 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 46 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(prev h 27 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 42 5 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 35 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 51 7 (by decide))⟩,(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1338b6)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe214426811) (leaf 0x2bd)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x13ee76282)) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ae2644b893) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x125643484)) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x14a864)) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1368bc)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1458da)) (leaf 0x1d239c72869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x13466127c)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15224444809) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x151872)) (leaf 0x5602c)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0xffdf83ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(start h 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(prev h 33 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 37 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1308b0)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x152874)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x134e624c2)) (leaf 0x1b235c6a899)) (.fork (leaf 0x19226444809) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x11762744c)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14c691520)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be27c4b81f) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x10ce12422)) (leaf 0x1722dc5a839)) (.fork (leaf 0xb615429843) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x140e7a284)) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x126e46274)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x15e6b5294)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0xf3de0258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 23 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 29 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 44 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 26 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 33 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x106e06262)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1568fc)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x13a66d4d8)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x11f637270)) (leaf 0x19e3346584b)) (.fork (leaf 0xda1ac3284d) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1546a128e)) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c62cc51883) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x111e1c268)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21642a819) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x145e84506)) (leaf 0x1da39462865)) (.fork (leaf 0x1b62744d893) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x13d8ca)) (leaf 0x1e635c69893)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1696cb29a)) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17a2c4568ab) (leaf 0xfb5ef3dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 24 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 31 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 46 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 42 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 52 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x103e00260)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x154878)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x137e6827e)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x11b62f26e)) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1a433863) (leaf 0x1ea3cc728e3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x14fe9828c)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1348b8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x142e7e4fa)) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1722644a889) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13c848)) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e42c839) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1626bd578)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0xf7de825a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 23 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 59 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 30 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(prev h 41 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x10a60d264)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xc214426849) (leaf 0x2b3)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1418d2)) (leaf 0x2023846f8d9)) (.fork (leaf 0x13a2644a893) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x12363f272)) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1498e2)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x114e2226a)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xba16c2681d) (leaf 0x1da3ac568ab))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x148e8a512)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e81d) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x132e5e27c)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14622c41803) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1706d929e)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2c4578a7) (leaf 0xfedf625e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 25 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(start h 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(inc h 32 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 28 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 43 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 37 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 54 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x102dfe260)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x153876)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x136e6627e)) (leaf 0x1f23646b859)) (.fork (leaf 0x19623445883) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13783e)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c32863) (leaf 0x1f63ac6d8cb))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x14d693524)) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x10de14426)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xea15429845) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x141e7c4f6)) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x128e4a276)) (leaf 0x1a233464851)) (.fork (leaf 0xea1942a835) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x14b866)) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15e2b45582b) (leaf 0xf5de4258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 23 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 38 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 26 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 41 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 34 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x10960b264)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1578fe)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13b66f4dc)) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a224447889) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x12163b272)) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x156ea6290)) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x113e2026a)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc21742d84d) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1448d8)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x130e5a27a)) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021fc3d877) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x16ced229c)) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0xfcdf225c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 25 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 32 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 47 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 28 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 36 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 53 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x105603262)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1558fa)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x140850)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44680d) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1388c0)) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1478de)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c22844f89d) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x110e1a268)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf21642a849) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x144e82502)) (leaf 0x1da3a472865)) (.fork (leaf 0x13e2744d88b) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x12ce52278)) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x165ec4298)) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d62bc5588b) (leaf 0x12e82c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 24 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 27 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 42 4 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 35 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x133836)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2bb)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x13e675282)) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x125643274)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c428831) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x15b6af292)) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13683c)) (leaf 0x1a632c61883)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x149e8c516)) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x133e604be)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x173ee02a0)) (leaf 0x87)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0xffdf825e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(start h 5 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(inc h 33 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 37 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 55 7 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1025fd260)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17a6ed2a4)) (leaf 0x6b056))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x13f8ce)) (leaf 0x1c23646b859)) (.fork (leaf 0x11e23445883) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x11862926c)) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842c821) (leaf 0x1da3ac668cb))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x14ce92522)) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x10d613424)) (leaf 0x1722dc4c839)) (.fork (leaf 0xb615429813) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x14167b4f4)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x13b8c6)) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d42a835) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x15eeb6294)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0xf4de2258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 23 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 42 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 29 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 44 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 26 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 41 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1328b4)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x188f0a2ac)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15e27c4780f) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x139842)) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21b42682d) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1488e0)) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16a2b4528a3) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1358ba)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17e2bc4f88f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x146685508)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17627c4d893) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12fe5827a)) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021f43d875) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x14e8ec)) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1da2f4568a5) (leaf 0xfbdf03de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 42 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 36 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x131832)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1816fb2a8)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x13866927e)) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744680d) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x11c63126e)) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1a433847) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x150e9a28c)) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e891) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x110619268)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x144681286)) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x12be50278)) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x14c8e8)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0xf8dea25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 30 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 27 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 42 3 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 35 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x10ae0e264)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2b7)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x13de74282)) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x13a8c4)) (leaf 0x19a32c4684d)) (.fork (leaf 0xde19c2782f) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15a6ad292)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x11562326a)) (leaf 0x19631461883)) (.fork (leaf 0xba1542681d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x14968b514)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17a2744681d) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x13365f4bc)) (leaf 0x1ae34c63897)) (.fork (leaf 0x14624c41803) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1508f0)) (leaf 0x85)) (.fork (leaf 0x15e29c4782f) (leaf 0xff5f725e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 25 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(start h 3 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 28 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 37 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 55 1 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1035ff260)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17def42a6)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13766727e)) (leaf 0x1b634c6585b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x11a62d26e)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xce19431823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1468dc)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10e615428)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x14267d4f8)) (leaf 0x1e639c718c3)) (.fork (leaf 0x1422644b889) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x129e4c276)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x161ebc576)) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x12d8aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 23 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 58 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 38 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 30 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 26 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 41 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x109e0c264)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x18c7112ae)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13be704de)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a626c49883) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x12263d272)) (leaf 0x1d633c6588b)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x157ea8290)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x11462126a)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2a81d) (leaf 0x1de39c578a7))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x148689510)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744d895) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13e84c)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc3d83f) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x14f8ee)) (leaf 0x2023f4768bd)) (.fork (leaf 0x1622bc558a7) (leaf 0x12f82e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 25 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 32 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 28 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 43 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x105e04406)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1857032aa)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x139e6c280)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e27c4788b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x11e635270)) (leaf 0x1b234464889)) (.fork (leaf 0x1d61b435863) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x15369f28e)) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16629451883) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x11161b268)) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21642a819) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x145683504)) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b627c4e89b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12de54278)) (leaf 0x1b635c69893)) (.fork (leaf 0xf61ac2d83b) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x14d86a)) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62ec558a3) (leaf 0xfadee25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 24 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 39 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 31 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 27 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 42 5 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10c611266)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2bf)) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13f677282)) (leaf 0x1d6394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x125e44274)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x15deb4294)) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x116e2626c)) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14be9028a)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1346614c0)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19224444809) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x176ee62a2)) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1005f93f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 26 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(start h 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 33 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 29 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 44 4 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 37 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x2f561ac833097a72f0427c4bd18812100a5e7c5850d2a160a5e6c60109761a1425c4b2194262c8450a4bcb885a10ac5824bc98ba60eec21a4bc189c62f02573c5e10be52ea62ff860709ba2e9c2ea8ba908722b9c5844bc7870e19b41c44bc58b9e18525e1c429084e2c1256acad516092f062708b04977f17fc21e867d086d2ef61fd867107f92eee2318b9e9773180c2608685097d2e665cc8604976f139c5824bb58b2a0f242d484a10b052ebe3018baf0ca6085a5d9c2df0b422ec616d82e30c12151c2c34baf8436180a5d6c1c303512eae0f981ed16052ea627c8af309f92e9e2ff85d508692e962ff80e703152e8e1db83fa97432c3c1d383cd07492e7e0ab81a8973b181c24784f8972b0f0c5ca4b9b8a9e15445824b978a022e5a5cccaf709de2e5e2818b08972b0edc2a883a4972703140638b06972317443034b8f80e217fc2ea860695ef18142768af709dd2e36123824316052e2e1108227160d2e265188a4096a32d444594b8796a222c25c2cb51115d2e0e5a888ac97032d444554b3996721f2a5bfcb390f912df659c87c696f72ce43e24b7996721f0a599cb330f792dde59987ba96eb2ccc3dc4b7396661eda5b8cb330f692cde59b879e96df2cdc3ce4b6d966e1e6a5b5cb370f312da659b879696cf2d243c74b65966a1cf25b1cb350e752d8659a873896bf2cd439b4b5d96821c6a59dcb3b0e152d6e59d8708967b2cf437e4b31967a1bea563c6ed158e2cc436f4b59958e1b6a5abc3b308052d5646288c716a7124c3034b51914e2c444544b4f8aa615545824b4d8bca15fa52ec601041229741084ac98bfa0fb433283ea965b1c4c38a8b27867601ac3024b29869a181a59bc793161e1e52599c7b1077a1eca597c7a10c821e8a595c7cd0f9e042c1e585fc96731efc58b87c0968f1e043bf863b0ead2d2e057876a96932d243bd876b167e2d245a18b350ef62d2c396873d0e9e2d2459a8b410ef62d2c3be87630eca1d5c3a5873b168e1caa59fc7410c6e1d0a5a5c76b0e4618cc3924b4996922d2c59a873f16861cc459f872116761c4459c8b2b165e2ccc59b8b29164e28fc51e86a0964f2c9c3574b2996521af259bcb370d8d2cce59986d4965f2cbc3724b2b96561bd259ccb390e052d2e59a8b4316822cec59e87530eaa1d0c39e872d0e5e1c9438e870b0dfa2d2c5988b2d0dba1b7c36c86cd15921b2a5a5c6ed07021ba25a4cb3516862d043b387690eae2d143a7873d0e5e2d1e38d87130c5a1c525a2c7570e8218d43a14ac7958e1b2458586ca958f2cb43664b358e662c5439a4b4396822cfc38f4b4196822d0c59a8b31165a1bbc37886e90dba1b7c36c86cd158e1b2a5a1cb3d0dfd2d0659d870c967f2cfc59e8b390e012cfe59d870e967b1bdc58986f896771c14586870696732cac59a86f296572cbc59586e2965f2ccc59786d296672cdc59986c4966f2cdc59c8a3d14761a7a59ccb270d592cde59486ba966b2cac59886e096572cbc59586d0965f2ccc59786c296672ccc59a8a3b14721a7259acb270d552cce59486b896632cac59686ce96572cbc59586c0965f2cbc5988a39146e1a6a598cb270d512cbe59486b6965b2cac35f8b2d165e28d45198696965f2c9c3524b2d96521aca595cb2b165a28dc51a8698965b2c9c3534b2b8d6a2ca62fc86b0964f17d43514b258012198c0054b23801219840054b218012197c0054b1f801219740054b1d8012196c0054b1b8012193c0054b19800a18940034b17800a188c0034b15800a18840034b13800a187c0034b11800218740014b0f8002186c0014b0d800218640014b0b8002185c0014b098bf617dc3084b078bf217d43074b058bee17ec3064b038bea17e43054b018bde002a57fc5dd00152bf6299800a95f7127c0034af9893a001a57bc49b000d2bd624c800695e7125c0034af1892a001a577c47b00052bb623c800295d711dc0014ae988ea002a573c3c1000d2b961df800695c70e8c0014ae18742000a56fc39f00052b761aa800695b70d4c0034ad986a2001a56bc34f000d2b56197800295a70cb40034ad18656001a567c329000d2b36186800295970c2c0014ac98612000a563c30700052b16003830500092b0e003830300092b06003830100092afe00382ff00092af600382fd00092aee00182fb00012ae600182f900012ade00182f700012ad600182f500012ace00182f300012ac600182f100012abe1778008955b0bb40044aab85d60022554c2e900112a9e1738008954b0b4c0044aa385a20022550c2cf00112a7e15d8008953b0ae40044a9b8512002254cc28700112a5e1428008952b07ac0024a9383d20012548c1e700092a3e0f28004951b073c0004a8b839a0002544c1cb00012a1e0e48008950b071c0044a8381f60012540c0f9000929fe07b800494fb03d40024a7b81e6001253cc0f1000929de041800494eb02040024a7380fe0012538c07d000929be03d800494db01e40024a6b80ee0012534c0750009299e039800494cb01640004a6380aa0012530c0530009297e028800494bb013c0024a5b809a001252cc04b0009295e0028021000d2956002801f000d294e002801d000d2946002801b000d293e0028019000d29360028017000d292e00080150005292600080130005291e000801100052916000800f0005290e000800d0005) (q (ReplayFast.packedGroup 6 0x2e145be8c7f11252df663588a097072e0c5be8c7f11212df6635889e96f72dec5be8b6d0f522dd25bdcb2b0fa9316662c8b7b16e62dac3d34c5996561f4a5afcb5f18b22cb45ad8b3116b231b2681c545075610846614c27962218041088a5d184e0742607c1170c0204645408c0e94f329e42ff4c1d961a01c460e4c51880e3142680cb0d00be016a573cb0f051e037406c4c21961a021c038805a9847063c06f8c231841312e5858c4a985330a43044c0b8bfe039c6054b25964a2b9a5dccbb90c0533fe5868bd49777116c5dd4bb185be2ec267ec1ad173d2e565878b9499f717f4096863f025d33e658a808499ef10ec2ff4cf5887217fa679c4370bfd33c6128860499df2c4423e4ced897e180a675cb1506ad33a627f860699cf2c440e84ce589de1812671c4c10c053386261860299bf2c3c06c4cdd849e181266dc2530c09336612b860499af09543024cd5961a016a669c2090c0133465858022999f081c3004ccd962e03f2665c1330bf9332609685fc96272c4c02b4cc7825217f2662c1310bf9330e58783a4998306142ff4cbf831217fa65ec2150c0532ee10886009973083c3004cb78416180265ac3e90bf932ce25d860096472c8c2f84cb1843a180a657c2130c0532b627e8606995713e43034ca98b661822653c5b70c11329659285f2994716bc3044ca18b721822638c5b50c11327e2d88608967f2c341984b3b8bfa0f242ca83ea992700e401b8601063617f25b6cb6d19261e243bf839d0f01324e6498b3b0ed62cfc59d876b1926327c638875d0e8a2d7c62c8b2d16b62cc46368b590dae189c36c4b3f8eae1d6c59f8c70993f1d04047874297ff25a45ff896a993b04ac2fe4c9b900210344014b57880e2d5a64cc5a1192f161c343857e98db31b43754b3b96761dca630cc61141132566308a0699272cec3ba4b2d965a1c5a62ccc590e4d32462cd8586991f18040198a6304152b1e0fb81fb03de2b1c2bf4c8d8146057c62b4c8b93da168c4f74c89923608a448e4c57961a091c62b4c8790a2110c4294c8592d214144b54a918c020824548820a99072e3413782689903104c0a78b0916322c1a63fc88d1696222a63ec85f10c2214442988450c9a20f263dc91b098a247263cc4350bfd31de106860098eb16446274c378c0607bc1408c3698e716a460d857e958f16a43014ba78bfe0d2c5d34b67879a0f445824b4b838211c42ff4b4585020a0c59ac34b070d2d0e1dd83fa968317f459c81b302552d2612e85050c092d8e10c860296cb0f7c1f08b04966f2c2c1874b3387b60f545824b3981ca0ec42fe4b2f923608c448e4c6f98de2cbc59c8b3316de1ebc59b8b6516c62d245a08b43166a1e3c3bf87910e822d145a587430f020dbc38a4b4b8e361cbc5a587430f020dfc3924b4b8e7a1cac39d87510ec62d2c3bb4b6396c61d2c5b38b470ebd2d965b38b4716ca1d8c3bc8b490f212cbe59587d898df1fb43f58c6f0fb62cbc3ee4c6f96de1eac5bb8b7f167b2cac3eb4b6f96de2cf459d877918de2d943b24b3d8f1a2cec3b9876b0f161e0431e877e967731bc3b0875f168a31c65b0874698df2d845b1874c96c32d846378c7116762cf46368ac698e32cb438c4c6f98b21ca2636c6e9064e1b9a635c8991636226a634c8d316322352633c8e118ce23840fd88e298cf180463388e10406238a633c6030946238a632c99917ba266a631cc6313ce165c4f24c638c02318c4f2859913cd318e2fe89e5055a279a630ca051862280a5aeca211646288a62fca29164a28aa5b2cb630ea22d9462c8b430e592d8e5b18c5f165a2d7262fcc590e5531760c185fe98b72edc2d74c598e462ca43924c5780c6016a62ac6090b6e16e42738bc298a718242e1841d0b6d31461d98400989f161c3448580989b16442c24c4b86b60c441874c4986b20d6c5824c47847e13143004ad397462c12572c3ff15ca2b4c5844c4582a2184a572c3fb15ca0ffa621c241046e2c1a620c601055a297261fc601006609041054c3d8c1216bc34685b69877062c2ff4c398b0219d42c44c378c062e2c583803f175d30d630485d10a8e16ba619c53f0a822c12618c5c5058a1822617c38b15ae30b61cb8b08985705640ad8b029853170429b85b8984f2a3c5834c2584e609d41be4c238c5e05fa610c18f01be060260fc2c7032605f260ec15b00b5306e25584af1609306614d829d160d305e04880951605305626584cd1611304e2e08c0c98231814277868109e12b5e1c58ad7070d303e5c5820a981b13b43024c0b831e062253cc183030e29e4604c191160d301e4ea857d13ad30162c784a50b012ede2748bb698070d7c2884c01804a17f401386010b2a00942fe83c917652ffe286850916112f8e2348be297fb12942a9858097f70b2c1284bf989f6181a5fbc54b0a922c125fac2170c052fce403881c97e321440ca885297df19a41c84bb9892216ac5dc4bc98bfe11bc1a2842917912f162e58bc4963f27d458f89f697a7181c24885d117a52fb6584848309e52fae2d9867f0b712fa61e4858497cf24fc4a84bcf879216a42508bce963b269458e89a697c3283c5f04be5887a17fa5f1c45b06ba179c1e78bcb08a52c865908a1897c32c8450b4bdf8aee15d430a4bdd8a5e181a5edc38d0cce0e3a5ecc3cf0bce161a5ebc531064a2f1a5e4cbc90bfd) (ReplayFast.packedGroup 6 0x7e45814ddd8c0a01a41658cdc9bb7182421285d5194537663c0839d0efd375e3a083610e85375667a8b5f16e2326c5f94dd38a7a17946504dd1844608943094dcf971607846584dcd80ca06440c04dcb81c6372a62cc2cb18b1372e01a82a90269372620e841f0bfe05a40dd81a89b8f322448788ef11f133ce679867918f131be5b2857e9b8316546bd4dc58b1e16225b6cb5f16da37143f78dc31b8231ba6e2cb3d18dd370e6cc87da98bf26c42a689b296bf1e8459c87a299eb33d45af831718bd33d62fe8cf516be0c6462f4cf58c02317c01d8b5e9afb35f467a86009b57263c6d5898c9b832dec68b4dbf86d20d1459f4dbd8116041c6d84dbb99361f726dcc1071b5d300601e8c0119a136de1b6831f166d2bd657a856e9b6b12042b24db386d20db45824ba1960a2fdc1dc8ba09b6301146d7c02919a1361630485d51b0935d62ff833f1ae936b61cc839b0c29338630185a9064a2ccc6704cff868a33fa673c1d719cd33b630185a9064a33b2673c1e319cd36ae6d5851f04f218026d5c51b0c0936a60168cd09b4f0d2c5e34af595ea15a26d2c22b160d368e0308c209b1f17346c74da1880e2c226cfc6070baa0d2c6554c5980d233925a3c851088a214a5bbcb77168e31626cec1f903ea36226cdc8f9121d36664008149100532b63038cad0bfd365e1a38b049b2b200420988029b27209c4174ce581c605e256dc851088e214a56ecadd15b633926c8c0d3160d363e2d28b249b1b08040fe8b029b1705940b38b029b1305740af8b02979f16545e74d879002103c4014cf5916a121c45b4cad868632b456e8cf495b333a456c8caa9b0b31c434a8ca8959f0eec2d08b43159e100a6c1c0d101ae2c1a6c0ccc3160935fe4b089749afb22d46b688b69aa7011c6a94d7b96ce16025a4cb49160d35e62208b089aef20bc4224bb9864a2ee26bac44119e92fb61c8866b07152e663028b99172e0ce45f64d73868e2cfa6b8c5ff07760d2c2ec8c789acf116c6b34d6f8126025c5814d6d8912077c3024d6b960a2bc459b4d6988ae359e1e284529acb0cfc1ca839295cb0c4c59b4af187ae0f4c5824ce199da33845788ae49ac70a3c1468b029ac32c0c6158cdf81b603fc66f4d5f94ba31042cc85fc95f3159c57c85649abb14e429d8b049ab70f3c2294d598af215ec5844d578bfa05140198cfa9aab07546734d538052025c0818cd09aa318040168d4a9a9f05040a28b069a9b01a46784d4b8c0207741548cd29a930f3c63a4d478bfa06cc06d8c9c9a8b18242e0853d193d350e13d85190c09350603486049a7f150c2a28b049a7b150c2468cee965b26d44c88b2c9a7725b44bf4c61928a257a5aec94512b13416490893698cf319c4854d0791ea242a634c8f5122131ae6358c689a1b215c4354b8390ae21c25c0c82b10812df6415884696d32da440e4b2b96561fe2685c7e10ff1344659587f29a271f843f94d159a1e34544b74d0f9a1e344c4ad4d0f9a1e34444a34d0f98fe343c49c4c7f96aa31fc4914b5598ce2d544864c6798ce342c5be8b811179319e63388f69a17342c5c18d0d1105342e6848d0b10d934266368d0910b131b66368d07108531b66368d05105931b65b48c6d103d2da65b88b6910112dc65958b710fe92cae5bc8b2b0fc5318e5228a43161601145d580229903103c0a58c8097ab138c19a8b0d08460d1c5ea4b6185ca05525bbcb7716c131665bb876f18b2318c3c34b7996ee2de45ae8770963f2c7c6304d3993a2277269bc9d313b534d64dd89c89a6726ec4e34d3193122cc2697c96512f534b64b389789a5725944bc4d29927e254a693c9171259349648c892c9a4724644974d2196d624025a8c87716a1347e43c8b509a3b213c4314d1b909a218a68cc84f10c92dbe412883698df31bc40a4b6d98de204a5b0c76f16f12dde5bb8b610e912dde3a2875c9713286c5c44b7f9436287a68bcd170ff92cf668b87fa98df345c63787fe96f72dec3f24d179a2e2cf45bf8b7716da2dbc3d64d1796f61fa2632cb7b0fcd2e2650e8b88964328445904c619402318264ac9ff19292c7e4f18b1e96b327845ac4b31932e2cc25adc99516b52c764c98b1d18ca267a58ecb1d135534564ab8d139286344649a8d0f923e31fe4848b5598ce23ca5b5c8c316d52dce4608b7296eb22fc5ba4c6991762df2633cb8118ce31a445c8b55119131a663488d698cf319c4724b5191122d425c3c887170d2e164428b8498d722045c14b819a1a2e04635887f18fe223a635cc6b113934364348d0b90aa342641f8d079052341640d8c6d900a2da63f88b7196561f7a5bcc78518b12cae6318b2b16f22dc43d2878316d12cae59587d098c71db45aec7450eb12d7e36c8b5e98bf1b5c5af4b899712317c5ae8a2698bf317c5174b899712318c5ae8a2498c7317c5164b1f963e27cc63189ea963f2c7c4fd4b5996b227c463189e896b32c7c4fc4b31966231944d14b31963a26ba5adcb5b18ca26825adcb1d13592cb65968c6513392cb658e89a896d72dac5968b5511a12cb663488de96d7319c4764b7396e62dac5aa88ce96d731a446e4b7398ce23aa5bacb7516e62d544664b7398d2236a5bacc6711d12df65be8b7516aa232a5bacc6911b12df663388e696a32d445be8c7f112d2df663588a4970f2e1c5be8c7f11292df663588a2970b))) (q (q (ReplayFast.packedGroup 6 0xec7308c9c9ceb09ac73a4c439236310c48e4cf5970a216c4374b9f83562e7a6bec3bb0ae52d7e0de8cd982ae37ba538ccf114e23362573c0ed15cd2c7668b8b1d16be35f467a8d1513052e1668b8b8498d7345c6354b879a2e2e1a68fcd171a3d2d4668b8b5096ab345c5aa4c679a2e319a63fcd1718fd39ee2e98e7a9b5b16ec6d64eb79862328274bc5971d2e180275ac2770c093ace2a3859f0b113ac604f804319a13856017814f1c29389e2d48e269d5f18242f484dd1945364e1ae845908a5391e2a08e4698fb217c63e8c871b253ab616581789d5730c42e181789d53246c264891c9b4b2fc442d4b2f923624745978da49ad3107c6b44ea780ca02b2752c347070d2d0e18f8b429d47356424585709d432acc55b83c307520ed469f4a7980de29e25b1c193031a184a660c5ff031e03a46604cb18c0632c43158b629d3f10842118b04982b246c60a891c9d3b180c15b8049195d3a6e1dc8cc29d33182473b8ca29d2f0ab42c885fc9a2f21f4730887a9a6b34d468b8e950fed345e68b880e9d2b200440186490fdd34fe69f8d809d2730c42e08cda9d23192c0bb4e8f86ce0dac5824e8d8c0601241408cae9d17051c0a1861299f32c1c604806714cf29b471e8a6719f13a262c486730afd36663ee8d0b0bfa202c4068d990fde344a743c32516853a16233835d0719356e2f3846706ba356a741c5e716ca119c740c35d08a52e7630384e1173939fe2d08da10792101273ec17f14de2a045c54e7b877616842b44e7980d205e273bc4e50c0d386660d8e189ceb09c43094b4388de2d0a739c52b1b4d39c60bf862f030139be0338b069cdb21440ce88529cd7181466b862f19b139a625884b3178534662e08b749af716446bd4d1d9a3a34644288853109220f4326883a9ccf12cc2c04b758c12327c33e8ca09bf31dac6eb8b7696632cc46fc4d33966234ca5c2cb8516e92cf659e880e9a6b345c4084df99bf234d2732cdf913892dae58e896d13052dce5b98d7d16d6240a731cb7311fd37ee5b988fc963b2c746fd4b5b930e2d6a730c1b508c617f2726cc331c99397e55a8ab1096638a272ec60902c638126fac35d1be9339e0fe824319cd353630282cb1a992c962d38b249c2330c47084d3185c634c26e9cdd30c1130be55e8c2e9b9706cc6e54db1811236c269ec4e11a792b962548ae497432aec5d04e17863e385a6b9c4df1ae536e604a8db89b1f14a46c74d0b98ca342a679ccf30bfd396e25984b1160939662e88ca09caf17546384e55883e327a729c98516b5394619283fa9c9f011c6684e4d960a2ccc1da84191c8d392e30484d10b8e10746c24e49813202b2723c3ab198539162a3860895cb0c7c5724ded863e37b2721cdd1197533863018ced091a3382567c48b159e2c22535c1ad02f933560518cd497432adc55984191741311e6198c389b5736ac6994e359c6a311c3094b6996e22da45f98d990fdd38e671c8607190a1812533ca6714d605f2720c9711c7f37ec4c08b1c9c7b29c453b817c94db29b4539817c94f3295452685ff037a29e271dc37b0cca0df26d0c40b1b4138e64b4826312d538de1a58606988f246c623891c9c6b247448d822d047638ce3018c7b0c01317e48d86571239311e623822f0c0534ee69d8c5e9c630f7c2a5857e999717f46658629198938be13686049c5b0f542d0854b0b0d387e1b183350836387a715c105020e2c0a714c5a11c4f2ccc2bf4e25840607ec30184a30c01388e54a8b0694df05e4537817e964b11cc5924c09831e3022710c4db09be2c1270fc4df06922cfa63ec86118fa20ec4224e1d858e336a614c5d11851386e5818c1719a1386619183c706222cda5a3cb4715b62c2270bc3c7189538562fe81af199131de3008c770ca232da647ca91191e2c1a709cdf9138538462e08e109adb35b424386009c23181413b806919b5383e2b8866f0ad5383601a8c9c9c17123c6774cc18bfe32fc3188cc09c13036c0d981789c0f12c45e54db5960a34fc6da4ad581c20a741484aef80ce336a566cacd15de2b526a0c601006a0a9c6694d439a8606b405685171a8135ce1b48d729c0b174c6514e039002200c0a5814f160d30b61ca8c2c9c03327453e8cc89bff05e453f817c9bfb18040ec8cba963f03240658612996b17f41d78591196935a62348d68965b00b40838c9c9a630b6c6a24dab9b5634c262fcc5f1b562cb258ecdab163931965af8c6498d735f46354b759afa2dd25b9cd7d16e534866be8d20967b2d7c59e4b7b96be2dea595ccf516be2caa68bcb5f1a2d2d565af8d7d19ea2d52633ccf516be35f46334c6d96be33d46364d0f99ea35f45af8d0e98ff33d45af8d7d18fe24da688ccf516be3442684ccf516be34244354b6996be33d45b44b7196be33d45b84b7996be33d45bc4b7796be33d45bb4b6f96da2dba645cc8b163d2d666458b589a6b317c69a4d3398be34ca5adcdab16b52cc66d5898b166137ee62f89b69bf3317c4dc4b238a3a2c8a6fbc1bd19f937d622c8de694b7327452d8cc49be704340878b029be317443034def8c7206a26f6c35b07b62cda6f2c605160a379423f8c0c95cb0d6c1ed8ae49b9318e46e44deb97e2217a6f4c58b0b1a1852617cabf063a30ba6f3c46907b2114a6f2c4d709b22c126f1c8510342214a6f0c601044e00c465c4ddf83ea) (ReplayFast.packedGroup 6 0x164429e85649edb033c06a8b069e3738fc78d8970985318242688c289ed7067c0cd8b0694cf01945334f699a16326c79c4cb38c020c542ca8ec319653d9e16e85e70c112e1e42d8b869ecb0e740564e3d9c7a2c1a76fc609084a174c76f4f6392523c026e2c4a11b8930be74b856498f731ec4784b8995b6378c6404ced891a33b2771cee317112ee6301852b17712af655e8c2e9ec306ec66c4f5f9cc6244a5adc97316b536065788d809ebb3bac6634af587762bd263fc5d118fd3d6e5bb8d129eb324a47824f5792aa2d72795c2c300d205f26c9c4171b2539ce192846f1ce52b8e4778ae29a1320040a6880295c731a47968f0718f6241c6834c6d904e31b47678ae31a112d8e5b182391e553b0676081971ba134a606f814b19953206640880096e7200464e880299ff2ae45588cfe9ab7116c6ad4ea19576109c7504d1f9a3e2dca5a8cb5116e5348668f8d2096ff2d446904ee39dc62dfa780cf011a513d56780894e9e0b3c044a64b3d967a3c1269acd351e092e1e43a8b869e0720347814b6996d21812797c4a11e5d38665598e189daf3b5c3004ef79dee1822676cced0c05385670a85fc9c8f10647234ce7851a339a635c327169602d41c54c63820e318a610c05f18413ac60fc8eb0983b018c60e4d099a1231aa76cc1ef0cb23b62758c1031d613c8e79185fc9707216c5c14f2b9e5630227a9c95512b930be55f8c2e99b306ac66c4f5186c60d945824d03876e340a672c2c119c93d3e16d860897e72fcc5be4c038bca129c2928c02989331241a38bda954717fc2ec834b08de0eec6794d999b323c0a783c9271e0d2a9e5538aa30c252c763048b1d16e93d3613682689647177c2c9846116453d2e6ef8da89e9330b4624837c97af11bc5eb4f47863a0e426e2c53d1b89393625984b11c99318e04e8c629e8b0b8c16d8c9f0b8e1822686cd0d18d53d0e0198ee69b4b36942ff4f41895a3cda79fce651399343678f8d0c97c323c43008603120e32247884ea9923624747548be09e7b06f45cf4db18bce168429e83d9192d3bc62fe80351de137e66fc8ec71b621d5a6dec2011b792c762a98bc3163a2d3a79dcb4f1666325a711c873170d3bfe1458c191dfd3c3e30080351e1d30ce5b28c330b0d298e5318e229e73202c7814f378b061a442bf4f3598662ccc2c34f339d2e14f42c34f31844237f268cc6090a7a3462640cc8110053cbe7128f0e9e5b24947834f2b84662d8a794cd1317e537de0458df69e4f161433b85889e4b05ec31f817c9e47036c78b4f2197e620c2606c5630ac2303278fcbf317013c7647d890e95a72ccc5694f1b92ba3c664928f0712912da62e08b689e2f17f40d5810119953c561558612962b20044018e03162a3272596cb2d0bf92e164378b849e273a5c75f4cbb9976180259bc5351b8939d630081ef1ce932ee65d862919713a3e7478b0506422cda6c8c0cd1b2134160158cd098cf319c5aa8d051d4b32244774ad78c062b5c192852b1d493c466838d049e1f18041398cd29e1b180c192866d0a563c341ac8ce09e1b0d041c44d698bce35a267fcbc319fd2c6658c8c2c9e1701bc5834d5b884a356a784c42719870ed46614e1995623862687c7ef1a1d391e1ea83b51c8d343e6888d0e95af2b5c3014b2194ea2c1a687cbf31b763b6a652c52d19492c7619b8cfe96d312146064c9d881e104c5844df19be20b346504edd90a23b744294c2f985a30bc18e866b072130ee5948c3a95af306c56b4add81d2333256bc603064a14ac56b8ce095ef2bdc56e8b089c7738ec1be83191939375e6338d0497c3131c5844c95992a2f8276dcedb1bae2da2770cee11db6375c58e4dd59db6375c6ea4d059dc23412694cee11a512f9e7708be69657375c5954c679bae3b6c6334c6d9bae3b6c6364d179dc23b6c6eb8d171a1d34466eb8d109a13375c76d8d0896ef375c5bb4bf39db62fca5b7cedb16dd2db676d8b6d104a20e2771cee316412f867718be09e0f3b8449d4f059db6208a781cedb10413c06770893c9dff038c160829097df2fbc1c64c7f892215c2721c3b30af63aea73ace751c8535e621f8d7898c700b46314eb1805a3ac2676c52b19d92d5676d8ee11bae2d546828c5f18fd2b8e5f8883a95bf2b7c571856496372c6c3094efd9df63aaa706c58f0c023a5c2c88e0d0bf93bee2e080690c0932662a38c989df30c942d483fe97072e0c5c24ef78856155474c4e558c12170c72a4ef58caa333a779c601160e2e2c0e98cb89de30aa464e4eef8b1e14f42c04eed94ea29847114eeb95020602774cc4f0c053b9e30082a9199d3b960718eac98bf241462f89069dc7181c50585db14193b864988ee11262181c26989329dc3181412489329dbf18242f38547194d3b760d0819d160d3b6e40b8163103137ae2ff883d109237aa5bccdd71bf23b643ab8b789db309cc6774ed78066089c63b4ed585c60b6c6504ed39c262732768c3d919313b366118ecc9d9f34346354ecd98122c1c03381809d9706cc6e64cef850202341344e21960a38846774e2f9cee13742688e2f04d12dc66eb876b1bb22dc2764cc0918753b1e6eb8b789d8b37ec4894ec3894a12a45824ec1971606646e84b799bb22de275fc5870d16161275ec63904d13aee2b686830add3ae659c80e30ac935c62ff846f1ae134561be837b1c76)) (q (ReplayFast.packedGroup 6 0x17fc6df8e5b0bfe39a423783b5174e181a560c5110a4e0e0c2908385158210546ca8c3916022f1430a8cf307e60fbc5a64cf38bfe31e46798bbf02c62bfc2248ca11e562bda5f2c3e507c61602675c5ff06e20dcc1bc87ef08de181c292834b0a220e4c73483f7174d35d626e86069b6f0f6c2598db69af317fc19f846f083a35e46ba8ceb17ca2f141f88afd08de359262dc7ef19363fda70ecc7d1c453e162528f849d67163c17182df1b7a180c2508eb2963f18140348e4917262c7c12d8e1c9743174c20e85471742316a53fc5fd01be29fc0bf4d0f9a1e2e027b8c45508ba1852703cafb1fa6397c7034c9d9c4a3a5c1508c3895832b145608c9c9c43123c7104b17962e2d227eacfd512d1317626e8606998317fc07781c502ae29e46608c5d017e3dc2691cd231a4a317c4894e878b563a1a689cec71a253ff61a58ffb8a560e4a789c5a107b23c4a6d2cda517093fe62f58fd29fef1fdc79c4bd188ca2f427fac5c11d56181406d8b8c9d6f01a40be8f2b1d6d3fce6c68f969fe3151c7684e1782a210342fe4f418b523d02726ce4d1c2e311a7f7c84910bd3fb62538f8c966b11bc59a4feb9002200c20884150c29330e2af8cc29ca316a47284fbd986217045334b658bce2d947de4fe9884a329a7f3cc311df633c26bec5a11af92f662c88bd89f0f0a7c74b8fc6998b38940f88f3694ff29fc5408cc49f733ee43044b1b92d225ac12c8b1b1f0d29e653c85fe9d3b180c0f18e9c9fcb179c3044dcf84da3cc467c4cdf81d6337a7b8c60317160adc7b88dce9923295c52985fd01be353c78b4fcf84423f3a6f4cde919213f8e74b8caf19a53f867618ce89d5f18242158eae9fbf157c7d44fdd8c1210b47bb4fdb8736148c1c64fd983b232ea652c5d708da16746524fd79f8218225d2c18f17493f567c3896a9c8716847214fbd98363ef2778c5fd01c63bc27e9c3d91fa316842bf4e85969e15fa71dcf770c0d35ce19a8d7296332c645834d159a2a38ec3004e3797ba38dc7424eef894e3bba7e7c1d91971351e6a385fc95a32c246d08ad108013f3616f82e31ddd393e04a802b1c9d2fa615185a117d13f2e26e8fb89f930f247e3c5470b42161a7e2c3c917652fa61548e9717d217f27e0c53d1f813f0e0348f889f83170c7d44fbf98620af46534dcf9b9e2c1a5abc5a116ad31fe2cf8c7e9957181c2e88caa9f7b151c2cf857e9f772ad45588c6f8a8e167c6374fb98ba2396433d8ca29eaf06b46c481a89c7f38fc7ab89729f6f01a40bc8efd058632827dac6451bed3ece304853d18a53ec61e48ebe97470c942d58ba29f5f0714024813e98b306cc62c4edb8c122f0461a4d0f9d8e343a6e6c157035a37327ccc2cb1f3137566ea8edb0bf93a262d082b51d113eb62ed86069f570d7c2928bda9ad72c1418f8d6a99f33e3c67c4b3d967a200469a8b7b0fba1f6c3238802951317f42cc82ae951b2a345444d8195663602741c4251d053a3e5b28e8e9bfb37f43004e4f948e393a5cdcab317353e8620f8fa09eff07fc7bf4f858a723e125e6c1d51799359e1ae8d669b27119c6c94f33854a3cca7d4c609194e1a3c64f4beb97d618225a9ce2516a536fe2748dbe9aa708046a94c2182b63082591c5bf16452d265a489689ed33da46cc4d518c0209b46a84e599cb218227d3ca51149a380a7d2ca5714a6380a626c3c91899351e01a8d469c770dec7308e3a9f4730c42e18efb1c1133a629e8f8c967f0ccc59f4ae395c61802609cd6d03aa304c3024f9b9f3618125ffc5371cb13de67bc8608962f2c5c5ff4dad8b7a36b2794c3ad1591343e6878f289eeb3dd43044b91972233a274fce9f193d299e302806919e2336c6ff8a9314cd3e862f38df49b1f11ac6c74ea380c6056c0bc4ee58a7a3e42666c18f02823332748c0e305963a447724b4992d638e45a44abf95862afc2d08ea299f306ac76b8cf89f3f107c2e18ca69bfb18140ec8dfd1f3b2a547354d4d8c0a07746a64f9b83aa33c27ccc06702f52bbe30282c704be2bba613c59f0a6a3a22544c1d71512309a7cbc26f19dd395e72b8608995f16442c785fd006a180265ec603056e012465e8e9c9d933b242ff4ddb8bd2137472bce570d26376a5a9cb53097a32ba57dc5e71bcd2bce5798afb19c53e565c58ec11f27019c7924b9587522e527c8cc310586329a7c7c1570356308a7c6c58f18713e2e79c8c9b1b313ca63f785fd0fb6326c7944f8982c20b0c6ff4f878a0e142c30a4ebf8a6a3afa7a1c601044e3d0a7c2c4811c1536fe2148dbe9f0732144a04b63831e06445b18235047a2c1a73cc1b31cf13e060d8817e9b030edc6c04cbd8caa32f275fc5a11d7d393e6f98e4e98fb20bc6f5884b18f9370608881011b8217f25e6c6011ada163c5e64c1998322b765838c0915b93a3e60d8e8e9eff38940f78eef0c013df62c88580967f0cf459f4e039c06326c2fe4f7b8bfe2c0c61580ed197d381630484251c093de62128ca29eef18242f284dd1869300e28a84dd18053abe30485d11d5d3a6e16a82d70c2529ee1228e98986f29345278a51186d359e2348d6695072a0c53d813e97372e6c74d4b8f971e31727bacbcb193d34ae5f38d2a9d8308841138ec09ee70784110821e9d833dac7604b998b8e2e62533cc0914ce2c1a740c45b1d01395e30484251cad3dc60208bf49edf) (ReplayFast.packedGroup 6 0x42408081050fde2cf45b681a510ce2dfc7478d1d1066209c5f88d1b107a392c2f68e1e9c972de476c8b8d0c0e392c3024c4b863e12cc6254e1f8fba181c70f85911c9935ae0f98d6b16f631943ed81071bf135ae52181f31ad62dfc72787ef10ce348457887f71b26041c6fc8f8b106a31f46f58ffb104d364e52181f31ad62dfc72788671a422bc42fe8c5b078a20d463e8deb104e0b8c6c94ffb882e3d9c6fa4d6b95e22db40f98a431a3a20d46b58ffb03e635ac5788b6d1a3a20d45238a431aa6316c7158a989ff717f47278c5a9ad7291c5218b7b18ca1f6c7158df895e334d459e8b7b15e21fba747c83b0bfe2db468d8d1d190e209c4194b918c0e12445c84ba387a611a45d14ee58b3e2cda60ec247183937b677d8fa31d6a2c0a5e6ce2509423e5c3014dbd9cf206cc06f8b07172636f2704c0691c1133de0bb819d19ed368e02e806d048e059c66a4ffd88d22fb26c2c16302ae36142ff4ead80d23ab2683ce770c113c1e7968f0718be341a6a6c60504ee353275aceb51f352bc66a987da9c3317fc23783b5174d2a9e2928b34953317f46fc8d9895cf0b6c3044bfb8c0a018c5fd4e7d824639f26c5cd8b15ce2c0a740c42b08d23a0260fc069183d3dc62ea8bc3194537a622a8de91ee133c66788cd715322a9a7bfce250a1e09a2752c9070c06348c6938ea51bf5331e71281ef1f1a1802607cc0f198d33b660d8cec9b7b00bc0564c5d98ba36f2730cc5d05b618226dec2db0c1131767b48b770ed63b1c3ab8c5d1b7a39dc30384e109c613443028e6116ce3dfc6de860709c613847308f6905be3b1c3ab83711c3216a417185911e693dfe3018f9705c63dfa730c2df1b7a181c268860509c6138473b8c5d1ed22ddc3b58ec70eae2ccc7308f9705c63dfa730ce611ed22ddc3b58ec70eae0ddc6de860709c2138c268860515e22ccc1b8837306f22dec3018ffd0bfe055c04685fd1e1e1fbc3fb8f39100216a40de8da303520b8c5e68ff7022e3cbc6f64ffd864a11bc7fe4af19b7a181c268860509c6138473b8c5d1ed23b1c3ab837706e20dcc5bb876b1cc2116422d85fd15e20b7c772842b1d1e35ac3018e251f2d3b962f384e109c62bc4268860504de39dc7728f7f1f2d3b9634785e709a2181473b8ee509c2138c57884690c060c942958ffb1d1e16a47fe84f7156615546f68f3b0b0e338c2ff8e251d2e30fc0ab8a669bdb37b47424dbd85be36f462e8f6916ee1dac7638757011a0ddc1b8837306f20dd45bd8e6105c633fc16d8c21172e117c62d8f0f175a044c6f9813d161a017c7d68cff1ed22ddc3b58ec70eae2e5c6de8b7b18b602347308c21175a37cc0868b0d021e044c78782e318ba0ddc64680bf169e320a7d6c605169e3eb413280bf19a93eb62a381c300be181c09c8fad19463284547813b0226070c0468e8d161a01c453285ff04d2109c612860119663b0c23f8dc09d1b030c05580a917263a345e78c4f1d2e2a427fdc3251ff52a3e6188dfe9d1b3a345478bf49f5b3eb42ea8b8e969f38946f68b4f158e2f9461c860107ce2cea5cbcc2105b633fc1718dbd1ed22ddc3b58ec70eae02345bd8e610bfa3c3c3f787f71e7220045cb826f1b4617fc034853d16ea3bf408a811f1bde02e47244b979b2a361c763875706f20dd43028607172e30426d1c08d037a368c08381a89b4702340de81a9020a38ac5c68da2984333fc6de8f691d8e1d5c5bb876b1cc2116c226844b184217f416d82e31a6214f43028c9f04de01a47fa80291d66392430080b7158e36e2610c5ff05b60b8c72b86069feb3e8c5818ff5184133fe15f816305c636f47b48ec70eae0dd40ab8d890bfe2c2c67f8b4f194617543034e8f8bce3a3c2a98c729b7b0b7c6de86011b7e11342278c989b7f2c446de86011496291c5248c5d1ed22ddc3b58ec70eae0de41ba8e611b7e2da46de858f0c012da65b4853d171a0b8c7f98ee89e1f04045d64dbf87ba2ccc5af8dbe9b7b0b7c5bd8f691d8e1d5c1ba837918ba36f4787827303ea0b8c60983c90a8e3f8c2d085869a8b14f46274e9d8c060a0474e4f0f982607d4763875704e6292c5238b770ed6023473085fd1e1e0b8c16d8ff71a8a058c22581a9018206f464185ff1a3218126a2c53d1496291c64f8d450c0a2e347f34ff7820204643f788011fed36f60fa8f691d8e1d5c1398a4b148e31745bb876b011a39846de8b8d00d2320c17182df16f202ec3018e49006a2ed42fe4dbd9ed23b1c3ab837906ea2da26dfccff0bfd31762f2854705be31746df85250c0d36fe7b48ec70eae0ddc6db8dbf16ee1dac1b8837916f6144471284ad0962129c6de81bd095a180c14084a70c0238940468c9b17763ce40ab87f704ce0b5c16a87ef18420124087810d027204f45818bf516a63a747608e7b187632aa6dec6010c063b1c3ab8b770ed6398413382db05ae0b546de8e6105b6099c763875704e63dd47e586069eeb17f40808ec70eae2ddc3b58df702ae3dd47898d571f7936f63f787f71e7220044018fa71f4a385c30085fd006a36f413981bd011a308458f8d751d4e3bca6bac5fd1c563d5c2e08f749d4f03147534dbf9ed23b1c3ab837706ea17fc6df8d75169e12cc6f64d7585be17947b48ec70eae0dd42ff837106f22ddc3b58b7b1cc235d467587f71e7220044018ae915823da4763875706ea)))) (q (q (q (ReplayFast.packedGroup 6 0x310e304841f188535162f38d4497e72fcc6ae4f079e0e2522621c5e71fad3c8641e8f210bfd3aa61ef8eda9eab3cb47aa4afd8c0e123c57e8b9c97f307d46aa4dc79ebe371a55dc96904c225aa74ec8f91d393c867908aba9c0709747014e9d9b323a72718c59f1c613c160d388669a1b17fc41e8bf11a19371e7ac8dc71e092aee4228d5d97e233d2589c14500822c4a6c0c8f91b012ace55b8ab31aba2aea57ecafd17f131a647d8c689f9f3f3c3004ec99bb22e027b9c2b700920a047b94f0b8bfe3c2c7644c15982a3aa43008c890c052cbe5978c431c65317e7b18c5f1e01316e7638c5b0fb93e4e0c88f929c3b1fbc70e4e9d9eb23c1462fcc5f121d36363008f3318ed29263018a4b1492363474e4ec79d8e3ce47818e951a25391e78f8b82979f02b41ae839d17dd3f2e73b8e590c0d348e16f8fc8970b2fcc67a8b8517e2348a5bdcb7b1f9631943ed876b0eae06cc7874d118ed634427e0cbc11cb134466ec8d109beb2f047dc4d1b9c4a129c75e4fc98b2a0b8c7e44c4b82023d82752ce231d492df65be8dea9a4720ec78f4b7796ee3ce47818e951eb538767e587f71e06316c3ee8f5a96df2dbc70e4b7996da2df468e8deb16f12cae7e58b2a9e0b24ac7824f5592563d52780c92b1e01398e7318d229b33398c48a4dfb9bf6348a6c0cdfb12292e1642e8b84967b2cf44194a8d967a20d269acd3510652df669a883496db34d45b64dd59baa2df25c0cdd51701342e6ea88309d8f3b1c6854c659d8e31925bbcb771a152a2e5458a8c9ee33dc43044d8b9c56362a55dcabb1b012f362538bcc998f07fc6634bff97fe18227f1c58f1fc52e965d285fe9f3f3e7c3044fe78b823f9a798cf310c0138de1408e3697b314f45ec4b9b884e2e6a702ce050c11307604d8c1c99bf056466f4ca58bc63292643c39d1c91387668e8e1c98eb31d44788c870b2a3f12643cc870ed62ddc6328d351b32312c68d841f0bce37d268dc86716a2388c68d82db083a181c1718fc0990f151c63a88f1190e2f3c72385c31caa13743034e5585b219141708b751caa37dc2ff4bcf8b86321c63a88f104e60b7c5e783c90c063b640f78cef1f9a0b8c73b84a51d3d2de67118b509c3b38745a84e47879216547234e9f89523a7a723c5e5094e1602643cc7511e23e846438e47037a3e842fe81af011631d447882df02ae06a41ee82e31931391e6cc85ff0a7a0b7c20e85fd1c8e0f74083810516f217947774e478bfe391c2e18ae51de205843038bc11b093bc62fe81af1de217fc29e8e470b1e170c5918ae50fba2dec01a808b1e1e06a43f780b90fee350c79c8801100610546c38b4108620814056806919fa37926c3c801100610446c38d951b6a2be41ac833516e630b46bc4cfd97aa181a643cfa110ce1f745bd8d3518ea23c4625883516a2388c643808b037a33f47da83dd05c632625bcc2e3192e2b1c2d4860316f239dc5c68f450c09346e41a8dea98eb31d43ee8b7b1a6a346c63a87dd16f634d46fc8b7f1a42219c7308df91d1e2dfa730c827106631f4730835d05b618242128afa9a37346c5bf8d211ed2219c7d08ae69ed3209c4198fee9d1f219c7b3841705b618247e086069bf331d43ee8b7b1a6a2db42fe8df918963a3c68e8d9910662ddc413876b036611bc04581571ed23c3c72783dd1ca210cc17182db1f653da620b8f671be931d66fc82e305b6182416f83c90a7a31d27e5cb7718c935ae3028b8d1a9935262f3853d1a9137e63018df916f634d45b68d6b1f963da46b582db1f4218227b4c827106634746908c7d1ed22ddc3b58c5d1db20d747b386091fde10946f34fef8bfe20f45f88fee9f9737e45bd8d351f9635ac16d86091bb6181a7e5c5ff107a346c5f88d2110be2124419882705b63f2a643c5ff1076321c7f74d6b9bf22dec69a8b6d0c0635ac4338b7f18963a3c68d8d1d1ed220cc5bb88270ed606b40ab808b1c9e07bc7258f0f020a3fdc3f787f71e7220044018fa51b2a361c70b8b9905b6323a725c60303de2ddc3b585fd18b6043472582db0c12107471d4c8f8c1217b401a808b035a09cc16a82d704ce3a9c6478b1f15ca13542e38b1c973300d45bb876b16f23b641398b8d0c123a9c64786050c0e39dc28b8b989bf3180c0f782df1bf1346e41e85ff16da2fc468d4c4b96da20d468e4df99bf2312c2f38fc69c0b179c2a38e0498970b6c3044df99bf2319469a8b6d0fb61f744338b7f1d1e347441a8c5b02023d826fcc2db1bf1387e5c980ac9bf337e430485e506be180c70f8b770ed61f741e48c4b17421f741e48df9189618242f2835f0c06387c5bb876b0fb606bc6b58de3011635a44338df716fe17fc726841d167a1fbc0e18f570c0e2c446b98e191609378e4138b6f1bc6359c6ad8e8117c6058c21685ff107a2edc72d855317e20a047448d1b1a42217c4248833167a1fbc0248cc101de2ebc6f88faf186239f26f1c08b0c0635ac4338df716fe20ec7268d1b167a378c73687ef1716070c15b8cb103c63d5a5d0c5a10a8e2e842a387dd0bca116c16f8e069743219c6fb8b7f0bfe20ec2378ba10776174c4138af516de346c56d8e7f168d3f2e30485e50a8e3f2c3034e4f90ce39345bf4e7f863a39fa6fcc60316ee1dac16f8ed90c120b8c7e3c7dd079216447e34e4d81163a3c0de8cfc9c3f2ddc3b587db1ad6) (ReplayFast.packedGroup 6 0x3cf60508f3d020a318c14081ef04da336468a81d51fda32ea6a8c1f91aa1328e1268cba96cf16445b34b7796ee316a56bc6090a8e2b5a7f6c53d1fd92f565ea860697031d5c3b58dd9170131c63048c7119452f565ea815702c635c27f8c6090bca14f46514bd585be0b6c3048bd50bce3fc43004ccd81ce333260ccc19024a3b325f5c6090ba214dc2e084d117d531c63498c7097ab0b7c16d860917aa18047e485fc967f2cfc5824bd58c020b6c3048bd51806181a5eacbd505b6182452a8bb918963b843034a5585be295252bca571e0638d466e82c71ce23c9406f8e6e94ab18042c78a5516fe02847678bb296ff219c477875718ca2f544138b6d16fe34d452a8c4b18b631f47118dfb105e1fbc5f8860105b618243038f850b1e277c29b8c0712fa06ac3b58d111bb22b945c488f91b32317c17186391f922ecc6148ee5198e38b455187dd07ba18144a089071db63f045868c231d3a243c2148c3119c62b8c41e8ec91f2625247888f5318c2394c5988da51cca272c71989bf137a33846008b491a7529562ff860105b618243038f8514a93b862ff86011f0a2952686c58f0c1214f467484a51a19369679f82e31cc92b0e7ac8e9d14ae2b0c58a8f209a1720f43ab876b1a16369256bc60919320f541ed8df499b306f466c8c1d1c553e162708f849a070f546814ce199ce362a7f6c5e51fd92f5616d86090c02181c5ea8ae519c213845e08b331a053e0e7208f8318c133867c28b331a062c12772c4a11dc936964228da49a3b14d45624e3f87c212a42c04c6198c238fa7a9cf531a39338e4aa8d2e999b037c6664c3f8fba342c4138b88967f2f0c5e08b3e94bb0ea452e4cdd9e063dac71a4a95952a33726d1c17502de37ba52ec3cd156d34de303852b09c234da5fdc60503ba2fea5e3c42d09c6328a7d2c26d171a09a268acb8d1e99386670c85fe9b5304040f78047014a36a27c0c18d1f012c665378a7f14b62c6468a4ea987c23aa2788cf111f4a2d52786c1ab1e1d37161408f4c96bf134472c4cf99e62055c67c4b6d9a6a2db26cbca6d160d3b766e38edd1eb13b3e1ee83d91e7929e664c8ed107ba3362686cc3909523dc25fdc26d17f52f6e1a08bda95c7209c5718f2d14ae2b0c6864e19884e386252acd7115ca2f0a687c7571a1d2d563ab876b16a9294e2ff81bd02ae294c52a8a790c863c2a723c5e50a8e3f747e98eaf1cb5373e0ab86010596373a686cb151a1934463ab8d1095a70c9c5694edd904e295c7818ac31dba2c547234d0f8ed637646874d3b92aa34ea559c53d17292ee65dc82e305b630a43034bb997720b6c3044bb985be2ee430185e71bae12ac2578bcb07b2351429e860705b63ea42af8ab31db534ee6bf8e5316622d7469d895d1c823b3a5aacdd916a93b3e4e08e33180e3992764c5ff17e220f441387571d923b3a5dccbb905b618225dccbb90c06365c0d58b5f05c614f46e28e251b3a2b1c1ee83d51bde2d2c78686069b8b181c30182df05c616a46e28bb91b2e2d7c73985ff0c0a3e3c0ab852b064a06ac1368bc7169633641ee8107020a3ccc5c68dfd14ba07545818da3160e30fc2488ce2978f180c29585a9064a2f1c1a0834719c212bc2558ad29e1b3c3456b4e659cca3b8252eccd314ba34f25c4cb891aba2fcc6dd8dd496bf0b7c1718b5f0bfe3cdc3034b5f8b52371429e81ab0c0a09b40ab8c1d16be0f7408381051c56313c5638f33171a07546fe8cd31abe34f608d8ecc9e6f0b6c171853d0baa3cdc1ea83db17823b546518f71085212ac69e855d188d3cde29e85a91e6e313c25784ab1ee22f0c5e08cc31f512e562c883c90b0d365e30385fd05be180c2d48591079214f42c38c4d095612bc301852b064a17442488d97172a0edc2d68ce318a2180c5c88ad915e62b4263dc9050c0631ec5aa4bb98c022ee43034d5d9aba2e225fdc605048e2fea5dec3bb0b560c942378bbc971320ec42285ff19ea2e245c24c5b98ca316a546ca8d1bd52a8e5998c989887310c5518aeb02023d82551caa30c0d2bae16d860915d6345c0d68dc89a2f0b6c30485c305c614f47d4860696cf2d9c6274ccf993a333a592c5cd16492dae5b58d171f4e2d22575c2db0c12151c575860705b6182426885d10b8e3b52691c60909ba17942a38fb895d7181c16d86090222044c2fe82e315d6348c300810d021e35aa575c3af0b8614f42c88fd70aca3df4211842115d62c14565842f19692cbe64a8ee29a4717f416d8d230c113ec62c88fb096b3277c5ac4fa59f4a2cba6bdce5b1af53b866458ee096ef2ddc6e18b2a9b2f14ac6cb8bd2973726fc5cd4d37891a367a770cee313b22d6464a4d179a2e25cc7704b6b92e22daa732ce651a6d38ce73289ce9c27384c69b4b9b9c26273a68ec96312ed34be4b08d2e96db2db468e4c8b93fa322a64ac9fd192937a629a8de89bdb30c42e08dec9c4338845824ea98cee3aa27a5ca431e953f067e086089beb37d43044fcb9f9618227b9c1ef1ee52fe61218bf89bab342c6ea4ab7956e2e6a6e3cdc71c65342e7638d0a96572cac79c4ac58b420f642c34c438c0e0b6c6214f4d83de3d327ecc60104da3f62602c53f1809375e1ec85a91e6d38ce48286031ebe38ca589cb8b16262c1a63dcc7b1bad295e52b8a55165d2b0e5618ac518293c0e5268a4f165d38ce7ac8c7b1d39)) (q (ReplayFast.packedGroup 6 0x3d9c7684cf9949633e46268e470c0d3136525860719f218242f38b090a6a17445e38beb12822ee46268bd507b216846628ac51d2e09b4798897d17b217f43f787570fba344c7e985ff17e231944138d351fde20f462d8d77170e2db468f88f11bf632245d189071d8a3b744aa8f63157e2c242d08a4b19f218245ec85fd0a6a179c7e986070ba22f1c5d18bd517720f646268cc514a6343a55fc9cb157e2c5478f8b831b363c647a9895d1ca62cc479f8ed31c82156c2b0896b1c1e13d45ff4abd98462c1a687cb09177231345ea8a4b07b2168467c86090bce331429a8ac51d2e09b4798897d17b217f476b87ef0eae1f7468985ff17e231944138d351fde20f462d8d77170e2db468f88f11bf63224687835d08d22e0c6c0860717d62af46c78941162e241c76e8d9b1a5a3c647a98e5316623bd4720895512b93bd65848c0917aa09b479f8c0713963bd46738d5118553bd60718ef51f32306267cca4b1ece31345ea8b0917720b0c2ff8a4b0a6a38e456285fd1d2e33e2626ca4b05b618145f58606949716845258c4d05c62cda626c5a1161214d45258c4d0bfa2ee42ff8bd51e9e33645f48dce99b3181c16d86090ba23d3c58485ff0b4214d45258c4d0bfa2ee45ea8cd909ba17946e98c3918623a5c67c4cd985b617fc58485a10a6a292c62685fd1e9e3e3c43388f10c0e1f745ea8bb912fa33644aa82e318d133e60f7826d19f1373e0f78dce9e9f181c30282db05c630a2525ca4b0b223f12525ce25161217fc5ea8bb90bfa181c52584a70d1612c47a782a91b9e17f458480e317aa06ac15481570a6a181428984cf18520b046728b27181a0f741ea8a7f1ea2390c58c4f4f8bfe2c242fe8f4f1f1e292c256868b094e181c0ab8bb90a6a2f542878f5505b60b5c16a86091cb23cf46188f949eab17fc58485fd1f1e26f45f88827107a1d5c62d8d7710ce33d46328d351fde2e1c4788d8117aa2ee464489071b363d543f787dd16da347c731876b1bb23b245f08f2d1ea62554780895d1a660b6c614894116ba2d6c5b58c069e9f292c30286070d160b6c6144a4b8c0e2c242fe81ab1c4a2ee42ff853517aa292c15480e31e9e2cb42e88d9905963a446e78ea3164e12dc25284b519c2390c55f8f4905c63aea6ccc6071e9e174429a860509a2170476a4a4b85c626f44be86070fde1d5c3ee85fd161217fc5f88c65104e34d47f7883d18b635dc5c38b6d1a3e219c67a8e6317aa2ee464485a10a6a292c7c7895505b61824614894119b21dac6348dd9164a3b244788d99192e3b9457284a5154629e47ac83d5120e2f041ac834716963d8c7e08f1d197a3f6c6d585bd1e323fac7a98c671c05292e303860505b630a266cc0a118c633641408a4b1a2931a64de875718b62c242ff8bf118ca209c69a8fef107a35dc5c38b6d1a3e33d47318c2912821fbc6898be71b563a743b58ec918d23c1c7a9895d1ca6301c7208f8316923e9c5aa4ef583ba0aa477a8d4a96132c2416d8fa10c11384e6e286029c432e2c7ec4b6396c63f625d1cba31835397e29a85d91cbe38a461c8e21091e15646be4b099612181c16d82e30c1210747eb4ebb8a6a16841db8e2d0ab63aea584cb0905c638e2584c5ff1612312c2fe4e0398c2394c6034b0985c62c2471cc5a10a6a2e525f3cbe71a563a744b4896b1c72380c7904b099612181c16d8d22980f26f46038e1317362cba584c60716120d641ad8bf705b60b8c3048d031be92c265848bd504da25f43ee85fd10ce1d5c6328c5b16fa388c5bc860705b60b5c16a863905c6182456b854711e23ee46fd84d1049213842718941166638a45d98ac71e66077465d8d0b1a06306a685c603120e32246e282251d8a3d644aa8be71bb22c946858d9b1e323d4c4ae8e5316622f544be85fd0bfe16342c58abb1c823cfc5fd89ca9e670b8c2d08bd50bfa0b6c30486070a8e3ee427184e116663ccc5638bb309a22504584824910ce1d5c6328c5b16f22df47118ad711e237ec31c897d0fba26f46038d030b1a162c6398603120e32246e28ed71d8a25547ac8dd9164a3d8c6858dab1b363c647a9895d1ca6384c6458ee3192a2d645cd8e41162e3afc7ea4bdb872a2f6a79fcf3f1a72322c7718c95180e2d62769c9bd180e3b4c7098b2e9613181416d86090b8e151c1718b5f0c0d2cbe6458b59165d3afe2328abc9e8f0e5c7a34c0d981a3afa676c3d519da2cca794c9411e3136862fe8da11e522c2252dc9551e0129fe2fe82a90582038c53f8a5b14de3bfc5834b5993b22d626ccc8fb1b31322e4ef8c8a9ec73d8c6974f019e0234ba5f3cbe71a5d34b67b18d2c9e5b3cb44a54c6798ce31ea55dcabb163530fe61f85fc978f2f1c3044b5f96be1822723ce470c113d2e5228f4a9f9709147e54b258a5a2c927dfc2e31f7d31167608f9501be05fa77fc1db1dfd342640088031a12311265ec6090b7617246504a498bfe180c14080ef1d62292465e8c370532358261bc5ff186e180c7588f73149230247bd4a538bfe180c61b8a531f1e2e2c5838db11fb129365ea8a4d149e2944113803316260e745f683f9192e36326c7c46906ba0f64304853d1bae363c6a283250a5612ac257858b07162f2c6d68fa897f718146a881dd055209b45fd82cb1b16358c56a824317f229c45454b4588de39dc5e08ebd063e2d1259ac31f1669) (ReplayFast.packedGroup 6 0x1a41718cc71f2e39dc53d8ed5151f058c5474aed95da3dc270ccfb9035a01a47c48f8f01be38645e08c7102c63eda67bce01076a33dc7844fc380d237fc7e18d891d3230f475a4cf7967233da540ca7d150138062ea8606996f17543034caf9d2e163c2c88caf196d3a9e0458ea695032a040bb4bcf88ce2f3a745c5fd0c263a2c1538cfa996f18042fe8cb71716037c7008c0f03012b5e03481b7059205f27dcc2db05be0b8c7dc8ad70c0d3ee67dc82db0c12151c1718fd70b8e2d7c3034fd79fae35343004fd79fae0b8c16f82db0c12340c2e185470c0e25542e88ca91bea0f6c639890718853f5e17182df05b63f5c3034fb985b618242a38e7705c63ee43034c439886026416f82e305b62b5c3008d230c12151c7dc84d10c0a37143b58e1d164a31d46448d2704e6138c2708e291efe09f42d08b3317623a5c5ee8e25128223c44be85d105ae0b543f789bd0b22314c7cf8d03195e16342c585fd0fba2a344338acd196e3d6c7118bdb044a2f9c7628abb1b562b0c6bf8e53180e39044ae8f191b363c846408aef1a113f5e30186090a7a3f5c210842319da31ca569c2010b422c2c5698dae995b32b45d44aa78bfe2a9c70c8db297ab0b7c6524ca98c12108c2718ca89613036c7384ca5994a38945848bd503de180c5dc86071ece0b6c7188d9d01423c342fe82e3184d3d9e3038f6717aa32940f78e730c0532967b382db0c1232942f286071eee39a421484271cbd32966528bd516ae32442c88fc4994b181c6528e8705b618247a682e31c7217f2652cb5717aa329464885911f89329616d8607194a3a1c3048b57177a2974632894105c630a2743c60705b618141718c28977b167c7b38bd5177a3a1c1dd846f064a17f41ee83fd035634a25abc60716ae3d9c16d86091eee179421484271cd2397a5abcb5705b618225abcb570b223f125abcb570c0e2e5430285fd1ece14d45ea80a103560b6c1718f4d1cae092470985351ece2d5c2fe80a103560b8c72b84e109c6181412485d317aa167c7728eb1084a3b7c7548b65156e2ec2758c5fd0202070c75881ab014218141368f0f02c636247df81d51f3639ac5388cbb1b46298c78b4e579cae39747874f4d96120b5416b82e317aa0b6c0d580a104da3d9c29a8bb905023d346318d151c5e090c7e58d8901b634346188c4519463aaa5cacf670ba614d426885c11da92d5e5ab85911f8929767b38a5d0696176429a85a1172a0f241dd8b25167e177c5a18bd1160a2f042478afd17be35f25abcf670c0e0b6c3048b571eee179421484271cd2397a5abc60705b617f45ea8b570c0a25047a3860318ca36a41718639194a17f40808c4b17aa09b40d58d71166a058c5ee8def1f4a04dc7914c658eae319458488271a6a1dac6ec8b7718fa32944338e230fba2dc461f89071b8e3d7c5b68b511cc62f543018c8912aa3d8c136897d0bfa06ac3048f670a6a1fbc59282e30c720b5c16a8b3517ba148c75e8e2f1f96343472e8cbd186216f44788c451fd6366c65d8c6d1e323d4c0ee8be11ca631845984f478c0e39cc7b34b578c0e0b6c1718c28967f0d647b38a5d15622ae459f8b570b220d2c2ec85350b420f241dd846f1e8e2f246ac8c4b0ae6122c6d04b579ece0d2c29a83c908de3d1c6ac85d916ae2b3c6be4ca58c123d9c1a5846706ba32947028edf0bce10947ed84e309c216ec7548de91d052cd67b38e730c060eec2d086090696176429a8b35173a0d6c1ac8b3317863cd47ef8d3e966b1684304834b0bb214d459a8b9d1ee22f0c2718b451f522ccc79a8ab78abe2ada7b3cf671f623d9c16d8a4b1c8e181a525c5fd0bfe312c5254f539afe3d4c6428f289ecf3d9c1718e3896632cc46034f67949617fc2fe8c4b1ece292c2ff85fd18962e0429a8ed0970317fc0ab8b81178e180c1408a4b00922f540f78b090bfe17f462582db0c12179c75881c519f214d466f8bd5178e180c6448b090bfe2fc43ab8c65104e34d47f7883d0fba3b1c6bb8b8711e2241c7628a4b0bfa312c16d860717d625047ac8b6d1a3e37ec4aa8f6319f22e0460e81c51492272c30485e704da25f47828cf51b363c647a9895d1ca62cc47988ed31c8207747a18b49017a2e9266fcdc51f4a3f2c07f80eb19be036c6188f811f2634747108c23031e302c6668aa902f62a845558a8307b23e1c12682b31ce938860f78e211e152f1e5258b090bfe17f462582db0c12179c5ea8b811d6233e460e81c504da14d42cf860717d617445e38e311c4a12bc2558c1b18662f2c5878ef71d2e3ea47c88b031bfa155c7cd81d518fe310465f8a7102de353c56e8293052e355265fc5ff181203bc7c98b07197e0a546664e318c12179c29a85d1178e167c7188f271f7631bc5e08fc10aba382a68eca4b17aa07bc2ff8c4b0bce33e476b8e971a392e0658485ff17e21d5c63288271a6a3fbc41e87dd1d8e35dc5c38b6d1a3e23c46fd8a4b0bfa312c4be8cf90a6a2f545c0835d1706360462689411d3a0b6c30485e70c0e363c3018907191207bc6cd8a5b1e323d4c7298b3112aa25747988e411f1e0f642348a4d16913cc65ea81ef149617fc62586090bce33e41368c0703ba0aa47a18f311de9363e3038a4b0bfe17f462582db0c12179c6c74c4d8bfe292c2fe8c4b05b62fac3034cf98c0a0b6c1718c290c0d292e29a8a4b19f2))) (q (q (ReplayFast.packedGroup 6 0x3f0c16d82e30bfe18046358f950c0606cc302806904ee00d40498c57165229a47f48fc30c0a32940498c571652180401a827703662c340348aa51c560b6c17185ff1f2a180c5408b4b150a02c464382d505ae2fbc1ad8d3714d22ca42ff8e0118d6329401a8b05196e2f0c5b38efb18f23db45838ae11e2a3a2c70a8ef89fd306a47f48c311df636f45e74c1b812602b25bacca5036600d404b80ac9bdb329430082db05c638046358f950c0637b45ba8ca71f12315460d86071fe2389a7cacca50c0a180401a806904ee06cc7ca80ad013232927cac605194a180401a8fc303662a0416d8f951c8a387c13b8fdd1f9e335475e8e2b1b063db46c88c1f014e329260fc35d0c0e307c7bc8e371c5d307e2ff8c1f04fe2ab413480db04862c0c7a583271ff9307e3008277006a3f3c7e181b3183e3c5476b8c7718122b5c6e84eed9dda335a556caad194a06cc7068ecb1d9a2e2c52c8d4517e93e563028ca50c0209dc01a8fdd1f9e335475e8a811c563f0c0d980691bde3abc04c82d7150a0b547ca860500d2180413b81d5048635046784f959f2a31dc1538e091eda3a6a704c069058e38245358b0318023daa7cacdd1058e3e527eec1ef0c0133566528ebd1502180401a86051f8601a413b81b3012202b40f7824719aa3f3c5528a69160e03547ee4f15854e3c5275ec15f150232940d986050c0200d470f86011d7a036c0b88bab0c0a32943008277006a3f3c54082db1c5606cc0348c4f1a0e3ad466d8d89182e300459080ac9d7b18040ae8bab189e0b6c0ab8e2b194a06cc3028e0d02c6180475e8bff0c0d3af62ff846f1a0e329413b8ebd0c0e0b8c5ee8da71fe23e445d3831f07ea3cd270fc0690c0209dc0f7808d1f9e387a627c2e31dd52a0616d86051c323f0c06f82db1c5632940d9860500d218047c785ff1c022a0465281b30c06037c16d8e2b18d638341e482e3189d2a066658a7d150231ac0b18fbe9a8b0f646a24e2b85b638aa680cca50c0209dc0ec8fcf1fc635143014e2b9c563294302860104ee00d41718d011fa23d047538c6b07ba2c440ea8cd31fc604747338dcd154d38ae7158ca50c0a180413b803505c634047e88f41036601a40af8091015a29a462b4f41994a3d043018e1918d6180401a8277199e041408381b300d22c1c6f081d51b12305c65780ac9fa30b8c1ee8e251fa132be7e18ca518b231ac300803504ee180c66783dd036601a46578b071cce160476b8de1172612c408e8d6d0c0e0d1c5828efd15be3ea25c9cd8317263eac3034d01820a041c17183dd194a3f0c0d9860500d2180413b803501322e346358ac71f3a3af40d182d705aa2a946808ca500d2180401a82771d5e2a5c0d98a691d8202cc5348b291f8616a45eb8d8d0bfe298455e4ec18c063f7470c8b069a03340458181d519a63f8c7608ee89c333e3c70c85fe9fbb01a4300803504ee3abc76b80d3054e3a6a7cec6010c0a07647ce8fd89c8b39143038fdd195a396c16f8ff89aa7025c6a98ad2961305747dc8b089e8304247a04ea7835a3a9a77dcefb15261822559cab30c1133b667686029d5f06b47244e6b849239aa7bccfe51ef138666528e190c1132b66568eae94d73ee45354cd582be33526e6cfb91b993e3e7dc8f8e985f31dc6178cb89d833ee408e8e2b030207547608cb89573297c0d680691f7229f455c8ab105aa0b5c16d85fd02423bf40c08cb714e617fc5b18b069a8f01a40d6826f1c922a1c5488ac71bbe0f241ee8d46952306b40348fb914fa09bc7248c7715222a6c54f8d97058e3a6a735cd6d09d639aa69acfb9104e34d459e8b7b0fdd2dbe63e8b6f1d492c260d58b089f733ee45ea4fc39f722f527e8cfd10c112a9e5538608996f32dc3044e019c0218227f6cfed0c1134de69b860895472a8c3044d459a8a18226c6cd8d0c1135266a486089bdb37b43044fe19fc218227dfcfbf0c113c26784860899d333a43044c99993218227b7cf6f0c113bee77d86089dfb3bf43044e2f9c5e1822749ce930c1138467088608974f2e9c3044bfd97fa18225e1cbc30c113fc627086089f23138c3044c55884e18227c4c4290c1131ae29e8608995b15443044e3d994a16242bf83dd1c1930be6b68c2e9bff37fc71e4fd18a8e3f42553c6070a4a17fc5538e01178611bc18e8cac97972f2c3044f65805206b41378e491eca31aa638c26f1ecb025c01481b300d23d927bcc6090a7a3de265bccb71786329a7f3c53d1fc2109c6534a939d262a4c7f34eeb82c23bac3044ccf8c023f3c0ec8221199d3bae0b181571dd631c2552c605058e05f45528cda9dd738042ff4bff89ba1822656c5ff0c0e13741a58cac9e830f747a04c87835a321a6cbcfb900d209bc0d68c771c9229846cb4f798c1238047bc4fe99fd218227d1c6091f462ffa7f4ce011fd129f653e8eea9c3338642f28fb9035a01a47c48e0108de3fb429e860118aa14f42f28fb9035a01a47c48e0102c6055c7c88ff11f86139c2748b0b166633dc5db4c559bfe30c47c88c550852109c7348ab51b6e35ec61c8c930bfa3a5c06f8f5c9c333864700853d1f2d38662378e190a7a0b8c6634e1984de02647dc81ad00d23e2470082e30a7a38645ee82691cee29ec5478ca09c33181c7dc81ad00d23e247008da7063e14f470c85fd07923a847be8bc115da367a7cbcfb9035a) (ReplayFast.packedGroup 5 0x31f44be84a1094a12a4711890716de32dc4aa8ec51a5620f47ac8dab1aee35fc67a8e531b363c6c6034f898bfe3e247008fe70c11326671583dd19313e36715858f194a18143038c3518d63e345e6826f1a362f740348c871c5a31ac7c684a518923f8271fcc6b0b1e38fc2288c05179538966358ca50c0a30d4715826f012e3fb47c68e25179a128425282690c062f7430381071b7230041938b0b08de369a585c6051616041c7dc8ca5012e09bc0d98069186a38ac2ff815714ce30c47d48bcb173e3d941ac8aa2986b38ac61a82e3150217fc7c48c551fc12a0661a82e31c5631ac2c78a811c7e2f2c2288bfc950318146528a8105c638ac6358f951bee2e7c5a58f8d1c4a128425286030c0e2e346838c3502c60b8c6528fa30c0d2e365c6802918e233441938bed06b2354a7cac105020e2e3261ac6071a0e0b8c61a4a8181323292715cca50c0a38ac16d8a811f2a180c6ce8dcb16123f0c3028e2b05b63e543018d9d194a2a04706817302d6036c0d980690c0209dc12382431bbe2e346b78b751a0a29b452c8b0703b22a547ec4b098132341c6528fc300d2180413b8b091fca375c6a28e251fc6092c7758f2496133294300803500d209dc0d980ad1a0e31ac58482e31dd52c2630082471612377c6528fc3036601a413b80351ce23c946f78b3918620b1c1258a85155e30bc6698a9b1e2938362d48c6b194a3f0c0d980690c0209dc01a8e0d1cf205b412582e31c7a2acc71284af09563cbc6658f3515723aba73ccca51a0e39e41718eea9b973f0c0d9860500d2180413b803501c607746e58ee7059605dc6ee8a7714c536766528fc303661814300827700d236745528e2b05b60b8c6a68c6b1f2a180c5408035193a329430286011b3a38ac16d8f950c062a0401a8ca500d2180413b8eaf1a920b8c63583d91a8a2b1c6808e971b222a4264ecdef1d5e2a140df85a9156632747ce8f6d1e2a2a4264ec601194a2b1c64e8cfb19da06b413780691c922c3416a8fb914fa297c5438d47193a2ae454e8e970792049c206815315922d8459c82b11d5a2a22676cced0c0d2a465488cfa9b3b055c6a6cca50c0218140348277006a3abc6a682db0bfe32946358a811c56058c300860500d209dc01a815f02ba36747ce8e1b1c02296458382e314ea38446534e1b9c3607547768cba9a9b0b6c2ff8e011f8632943008d4d18d62a0471581b30c0a01a413b803505c62a946f68a43148a291c5ba8ddf1ade3d2c7ce8a591eda36445838a7314da29d47388eb7186239ac59c8eb9185e3dbc74b8e9b153e33226f6c5ff194a06cc30280690c0209dc01a8ded183617fc6f68e2b194a)) (q (ReplayFast.packedGroup 2 0x3a4c6188e2b03663ee47c6802f1df637fc7758e251b123e4458881570bfe31ac5838a7702ee2ce45998f091fc13ea67158c6b1f523e247158ca5013232646358fa902c638fc16a81b303522abc7dc860518b226f469a88671f1a00d4477802f104e25045f88f8f037a312c0dc8b490ed6295c70e8fed19d2) (ReplayFast.packedGroup 1 0x2df05b60b8c7158c290c0d38ae71585fd079216442d08bb09c570b6c17186070c0a38ac61a8e191dca180a61acc351f523294302806904de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a00000000000008000a000000008000000084000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a00000000000008000a000000008000000084000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a00000000000008000a000000008000000084000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 91, 123, 157, 159, 175, 229, 231, 235] 0x8a00000000000008000a000000008000000084000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
