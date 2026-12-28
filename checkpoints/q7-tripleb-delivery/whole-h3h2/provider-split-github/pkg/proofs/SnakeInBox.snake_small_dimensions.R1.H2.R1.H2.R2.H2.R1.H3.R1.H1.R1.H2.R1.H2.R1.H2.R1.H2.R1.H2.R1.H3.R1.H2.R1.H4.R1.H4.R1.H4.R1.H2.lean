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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17265f985c917e924e663e8938927f148c40b493d87921784364893b91aa244248cc919190d24e648c8c84926f1d1c3a2882a926b11f4499c45f11f11ffe3fa87fe92570e144834929903e249e39c88db0e792496271843c9247130425d4921985e0aa4618491b8c562244314491999021734641491788c61cda27bc4f709ea0efa489c66d1225245622e83be922719ac1df49118792243e37986c4921b0cec1b983cc916712cc45984b4921718c4319882a92130fc444e83ee8b8f171c40f4907902624142218449077e0f342f2859d0c1d2416409849711661252464c62311921882481c5af0f761c82472c8e510350a6e14c88710535240640b84ef0fc2146247fc66f077d23f640983510986127a47dc8170fc6146247cc46d09d6110c21e48f78f7e1eaa47ac45f096523ce3f887b90ee61fea3bec0090fea1df43ec87fe91e3205431886330a0e143c3dc87b7105623be29985318a6223a2476c7b111aa1eb2475c70d0e1e0efa474c6350c5e0f32473c1051031238e1a886350c251a5e12d82ec83bb1a5c47141db83b607741de48e587621a0c471c69b0799238625e88af096d237e05a80b7078123760ec81d707790ec640d867f07621a0a455cca1196122563268afe910f193457e48858c9a2bea441c64d15f122061eb8a1490fb0f5c509487987ae2842435c3d7141d21662328a0690ab1194502485388ca280a427c4651401212623389e89087119c4f3483b88ce279241cc46713c520de05289d8906b1d7c4c148338ebe2602418c75f12fd20be3af897c905b19cc4b046a38d462542413c6a3129d1b5636a89428f9f1b544a0460792661f3c3038924904b1f3c49048238d86233436348218f7e0e44288480b90220164404c24f014d201e0c682be900b12f444884ba900707541de476788b212ea37fc4bf08921272212c425084e20aa347c0ab102119e658885c716251936579847115e9192e4f5845113d9183629385290a5614b41e6864b0c9a20aa015c811014e00ac05643a992b2256c1c9c393102901761d4805d102d119e4ee846d13bd11964fd89fd01b71194233881701b6207a2f8c9eb10b227b22f7ca1701fb03f42edc48310250f5e50484931415022e1eb808b103117564e489c710aa2672051c9b1014626ca052c0a5138626c44d985d7014a1c943af89c30baa25cc4c18995014a1d7c33989c30baa27144d489ab133a26444c0880312e1175e4c38853131117564d989b112d221244b540a5900a02943af89850e4a25dc37f89670d46255c2f785db0be2183433c85d70baa32bc65688e68bab175447a45d78bae240a33cc67912191836306891a8be317c449545db8bb624ea2f7c68f129102963af87250ce61a8c36a89991336261c4c4898312e625d44b4896b12c625444a180a50c0e17bc4918925123e244c12b8910814b24cc496892f014a1d9a402c75f0e4a19cc4d689af133a20044ca898312ea200e4b089591086256a400c99d130e213c4c447cf8f9e243c23489108f9f17bc4894767880a20423afc979092225ea392c6730dfe2592339c7250ebe19cc30385ef126a24dc4978923124a247c489823d12211d7e36a89448e4b1a8c4a946ff8dfe1b5434789468dff1a8c4aa46d5927a11cc49f46a3929611ac4a6468f8bb619cc49c45db8be2176c49445f18c1a17c448c460d8cf2183448546798cf21a3c6568cab11c91a3e2ea88f28cf3175c48046738bb6181c49345db8be2176c48b45f18c1a17c4484460d8c1a19cc6558ca911c519ce2ea88f08c1b175c47f46078bb617bc48a45db8be2176c48345f18be2181c6548ca711c1181e2ea88ee8be3175c47e45ef8bb624142f785f1194a328c46e45f18baa23aa2f7c5d711f1176e2ed85ef194e329446f45ef8baa23b22edc8fb0baf203447b45d5901223a2004c009110e002a2e9c009110a002a2e6c0091106002a2e5c0091102002a2e4c00910f2002a2ccc00910d6002a2c9c0051076001a249c0051072001a248c005106e001a239c005106a001a238c0011066000a236c0011062000a235c001105e000a234c001105a000a1e6c80f1016209a1e0c80d101220921dfc80b101e208a1dec809101a20821ddc6ff00150ee62ed8006876f175c00343b58baa001a1d8c5d3000d0ebe2e68006872b172c003438d8b92001a1bec59900050dee2c9800286ef11cc003437388e2001a1b8c46d000d0dbe235800686db11a4003436b8782001a19ec3bf000d0cee1de800686730eec00343378772001a19ac3b7000d0cce1da800686630ec4003432f875e001a196c37d00050cae1bd800286530ddc003432786e6001a192c371000d0c8e1b78006863b0db400342b786d6001a12bc33d000508f619d80028443001c19c8004843b001c19b8004836b001c19a80048303001c199800482b3001c198800482af001c197800482ab000c1968000828b000c19580008287000c194800081cb000c1938000813f000c1928000813b000c19180008123095c004406783020012032c1590001018e0ab800880c30394002405f80ce0012023c06500090116031800480870184002403f80be001201ac035000100c60188000805b00b4002402b8056001200ec01d000100660028019000d005e0028017000d005600080150005004e00080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x247e4e68706923b26d4455c98b133d0ea648f83a8906724741d4482d915620b44198c96905b20b464f48ab915624b44198c94925b20b464e4835925a316c41a8c50925b251c6324895912a316441a8c4e912b251c6314887910e315c41a8c4c910f251c6304885910a25cc5f848858b922ff2441c88312e62fba441c5c917f521e643c88830cf22c72441c9fd165521e64fd8b3890d721ac43c8679163521e64fe8b2890d727ec59b485390a621ac33c8b1890d727f4593485393f62cd2427c84f10a619e458b485393fa2c92427c9fb166520e644a883911022b8a41cca0115e120be443882f11022b82417ca0115dd209e442882711022b7a413ca0115d92096441882511022b72412ca0115d51f3e3e7887900e627cc42947cf82022872383c70710d6213c41c89f08e0f040450d43a9905e25841d488270f9e2094496445388a62052137c26f103e0994383881c8df7314c16c8c5484a71bec1298810937703ec40c49ad897e278a4d5c81f060e20024d4c47113c9269e235806b00a600da2c5c46b00ae00da004c0090b151bfe37f8812934b1ef438487aa91471b0c45186ca8a1f205428788970a19017602e80ae926b1c3c49a4069892201a2149c293103d148629088168a3b147440b49a18a162052284c5091029147e28f8816932f127c409499588e2166a3f7c723103917362e687ee8d0b1a1440d46818d02206a3bec6f10ef9056e238815a8d071a0c40d437988e60de24c9c281103911ee249847a932311ac01b4295852a207a14ec29d103d0a6614c881e931b11b421e4983824a205a393c7271039257624d8812907b127440947298e5220722a9c553103120ee28388148e3f1c7c40e40a981522042053c0a7102104e609c8818906311ac1bf44138826204236ac4091021175e20588108a9f153c40c4073907601cc4e885d5138e27244e9841f102226cc4db89a10daa261c045898887cb261c1f2898880e7257441889b31362175c41889b112ba01cc36a89a3131620bc4b083a9104e1f3c4968825123a20f448f45d7933a26842eb86d480e7261c0398988930320642a688b50aa125d636b83d5104525c60cd819f077925be0438083077925b62af839107e9131e52484c71495240e481881c92d71bcc2f0862884c7098c1de432180120c82056c0ad10210d0623485e306ca0d023b3c4bf0ecd24c647089ad09860f32496c92d126120c641889ba8f831f0463b49698f8231d24aec83113790ea61d4895c92c3279c4b6495f902a14ac28546878b5e1a1a4adca9b0a5e2a7234ecbb30d3a2ed2497c6db12a21b0c2f383be91f717b40ce86c2919f164c1e0488195b2053c56b485995522aac54d8a9d151e21a4543485796c618dc5b2484980b6015c41bc519102d1e0e2be854a85b31e0c16c881e900305f414e475f91d2277c1e645898f721edc41545818d321a544154151902e0e9c47d414f8b0220640a78151102e16244084725823e04741de467388c612ca14bc297103d17c616f89948bdf11a41a04485902a1ef4223850687fb205c22d85290a39029632e8659077d028e36288cf0d8102862f888571102216435189f9109217bc24280a50ce61c943af89d9138e276c4c38801014226244e483eb12b502864b08975014626244c389c9138e25a44b580a107fa2042051c98312e226044cb89a9014626fa242c485132220dc2ea89a48bdf20dc2ea85ef1352270405289da90af040451045f1946a28cc42b8a230be2289242bc6a313ea215443e88438202287a351c84310ae20c44e086a30bde26aa42bc9d7106226ec4d889b313aa272442b89c690631a8c4d389a510021b56303898c8d47181c24289928c0f20c4497895f0d461b54496860692bf0ea44af492f93ce25ba496c92d06d224ba500cae50b322b9a4fecb1f0b262c824fdcb2d0bda2cba4b9c97310222fa41298be692e72f9c37d8be8906b20d440e8c4b0ede312241acc490596312a419cc910ba6324a416cc990012326a2f7c485132e20d44f3872512e512164198485075220b2242c9e712e1040608085ef1032121450b41019026040450b4679962619e440f817f162127a6090881693cf25a402d896a9203205c2318579120127960bb819b02b5278e22c84b893bf16a430b49dd8c22185c1a8838d0799271636f86dd1055063e238818f02c6056a4e1c50d1029145e06d805b0a2e0482194c4b7135a0ca41e649af90220ccc19e840a935b12cc1b784b69337160c22e84b28d532ecc5da86a91035200e0e88802900f0b5440349998406019c104499582fa0a4a4c2c499102525fe20c83cc92fb035c090497b854a0a9c1e0407980ea01e41de497984ee09d41de4977903616bc369865b0f7619fa4b3c811081a0cc4204467f8cfe206a390c72110392596617874d1861258e0ee820512b31a9435583cc92af1ba4378882a89ab05d410f820489a71354269882a91ff19c447f49558bca0efa4a8c66f12a1254e63c831718f525462f286c2929f0f3c33886c28f8331c463987c110351bd625d888f0971162e37a858a929b293c532494b8de61b32057c0af10212526343881a8fff17143c088c88b17162c3ff494798ba172c62f493d8db624f24a2c5e10d91250e6178c310eb61d741e6484581622042055c3cd0b521a1a02ec811108a02aa02dc05b00ba20424a0cb871735) (ReplayFast.packedGroup 6 0x1bac3ff4c4187aa30ee36d86c2865720741df8a150655114e1df88eb0b8617944ca40d381a6114c40e4c2b98322a6601589990781185e30b88e5076e0f32270c3dd153104662708119102d306640880b5009e02b2603ca491496043c08883c0980b093c600c05904052ffe20b897e97fb02e405d882897f715f452e4bf986c628d25fac49307992c9e40d87bf164d2fce3bd863311892fc640c83d50ff226023e0c6fb0f81278e59f89e2910f1bec4434961967e25824dfc3a9137d2fbe57a892c97db2bd44294be995ea21aa5f3caf513a11f3e1d487ce8d470ea43514073875201ca2eac3a906aa17524dec6fb1379225637d889493cb192c4f24883967e220a5f2c64b18092f8e3258c068b6316c440d424b861e0b4c1258be182a60c825eec3bd100605ec10147838f0620625edc259103d2f5e2418bc781f6204a5d8c81b077e2dfc2d1867e974704145cec10707792e6e42c8b8794de29e257ec53d0a720f32460c811049e02b4347805500460ef22e3c17f0b8d1a0e2e08afc8d031a04460868296ff198433183be96ef204403880ac96eb204c4cb8b69915226123b7c6d70edd2d861b387810c412d7e2be84bc96b31c0450f8726969716b41e64b399032052c037813893db17ac4f5c6eb0d99262e36986c286af0d5c1a185ee89c3138440a40a18752262c4f58a3710662ce405049eb8f9e0282419c10d1445192e5ff826f18010ea64f583a913d627b4419864b102920ce06988128753207422989ec86ab0ea41aa883295eb2bd440d4b3f97ba1b945ed4b398d4601ca557caaf10352cde1ee83a110612cd61f0836114692cce40f817d05aa0a4a2f8c5f1103d2cbe1f083610bdd0cae2d2872084af0cac12b83be80ff01fc03e86c2965b05f4120820c96570f741f083be95e72bcc40d4b298fc60c541064ad1902e0e745684b27903616c43b7c3910cfd0b2e3b782ca964b204c3b6844f12090b2e165881c959b20542b48acc82f305e40ad44d389a60de214dc97b05352c8617782ec963f12fc22b880495e323a45784b1d91d20f342d586169637205c3f0845a95df2bbc30b4b19902612fc22486ff111a265a58bc2c110512c4e0818818962312fc1e6459f8b3e2652453c335065e175a43ec8150a560e3c383c8150a12229c4d045d590fa17543834b0f96862d5a410c4490ad22082086ca49021a292a111cbb304462ed2586cc1118452c2e02c80a6856f19cc23182b6960f29c453c4959976625645da4aff86660cbc341436b86d60cdc341433992920ce433f4afd8b46265257dc113022a0ef2462c625118a189a078c0f110312bb640a852915d92be652484cd14952bd658085b116050ade15b84ba95cf149c5734af38b52185c1db894895e30f343af85a915df223430a445b902e14a422d4aed902a050409e89c30892204a575c98d077d2b9e296882a95cb2eac5e0403980722642571c2d5057d2b86453898495bf14ac1e64add8296204256cc47d09020efa4eeca79151d1dd631a815702b2246c1af86250f0e0afc07d88130eea277256bc6111182184a56ac38910612b4e1b387fe95a314ac28f4689871e1a221b6c36d0a1d2b36224883a90bb206442e8138958b168c1df4345868a17ba561c81708ae14a429048e58c1e0c9c30b40ab903623940ee838f01552abe0ee83cd0b521a12556c81b0b5e1f2c33f4a99874620c254bc6e106a60e442b483f08277206409d8147027101ee40880890296029a03bc07700f60ef222dc45b0a4129d602d80550da929762ae8a5b88fe155a527c105020e200a523c3490bdd29162448487077d03de07b83bc94870914038822c94831dec26284b6865318843128395065128d61a585ee9467206c1c487cb1463206c2d78a0e945f0f3447485bb0c5528b639383b50e4128a62d289949443206c1c789a106d61a0a50fc7490e960f32131c26104c528760bd815a84e709cc13883bc94370224122822c8dc71b8c40d4a178342068c1de4a158e121c2c1df4a138b7e2652508cbc3174e2e245c9416782ce283e40d86d30cfd282e40c847f0aba154a504c2c704b2201a479c81f05460c0414e46d98db2174c2b588f281af207c18980d70525281e5c78ba2940b2da45bf4a03967e2d4a4a3cb3f16b124b6496894693f32a8455b49f794ea2a2a4faca751521273e5148a40936f28a451d4925890e1c14236845f088e249243ec60710f91c1e30389b70e0e24744e747c1933e1f024dec99f137927ce6158c3c93e330b461d49e7985630ea4f2cc091831278e5eb888493bf2ebc5e349db97622f124eccb871739275e5af8b7493ab2d845ba49d396c22dda4e8c879169520e65618838939b2b1441c49c195322ab24d1ca971559263e54c8aae8143028452e498b8142296a43ec9b7123d181e43e8607131d21f64c589a290ab322441648439912323a039c07314891f3e0398a42814301cc0508a468d471f3c51640739382210c43e885500e61a8c4fb49c18f9e28c24dfc7cf145d20b6646882c923331fc48c47c198de1f024decc6d0f8125a66358968936b31a44b44835988e20d24cfcc45106922566218894910f3104443488597ca2212441cbe3110525865f0896112e62fb24b0c5c917f121e6587887890d72c3443548539616214a4a3cb07109d20e656a8838905f2b4c417482795a2209a496cacd1049))) (q (q (ReplayFast.packedGroup 6 0x22e645c88109a932d34613432386460fc269cc2451a712afe55f882e9a8f294c5344ce9900633a26a2c1d91a71350e0be880302f233a26a0c38909b934fe46e8273077934f65b68d0087cf1b4c1f388229a771b4c45144dd89ba2cda69cc055040534de6928c309a6b25bc6274d33950629ea698ca8313ed2fd65d98bb504462fd24b4c96912712fd63558bf49a5f2e9c696cb6d1a022e4a33fc7bb0cfd2fa655d8be89a572a0c53d8a8e9a5301640304d2782ee056a692c2af05620f02691c5af0f760ce245cc05910991e0e2be87831172153a32fca030cbd34862d18c429a3f0ebc1c6894886d720541c7836b0e0d136e26d84dd077d347634d86809a372bcc1e64a619536298454e4d19915a12da510c8150ad22b3451083cc98ff20642778c7e8b3f16dc2cf4d1783a608d45214d1588ba2632498c767079a0d6c4984d13902612fc22489969a23204c261834d13090c8e19183f49a1f169c5094cfd872233f210fcbb3043e2ed2623cbb3176a088c62389588cff16bc33f4d0d848a2c2a590c4eb09da2ec217fc2ff1641342e1b3899a9a13194437586c8936b26d449c42f385de0bcc414465f8cbe2812683c65f13b1341632f89409a070f942ea4a8394be25324a9ca5f014229b4541491992a6246249cc9531271340632f8b8294d7297c5354a6994be29a267fc65f170933f63708aac87f72ffc1fd490d8762243267dc52915bd328e0a480bf194533e606d8b3299ef0d9c4b38328849b09341904c9f8b5e339a63dc65b193d31e643a8b4e92a7254c67b881f18f21f9c63d495392a6205a67bcc79062a31ea42cca9510b12986297812d102d243641d890d1341297e52f811914c12e6e40b8a8715262e6a67acc15184d33ce2f485eb077d33c640c814b192204e207bc0ff01ed2fbe4fc8bee99df0ef403c88dd0b1533b61e985eb18b5262654d812b1539261e40c814b01122172274c3bf0cca26521f2c98713120f94045881082330464274881899d7329c5ad4ce9877a015c1014ce790361b4c4a44b358bce2cd2672c2c704be0afa5fac21f0d4a2fd2671c365148f0f4c52349819032157c4c04ce19032139c4c04cdf97d233765528aba90a300b4428476f8ede206a66dc81b0722335a5f4ca5717d12fbe52b8bee905f295c41749cd94ae273241cca57107133660be891a99af206c3df867e99ab0f2436d86cc92fb25f4089881697eb2fd41e04cd3902201bc05e80ac969720541c88b4a99a31bcc1944ccf9022333602c8c62927b1bcc49e48f78cb623da665c3c70abe155a583caa910b2256c5834cc984462564239897a998f23a43af835115ad33161b08cb2992f0d7c64b4cc395fa205226bca4909ae292a321cb630c862d92660c6ef197f2cac1df85e70d91034e0698814955f060410e8aae997b20541c484ed107532ee1af84c3096d2fee3fc84e717f5018640b814b130601844f44c8399060fbc1ec8571027132c625f895c8287027c0a1847d088a11746584cb98ff2312265bc6eb128932d6026883e959313ac27683be958f112429484bf08f5296602c82450405295e5648571158d01ce52c807310ca28fa039c07314ad21965248a4b10ca28da32fcb7b16f2197c40d4cb387a2291a658ca1515d5327640e844f0b5e1c7c46b872096b308b411b822f105121ee1358ae289d313a440a45f1902a1efc26f870685bf2044122802a852b207c2f882df02fa21ec14a4b4b902a1efc2b484eb193927062d180a51329263e32d881a915320743dd8a1f16b222a42258b4a90d327044c78a9b153a2a4c5438869150932be40e87bd0e4132b6369865b0d990cd61f9833507e132ae08b8b38982f003c00a880302ee09041014bed8f5622fc3d947c5903a24dc41587c50fdd2a664088803048a2a625f4c82717d91f3e3e78a5694b301cc52c4b4d97c6305a57acbe915ea21e643c8b4c99532fa45a44ca797d22d1a047c08d011d15c62b888149933056464c4273802609ca5accb5910392886510881497b719441c484e0966b120459a47878f0e1e045ed82be8d07177c3414c538696314a340c6811035329608a808d03aa162a0c7c25d03a205ec0c749cf937e273a651c811009a02b2650c7df0f65214640880af10a202a264fc7bf0f5d3276221883a993709ac40f4bd397a6220a64ccc99103909ce1398178811f023c1de4c99943e11343f74c97898612e264ac023015d324e124822c9923020404283bc991b278c4f24c8992ca207a41fc811015a20fc4224c87977a2f3e5f28bcf12c1321636988fa99070fd444483f69623130c5884c819242250c40f487596c621d45b24c7f903211fc2bc855292ab179c4aa4c7d8de631961b386248a3b147c456851c98c720440a580ac962f0f3c1c284dd162d318637988108edf1efc3b74c5f903a112c3904c5d897e115c25d46658cca19a41df4b178cd20e944184aab858a2c5a42ccaab10b22a14547498b8cb6262a50ec26d1439316e1b28c598902315e1a385ee98ab094c379802a98a712041a0497d902e0c4c4be4c5195362bf454e40d381a611444094c4f80aa2642036c06b00da0ef260acbe318290f9e1f483e7077d2136053884d0151313602c82089897008402e48a9903a1eec38087ef11521ca2624c4ef0fc21ed2623c473043e0f02622c7bf1075240602d80591201310e2e189948fff) (ReplayFast.packedGroup 6 0x1a6e116869b07c6091440848a9903a1db41a888a88d37348411687f90d3523961b4836715ba029a431c5a71a1d1f3e3e78a4900e61a8c5128a2310c6292a394c8e50e5128d64aa8a34988705146214d63801a35ba690c7f9131534763818d908ecb1d9440e4cf19a3a206a66dccdb103533a603e8d628ca7194c690406b8a3a205a01cc06b00712c1e0eb8b06880f053c2034cc58cc235ea4e0c0e51381006600c80171b1d2dd618982048d1b17b434687f916ea32b6379857d176213d42438ccb10292ec63fc8cc51b652dd634687f90bda2dd41ea8cad10352dd66da81051b6a20440d181a115f608a450b8d67072611ac35b86ad0d1a36d407d881318a62ec440a881b1642110c6cd468d834606846da8afb032606741138229045617b403d881f008608ac0d181a11b6a06742f683670de60f2434680e5028a36dc478c6d310351a36478807b103e0c4c0d181a11b6a089c2e38105174633a4333868d1b6123c63bd88c912d61e1431a862f0c621bcc1b38afb1626042407d8ba3102611ac6528b35146a0e4c4788393029e15dc09c8571102a110c5648dba91e323c40a58db912ce11541e648f1827215c447840439022239c02c814b1ace261c6788c63121a0e4c15d82bd0212204c2b8809300861b6c1a983ef07e210b435b8da51026207c31788e91622124c5ba83c1103a05d46de4da5923618442e3876d1b4a0a626dec97b053123c640a8443159223c26ddc5890a0d36e60a7814b12ce36b244bc897103536de0aa81a11b6a2e8c5d8cca50726205440d87bf176101ee6da819d0346068411585ed00f62c4c3c083670de62d842e08db7029e052c08486f319a223d4595896680f706743c0822b034606846da8afb1626089c11485ed1022239c02c814b1ace261c678807b18c60e4c08488130ae20da404989ad0db60d4c64183f1085a10cc35b8a2e9b6f2bec42e8ba3102611ac6ce88149b6b357c40a4db391fe33526d8cca51b2a206c6d7c7bf10292436408805905bd0c8e191890c90bf217c15f4dad962220126d5c5710ac204e214cc81f053a216c14c4da98c6a0de24afc95f1029369e2d88aee92bf0e2c4af4da592f62072626c6f3014525d640e844f0f7a28b21dbc7f912e900561d783b70c45003e00a800f11ba0c2c1014a59902a206c3df8a9707222d2c1e983cf1761019e4088089048a074c40b814b14b2313402c802b00ce368e03083c09b4303ec24588189a9717846a54cc181ca027404f8cc09b3f137c40a4d9d966a327e49a83be847f046408b88ec8177204405d823f0159282e40c84e71415185e40d86d3103a1eec3b68c9f1a46185a6cdc55d18892efe5df8bce98ff20642ae84e718fe282c0a78982988b311440a4caf889e32ba4bac65b12e9114e33384528edf206c32d876e8073012401c464786163012322c5e1198d183632386450c192c1e13a89a8952b29e45cd8a95160d366606d846313d128d61df8b2b1469365e409847f16312ab608d89a7102a0e4c5564d9587261a02199c32f06661a02687cd0f132a171c4018d388e531c8439483770ebd364e1c789a09ae309bc12f87ac94672cec6b8465d903619745194d918b8228a26c7cc07098e204a203c05b080e029a6bac7e1073a14923bdc6330ef6189a64ecc9d1039191e57386470c1935ce3b68d74860b1b4c4aa88a2848f091c182832083a307446b94d8d8986257262fc7bf0155185e2d787bb1aea185c1a58a1518bd32763e58c9c9b17139c3fc88f6993b20743b68c9c849b0c441264d8989ce240e3df8d78888b20743b684450e16240a6c3c077046a08b26c2c2cb057d360e61f889486af0d5c1df4d81903e0c1c5994c4391d6310a65ac811016a32d26bfc811049e22e26bec241045935ee38686829af31ebc46d87aa9ab3329c6ac4d778ff231ea67fcb7119fd35d62d7860e8e271c4c3074d738332349a6b8cb4f10ae197a68bc1931a2d35be4018c4e9ac701bc6b14cdb8dc2336a6b6c39d127d283e2d18a0e9ad70c2c46e82ec92971fe44a54c4d83a63132569c6f715a531361228c4c9a3b0e3c68e4d69935e229c3404d67834234d450b494b87c6252a3b2c7650e8a1ca26b2c07119251a6e1298cac8d131a6c3444c4d861631326b1c3d918c21b22057c81100d602ba6b0cd0710a9357e40c84e717e3157c5f84d5d86d212e26adcd03136d35665ad8d5796e229aa6aacd3d1a02190c5018c5117dd02be02a80ae9aa72eb45e04ce78926237a44bc6d319ce225c34249c18bca05544e0414382aa13c40a14af590722bd25f3c9cd17cd354641c8be69a0f24644214cff99fe341a6a0ccff173129ae67f8b968f9f1f3c535407380e629aa510ca5514d11f9e18a881f0fce0c5c40b43b187622882677cafb19dd2c8645d8b2086d70dac40d46ab8d56206a352c6a5103519fe33f881a8f071e0c40c4d239a46206a687c6531a1d338e2f38ce2955f08845574cc5891233125fdc3e317f532ae6558818993306d464c4273801e09ca67ec65d1a812ff667e881a96ef20445fe8b769897204405b8c4a86e30d641a2436d86e20db20b7c16f02b534de69b8c2e9947328c4084d4f879e0f4c1df4d4d950627d2680cb6f1a01350e189817d0482350c0cc8ce89a9723a463e4d45849e3512352c5a90d4a339a367c6cf0dd21b2a355c38f0d561a0244cc89907f9)) (q (ReplayFast.packedGroup 6 0x524054801d07b2207c0be825905320b5406b824b131e00d41de8065057e206c2488259059209e413e8813102a1efc54b86a51886312440c424b90360f6440f817d04b20a6416a80d7057e0b2413d8813143a01b454b8814810f03dc1078069131e00c41c983bd1036019415f82c904f209f440986d3155e29646218819196a2052022c051103e0c4c16a817d04b223cc06b819d0482206c02288110496252440882410436030410780871005252614a8ca312de305c0e886e113da205214acaab057d0116120881f033a0c4c14a836704b22ccc06d82d5008a325440c848b16be206c028849102fa217c4098b11098612fc2d489630cb61b4c4a48dae992b067440f817d04b20a6416a8ca5057e09ec0e88ba2808b0904028881f02fa0c4c022820f149e207c16a825901ae0144120817d06260114107880301fe204c40c8bfb1029021e4088087192936e66528ba29b6f094c12086ca97d329bc40a8cdf17d236ce4ad8a871a6136c61ea8ce09067351c4198d648533207c16a82989b4b19145788d6311593516183817d1a892f86361898e88c315a4230480984a22f82012c0251011367e37586690d25366e1a986db0c210a5614a881e9acb35946a38a2110ca356a6c8cd0f147e28844b68a251ab529ae5b98a6a9a832dcc6a04ca999522d72653cca7115136066538b5c97d32a9c5f44d7d8f9e29f26bdc7cf14fd254e3e789529aef01cc53f4d6f80e6254a6b2cd03139d358e1658a3185b20afa34bca4f1af9136e26d8696868333cc1a048f988fa23e2507c18b146123861ee88e09227039448946a182b21a82052c81b166a029450783be95eb03c45598cd714fe2bd46aacabf1a5329bc54a4d15849e3282687cd03137d0a5606c82949a03205c542895b0df11b76530801909ae1b72671c7f90fe7157426c83d50fe533660398cd792a629fc4344ccd80b601aa622c8150722311265bc781192d1dde485882b0eee18aa65ac81b0f7e33c46244caf91d22bba63fc81700b2240463f44f7897612e41b484f69943205c4088059029621246154c9b9216255c3154901902e052c480898299332b245ed4c43902201bc0a58cb4922705544898c429893204c588847f0aba2c641e6835111fa2f764c280d30596264a593c1d309092b1e1c98cd710292ab61a983348d2f0efc2218696955334f46808a9398f2280a518c2351ac927b640d8655164d054640b858308ba05424a2c6f3128903c603987cf0d4628dc0788a2293ab036c23189d39936360246dcd8b11b635da4e2c81f01aa0a9c14b48ad997622b464b49af8ae2157409c48f988ba23e2350c22119850c3e5d986a1176909560a582d504aa0c3c190464780de205c0a581170c8e0164185824f02e6018401f83c1135702dc01080b292db28dc263886292971b6c4a748e18ce209da01fc81700a200fc4c1485190a206ca454c9d313aa31e45ad400f849e01640bb800e90c728fc6a348499a52205a3f9c57914b505363ef86550f69051e0a3814d10511f1649e89b28ed717844a5476590220914666472989860de237cca931551017e22b8ac6807f00fc02f82088dc71b6c65b42e5902a206c32d87bf05c91b764c488cf18a105be0af816e8d37171c14c469795b23452341c41317dd0ba65ab8d3d05d22d92209ca61082519fe1898bdc8c7b207c16782a10531156640f82d504d626aa27bc57d029e15e44058816890b0c1c34b446990220d9c4d7431d879a2c4418e84b888c3204c1a98b248827256c628881708e626241e043e789860d6425c43978302055c4098b1106a226121c1c35b09862382123c14d05b6091a1b1c72505d90d061df85bf09d10ce62e38cd88537207c12c829a864732bc40e42eb8fbe328445d87a885d334f46aa823d8c7a2d8a0d7c1b1035e029a084cce3047a042440c423d87d212241a087f90cce0fa44f685eb0b8a1bac2fe823d0f0218b2172c81b07aa1b5c2af8391064625b213bc383072e20c206bc81f02fa035a07bc17d16e901de12f826b103e0ce44dd865b04d6207c137868300ee196c12f881d0ff209ac40f83e7124a205203bc25f103a16bc13787bb04d6207c3b2827705d609d417480770cb60d8c172881101ee17b450b846b1a3a0efc2228813137613dc20987990fee1fcc230881d0b5e1eec3b283930cfe205424286dd088e11a207bc65b01ed11a62ac87c488271eec45487b513221f643e88393102a121433f855913890b9632d82e501ef178407b42e586c6196c13b825f103a1eec135881f05ca0ba413785ed0346285c2358863077e111440989bb0da632e4556881686c7104c23489790cb609dc13a807704d6207c17582e904be09bc2f180f70326162c40b87e11b3e0d8a209c65b04be20743dd839314610d8e40e85af0f761d946b1833910220d8c2c588171322016c2f1881d0b5e26ec2bd83df0a3e29d420986ad0df20eec19d87290ed62b9c40a433990260ce2230c9910b16205c230857b109103de07b827704ea01dc12f881d04d6207c17582e904de0ce440989bb0d361b8c33f839313221fe4454c7bb1892015c40b4339993a205207bc27704ea01dc174865b1a1e08d4371825f103a16bc64c86e304be20742d787bb067209ac40f88a904ea03dc4094c998c2a097c40e86e30b5e1eec19c826f04d6207c40a8c9911d1343e34d8ba31031) (ReplayFast.packedGroup 6 0x20744908c8d182a2e7c5598a3714461a8c40984c710c633d46d087c11ac225a46198b0d190e2e9c6968b0f19be374653789dc9b9f0aa402f8cc89b9b2c5c6768d4f0b460d0265fc81f102e2b0c02f87e705520a72642c81719fa205c3f184df0da613c437783a712aa32fc03585a31909372e67e8d9c9b9328dc4098a23098e32e46984dc7849a28dc4098a23098e356c6954dc5991a31fa30bc81b0cb611144aa8616989b01bc1ec8c4d102133e63f38cf89a77196c69d4305920613b418249038cb6240a654c4df0f7e32a26e1cd4f129624ba6e0c35106f136fe595894499532bb46544a6b89da19b43d6474b8e96017a4decb4f14d62c3c4de4c7f99ea305463f49b5978626d24dec8571a5926d64da89bd1aeb30744908d749b7b16143be49bd93e231fa4dacd4913e626f46b089b51ab336846c18d59161931fe4de8da118fd36ee40a881b0722137c32d83b09ab335646064c4b9af6312a419c8331af52fa650e8be89b63052c0424daf82ee2bea6aec4f7164d00964088059004a35744054dab8a6e1d5c23d4da9935a223c3b34d0f99f60f3422b852489a7055c2694833849a343c4194d839872360a6d0cc371b0526f661f89bc8f8330fc3e04cff99fe277a682cd0513bd350667f89da9a7b34cc42c4aa995523502686cd3d1729042e0a7810b1a19365e6c5881e97f3179c5fc482189be14a44104d939696353a042c085102136461248089080d0c4616a825910bd0b6e16d83108d0f206c3dd86869b1723ac67b44d3843a137c2694a5994b21fe440a8a591b16204c1ea8a971035362e40a8a59131f157c07d898e94b3206440d86e101f629644094899902e137c3f08899163536064b18ac889a7118c2c184d29aeb259440e4d6d85a20b0415f446188c2204a6accc891815350e1ae8da889e313c440b4085810a0532686c369097933de67b83be835706ac0d480a699ef170c4044cdb902201640d744f189e20542121c24306191c5e67b88108e271c5c3894c8992423222661c4630f020d9c2c188b2934b19bc4d24cb98f8a356a65ac7c51a1d27b63df84df0fc227b2654c87d0c892fe61f08bf8992b0f24371435796560d5a4afcd9b02cf257c4744071902201c40b34c858c1a2bba63fc9b51ac12f0e6088bc293e32d344f84c15982a27c25e1cc1518512eb65d68bc293bf2eac4ef4c7997562f0a4a9c9531345317e6b788689897254c43449bd98ce26f24dacc6713690c36169830c8caf195c40d4b5f96be205a404c2e5103d0c46188880891c313b44704c4990fa2bc25fecd0513b50c8640d865b17f90c361868320982f0b1c16586448d53254c4348a6f1af9134e67d8d74861f1aa41878bf506a218d42694a1196762d3c42b8d588c8b1b4c3224025804a2042174ca87169e2e7c4a48d3116860ba45ab8d4117562842341c68314651a8654e86a115352f8640d81dd0cad2d7e2958d6c8caf0e2432b8680964f2aa45c94833947e20ca4a4ca87129129c669e8d409257206c32a892a94d7337c36e8be884972d0c12549499a66252250ecd331a99092e654824a92d325a4505cc3f110d27b632d87b4931f36c440c496f8bca168c48949638b46114a4a4ca8f17d102ae32880aa9257317c40d49179a0229c454a4851968636023c1c81f164e11c43238db48ed7343440846e5902615746cb4647823e2e8a033c817022e2044033814b048a00fa2a1c76d065513de5a2894687f7237424242ef998a206a172c7e1122d09f62418da11025093651b8d908497355c53581d998f22d5a0b3c8110492312a031c13500c5053640880231015018e1ea814d04de040c245881b0cb6205409b80350ff232146c4830b0f7e041408380fb026235ac40982ef09ce338c1728bfb1022059c02c8c7f05b220fc05d824d057e018c55541678aba04dc408824f00b2052c03080a7005620fc6cc898306d2011c27b84b30782130c2a185931986364c588414d902a206c6c5865b0f7e00d43fc84e719720534172816703a32fec5e341679022003c32381d91745054e49a881b0f7e02946ce839308e236e20a3c16703a100d640f831302fa0b5412c863d01ae0a64479803512f611cc0a9824b01230fec49e824101f6204c50482bf192a0b2c162827b149e041c0e88d4315f60ef4047866700ae1a5c10786e5166a02443b581470272026c13e43fb9022093c010805910a109f640983530db60f246d58909155a24ac40a424b903e05f416a825901ae0a6401a897b02a606e60cd897100ae06cc0ce893c83672044127814b192200aa0a9c819103e05f412c8299006a25ec16a88f304aa2044127802100b200b42f6819d0ff2263c620402d836600b40dc80a90292054c14a4035806a092c12ac81907c61fe424587831029092e01a898f102a03ec022cbd71026206c36983c906a6336c1c885691a2616a41fd4035903e0b5412c80d7102200d40cd8045010f052c64881ab1015011640c83d5008a00d43fc85ed0db62f8201ac81f102200d4032c2551b6900d640f82d504b20afc0288811103e05f401a82d504b223cc1648aab102603040438c43103220542ae80651032204412788a507b202b40a78a0a80cb019440c408790261b6c52c40658ff2338201ac811049e014440f831302fa096414c82d501ae328c05f8129029202a400e80871022093c65180bf00a2)))) (q (q (ReplayFast.packedGroup 6 0x196c40b86d3001e040c173881f01f6204c4ac867513aa156415282a70bc201fc45186cb1022186430f861d11be2bbc45985b1029e2c1c4b1467592be2cec5598103146e205c4ad8a8512a6354407d881314461a8c4b68d7b122e2afc65386d9098e1944173881f183e206c32d8b9f0da62e240078bc9169e284442b85e10d9e32e468286cb1a561bc466f8b0f1a5a2e9c5d68bd310ae204c40b84df0f7e256c5428b3b020621f44748cc715de1db43b48dd315ce2ed433a85f092c7239c460495f902e03ec409882110350b9e40b84df10361efc328800f020627b44af870f102e1f8423184df0f7e124c44c8b1b0a522bb41fe8811029e16142ba80fb020e041402d806f0272204c46e85f105ce1b6422484bf00be0e246158dab0e5e1cb43a88955049e326a4afc0fb1026200436c89ed0e1a118c32d86d30bc236f4367864515e21da465b8ae70be20e2456c46519036003c328454190260d442618ae10a8125662a3881c8a83150440946518dd6178436986510d951f163e288329293207460689211b8922965af8cf915a11f0659d8b4f10ae1f02400c87d102d1f065878a708eef130c1f383591a311a5611081b502b2160c687468981f61512341c81f05aa2002007c00f0cbf03ec230461791c236722a3c65d0c2d15061a88d8c81571b4c055400f978e206c2a0869d103a003c0ac81b51902040c57c895f181a2cec5e48a3701f6288c37286a3156625b46bd8c4b1aa21fc43fa8025183e151c40d85410a93194464a4547902226cc2a28d5b14de34f45f48abf10a2329c42b854709ee2aa46a08dc517a6354c68680351465151e3728ab30d422fbc196cdc910422a1a0d7c583163d00963df8449097e1b4c22c89350fbe06bc6d5881100de052c2f086eb1a1204242e28cc50f020efc1968cbd1b3e158c34a80250eed151603782e88a832f1c007881b020612fc32f836d8a8215142a3854906d9197e081800f15f2257c40d8c0d103a2cec5e48a371566235449e8811136601bc126883301f629bc57a8a23152a356c55f8be9194e2144174865f0206204403780fb05d22acc51b89b3106609345378a95157e2cec57c8a231ab62fa44288af5194e01640a58c0d097e2e7c0ac86d31792116442b85e1198a1e045c48d571a0a32340128b4f161e34b45d38c7917a626d46438bf518aa364c364465f90ae22921b6c36d1009009613e802485d3052c08b89af04fa2c62007cbc710361b4c007821f8ca21efc2f0821f0b46364c684425186a2350a10fc689195d06be49a86510da633040d789350ca21b4c6608bdb12c636720d7c4ed1b01003e40d85e105e62f1c59d8103146e09443548ab31aa22a1c2f08b9f12be206c3698c0d103a2f2426388d50fe21fd43df8cb512da03ec6bd8b9b14462afc65c8ca7129234ac4288b890496341464681af198a24d46df881114de372400782e9137a2f4c5d3821f00b2052c3c087a3022e0c2c1b58d9904fa325c578421f936a321c5df8bb3043e281c3528682835f30345e48c8d1712206c46a87bf04a22a1c42b8b9f12be207459d8103103e307c01a8921169e279c5878d2d174e31e45e98cf51b421f046b0896918662c346438bb3043e332435284130cbd003e408805902961b4c2f08ce9173e2f240078c43107e093c4d581af035634dc05e88e5061e2b945e98c7f183a096407b82bf0d56305a452c81f183e00d44908a71091f2d3c5874251978e178440d825105e7229469042519712040c26385e110ae2e7c4af881b0da6303440e8b3b179228dc55988d50f7e32d426f8ce912da03ec6bd8cd91446354465c8d3d157e329c12887bf08c633145938cc715e2123c65b4251903e307c01a825912422d3c5088ceb1a0a094440f83131242307c2f08b9f17921bcc05287a11b8a2f4c5728959188e18d45f342519022052c02c8a6f189202ec5f4835f0c6a0d442618b0f06f229c4669811711ce094c128813b020e0fec19c863d05e52f9e19c89c4814b2cd467e85e10da623e426d80a50b4632ba247cad9091a123c65e40a58f7e0e3c47080a48b3f372c386827d0b3d2c9e26f87bf10f9003e4088db100de052c655800f11ce23040498cee8b3f372c2c185e50b3e0e0c1e649238aea248a4afc0fb12bd29c65cf8a7119fe37145e98c79171234ba4afc103146e205c4ad8a8512a6206c3698c0d103a2cec5e488131446131c35188631aee245c5f38b890ff223543f887f515662afc653895f103e307c4908d5d0d3a32144d98dc719be092c5fe85e11a12375427b8b271aa62f4c6e287a111f237326aec81d12be207c60f8b3b020628dc40b895b150a254c51186a31026131c4318d77122e2f9c3fc8ab3157e329c40d8b8917922e7c65c8d2b19be092c6828dd91b9e197c5e98c791ab9376640e8921181a2f2464689e70ff22acc40984c7146e288c3518863197234ac66f8b3b15ca2f4c67a8da10f8235844b48c33161a321c6aecba71bb2357232fc81d103e248460f8c0d179232344f387f91566204c2638a3714461a8c4318cb91a56337c42b8b3b19ea37146d085590f822d3c6b08b0f12d234b46198ba7161a2efc503865f1bb32fbc6ebca6f1b91375651b8a231ab6205c40984c712b62a145f78dbb94de34c24afc81b1026178440b810308c6137c3df86d3104215a4622895f1b76123465b4dd3981a) (q (ReplayFast.packedGroup 6 0x24ac478403981f6040c40980150072330c408800f00e2345c12285e117ae206c369881b002a040c2318813196e330c4088781001e01f426f87e100c62bc44d682e90ece0ff41b4840680e3204c01c8103002a36f466188110f02118c3f084df001e2f5c65b892310361efc63d88ed0fe21abc35e806300ce2bc402f87510eae0c12033c23503261112031cb27103500e640f804500c604140818bd7002a204c007881b00ce01c403f82bb142e11ac04c8821007101fe081801517ae207c02280631026206c03882591042025201cc055048a1b4c2f08a4f17ae191457888e9111a11cc261835f06f202f466980af025e042c01c807e8133206c36985e10b060d9c0d786f3014a2bc447484c3123620141be845d1469025636985e11b4901c640d87bf002a137c43e406790361b4c32d87bf0bc220442c1836719fa06bc3798bf9014a35a457888e90986246c402837d1229018e0078a4f020a040c5eb8015046a064c163818f1b0e286c3c38ba304a62044235858306ce342c67987170c42334459586b10d720dec23488a70d090116230881c802b03ec022881300e2205c00a881b00c6327200ac10300e2204c49a8095008a0f54273847f102e045c00782ef0dca314c1df881b0f7e196c1c48ad50d020ccc04c81d30616005403340998f0217145f0868b06be232200ac78106ce1bcc00a8542812b0114273881b11b601c607d8817012a207c1898045001e01f4038814b048a01644be80991832205c02c814b020e04d44248a9880e301c44094099808a026204ac0fb102e011440d86550f7e33c437288e91026003c03e809501332fec409409590221d941228059017a1b4c472892b09863702038cbfb10210116007881700e21a34022807d01f6204c0838a4f01320904049881b046e08bc3df865b193a04ec0a988110eca0c840a582db00b202e404a8303194a2aac5bb826305a20afa04cc10317ae003c40b868d00fa03ec40980451036331404c87811b5202aa04cc8110eca0264222413b820e11ac1c48ba304c6051a055c6171a9501c626a881704ae052c128800f049201f4473819d01f6204c5eb8107103625643df8071022e097c123868903b60bfc09d89af01562d641cb82d11b0901c626a8045102e003c03e80fb10262f5c128819d04ae239c083881b061e01c462186670f7e25640a587df126a0dc4137816f19b636120b7c19d1026205c2a080ab09262c641e089af15f6200c0b744d584a2003c12b88e70763041c4018a0e86e3206c40982eb047e29ac35f86bd135e194c58c83bf06e202aa12bc0fb1026011449a881104ad0c3e409893504af2cd440d896f076109460228817001e01f456988110296026e3ff83690ed5011640b800f00fa03ec4098045006a256411a8093833a1a5a022c81f102e003c049868d0136206c07d88110cb6011204dc059048a239c08384450cfe0454652809b1671024e2d7881d061e178440b800f00fa03ec40986d910361b4c32d87bf17ae041c0828257029633c427d82270452068450b8afb00a6269c59c89af11ca0e4c6ca809316322fcc557869918c624ac58884d504a1095e0818bd7103616bc40e8817001e03ec18788110d1a095a128c42504a113ee40986eb103e09642f086d30eea24ac2b48b1884af13542f0836717e61bac40f825910261b64369865b0f7e1dd449584bf08922c642b185810cae1a0444b84fb0b4628d422a86f508f6358c15482e70bf2095a2d7c30f0bc2206c07d88130da60d4c6b9430f801e08d40c9830f088b293c50d430f9036207c40b88110bc21b4c379800f0326196c2d886d3001e196c2d7830f031e2e8c5638ca4861f03ec4098445061d16c640e82c7031e1e1c5d18c65194a17ec5634321902e20441908db11b5e30122a1cb1112621bd40a7851689ab1f6c3c28008876332641df430f903a2cd4187436b902e137c45283cc861f113c40d87bf0cba150a007c81b01f6204c3df800f0ede15a467686d707222c8407d881310361b5c32d83b117ae181468843058e5e326a055c0ab10350b9e40984491961095e63e836705b21a6c4b5424b9a8a34fa007c00f076e206a03fc0db0535003e12b881b05ce196c12586d3001e0c3c01a8903023213ac276830512aa204403f8db70296333c04bc09702710c3e007881b0da6196c2f088a30ca20dac40f8c1f17122e7c42b8b4f16762acc65a8103146e1f1462f8d5113ae26cc1268a6f152a2afc5088d05178e092c328831310360b9c32d86d3001e17843658253114620440a5805919a601fc4728c55199e1bc45cf8bc90db20c3c5728bd3129216bc3438d230eda238c26a8ce716390dae173800f1036196c2f08cc5120613ac6e14321902201bc68a881085cf2f1c007881b0ca2092c32d832110361efc32d84df0496045c40d86d3001e17846268d3b0d962044129814b00b22ce434488e519a632a41b588e905ce3122190c30b022e1b4c2f08c4d1a761b2c1298ca111ce041c46e42e7911a1ca2125c24b04af0c8440e424b801e0b9c40b84df1036196c3df8bed0bc21b4c4118257181a2cec5598103146e256c54289531aa21f146808abf194e34ec4d98903103e248460f8c7b0fce09bc3288b9f17122f2407d88131b8e337c12588511a0a1f044a4868317a6373c572425790361b4c4bb89a50e16095c38942e79036) (ReplayFast.packedGroup 6 0x172c3c446898e72207a343c741103d1a1639d881e8bbb164c2ee46838e6e207a340c73f103d0c7e2e9831e8aa3154440c454d8a9a20621e1c4910785037606d80dc8757016c40783aa830f164c0c3467f850e207213fc27f10390a0e141881c8247048c40b4497892e204a207c40f102115562aa88188a97152c40c449b902613143b4849a88a320541c887bf08a2141a33ac6c111961b1a32ec69f0d4e20aa23ac47518ed195e23a8c748a17205441585890a5a142a088c4cf02220f344674281903a1f0c0b582808ca7205c02c831313d1119e40e825f058e0a0210ac467102d02c6408868f108e02c2108c215042220a2328cb6303762d9223ac47518e6173c638447588ea2072327c81d04b20a92326c8150f7a192622785068c7f271c4e48433085a0f32314c4910781187e36d83530bca183a24fc34d093d1876295852911d1186631c85d88a1b205422788150f7a15b42864617871614422fcc44f0a19176631f83cc8a6714ec299890a8a0b141440a453b8a6e14ec47445d195362a7429f8814824f049c40b45cf8f9a2052206c811081a259c4bf45b38c92193c1e645b185ea097c17640d181a20a122d7c81701aa04ac091459f886a10dc41544fb89f61d022cbc8e9079a167430a45958e9e1d54415458f8836107427d4587902e160c1d084f307890ece1e786710d910e063ea83b286670e04199458586760cdc1f745238db6148a067c0cf102516061ff840507e5151e5d982191769150e2c185870d1d000e00183be8a470f543fc85e10d8914661e483f289f71f643e8882a89ab204c25384ad093d127639e881e8823104420744999026129c25684988823223c208416d82da1272254c81f12521cdc3ab87d9105512762d9881c892b1274409443b903e16ec1da8926819f033c1b98494878b10ec40b437f878a0dfa24ec0e306ee125223cc4c1098a20aa170c5cb05820a8416782e088ef204c25484af093111d663882fb18e511be2f2866f0b3a166a233c58308751026204881088cb1b6c488443990220d9c21c443d91d61ea221dc7e108c61462205c6330ed21842204c409113a102a21cc8110afa0f1c20443d7902e0dd428c813b07671f7441543b1879e0fc21cbc5e106390dd640b8523117e146a1b8c7d30fb620aa142c28310da0a121b1c56106090cfe40f88eb03050cce33884f3079e0dfa18ec6670dd61b2a188c5a30c2909961328182861f168c30743058db60f541f84303879a23a42dc8628854b2074140828700e20a941e04251832a094217fc8ef0b210bbe10b821307810b6e3db87d111d90b4631288c70c5109ce37386ed1055095e40f87d70b7a1d5439c425183220ef2125c45f0e1e10f2123c5ad0e921c8a092c817024e216c09241cb8396071c1de4243839e07341de42378c9a2bda117c3d71419076e23289fe830b119c4f040dd901a0372013c80d004d060e40f87df0b8a1cda0b7c6670dd61b020a9c03d006d051e409849d1112126a005c7fd001504ee3f6800a82171bf400540078bb2001a077c5d1000d03b62e780068007165c00140eb8b2a000a074c58f0015039e23c800681c711dc00340cf88ea001a05ec46f000d02be21d8002814b10e400140998766001a04ac375000d024e19f8002800b0614002407f8306001203bc0ef000901c6076800480cf03ac002406381d2001201cc0e7000900d607180048003033c000403380660002017c02f0001006e002801b000d004600080110005003e40a8a59001e2064273800f002b20645f8400f81f6204c00a803500c61d2c40e844900be12fc01c800f1036067426f87e10cb61efc6b88bd700ce358c4ae834b02760292033c81300c6026400a80350fc2137c0498039001e040c62e89ad029e0da46bf8d9107f9018e08180150072003c40d809300ce345c369819d0cb6204c01a806300ee256449a87bf08c62f5c08381050276255404a8067001e206c0498d1700ee204c4ac807100fd025604a819d11d2369c1254095812a358c05783cd063a1ddc5628aee815f206c3df85a91a3e02bc44b40958a82346a033c015006a1f8426f8039001e206c3df819d0cb61eb413780931026040c5eb806700c60252057c3b91251024e40988110132204c0498810814b1cc439689c109b5026600a8035001e137c3f088990d2a0e840a94093802a040c01a84d31036196c2cf407f90361efc0818035102624d400a8463001e00e40ce86d3125615043b987691ac6248c3bb82b71b2e16142c08656806b003c01c819d002a01f440f82d5013214a4120817d09be024c00a800f0072137c40f817d01320b540ce858300fe0c4401a8259197e204a049c07f062200d412c88f31ada204c049805f197e08dc154814f0d06090c3f38ccd16ed02660078039033a207c16a8105002a09040be881b09be196c3df80a507621b4c03f8311006a09640388bd7149e36142a08099079a1a945798b2d16521af41838c7a814b003c01c819d103e02940e9887b04d60c1c083855900fe09e413d827306c5029601c800f10361efc0ce865b002a137c4088583103e05f412082d500fe0c4401a8a0904b22f5c5278d850da615041b586a515e62ca435e8c7a8133206c3df84df0a561aac57f8b2900d501fe40e8039001e01f407d8093102608d42a340718072003c0ce82d5062209645eb8d850a82))) (q (q (ReplayFast.packedGroup 6 0x3344bd48b1902e2a144ad88af951e2a923fdc81306a61fea450c3d9187505be0b788a1063912d636588a10d81073622c8781096a22d425c4179839a05840c481789157070418585b08823104440848a382ee06fc2e748978ad2221636d835307e521060408c4e8e9b0aa4157881f07821d6c44242ab85561d3440f416982d22102437c20910de081a0b9c173078121060fb884103e5224e0b483c08d0b207c34388af0d09223e2af839107e122263b184730781221623983cc91031c2443847338e661caa438c5e51451060e3c0818286c70d4c1b1486d8e021f7c3da43e987d223fa3e1c85716d915de2bb87c290d706f403e82410e8121860b5881c90b7178436d86c4852f036c23182968e7706fc0bd8698887b015c23641f18fc210f20f7c1ef10ee07c237dc3c70aa9192e37d873a8b93192c59f85c890a70a8c49648518546214a1d6c3a906aa0eb455e484f854621aa423c2a313a108de1aa83a9054608da2b5c3a906aa15aa1ccc3a906aa0e62080c35507520402397c35507520eb455b418587520d540c2415387520d540a9460787520d54303422f87520d541178a908143028439747238df61c8a23ac6fb08e91cde325873690872cfc5ec8884906b0f7433886c0905b05ac11881bd03e12096409846f069a130c5b4481b903e0f3450f85bb0939203e27787e30f51203640b87e108c61482401c9c9083e271a3bbcb8b0a8e1dda390ca150e420efa3fec813068e1fee2b484968fdb0d541d48153098e253228dc51b116e20da3edc5df0bc60efa156c74d055a207a390c81d0f76169c3904141898e289209ec141027a20ea3b1c7630ec20f322dbc59d0b6e26523e8c7d10d011d06119822c8d571d0440b441988320d3c355870591260fca307c41b083a20aa206c5811126183a1aec811079a0d74206440f9022105c1ce840e851b0e8414646c78ad20d4c484460f902a14a43634581902a14a422689c28adf17143a145658aca15bc485440582ca05e2077c61101de183a1ffc3ff080a1c142c047d786a603e44094373902a15a42218336864f20ec1b989a0812b025419383ee8fa720441d384088fa303b434144218846108441544bd897e115c25e461391d2184c1e647cd85b218923e4c8eb0f5906de0db83c08baf0c24176433b914e1c1c04c833b0bad1f0e26084b68f8330dc61c8921183a308a3c4cc231865143e40a85630a4e143a3bbcb930ee72e9c5de474f874220da09ec13d0e9e2052268ca4909a2292a3b7c81116151dae4218854899f29242678a4a8ecf224418142a3960205b458142a185460a8221fc43f13191d561b388108e9f113c409474b827a204c0a085f910290dde1bb89c28c5723a41e685b90c55184e2d58612864b125c192883c85430a8441447418a560e7c28f473f90221bdc40883a706ce1b5239ec34f0c22190404a870591260fda381c38510611bf607380bd0a411aae1a7841907ed1a462b08a5a8c83025419383f2866f20ec19b89c2859b20741668813089e1dc439345d98d56205a29cc5d90a7214f432045d98a6a14f429f85390bb220aa320c641079917be1df8a450bdd05fe0bf869104051a7e17a869e8deb0b6416a86208dbf122c07d854a8b6b0e7420b84148b4316842da89948d8f113428446b18e061c141df46ab873a14ac49f88b10a3d168e2d1849e8d4f0bec17a87ae862f0c2c18b87a88d4b09bc12c826b103a1ef43d5469f85f61eaa34dc861057d1a660b0815a8b9f05940ad42fb8b9e0bec40e46978e12284a34acbc10a8d19e66078c248cdb303c61045c998062f7c2e445d397722f2a2cdcb8f175108de11b8b528b1b2a8455e456b845e2a2a0c2c18514c904060808a3a899b133437e8bcc899b133437a8bba899b13343638ba4899b13343588b90899b13343558b80899b13343538b6a899b08dc3528b54846f15ac266884f046e2c222b5c6791681133626688250d3e2b3a266c3ad0d362ae21d6c3990d322a8a1ccc22f0d2e2a32117c22f0d2a29da117c185045e299a0edc4710b8218ac2fb859a830b054c0ed8a5082a704040c28a3c822311ac008824302a504063038101145500de2358075007a045401b410f899a043c088437f8cda0e1423584ed07460dfa199c46b07320cca18dc56b0ba61b7c3b987c90ff50c662c683ac81c30c6407042b586360ad2303c607123e22ac4dc4475906a11d239dc99f08e91c8e4cf87228e7330b461e47379812306a398cbaf17891cbe5368a808e5b322c41647299916323a23acc6f08e91c8e63684748caf31ac32b471398d2195a37ecbb70deb2e84363cb8d0d632df4355cb670d4f2d44352cb3d0cf308dc35286a7160a19e458a46a793fa2c8a352c9fb166108de34f82370d4a2b2c4408ada8d4b2804574469f956a1a6e54f869995121a5e539869594c608be52681db947206165138101923a040411781db13de272c0c24101820228622e4c5c912e62faa2e4c5c917ed1a36385844709d626322ccc8e9079a18541c6862685ff166417f449f88e217a42e0859a850f1ef440e87c302d60a1a237c8130986127a140c7bd0501034640e82a701a111b6235803d038600da147c47108dd0a36235837e84cb09641324121902e0a341478120832f064c0cb816e849711b4125468b841221c41054285850a207228dc51b102d16462cc85908b97) (ReplayFast.packedGroup 6 0x164c4b78c0690ff054c3e3c9c9018a271a32bc475110e246432b872912721cb22d4c5a90c5e18522ecc5d908b60f323a4c815072210d421b87c71029194624986508c53256c54342b1985e30c44a182b1055e18a229cca9b0a722a72343c81f0e9216ec343481b8442060410e881a825b2a1c552888914223142095ca9b153a3144096812b119d0a0e141887f04fd284e2e08b609423133c5414a0f8ea2183a3a6c75d0e991f0e3e189aa941b2d5c50040cb819603222a8c4d90abe1542502c10f149528065b689aa93ff109450f49fd936e2a0a3afc6e10ebd1f4e12287d3102127ee32b893893f32d145ab49ef974e27b65b689ab172527a62c9863e93cb2e9c64349e39576133246ec99d102226c4401856a8107020c02a80a68ebf23a43af42ab985e0aac618453b897e112c4ae45318a7614c21acc8dd07790d161ac83449373016c056484d92ae1b2a3e5ca031371194e42688108c9320543e586488c0f181c40b42898512194a252c4a516211d8e33f828305f61d8a4f0c5351055033622780cc93b31d6c2ee49d18de61b223b5c6d707e1103e23a86570ed50d76207835c851b0e1c14649cb95362a923afcad7069e1d7a3acc491079908de11b89b88ea71d4c3ac882a937b0f4c1a483f093531d6c1e649158a5614a4573863b07991dae48c89390ed5237646e89a8916b207c60e8c2312291c4e389893890870f2437786c8804f0da401343e594be0f9445a42a390860f9452f82a28fdb297c1f287ec9373210c50243ad87ca297c1d649b5908627624a0c843128108de1f28a5f046d15ae1f28a5f0ad50e661f28a5f073104061f281008e5f0f9452f872e830b0f9452f818482a70f940a9422f94be0f9411740a194be02824d5c843170514ce4218b848a6314cc298890a933f0134054476381a620ea155c2ab09221d8a477c9f70b1b1634266488b8f7a23ba255c99b19e50fe6522857d0aad0dde1fa888b07f1039e0738376894b129425587d092e708740c08a1f0eb6207416389728acf183c2b38884803f08e400f498d903a05ac233497f93f2214a0d2c81d02d6069201bc057038600da049c6c901260fc2425c8190296324442e427384e6265a0d2c2f50cfd007e00f81a48ba7281c2e9420d8b76189a105c20b109608324bbc395000e1a124b9c2f502d6097c33f496f825a29bc54e8a79115d25a61d783b90d0921e61f288111362200c0a943ab87560f923f5ca7b151e22223f4c38d076a1a12303c05910f117563358b5a8757181c2ea880313650c661a485e70db61852047c08f048224c209dc0990a2604ec1d587e906321faa4afc8110296257a449c3131801061e44982ef030e0f024b3c17d062630124b1c217009e1a2a0c3c97b030d258602c820291430f6436d88a10d9a02246304877899a3372102c1bf0779080e1018877040922ee45d87a88eef1ddc5e744cd94ae1332151ca570545214e52b8852846f295c11b495f902209140de80590d1600ac17748bb91761eca3e6c2d50f9925660df817182e2056a4a6c8170b06118c1ce851a929311743464931846206f4116492d85960b240778353102524ae362892791aa1b2248fc6e106a60fc248ec7bf0caa1eb244fc1bd038a208a3fbc7f90cce1ea2156c4ef0fee1f743d742ab85560ab41e04889954e29bc4fb483d855a2222192c325113e20f239fc73f0b0620422f5c5eb06ca188246bc81f0d06235c3444915986630d44b28c0d0cd9209e6178c310eba209a328cb6316ca19440db48a3932e223441e42738982131413948898556222214fc2d5053d01c6038867e91070d84339434389860d0c4ae4879829627a2428c047130516ce5b185b316c9213e56e885c885f10a4217894290872dec5bc81c4904f30bc3a68c308fdf20543de883a80ff15e42c1882710310016002807f03e90d162f3834480db01b40884727903a1fbc461872687bf0f6c1ef83be8f8f20ac29687c71341209e0448810821b28944e7881314a629540868a37136d201e40b87e109be116c56f85208fa70d9c339c5830ce51cee40886f70fa51cde33386ef0d811c8640a87bd066d1a6e34d8807057e0b6419443a993c60ea2334c8430751172642189e4899b209c42843a997c61cda1aac66917722f42151c5c905460d541d484cc8df7213c15188788d2f213c5a4466b909e2d1a334c96117c90f2e5ea88828117022c1e58810880b25c41de82631145071e390881c833306640e38404851f1c342de828e881b20642be86fa862b103440a417f862a05fa166c2c70599196633586968b4719642d1427184ba05ec2e74247848e2072088c00d022105e6138817884db0644136873a89c319a427048818cde22023a6c2b10e99244613081bf02ca26a2092c125102d146e28d8816824f036c23181270296205a478c7e30f5d23be27387aa91c729142ab48db869e1852465c97902b5231e1ea88bf8af213bc34848bd902a0e442b4864c89671f7c476445586ce12ca092c14b024910fe22a843e8baf045c2eb426984ce09a41de40cd902a033441d456d902a15b422780cd027922de0468990916b054c0c2894d021a28da061c0c3083e204244fc0e307991b564e489c70186200c408454f8a9e22f42a645d38ba617222a9c8110de61b522a5c8190a96227c2a940f981ea03e41de40cd916e1412064c2a10192)) (q (ReplayFast.packedGroup 6 0x1a96352881e847b2d5c500823d16c9269e0b18d26913b2a5c2b48391113a28f24c8c7011115190e0e582310c85226e3ae889a8eb313443ac8d8e8dfb199c175431f822e205453786fc827f04fc18f48f5902a1efc1c889a091df1bcc2f08cd49173052c45c46ab8d5623a2449c143077d1eae40b8a8512b623ba330c1c10f5506ee33081ba85bf204402a82de839f28543de81ce809300ec024899086471db41914615918618522a6c7e70fc215344498da28c870224649423d9402190c11e48dd979e151c5de48d382fa093c107488f885e1d4a437c3670f0223d2068c81d059203423f6c385077d18a62e385c504150c5e47f831687cb1fb41f288128037006c00b81c505de21ba150c2d3054117be1df83610bdd0eb631488148187107c061422f875a06160c2822e8d23061452a454f82b2223a1e8c22107a115363ef8a46899b2964409443d878e1a42208c54d10310d8e24489a68497273420841cf8f62234c3d5411b839e046a115c4870495010602084cc845319c452b42278a9e2062104c8dd0219068e02b8209132101ee3388702808717b402187f9195a204402181a3034236d457d82290456041407d8ba31ace204c1c983630879010e0d181a11b6a2bec0c9819d044e08a411585ed00f6207c0218a73034236d453ac037174529ce36d8db5020a285c652839301f6204c3638814841307941044a719216255c1684a6d88020dda4bac815089e2b242b487ee864b25d41924a698b722322065c4e70f7a1ec2064c97b0ec5031e06480cb018e25ea28eccfb0a391fee40984430ff5299e40e825905420a12532c03d108123c63fc866711e223644074a638f7a1eb2465c8cb0779046e01e811a94bf17b449f4a199432205252dc253048a1b124feca371026288c26389fc94b315a46894a5789e62cda20cc6db0831235e26f87e111d913d640f878111ad092e27a824a94ab08bc4f14a5384a61bac1044467903a058c2334a5191d60efc47f849e8b9b2b9c2e64a4d8f7a28543da49d18b8e16fc101406d80aa01b2436c7bd10d922d627383bf142a111c4e8486d8cce21b2208cc1d1826308c45a8c39082128fe19b80e70799224e00d8017009e0bbc104435d903e1e041ae40cd902a15a406644cd842e013c05a806883f305ac0fc422f875626fc51f8d4714f608bc266881482f705ec449483186a61db425044e589ca20c246dc63511b518a61cc86288e5f2a1c39747538ea630ba1e2cb3b078901de03b80390245291e3f087e7102e01644cc47f78fbe1fda284c8150f7a14222e6c5890b99249e493885a947b1b841a983ee83771eec0dd4a3b92aa33521c3c387123d28e626b82b08d2315f434841bb942a1eaa0dbc1bb036d158640888df0782012441f407180e2264a2a6c5610a9928ce53a846c945725043984a19871219224ffc3910c9122c63fe83be8187204406188b091e313bc47849159b0a2612051c6f319e6028a3c4c81f183e24843c445cd8b9a20aa3a3c39106c51d163a2874713fd22be53c88af13c523764e784c71a8d1dc63b882be911329bc53c8889102915361ea854c89b32a94417444d8cd628621e8c159089a13621a4c3d1069122c606283c08a430eac290451f874e147a42ecb710a6520de46e868192fe256c40a456b902a15ac4ad897e8a43273c6a342b7903e1c0415b4099906e026429043c5969e215c3e542b7902e207c3f08463078a203415b809981321a023e8c63912291d560a7807f10b91bf653c88b08d031a043e886fd0799154e3aa85528e5b015434547298e521cb22aac8190abe0f542aa4a27944e2062447c8e9111d28a62e286f716c118a62c686290759269e1b28cb287972ef41e548c58d2e2d6a328c6510b65046e08d89a6911f0d7c3134457902e115c294888e86b325e41ac462b91d218ac1af88c493a3291457546b18d6221c41df49cb9392167c4e3493f87922742444c9f50999136626c8cfb0a210d7640f846311110c5618a835c913711643444555903213642bc8554825b04b44e5488f927e226c56144cb9162278a264c4c9099620aa1a4c6e10692223a513cd031366157c2064a1996b628165b88958910f014c4c848559826308c61c889508ea341c443885494072cac39f4643940215ec3218a0318a225fa39dc81106ce160c39d49cd9826308c61c889508ea1ca4396888793f6221c6198c351242302c336493996761f0a444c81f0fca171446b47c3928e1f0a32bcc330cad04b65438817025a24e444449b5940a2922036c011002601b237dc9cd0df520e641c86fa908f273442349199072211a394c9190e5114ce29989b492df14cc5cc49598a662e5a417cac1105d023e0c5808e9143178445040838106204229dc53b102524b6163892c8bcf085c18981bd048201440be820e8aa3154440c443f8bce291a0aec15d12b1097623e843e833309740cc4271837e09c2429c96f10a50a0e141881c8ea71d4c618499f80a6029a397c72f10a5030e40880c3133d27862bc84d90aad250e552858c899b250c3f543ad875a1332316c63506be18b22e8ca9b153a17444f04a1181c61a224d5c8190296045c42e496f94de1cba207c895110e103a208c8950cad0e8e1d184108a37205c3f283a70b06118c28d47738ee60f2a086c10d14d115ee5b789aa8aa30f1c2bd8550928718a455249399506) (ReplayFast.packedGroup 6 0x11c40a801709ce1fe418b8935178d011e0238ce3178d0186244843e808f093c48080610406011c0b94051810e11ac40a855f09ce01443fc86db12a20fe2043c911174501460288bc680d30f34588834d012a0196219837880a320544358569006206f44888241002e1b6c1a98105020e2e8c57d846b00ae32941c9890907e226f440881b30d7e1ae4475854d1175006e4aa830f077d005e40f831302fa0b5412c863d01ae0a64479801712f611cc00d8091103e05f416a825901ae0a6400b897b003606e2016c3c90db624aa00ec6db1085006e40c881f02fa096414c801712f60b5447982551022093c0108059005a20442f6819d0ff2259c6204017803a095440f801d002e0c4c0be82590532271400d891105de0b24409827b04f22e8c01b803b038607cc44e88148063045c455401b903e0c4c00e85e700a205f412c82d5057e17b400d83c90db6210c36482530405007640f82d504b2035c408801d0336021c40c83d5103e179c00e87f90bda204436d88d0803b207c4088065103e0b540be825911e60074018821b052900c640f82d504b20afc2f380511022093c40f817d0626083c0e280f7003a0b5412c88f301ae2aac06080311022207c6318c9104e100c640c83d50dc50076408824f00a2207c189817d04b20b5406b8ca3017e04a40a480a9003a085c1078069006210122f3c81f0bcd2196699814109e518e6069844f103a0bd44c64487890e2522305c81f0d12182c4d443ab8756351c510886514c114fe537881510ee17bc6d9453595fa14d429f8639105526fe4bf8d8f1a61253e40889b110060402451c9551145234636188d1129d197632e8b10934f35dc5cd496f872614124acca611a611f463e88cfa8ceb1bac517452184a6091433a42d39026288c26385208143028416948699ade35dc4348b9b14e515363ef854c918f2dcc4ac48b996e625ba299cb730a6522a65b8896e8d2f1a5c5ae466b8cd622a244dc66b16b920be553882e8bdf2a9c4f1407380e629f21f2c3e513e915561f289f689e70f9453d43ab8756273a272c3ab137d12860da84a089c7138c279400d801a297a1efc1550aa90f6e1ed84e4875b0f7c2f74185830a0eb22b9c9ff1029156e3fc88c68aaf11fc2b9855b0aad117e387845e88470f24211486b833a21aa27ac4f5103d115616b845490c306f452146658f7e2182331c189134d16360e0858c86470c8c40e460b9136207a0ddc1450375153e45c88108307060c40f41d58386299200dc6670035055e0ab854e82771f9c09d41b185b206c2008c1d500210a36331828c8bc7177c68e43638bc60d8a304c6ef0cca1b3224bc60b0c12125a4a2c5e113d512865888449094120e646b881e8fd71c0446b47cf8f9e357a169c86905a517d62fa89448f9f040c5e380fb146e1f3c51186a312da335c0788bfb0ff226cc68189fd14921bec41787eb118e2a1a078c0f11566335c53f88391aa929ce55f883885a70b4c41c4a4994fe29ec42c486f837e2922340c4870afa21ba1ccc3990d01228e36d83d511a11cbe451881288bf117c0c146818d021cba467c6d50f8e233c31f42138b6e33ea0b4c21302d1290e1198a42807f00fc1e045918ac61642517c5e10c5513d623184f485db09ac176457b940215ec5494553822e36d2279c48719950e8640883dd0742154a146c4f30519236e37088da840f1db4309404b8096081a2ffc8e905a21e041af8a2e8beb17d42ff86248023004c0088d348e0b068413843f78e0a0fda536c2490112072411645f9902a15a42fc4a5f95f6221a49fc301105124ee47f81f0882b0d9c2c184148a3f1f8c28f44238b06108a2dac93b127d108e1b386f30b690b4e54a8abe81c7108c1e140bd81c602f425c41b186d206c446442cf859e0b4c4144a4b8326297a41ac6f3106924de3f38a4a89f7207c49b84fa944f170c27449b78b8a1e042f549678cce253e0e2896691c707041de872514c922be36d83d50ff225444a788e28f57253c45a45558de617046798620821b155440b81171032205451288130232122c513810d0f5622bc0878a83136e03cc51b4555902603ec40c848b0aaa2052530c3ab136d0ca61b385830b6a0ca220ac3a70dee1052457c817150e045c5378ab1115d04b609689e28e73236c31a834f0e71222633286e2863f2064559831f13c51eae40a8a6f1112278c3d581171561056e0c8815a9487010c52147b18f7a175e189881f0e021ec212dc25b0bad14665ff851894b31b64485445585b21152506cb4f0eb3215c50644d789ae1d62114c3850451295e5ff859294ab205c185860694971f843034a4982ee1a623d8c7e706161ec2523c7f90e6d27a61c983768b27157c2c94687903e1c043434525879a33ec1cf85248a6f205427389c28897112c418447b8a6e11ea468c6c511a21b0a352c26f0fee1fe433386a489cb157c3fc8671070a13945368674921f207c44d845909ea19fa187c6e1061d164e1c583768b1b0bd424244d18daa13444f48d8e85d70bd40e0830b05d908be47582ea84131784487417187ca29bc4fb83ab0412222440a858d045e298462885931b1d057e0af8170939b204c2ae8b249187016c02c88110afa0f8c2a9453d99e61bac310410f9496292454d8a9d14c214f4087485f90be176a39cc8c30c21092e39c824a90c30bec3de886103dd))))) (q (q (q (ReplayFast.packedGroup 6 0x25fa04ec09f013a0f4c4974099902e160c40f846311660d6c04c494f903e0f4c1e789a119ed1fa64b487e9129d26861e989a093b32f7439741f18d7e0f4c0f849a1879e23aa4bbc353090228321c3c3cf070d25665cf8b9304822682432c47910ca20aa4a7c81f0b7a25dc4ec42a3946e25620a0ca37133a204c5128a61028102f605e83cc849726744a7420f8546092a0a0cd310282083a4acc8131446131c4ac4a218eb22e4a4d0cba713411c8e6068722921b20440a580891219287e5e98c0d13b6321c2e4871283e30f3c0f84a118f8e0e62506c47d0035083e4ce820f1a61282e37985e117610876648823a841f2be42aa820f043a18fa4fdc9b30731224e6768892882f18fc2aa4377882e0dda466c81f0b8223323e0cb930f81233640f88eb1011225660689fa9013207c3c088088f832d0c6068b9f12c209042a38ba7191a2f4c6438713981a207460887130f82225431188cd1ac127fe3f187810b8a118c475874280cb130c032459586be1ffa21bc4370b2927f636d889f047527ee2a3872393b61c8a4fbc70517451c8e2e483cb0e4527d62a3896e81ef139407b471f97a619a44f88d490e3d278e5c5886f13c50f0667684da830f061c1e046558fc6195248ec7e3123927ae6bd8b9a93c724244a089428cab19543d74943973e151c4a14723983e207c40e8c0d12421c8a31dc8c50c75273e5a78b3b0baa10cc4e7418782ea061a060c4130181273e5a189c592c209043b049bf80ce0a1239bcb2b0e6d250e398894293472e9c6a989a187961724391467d96762e7c2198b431152052412089df0cf90c5637983c9062921564f988548caf33d461b889513b6321c6468c1113e2308c32b48b187ca21da360c7a70f421c2c3848b2b0d81109621283789153215c454463b90ae2172112cb171161088e5c58c87177e2ecc5da8223140e08944df83c48a6b14d431d8afc8a2b14544d04943991a250a0fcc2f503f119f62e4867c92df276c6a9876092872b9433e48d18c463582466c475111f27cc60a8921183921be5a7885713ad19f64f38bd30d5633d43948c370cf91f965728761991a2f4c391c9e719ea1c7e3558c371ac219f644a86228cf719ec33e8aee86ab2ef41aa466d8cda30d2389cb4d18511b166b789a28d57319c391462398ce1c4a085c6c102161b0a2f1ca27077d177e0de85e289430884250441188222072268cd6509a116b62b485de80f70f3c03d44e38afa138a006c08100190f7e0a283de87cb13cc1f2445f88be207a0c4c18910dd06ee07281ba89e70eac279445b943e23441e6443d9282276a219cb3b12dd10462d687610e3d0c9640b87e508b61aaa17cc88f08561042166c34f12850b1619282cc82e310cc0b8423b8bc21b6c362843d18aa0bba0fdc623119a189a0fbc4e70abe22ba0b2c1650b9e07ec0fb413f858a0be411d813e935313644ad863c931b040c6af48af8af222ba3a0c7250b1917ce0de80430e810b4640e8701064617ec2f982d0889b2cec5a78857089926163b485ca818303044bf496f96862832429c8530eb1259e29c897e92631f1c43fc43302550d660b083588d2b0f1c0da887e84832e7c34a418b8482062c49846958d2a07645d54961973e1cc42a341d99152076445c4433939210cc4e34949939615aa11eca87169e2e7c1878d31168608f45ab88b9128b2eac34a420d91d208341e64909969e2314484494388660fda330c1c50cc11d665a28758846f215c11b492b843a08842d9490990ae2812065c7e10195174e5c585470ba524062d083cc8e4f1c9c5168a3e91e71fe447f86c291a316ac39548c79a9a14fa44dc57b1725116e40b87e508b521fe10e8a5690cb1da44c2436f86de2842187ca87061d216e43f812a8c2f33ec30b485184a61bcc3b7484395fa25ba418c4e70ff221b23a9cd330ea5185e30b83cc8fef280445c467f8066029a0aac3d50ff2055217bc2f70cfd1e0e1c987628ea72a1c5478dbb105d1b7643b86dd0a7d1b7e00c8a38817f2d0c05f44d19a661344279430f9a660c3a05fc697017d19665bf8d888c7b2a1c547881709b220bc36e8dba8bcf094c12284b48bc7064c1188a1a8b2710b42c945df889e20c227ac76d1b35032e38080ca89af27ec505443d94a6216a0b8c9b31aca29bc53c8a8f102a20440b8894308631f1c09541b98bbe06e20aac66702a910be51b824d02022192208c42f190210c43a9430f951e14fa026c811102e013418743ef820e206413e87f907de03fc208881287df041c40c84e710290d3640f82d705350c5e5a1889a861f214441f42e5838216c2164c2f501d61e0a14cc3ef066201aa14ac42d07160fba12ac39f00d5055636d894481d736d412a815501d6169413dc58d103909e60a7813884ab11c432340eb82aa03ac6da415581ca05140aa8a5081d703ac2e0870d0f020b9440b85e300622072125cb4d184e092a10dc81f0fc213d2102c1c30409083e2aa8d310daa26d20dcc5a50cb106ce0ce8ae2829321740ec853282530f1c2be843d0dbe204a07bc3ab12da289206bc17d0626093c4b040c189ae34c205fca05118e0762030c3e3148d014640880590055011e09a83d5002e244409b80511022093c02c814b014e0da4030804711d602462358ba2808f04dc0288811049e052c02c80a706d2005c40a8031005620fc03084e70fee) (q (ReplayFast.packedGroup 6 0xa763a8805e842b15d440341e98db615a41a983b1126a255440b84df079208540168401112d067e00889bb05fa205c4888547187e2acc59d8a85133a13944ad86c512320b4c6bb8d01157e19ac2308c0d09be2e7c40c881f183e248412c861717920a741ba824f10260b5436d856906a60ec41c889bd0b62067c0828ba3040a12340f4884086eb2e2c4a087310ec22b943af429d987e2acc59d8a85133a139440b895b0d8a24641698d771a022afc3358813098e11845118819102221e444e8d331716132c4a08103146e1542027c6db1376204c2b483530762004440b84df19da013c49a893a809f0bf440f8921183e004440b89bb0a8e2e7c027885715662cec542899d09ca256c362891905a635dc6808abf0cd62d3c2ea885d0e62204c1a985e10db6102c61f8461181a1b642638a2309be2c4c51b8a611a66132c5a18433115209044ac872317162e9c63d889d172a1f543ee89b312920f12027c011102e26ec36d88130ad20d4c1d884df05fa008449a8ced1275008640b8c3f15662cec542899d09ca256c362891905a635dc6808abf0cd6118460684df1032207c30b8bc90e7a1854127881709be204c40f861705aa09640be86db0ad20d4c1d886d90722196c63d8a97147a26f43f387d50fba022c00d8b3304060a74165876901b6016c027897b057e167c01085ed0a8612d41ba83bb15cd18565c589410c2a1d7e05f875589962e1a39ec93d1021185e16a825902fa244436d88130ad20d4c1d8819d0d7a06f442f82bf1b0a12fc5d187fb12aa24b428c8b111022185c14c472d97a61c4a37fc8170fc222ec337867107811af60ce82d517ae24522a8cb3b16861a5c5598811106e227449c8b8b0f81043e0878551118d1ab65c58a050c29185e3f38d388c2b207c60f8921128507860f0868a843b178436d8a5b113e01640a5831312fa05ec424821c8ad7206404583c9109d12360e1872c87ff1ef43f5434f8db60d3c2b583fe87f703bc246401187f61fe400845ad8d7a1ad42ff43fb87f616ae40c80310dfd0fee40a881707f614a400887a30f2226ec40985690892270a2b5c3b112a9123619a856a87f726ec4098353102a15a4246881700221e8440c86db0762041408383c119da0bd41fd88cc8ad71cf41e6448d8bc2004440a881d0db6205c3d087a30f221ce44dd88130ad20c8c22785ab0c2d0dde1c5837688772c442d6410f918e131c0878a251161004640a8011127a1b6c2f08811129610ec2af84e707aa25441b18d5f115e205c52a803101b622d440e443b802217844a588150ee6207c4dd881301d624d4175cced077d004640a80110876204c230881d04be0f5445f881705d50f1e273855f078e0dfc1fc443b902a263c008c9bb102a004430a420f88662e4c21b407f92fe0f1446e4011902a205c26f8773103e004458d814f00fe1d5409c827d1109004640b8773103e1f840088781102a137c107839f0ce9083e40b8773103e1f840088857169e2acc59d8a85133a139440a895b0d8a24644eb8b1301ee35dc6808abf0baa217451b84df173e26ec4098a230ad20d4c2638a611a66132c5a1843312c217840ec848d1716151c10786db0531083e40f8c3f198626cc26384630f02307451b8ab310ae2d3c59d899d11d217fc3568aef087618fc2b583c5041d12361a98569102e1f8423184df0dc216a414c83cd0ebe32dc2468c44910b15c458c439f902e0e7c295806a8ee7163437fc81505fb20740e442f185e20bf41764437941a2f4c5cf8547086d083e537820e8a9703ec2a54673973e151c3b9454b84fa152a00dc81306a6006c4bb87fa8b63204c1a9885f1b0a1fec00d45519392271c36a842d136900460088551102a0f6e6af865e84f7139c2af86db12a20f6c1fc40118bc21bfc40e82f504be205c40a84df0ce6206400886db129603ec13e8105020e204c121856906a616c458c87e7053222141e988fd0dfe09ea47ec81f134224d426d88ff0b6e1ed41e68b1111fa2764281816d012a2bba442c813102e252c36d89510d861e9c1e046ff902a0724339c817102a157c1ea864184fa27821ebca0d17a5004640a801107ae204432080110aa20f5440a855f08c203ec6704641930e1856230855087af00441eb8551915620721ebc8150252072640c865e8253139c0944011833a072440a881709be0f5c40886db1abe29b400881eb902a03ec6af4011902611842b48353103a0ec42d8825f05ea16343f3881f126a255414c8011072607ac1f889bd0d7226841df85b7162209f44ec4011922200445d14299902e0e2c295829887ff0d3c39e86410c29095640983530ad2205c58b885f1b0a1bfc3fd8d1112aa03bc67d825507990f5e40b881509be06742a885830db627545af83c9083203ec40984610ad20d4c4428b350db220741d8890708361074081825f0b1a1da46b183d7103e09f41ff867287630e141d848dd8b362372506c5471aa527162a389da841f2e4c5d38bad079619a45038355041d112e25f844a84632ffc3ab8a0f17fd08b60e58231045925be5a287591389147e28f88168caf195c4bf49698ce223ba2b3c3c90ace20aa377c6ef0cce28ea413cc1d103e303440e88270ca227b44b746578f8e155220bcd6514f2267454788770bde1a8420b4437974e195a1adc07318bd05064e489c70c7e10d421b409f8282) (ReplayFast.packedGroup 6 0xbf402789b3103e307c490825905aa02a45e480c50d762c4c51b8a6109a2132c5a186970292000c5c580bf13ea2e4c200400390260d4c2b48b1709be1b6c48e85a916222f5c58c872f15e2029400188da818b205c26f87e3103e096416a80a901871b6c1cb40a98db6067412a409d813a08ba027c8170fc6137c58b86db079210641d380fb102615a41a986d9112e2ab40a8806b166a241c377852d0ed21fd4307402d8db62064027802d0bc209c4408814b00b2039c46a87f102021e044dd88130ad20d4c67689350762102c52888eb077e17040ab80a90f0217842e081570db6204c2b48353076233b404586b303b623240cf89068153225c55689070b2e076c2fb849308b2094c374862706d202a4062843501860bbc254817516e9067e1b48295016105ee1c8876a8203004461f8271136620440168857169e013c5cf82fd15662cec4ce84e5103e307c4908b13146e03dc6bb8c5f1232275c4dd8813144611845308c0d09a2216455f85d510ba04040168857169e2acc59d899d09ca0bf4138801101ce2c4c07b8d7718be24644eb89b3103e26ec4098a23146e29842688859157e175442e8461181a131c4908c1f187e1afc5e489cf0389040654b8b8b0a8e0784226873117921f92073c04f04e2204402c802d0bc21b6c40c837701ce204c2b4835307621e04676893511fe0efc52885e7114217044728ccf02ae189c14a85f7120d03e614a8cce81cf0ddc027881904e220444d9802d0bc21b6c008899d0a86296c44f8b13146e03dc4c38bc91316039c04080f9002200b4027881904e220441bb8547173e17842a1898713161b6c4a8894b179226cc17e8c8907fe1ce41038a87043a30fc5128c1d14de08ea07ccc0d187e03e460e8a6f0a8e2e7c5a7885715662cec4ce84e51aee317c48c89d7171625043988a9514f22afc2268ae51286067c6178c310eee1d743ad84330c7e040408740f982f603e2103c7390ad20d4c556820715b2112a11dcb8b169e215c5598b3b133a13941ad891913ae2504398807307562a5453c8abf151e1134572871f0eee10cc087885b10ed039e36d85e10d86227c4088a5b0f02206402c814b0272239466780510ae20b341fa854d041a124c22c823b05de0c4c314868312521e4c3d280e6880726cc40880191421043e4ce810e87eb0e2c21683f486ef0bf402782711022207c00883771026206401681e117922d3c42b8ab31676267427282d31aee317c48c89d70db615a41a98c3f08c230342638a231242307c4d985e1162628dc5eb8a611632134442c8abf0baa2174356867d0b5218fc34841e180b2206402182450e0a06f420181e114350dde027881f04e2204440c85e10db603d41bb85438ad6013a1bbca5b113e05ec42542f98bce2742138c02d0bc2013c17e8819127a1bcc026881f1376204c5098214809b010c36d80fb10261b1c1c98ca504e22e8a016c04f173e1b6c17e8ab31032004459d899d09ca26ec4098a230ad20d4c36c83ab1aee317c48c801706ee00b44d9804d11aa1fd461f8461098e30340348a97112e0fc45c582f90726151c06b8911183a100c5e48103146e29842688859157e19ac4a087310ec22b9405f81c594de231a026c01105fa013c4dd8813002e0ddc01688190db615a41a983b1126a071402c824f0296022c1e989a100a223fc45d87e70fc201320e2c3f107262444201892f038a11ee4208ba280d31b6c409856906a60ec449a895500b2093c0a5808b07a626843b7883f077e2f5c1b4829508e216dc58c8ba300d20e4c42081c2880720646dc402d8db6204c2b48353076220641e486c7112e0e4c20189111b3a17940168db886ef0bf402789bb1026005c36d856906a60ec436c8811079210641bb8897083a150c46a87f51b3a2cd438685e50b6e241c5ff8b1104621da422c844908f6159a2a1c9bb102620441e488970ad20ddc20c801105fa013c00b86db06a60ec436c8d9d166a1c34337890711761da42c7417394c2231a026c24f109201340b98202842b1b6c2b48353076236720cfcbd30cd21c7c4b28712809f1b6c008881709be26ec409856906a61b641d8804f0fea067c2f08ced0816150c23189350f02294447583bf0b3a0dec16d82148a87004440b89bb0a8e2e7c0cf885715662cec542899d09ca256c362891905a635dc6808abf0cd62d3c2ea885d1026013c61f8461181a131c51182fd1032207c60f892106ea2f244e784cb1a6612d65308103146d08560ab821519350dd642b8ab316762a144ce84e5102e256c36289191aee340455f866b169e175442e86bf152e2e2c2268ae50e462e9c5c984330ea9067e00888171376151c02787f511aa1b6c409856906a60ec45cf819f06ea067c00889bb10260bf440b8547009e1fd461f8ab316762a144ce84e512b61b1448c82d31aee340455f866b08c2303436c84c71446137c5cf88190d7e040c30b8a97112e28dc60e8b8b05f229844a08d330e62132c5a1869712b210063e183bb92fe29bc1514375979207a44d98ced11d6235c3df8b8b053b1b6c409856906a60ec449a8955102e137c61f8ab3133a13941698d771a022afc36c8a2312b62a1447583bf05b616dc1ba84cb09e618fc14e89ca86eb2acc59d899d09ca1b1448c866b1282204c1a9846114462d0c05f8ae5143e2e9c5c987c312fe102c4e58a6f0aa9))) (q (q (ReplayFast.packedGroup 6 0x20540038d5f027704d4008400782aa04ec40e80111032001c4338113022a05244dd881302e22044044814d829a10120b8c8150ad21b6c1a983b1103e24d44aa83c9166a1824062c7f5018905260cc8ba2800f055433386db0276207440a80110232205c3f189bb102605241a98569103e07c400383f082ab04ec40e881502aa0f543fc855f1abe011c40b864082ab04ec40e8911002220640aa83ef15f502ce0088867029a205402c802301661f5c20f83f682ab04ec40e8155183a207c40c8ab30a8e1b6c5c588150022046459d899d09ca205c542895b0fc2118c3628919187e040c51b80f71aee245c55f866b128226ec4098a2306a615a42638a61053234cc2658b430d2e204c2638b9f0e62303440e827d14de34c44bf87c312b232dc640415590321b6c0ce88150022046416a80fb04b2204c1a98d850ad20ec448284490886255407785191022035c30b413b8276054640a81c88277004440a81351abd02b6227856915b20cdc21d405385b20b7415b403f973e174a016c0530f51004601688150abe139c01f80cb102a00b43fc83d5007e09ec40884e7130204dc36d8817029600442f081550a460d8c479825310a2016410e8ccf06d205c440f82cd0f0208ac220820c8023004440a802d0ff20f542738981008e207201fc02d102a00fc3fc83d50abe122c4f0403f805a0f543fc8011102a139c4c0881d026e1b6c40b803f02aa00b201fc0470bc2230c01f8811048a2394408898d102e054440f8781015900fe3fc8180802300b40c28011102a157c273803f01971784457403f87aa1fe427389810db6254440b87b10c0e036c2f083630f5500460c2802d07aa00443fc88150abe139c3de89a5007e23c4065848713c2207c1a78489148a09140de819b11fe01ec199838511161ebc156805b02760f440bf868b0a220f3447482190e2a067a01fc3d50ff2139c4c088170f62055412281bd00b226640c0803e833f1c442ee419b89de0f543fc855f134a138c1fc88ff070a13720c2c02d10221fe440a818189c6282a0bac731134500fe40b824502962434424803e815b0914044814b02e206f4056890d059a15341068493039a0bbc314836e82e31a542c980ac82a30c4c044884912bd04b63fc88130692005c49a865882032a1c4ce8a25075629e45478817102621dc096841702a6060421840e7933a0eac53c8a8f09b220bc4988554815326cc543899d14c229bc698881702e20612016c02d102901a63b685a50c3d014e46c87ae805b1b6c01680a900a626ec409856906a60ec4073810902022ab403441018db6204c2b483530762206404583c91022052c3ff8369090602c414a805c81cf1b6c4dd88130ad20d4c1d880530bc200b407386db1376204c2b483530762014c2f0840b0db200b437580a90cce20641e483d31022052c08087f5090601741c58c83085610a419e833106e2162434985bf077e2b241b941018152206440f86db1376204c2b4835300a61784016866705fa0c7412c8bd716320f24408808b0dd6178436d85e700b2333c02188e5052a1dd418140e7955a316c034c48300bb204c2b48b190dd617844748675123622442df8303077e110c23740538152004401686670db60bf440c80691376204c2b48353112e2ab41d883f10726040449a895500ba1fd402988130ad21b6c556835307620fc449a895508c2199c12c82d502ea0714364881104a6052c073848118b22c641a28369079a24b415f819b020a2e8c648899e81cf204c49a87df0cce23ac1df8453051e05b458880e70f5a13e4241899680a70314408814b02a21b24129805318b20da40828911033d014e33386db102615a41a983b1126a25541f8839310320544364825310220efc238828f00a602045d14053903220440a588130ad22ab45eb8ba31632014c1e682cd0159067e648876e82a3204440c808911ce0fbc0e588870809031636d856906a60ec436c8b3511d60312073c81305f6039a02ec813126a25543ef86d906a615a433386db045e027437e88fb0d9a05440cf86ef0902316413782530dda13e44088b19068a0da448284d5093602241e6805d1ac6095c2cf417584b2204c1a981750365071640985690db60d4c1d88aad08322cd400e8907059606ca0cfc2d504b2204c1a986db11f61b0c15f81758d7a24b458840c58fbe225c10a828f0b8608c43424069815200b43338819079220440628069020302a400b82fc818b15ac054c02d102e137c3f180a9073e26ec4098483014b204c67685690dd6178458b8b1911d218ac48d88910b7e0c0c1df83c1014a11ba054c02d0cce031436d89bb1026040417e856906a60fc43718007902624d440b846306a615a43f184df073e2c5c3338149000e204c40b87e309be0e7c1378d7104fa1404281880d094a265a003c0a905b2362c240834516320f342de8689000e0ed418c41519026199c3d7822f0d9a1edc281848104e5052612c82d50151040606289bb102e0bf401687e309be199c40f825905aa02a437140c5802200b440b87e309be0e7c17e8b1707a626ec40980c508c6268449a88d709b6114c147816d1622040412c818282030bec40983530ad21184073c48313b103165598b3b150a2674272881712b61b1448c89bb05a635dc6808abf0cd6118460688130022288c01683d3187e1f8c26f839f1032) (ReplayFast.packedGroup 6 0x248460f800110ae2d3c5598b3b133a13941698d7718be24644eb8917157e175442e8a85102e000c409889d136630342638353144630fc5cf86e11032004408c85e10db2151c2058103146e298426884cb168610cc4e781d9179205d41ba8b9518f60f143ee87d51291000e40c8001102a004408c8b8b00062f2449e86db0bc220444d980ad00160e5c33386eb0fbe171408487f50fe230fc37183b311d6013404582db0b2a1e043ff891b06d218c431786330aca14e4298890b139602cc43380b114de10d4067890b0c5e18c423185750a4a132417f40cf819e0d4c49a8479052a13a42c886750bee12bc25040cf981a000442b8b4f15662cec4ce84e506b624644eb894100e62a1c37c8abf089a27146468815144a04042aa843312fe2e4c1e28a0d11ba1cb2059c8170aea0c92005cb8b0002215c5a78ab316762674272801114de0d6c48c89d7128201cc2a38b9f015a000c49e89b30bc21b6c5e48815023226ec4098a2308c20b4c1a985690db2102c2638ced126a2a5453c83b1187e23ac47f8abf077e0b6c22685b70292287c5d38b930866231c20b8153150e272c49d800b0ef9008636d8815002204641a9856907620082003c8130ad20d4c00340ad8002000c5e48b8b1566206442b8b4f102a2cec4ce84e5103e307c61f8a6f00e60d6c48c89d71282072440e8c0d124226ec4098a2305a6131c54a8a79157e11344fa8b930866029646384b4813703ec5eb805c809b1ef450a88ec8007206400080110006013404480ad103e2b4c0528867013502b64dd8819014a2054008811508c220744fb40a5800226ec40a80031032004408c88170fc601a61cf806597ae0292026c8150006204440189b117162acc000899d09ca013453780731376204c51183ab10f213cc1f28a9513521b7422684331726019440a88130ad20d4c0088119000f1ef4326876d0bf20e2c06788e9000d019661f8a0d1716215c5a78ab3167613941ad891913ae250440c8103146e2b4c2638399078a166c44a404d80061cec40b40038006006e40989ba800706f440c8001102a004408c83530ad2000c08981150036022412286db00b217844728a17076233b4010881d009a24343b2829500d20b2c3c380fb00ca124c58c895f05de11f440f862914a217dc0fd406586a623a4032859880d31784308863501f6241a010c7bd0041006e40a881100360e1436d86c68037204400888190006046440a801b103a013600088150bc21bcc026881f1426367200dc56906a61db43de864d070a006a010c76d06a6006e36d85e100d203bc05640078bc213d2001c547173e2e2c559800110ae2d3c40a8b3b133a139440b8a8512b61b1448c89d712821cc44dd8a23075635dc48b8abf0baa1b6c2f0800709962d0c2198c3f102a1184606881d102e15a41a98001002204641d88ced000624844ac8c1f126a1f843c0893b11d60efc47f82990d6a16b40ed849500bd001e1d58b868007205440f89350ad20d4c1d88ced119a0efa000c133000e20544098747000204cc0088819102a001c4098569023215cc40e811d023e25c408380b28003001c40a8133000201140968133102a001c409889d00022a5c00888191696219c0428afb08e2353a000c007102a04cc4098747102e001c40a87bf0266204c54b80110232206400086550fc60e7c1e986bb0005000640c8817000e20543df813310262a5c0458569072228f444e801102320e1c1e986d908c2006c40e89110ed2053401087f5000204bc3a488c0829b268446b41339b6a26ec09d40b38382047c392826902ee173a057c5750975001e6da80070022047c04380a7902a013e40e865e805f21c426d4007902a357c00380fb102605340bf802f02e202cc408402f90260d4c36d88150ad20ec40088113022a25c416a82591b0a2414224844312aa0fec6a784711745001e003814d0cce205440b8b17015e205440b80fb000e204c0a68667030a24d401782d905aa253c371402f83320044099812f04fa001c1f78001133a139407d8a23075635dc48b88171026156c5598abf16762e2c40a814d02fe013c4d98103146e298426884cb017e2d0c58b8185126a2554542895b0d8a211c3358941187e118408c87e3073e20445e48547049e1014102802f006629bc05382a306d225fc21f894711d6178c41388d702da085c17d81f2815f20641ea87f90abe203c45180af044d06660088119102a053440b87e301f604cc097800102fe013c36d825904aa25c401981aa830b2e2c59d8a85133a139440a881712b61b1407d8a23075635dc48b8847000e204c2ad8ab3157e19ac4a08c3f08c230340bf8bc9103e307c4908a6f14f2132c5a180bf13ea2e4c3e1818192fe040c151414d82fe20540c0814d0166357a0a6cb9f0a8e2e2c40a881703d6001c409855b030a07a44d98181049e05fc4888bc9029a23543fa8ced0539053640983530db620542b483b1126a25540f48d5f102e004408c86ff1276268462c8369174604bc099867e8167093c48886db0022219c089811515f63244059814c830b20540038a85133a139440b895b0d8a05fc2a38b9f17922e2c59d881f183e24840f5881308c20b4c2ad8c0d1aee245c61f8ab3108e2afc33589410e621d840a4875e8303001c39e417f902a20741ed41558e0212ca059c3c9016505265cf8944800f)) (q (ReplayFast.packedGroup 6 0x3534153853f119e2314056839912dd027e40a800101aa177c40f826d0032027c00c83910f7603ec0668812813f205c1898059029625f41db809f1376204c05888bc813f1b5c32d809f104613ac27683d31a9e33cc50a85a705f2265206ac8151abe205440880190792029607d8a97102501ee000865b0dae292c12c82c7051a160c50482bf05b20b5c1b3842304fa12ac66840198002006405287f91566206403d854717162e7c60f881f133a13942ef8bc9187e205406a80a50ff2072206ac81d181a24840818a6f146e03dc0398a9514f2028455f886f12821cc43b08ae5121226ec4098a23098e05ca058c81319da113c2b48c91102e052c02c87bd11aa04643cf84eb09da2b2407e898319e6041c5d185a1104a0814421858a814b20546af807b0032307c40f8001133a13942ef8bc9014a263451b80f71aee317c05880a5000200642ef80cb8abe139c06540b1820227ac4d980fb1026288c2638ced14c2134431e80b109ce044a058c81d181a248461f80a9016101de40b80d500ee26fc09140a5800200642ef8bc900f6307c40f899d09ca2acc32f881d181a2484537807306b602945438c3f01f60b4c54a8a79157e2a3c05885ef16260a8a052c99d09ca000440f80190cbe29bc1ad8073103a24846068ab30bbe2f2403d8c1f12b603cc0528813144a0eac54a8a79157e30fc0588877127a26cc08783e514c21b543e38a3701b20d32052c81f133a139400080190cbe29bc1ad8073103a24846068ab30bbe2f2403d8c1f098e03d451182d3152a29e455f8c3f0162029207ac01901e6000440f826d01fe2bec07a884a81e7307c40f865f103a248460680010032177c5e4899d09ca29bc0398d0106b62acc55f807b022a000400c85df00f62674272881f0cbe29bc0398d0106b62acc55f881d124230345e48c1f187e02c42658a7901e603da08ac2d314f2132c61f80b08227205c02c814b12fa15a43de800104da19341c98385142a19840068b9c80f7205440f807b00021fe440c80cf81f62824022407b903e006403d80d7102e15e4277855b0a96204a03dc815103e000440c807b103e006406b8817005a2f1a03dca09103900b63de84df0ad2033c227838500f619c428885130059006600c87f910220064080c81502510066408893d171626742728b1301ee35dc4d88811100610bc42c8c5f15662afc37d80ef10de25045a7881f02a220744908c0d146e092c40c8547173e307c0808a870032242461f80fb1026288c0ba84c710a62e4a080c81f0002054440e818f10220d9c58988190b060b1c12c819304fa1bcc3c38ba30812266c235839d19e61a6a077c81f02a22074504800081d3118440a40cf89be26944494019950e2a3c40b830f10ee205400c84cf0255023e1368105011d02c637d89e2815b2d3c31d409f837623dc32d86d70e16353c41140658ad20d4c36d83b0808726cc467839880232e2c2264001902a357c000813a80170da442840078ff22692001c109067d00060038001103200440018815022e205c00580fb00c9008658b80428017000c00388190022205408b8119102e1f8c1cf40079376000c00380eb1026002c3d080111032045c40b881506a615a436d83b10781001e59d8001169e2acc40a80111032000c08b899d09ca29bc0398d01157e17544dd8a2307560c7c5a184330482215c1ad891913ae21744b08119102e204c1a9895b150a001c40e8c0d00421b841c88a970be22d2c30e85e10622353a010c81f124230fc60f8b9f1716151c5c98ba70ce619a467a8c15186e103c3c48c1106aa281c1e281808017000c00580eb1032004440a8117102e26ec40983530ad21b6c1d883c119da23aa005c0111032000c08b8817102a046436d85e1015a002c1c8865b0d9e1b2c37889bb10260d4c2b48a3d063617c420580e90a15002e0568bc9187e307c40f800110ae2d3c5598b3b133a139440c8011000629bc1ad891913ae205408b80731a022afc2ea885d171611340588921001603cc23082d3181a0c7c107400b903e02c449080011566205400888190006045c4ce84e514de01cc6808abf171611340a48857169e2cec1ad891913ae175442e854713b602b45e48bd30cd2002c4d98c3f183e2e7c40b895b150a03dc18f84330eee2e4c6a48855086e00fc60683c50042027a058c0011566205400888190006045c4ce84e514de01cc6808abf171611340a48857169e2cec1ad891913ae175442e854713b602b45e48bd30cd2002c40885e10db626cc61f8c1f103e2e7c40b895b150a207460580210e7233d4512810d08661ddc5c98855086e00fc1558657078902b600880031032207c40a89bb08c220743828646801700440018819102a045c40b88ef12d21e9c33783c1178d000e40c80111376000c370881507221efc005881306a615a408c87070b0a20542b48001070e010e676809a8017205400189bb10262a5c5a5800b198a353a005c0011032000c4dd8813102a2a5c230881d113a2044045800b002204643df8391159a1b842b483530e0e161405688e900b22f2412280430d6e178460b88e50f0e1892056c857169e2acc59d899d09ca0b4c6bb8c5f1232275c5378a95157e175442e8a79181a131c5118c3f103e307c4908103139e28dc0b9400b9376000c40a8813152e1efc40b814d102a26ec230881d103e) (ReplayFast.packedGroup 6 0x27c40b941779a9227cc07f8d6102eb188c6ac417182e2188a0b9c0ff1b422342021c04302e6205209ac463026905ce032816d99da05b20b8ccf51b4105be2b4835302f505b600380eb193d054e50e853e82a31bac4db41458fee045209dc007152e168c6a741358a5633ec2dd860a8267215c06c4131969e27e409140ad8732100c056412d93da01245b2892b12cd04ae27b889a8253099c0eb866282032e9c024cb4f1441001e003804910221fe4080412581fa2c346b08c3309ad004e409881d057e217c3b882c4800f001c00988170b55048e42b87f6813f151c04f4013800e207c000830704da20546af8123009220540098d5e8247207432382e48027204440a82290f7a137c2c1801301f6204c0a1889319da23fc67987090b41038607080dc822b05245e940e581ca05144664113987211d2087cc110cf103fe61f86aa81fb30fc32540ef90ba277a06cc85d0e6103262998730814321744ed409f8a66276a04ac57b1171024e2bd8b94811f28045ca408b90ca204a009c3151021000e001881e801b004c00640618df621ba02ec0a110dd01260038049102e022c0038001103e012440a87bd1abe017440986390ad201843d1883b072603d440b4061800e000402488170aa620546af805d102633b42b486390f7a207c18480610bd22b2406c87db15b21a3406d860680c3012440b80070002154c40a8d5f00ba204c67680610bbe05ba045c81d0aa622aa030c5690092205c0038001103e0c240e0826d14aa022c17680db04fa03d45d1868d072611ac0d18cf311fe19343d185e680bb01740248817000e000440a8d5f103e022c4d5405d902a357c3fc84e703d6204c67680490226207a024c007000220546af881f04da017440f8007000220546af826d008618e42b484df0fde0e4c323804880bb207402bc1070e81012640f826d038211ea021c8151abe2f1a00dc3d318ad001e0038814803320744e486d50f8e0fac06440079abe006c3fc801900020f540cb84e70d4a010c2af881f01f6204c2ad848b14ba205c0a78007103a0b1c0b582bf026a0a243c180f4800f139c3fc8813000e113c047876d0ff9010e00d855f09ce006440f80011022027c40b857d0086096416386f70872015c024848b057e04d409884550626145a021c8110086207202bc5ed03260182024c48b0819010e00c801b09ce1fe400383c68037205400d80ef00ae006440f89bb102615a402e86670dd6010c1c886d70092024c07e8b4b0002206440e8259058e199c0b588170ad21bac1c886d700921efc3fa87f1012a15a437583910dae01240f681df01fe0d4c1d840ff90320efc238800d174502564c980d308a232f42828119159233cc2df891b012a14d402c812481fb0e442b486490f3e13b42758ac90b4e0d02049c9bb102615a402e80190cce03bc375804307221b5c02480570fea1fc458b86d707221bac2b48b4b0be20efc67985bf123602543e8404987a6024a021c0ef00ba30fc5e4899d1376288c1d5881300362d3c5598819183e207c2728b8b098e012440b8a87134e21a455f886f1282072440e8c0d1242040c51b8a61061e24244fa8b930eb229bc151897f127a1a844c4804281eb041c082826d040a2bec23d408b902e052c04540d9870a141a045c05904da25f464840499376204c000881f0032015c00d80ef00ba131c5c58c3f0fea1fc45e4899d09ca288c1d58d7718be15a45a78ab31032307c26f80d9162e2074606892102d6040c51b8a611a66216455f86fb10de250407a80fd14de231c48489f517261d64024801900ba199c04586e2809329bc0008819103a040c51b8259058e1bac559899d04da03fc0ca8afb020a2e8c102858b00920e4c3b1897b08060f241b38583082a106c520810e81ff0004136881d020628dc12c82c7133a1e1c08281071746081457d858b00920e4c3b1897b08060f2407f410f883a142a07fcd0b19e60ca207ec9bb0bb503d65c5899d09ca26ec51183ab1aee204c40f801901de0174263881901b220740818a3714c234cc42c8c5f15662afc37d886f12822484606895b187e2f245a78c1f150a132c48489f517261d641dd405d9376204c2b480ef00ae00641a9827d0d5e1afc67683b1066a017206ccced01b1006e00d8811127a207c0a8881d04b20004163881101de00641b388150ad21bdc02b881901f6064c5188a6906a609f42668bff0d7e1abc1f940f39592097206cc7e309be2c5c02640d589be298a058c7bf09be195202bc01900ae030a047cac9011d015e00088190bbe015a02fc8ad00be0f32056c87f12fd023e2b481cf070a193202bc815037a006440886f70002206440f809f102e023c07d826d0326204c2b48367008a0b1c1a9878704fa041c5d184cd14d22bec02b88b717fe0f244f4409f8e76006203dc4c1098a197200ccdb5103e01ec40b831301aa016404f881d04b20004163814b00ee2a1c40a85df003228241db8a6f15662d3c61f8921181a2f2460f899d09ca040c4dd8a3701ee204c51182a313d6298443484c7157e0c3c43788c5015a25bc4bf86a1119e22744fd407b903e006404f881d102a000406a85df00f626cc26f899d09ca28241db8a6f00e62acc5a78c3f0f7e0e4412c82c702d624846068bc9183e040c51b80f7152a29e40508abf10de03ec4098a23098e15a45668a610ec6)))) (q (q (q (ReplayFast.packedGroup 6 0x178437587bd0b022c9433a83510ecd01863de806080cb21dc08a4061819a0e1444940238bc220d459a83be801b20742278b250eda0d4439340079656028a001cb0f0289000608180230002000c0c680ff102a00340038463162e199c1ff881d058e2824032826f13421c3c07d88eb00c209f45188813020e04141a38811099a0f9c2b486430db61b6404e8955155a1fd436483cd0dce095c23c80af0115019640a80ff0002000c011800707fe20740068a0908c6060a030c007000209bc38088eb103a09f41638a311105008e0018001001a001c333818d011a204401189a1020e041432186e2804702344088815000e03ec40989350ad2000c00080a7001a282440b87df0db601941a9895500c2205407d881300ca001c07f893512aa003437e808d0ad2000405286db0ff2205c408814b0002000c0c688150112092435f88e7045a0b3401140a5814a0f4c2f1860509063442030c0a9102a001c07f800d0dfa1fe4046881100060182054c0a507a60f646a785e30b8616743028685092a0f3412780f8814b003433386e28047008c347408d81f62054409800d06fe001c046870d1b390236000800301f603fc40a8813001a0f2400380a714121bf4062407387960232030c001031a022412488e7020e08b200cc09f00c1000e00c8001024e0b1c07f8815001a001c231878104ca2c5c084800311d627fc46b82a9050d0066081814717920034003866701f600644d086e280c332344f683d7010100665a78a87029a26cc40a8a6f102e04ec4ce84e500e603dc54a8a2301ce28dc40984c7015223140528b8b12120d6c03082a3024204946068c1d024e001c00685c501fe1f7c37e81830d0a1fe43fa87f108b22acc0a080ad009227e400c8a0d013e30bc5e985c90fd20abc0bb8413046e23720a3c13b028d05360068667027632540a3c5df000104ee0908811001a20541bf800d000e117c6798a2882430004093816b058e2054006800704b2054407d88130ad20484380870d11d62b2423583850ec60a2c0a380e882432054093825900020b1c09d88171022052c006800700b203ec40989350dd605442e2814d102e001c00687df00020a2c0908287047d053615f81050bda094448d846b0bf6178a0a3c191174504ee006800702a20dfc51480fb04fa23ac67989331025049e00380ff103a20543de800d021205540dc8ac880332d3c02489f9141a027c00c412581fe001c40a87bd001a05540848ac90bd2244c38084eb0fbe29ac2e2878103061a1429e871b0e3212b425380fb028d03fe07f800d102a2c5c07d816d102503fe07f8031102d04066d0812481ff2f1c40e800701d60602052c00d000e03ec4098b4b014a26846a785c31381029640a80a48033323400c40e984de0afa046c5c9010333d460a817280cf151c5cf87f702922f4c33489ed033901465a788c5026500ee646819e8033279c0b8400d902a357c00c8001102a07ac4098007126a33b40bf8a0901d200640bf8911174600640bf8911011a20446d88afb029601640008a0902d60b1c0f5881319da205400389350f02093c23581c30102003401d88eb077e014440583930b8215340d681a30d0a1a0c1058d25024e0bbc0f2806704fd03a640b819a811b24f400c800103d6062c04680e9103a021a021cbc30275006640a8d5f020600040808815000e010c0b788110bbe0ffc40e816b179205345c58547133a1394537807303d6288c1d58a95102628dc263893519da156c53088ff15662afc0a9890902922f4c0cd8c0d173e26742728a6f00e6288c1d5805d1456323451b8a611026131c0a98001103a0b1c4d988110086205426f895b000e1f842b4892104b2305407f8d610c4636845e18c87174e0124201839912fe1b5400c82a3054a2a1417d81990f91066e072819a833f279c0a4817181fe2f4c0b88d6082df040400381eb1026040c661414d8086205400381eb10261efc0a6816e833b2e9c6438176830b215c4f6413b82ee05ec6ba41018202263440a410182762e2c5cf8547133a1394537835b00e607ac51183ab152a205c0ce89b3102a2a1c40880e700c228ac00085df1792001c0218813126a33b447f84c7146e0a8c054890902922f4c334819f102e0674408800102020e4c07a4101902e0c4c0bf819d1022052c02c800702021c0440a800703d6204c49a8ced11fe1e042b48181030a19342e0849f0f2e046438e8d990e8504060bf892102762e2c40b8a6f033a26cc40a8a8703d6288c4ce84e500e60eac54a881101ce204c2638a37015224240a48b9f0a8e0d6c0308a2b0002177c5e48bd30cd20a8c2b48043181a305407f8d610c4636841a9830517862acc64380ad0201067e60e8177190e2e9c02480ad15661fe40cf41a3902a001c0f58813126a33b447f85690302061432685c1093e1e5c38e8684833f0f5436d8822833b205400381eb102624d4676878106ce0f7c0cdc065077d04ee0f58813102a15a41c880070276268448f413b83d6204c40a8007126a04ea08ac9090229066640a8703070a14520cbc6e909be255c5738575101902b64d98a6f102a26740564185902a001c021893519da23fc6af87810e0206042f485c1093e269445d85e70e3a04643f38203126e3664148849c82eb35244f980ff02ea1ca2004c7d90011060640a8007126a33b43f6897482f7) (ReplayFast.packedGroup 6 0x211c3fc8ab3157e19ac00c87bf181a2f2446b870d1b9626cc6e38877062e01fc5cf854700ba006440e891101221efc40b88d70e1a040c409893509be1b4c4aa88eb15b221f43c08365115a26b4578405d969e014442b8b0f191a1fdc0a4805c80ff00643df881711ae205c3f084df0bc203dc37585c50f020e946cf862d07fa077202ecbd30086321c5d3808f078a006e4bf8dd680331fe4081801b015224f44d98a6f13762f2442b8ab3146e20cc1268a9500ba2e2c55f844d169e2cec2ea8813098e288c6ad8153161e006446a87f10fea2acc606881d006201fa00ccb8b181a207440f8c1f124200644738107003901fe5e48b8b146e20cc1268a95157e113442b8b3b169e204c2638a231ab6054c58789ed141a2f4c02e85d5013e323402180b3102615a41a989350f02131c51185e1171628dc37585c50ffe1f7c2ca86e3123626846a7862f0a72076c03f890508ee1264543844909be1492059cb9f0a8e2792054c01b014f207404dc91114e9007617a824304b5006e3fc87f10fea006c3d087990136215c59d8103146e205c4ad8a8512a62acc48c8b4f13ae32d440e8b8b181a2f242a3801d173e28ac64680b3003a151c559881712b62a145c58bc9020628dc05389b3049a20cc48b8abf089a05245e980a9049a30345e485471716215c59d8a3712a62acc48c8b4f13ae2e7c5158c8d103a24842c68c15063e29bc58789ed174e321c5e18da101fa358426b8c33021e00fc1e2897f01f63722054c0fb183a30345e48b8b10ae2cec0818a37102e256c5428953156624645a789d7173e28ac64680a7136620cc1268917157e11340a48bd319ea27cc40e88131446371c65c8877161e27b45d38c87161a360c0898d6109ae30cc336803f078a29bc05440b3903e307c490858d13ce29bc6be8d01157e11340a48bd319ea368407e8d6109ae30cc5868c87174e27b4587831f12da043200ec5e1102e137c375801d183e207c2a388571676040c51b881712b62a144a98ab312322d3c4eb881d171630345e489210b1a29bc6be8d01157e113421e8c8d13ce03ec5c58ab3146e35f46808abf089a32d45a7881712b62a1459d8bc91026288c263896d19720c7c6988b0f025a25fc50683c517a6237467a8100803b0e7c40b84630f0217142ff801d0add026e00d8799103a1e843fa87f111aa026c015881e8137040c40e80fb0117204c488802b00c601e602b881080c7205c47c84df1132161c26980c5013203fc6ce89550a4e14b43068779094612c42db882b079a109c6e04057820e0414471402b9222015a00ec91b0eae02cc485401b8206205c4ad87f91566303440e80630a8e2cec0818a37102e256c54289530ff22acc48c84df0fea1fc446a8b8b181a20745e489110036207c60e87e1003a20444d9806f049e09344198917157e19ac07d8ba31026288c0ea8055098e356c537812f0056054c6988c191a6e02fc18b897f019a13dc1cf86510031018e031881f183e248407d8857167628dc542895312322d3c4eb8cb517162f244098a23098e25b465c8d77122e34ac55f88770115018e2a38103014e26cc1268ab3146e03ec6068bc910ae2cec40b895b150a254c48c8b4f13ae2e2c05389b31066245c55f844d087a32343f084df1026288c26389351ab634ac43b8b0f13da28345e98043190e2e9c5cf8151073e22241e7809a803b040c07d8817103e137c062860d0a5a134c2c385830fc2204c49a8d9d12aa1c342db80c101fe026458885d9111a1da425884248037207448885471676040c51b881712b62a144a987f91566246446a8b8b181a2f2407d89211026288c26386a310c635dc48b8abf0cd6007440b881d01f6204c488893504fa2e8c2358955003620744888ba308d6041403c8107040a09f407d881305aa096446a813f02060bec3c7816901fe204409082b9103a24440828079174605f412c813f1022093c0ea8055025e20fc05d830d0ca600ac2b080b914ce031c0d3803500c60a7c170893e8243093c0ea8055057e04bc41f80bb05820c3405c821110520c04469401b91ae1c344758d9d1022093c0ea8055025e194c1b4801a803b307c5d1846b003a1a8c08ac8631ba1007643b80bf087a02045e98a0d022a205c60f8a230d4628dc40984c710c635dc48b8abf181a2e2c5e48b3b12b62a144a989190cd6151c06684f112aa007208ac12b136625fc6ad8dba803b205c59d8a3712b62a144a9891914461a8c40984c710c635dc48b8abf0cd62e2c5e4801d019903fe49a8955102e137c2c18d9d018a0e0c1094081991a0202039cc7900e503e61378259107103de08488ea8097085c02540e79022160c1d080d48047050c01140d5903a1db40a18b35065503365cf8a2b017e00ea062c8170b062032033cc0d103a2e2c53780668183204c40b84df0b0e2cd42c18d9d08c623ac40685b711ae13f427f880706a22412057c857171627bc111408b889a022a056c17517863074490817a80ff215c59d8b4f0d46218c4ee8877161e27b45e48cb917a634c403f8042815330bc61882af0eb60302033cc8d169e2314033890913f205244bf8bd31a621b7c04040a7902e1f843c08899129a352a04ec817166a0272051c5e1014502962f086f31426008a051cced129624ea04ec587127502363f180d481172c3c2ea80188113205c3f184df073e)) (q (ReplayFast.packedGroup 6 0x2acc55f866b09be151c0018bc9103a3034490803f103a24846068b3b146e205c4ad8a8512a6288c3518813098e218c6bd8917108e2acc55f866b0a8e2e7c5e4858d00560c7c5378b4f00a20c5c6e48b0f191a25fc09189e7078a05240498bd3174e33d46438018807f00fc51b8a230d46204c2638114807f21dc18b80cd007e2e2c4088c7b00ba2cec5a78857011501763f3881f1222093c0be820300aa2e8a01fc81f1242307c2a38bc9019a2e2c2f08d3a8033368458680fd0135005e40b84df1026000c49a87e1002e113c3b687bd0e021ed4338866f11fe017456c834b12ba130c22d852b00d60cbc2844017902e1f840818813126a2cec51b895b150a254c51186a3098e218c6bd8917108e2acc55f866b09be151c5cf8003179220746068095181a207440b8103167628dc4ad8a8512a6288c3518813098e218c6bd8917108e2acc55f866b0a8e2e7c0018bc903820bd401f8485183a006440889b300da356c00b80870206204c40e81c105ea00fc2428019102201bc40b87e109be1efc0318813102e137c081881d03820bd401f8485003220443df88010db2026440e891100ad02666de80b4810f2e2c51580bf191a05245e98cf5111e29bc698897f010d025604e8c7b13662e2c6ad8dc7145621dc64680bf02922f4c0568c87174e04ac03fc97f1b75018e40b8ac315da09e200cc8170fc2118c49a84df0db22cd400c88ff11d602643bf8062807f20746068103102624d459d8a37102e256c542895314461a8c26388631af6245c4238ab3157e19ac36c8b9f00062f2418f8a6f062e02544d98d5b1a6225fc27b8123013e05246468bd300fe3074490802b182a0f146de80a9015e00fc5e1810f1b42044c04d407f97922cec5598103146e288c3518813098e218c6bd8917157e0c7c18b8a8514de000c40b84df126a207404a89b31ab634c44ad897f09ee048c0a48bd3181a254c423866b013e323408f811d0a8e2e7c67a888f010e1efc43e80a102b23204083807f080a2d3a050c81708c6137c3df887d0da61784578827d196d026e61984d70e51021e40e8c0d0a8e2e7c59d8b8b02562e9c6438b0d1b06044c39484d70cda00fc1e28086812b047c052808681172c3c01040179566005a02ec76d00ba2b641a5853a80bb03cc1df40038006197a01dc7450745009640b814309be1ef43b6844f166a160c47083bf16be2b4450a88810b4a1f9c2e3872b05520a5a00cc8170b061d3a00bc8771376371a001cbc70032017434e881d007605640da8c8102062be40018c0d16762f2451b80fb14461b943518ab312da35ec62589190fe21fd40128c1f002e006402e8548802f20444d985451ab629bc69e8153157e0c5c3358857011613dc04a80a101022f4c6a9808f002e0f12045c6e515661a844bf832c80bb2f1c01d8019020612fc1b6810300762be40018019181a207459d8bc9146e2acc3f887f5127a20444d9806f049a20cc07d8a6f01e2288c54a8d5b157e054c335831705d2022c40e8c0d089212fc110815908b236ac2f0805d09be33ec28785f1121619ea045c85700b500ee5e380190da6087c00c85e105e62f1c01d80030032303440e87f10fea01765598103146e32d44b68d7b17362afc59d84c70da6178407d8a2319720c3c18b86a9123219ac5438857173e2f242a3803101b2323402d8cc5126a026c5a78a6f161e372411e8bd30086321c5d3808f078a0d4c6a7892712fe102c37485d080b7207c60f801712420084247403b978e040c263885700060064606881d16762f2451b80310ff21fc43fa8cb501362acc4b68b4f1af6336448c89d700762c9c05a403b903e307c49080fb144632e469e8abf0baa00845878a6f02a5000e07d800280432e7c3fb80ef0075000e00c87f911aa1fc43fa80030f421e640104003903a017440f8921183e2cec0818a37102e256c542895314461a8c40984c710c635dc48b88470ff22acc55f866b181a2f242a3805b173e000c02e881f103a016c5cf85471242307c40b8b3b020628dc4ad8a8512a6288c3518813098e218c6bb8917108e1fe45598abf0cd630345e48875197234ac43b831701b202045e981490fee13dc00d4003969e215c65c85d51a56036443b8003010101fe40b895b150a254c35188631aee245c4238abf0cd6032464689e71ab634c44bf809515ca2f4c67a8da101fa358426b8c33161a321c03f8ba680432cec0818a37102e256c542895314461a8c40984c710c635dc48b884715662afc33584df0f7e303440e8bc90a8e008405481030115008640f8c1f124200ac2c68b4f063e29bc43e8857197217545878d310fee25fc04f83c5191a024c4f38a0d17a633d46d080fd1ac2135c6198b0d190e2e9c0108b9e816b17842ff864511d21ba43b4867b15ce17c2054c8171026178426f87bf0da621f441083530ad223d42ff840b0dd22b9a02dc8171026137c3f1839f0042006440988d50fe21fd4642881100de205c40e805d103e1efc07c82d5102e1f8c08184df073e178405484930a52115c035814f0b06016c41f88110be202d405b867b036e061a054c6eb0bc224443698c170c8a2bc447482bf111a0d7c2618aef04fa2e8c0d483790cee22b430d869300b60e9c236812f19a501fe04987cb104216ca02ecb3b020628dc40b895b150a254c51186a31026131c4318d77122e) (ReplayFast.packedGroup 6 0x21c1ae826b0f7a204c0a1844f0dd6000c408803b06ce11c438485e90b7e041c3a086f5002500763de8571102615b41c9866706ba050c001808d0e1200ec07a8088801b1ef407d8813000608e4081881700a2021409e8393001a046c4738107174625e4121816102b6016c028881700061ef4042813d0726007202dc05b03fa07d2043c26d00ad00ee5018810801b021402880fb102615c42278721102200342f480090f7a04f41c98817003a000a004c8110dd6207c22f870110da1f7c2e287810012017459587f100761a1200ec105020e09b4677400d820a041c2b888130f7a205c3758a290d82207c00e800c810b205c02880fb102601a600184ed00ba207c03484ed09d633cc3d1873708e229d2034c8110236008a028c8170f7a000c01b8051102e00dc0018ba308e209b45648151103d01460aa8043903e008e1368ba2803703ec51188131566000c2f68873032a064401188d50fe21fd400d88111366021404a8069010e2bec39280419792040c51b8d5b098e1a8c4318a6f02a62d3c4ad8a851a6225fc4fc8d7b1a7a2afc462812302922f4c60685470f9e21bc5cf8051191a207426f80190f021f8402180b3030a2e2c3df887d1ae21eb42b4845111ea268436b82850a5a14bc36480410dd2065c3a684790c662612034c08509be000c07d8191032a1f8c0458afb00d1026640e82a105ee0b3a04ac08509be256c00187cf1566040c07d8813098e28dc51186a310c635ec00d89b31ab634f455f886f032206545a78bc9012a2e7c2a3808b0e4a2bec1ff8a6f150a307c0a98d31118a01444bf89f9024605245e983a902ee02cc0c28097917a2e2a04ac085000603ec409802311aa06440ca808b0e4a023438480608117000c00d88110322021e0ea8ba28037008c3fa87f1000606442f680fb10262acc081836717ae0af415d8ba308d602142c181af148200bc00d803700990216001819100590136278808a805f040c4098cc317ae160c26f8ba308d6235422781430126047c0428b2f142a0efc02685a1010e171c50a802e810f15a404340938de60d9c1e48a328117160c26f86f30fc6147c5688ae70c32246c2dc85bf06ae33ea043c7e70f160a4c19b80db1b5902161f685b48047000c0c88023005b205c53a4023810a00b407d881309be008c0168085020603ec40980030322330c40f844f0f7a0654043874101cd008e4d28022810b00b4001819101f62acc5d1808b007a000c40e816b0322065440982390206137c00d86670fc61a9c04280b103dd006e08188131986207c40e8003032206543a080370206204c51b8a230d46131c4318d7b0f9e2a146808abf10de204c661895b169e28dc51186a3098e218c53789dd10ee231400d408599861d0440f402d8006064407d8813102202145d18087005a022a043c003010d02160018ab301f620440c88ba3010e022c01e80030472137c04286670fc619943d74085806e0212045c037102d021e0c88056810b040c4d98a850f9e21bc26f895b1026131c51b8a230d46218c6bd8d5b1a7a2afc5a78dc710ee231400d89350145006e42b8c0d103a2d3c5e4881f183e248401089f9003502066068bc9191a20740a48bd3015a02cc0248b8b1206006600c881e80db11ac17540638faa1082029c7bf102e137c67e844f04fa06340a1858300a6018c22788170b061efc38084630706091c4034063903e03ec43d826b0596071c1b084bd00c60d0c1b5406388221562029c18d1412014c672405d926a03ac08483be8033307c00c405b903e01640a585c502121f7c22f87810f7e03ac08b8bd715920efc4d7846b0712286465e8ba3064e2074069816308ce0b1c14182e31b3232dc0ee860b0736367a00bc11f00d900465438817146e204c5118dc71ab61b72005c91b0016189a001c0030186004400b80fb00b500ae015881111861e042f084e708fe1b6452e855718a615fc47f8d790a42042c3db88e508f220ac52c84b90ed21dec39a85ca80b7178440989350db60f541b188f280571e042f083e306ce1a04104883518fa0f7c2fe83ac802f197c606881d0022005c0018103146e2acc01589b3049a016c0188a6f01f62f242a38b9f10ae2cec6258919169e275c4198a95157e175406c8c8d0bc2204c51184c7126a356c0a98b0f0fee05245e980ad190e2e9c4f68b8b0cb633146e1405b8056005c4088059029601bc32f881d010a20fc4888afb012d00fe38087bd11fe35e43d984ed15921ac42d287328023005c001881f06260044015881100de052c02c805b103a0964068803f07aa27f202dc02b002e204402c806f0296207c2f0831300061ef401f83d509ce016c36d855f06c627f447985af088e270a02dc5e103ee00fe4dd8010805717840018464802300fc00b881f005632d40818a370f8a317c42b8b4f183e151c5cf8b3b1792204c51184c712da32e469e884713ae118440e8c0d00b60044081881317922cec00b802b169e215c01f84c7196a25b451b8a2319721f1469e8c5f108e275c230881d181a016c06540118ea6175406c801917a605241db801080b72acc55f8a6f0baa054c02d403f81f6005c01880448057005c40f800301ae20442f084648033207460689210101005e07d88171026156c2308017183e207c59d8103146e205c4ad8a8512a6288c3518813098e218c6bd8917108e))) (q (q (ReplayFast.packedGroup 6 0x18e4408858701a9001640b84df0382000c0c682390206207c4e98559141221ec0bc826b020e05f41838039103a04141618087001a1c9402580dd102200f417880df00a6160c15a8005114a20f4159400b80060024003800b04ea0622005c0110016002428d8078802300240018007006e0036083810506b22e8a005c0fb1026000c0048639000e063440f8a0905aa21ec0bc826b103a0b2c5eb8ba30f7a002c26f81430fc600dc1cf8569044a1c24009400b8012001c40b8003103e05e453a40098006001c07d8813001224d400583ff103a28244888ced01ca0efc048400b800e205c32f80a68013000c003881f019d001e003806f1022040c03a80fb1026000c0048cc300850026003806f10220d9c1ec80fb1026000c0048781001a0062004c8170109001e07d88130036001c40f800901d6002c00e8011103e040c07d88131986204400b84630fc2137c0e08781000608e40b582c704be0bd413e8107020a015c45688cb02be171c10d88090d12243c0d280710f2a25cc1e6813511be201c400806b029e05944dc401d80c22072005c0090382040c003881f0f02006c07d88130006205c01b80310616045c40e87bd0e02002c52a8cab029601645eb810700ae036c4c18c9712f21a6440d8afd0b8e1d2c3ce86828023207c08180fb1026330c40887e109be1e040188cab103a2f5c2868687115a33ea005c8170062000c409881106ce1bcc1684009800e307440f800901f6288c4098ab3020628dc008895b09be330c1ff89b31ab60074001810301f6204c003881f0022330c1ff881d102236f423184df0f02006c0a58a7504c206fc2e7827d0b8e248c2f0800b0c0618c431986010b120b9c2b48166803b2a146e38877003a23543f88103198626cc00183ff103a0b1c4088dbd0bc2010200ec547173e1f3c0818813098e28dc51186a310c635ec69e8abf10de2d3c4628133150a2f24481885700cd004607d80450f9e2acc0818a3701f6288c3518813098e218c4f58abf10de2a1c40b8007103e3074004801b169e004400180fb1026205c003881f0f02006c38080231022052c0168261037e173c2e3801d0fe21fd42f0800b0c0618c4319802e803b207c3808813089e205c3c089350eda1b642f0803f001617ac1a586310c661bc40174011981a007440889b30296356c0088a6f118a34c453a826102ba06fc2e785c700060b1c0b58781169e2f2442b85e102ae002c31786370826007c4bf82b113f20082017cb250ac613ea011c81f102600760018781126a0d9c1ef800d1656006646a86f30be9003649a80a4800f000c136800700f2001c01d8583000609b45d186470125001e01d84df12b600242a38b9f169e040c51b80fb14461a8c40984c710c635ec55987cf1792001c4d98d5b1a7a2afc4378019103a302c1ff8c1f00b62a146e38877118a04cc6468b4f0d46218c6bd8d5b1a7a2afc4628a6f1a6225fc098814917a6003200cc0030f9e2acc08180fb1026131c51b8a230d46218c6bd80071366356c69e8abf10de204401d84df12b600241368547173e2d3c5e482c700b62a146e38877118a04cc00c8547173e1f3c08184c7146e1a8c4318d7b1ab634f455f886f169e231409984df12b62f241ff8c1f14de34c44bf813102922f4c1d4800c803329bc698897f026205240408bd311aa1fc43fa8019008224d45d1846b19e500360bb80b3012e0122003c007007603ec40e87bd1026113c001826d174611ac06a40078076040c07d88131986160c379836709be256c004801b146e288c35184c710c635ec55980030f9e2f241638259057e0b64459845d00b62a146808abf10de001c08183670b06204c00182c704b20afc16c88b308ba09b45d1827d08d633cc0128cd0800f007467e800719e61fc43fa87cd0dea09f41ca8577197612dc5208cd119f601ec568839d071e038c1c040078de633f447b800719e6003200ec547173e2e2c5158a6f00322774032400d86fa1bd2004c00300122074163801b02061e1c5eb80fb1026008c26f87e3115a003408180fb1026000c004881d058e006c3c38bd7004622b43f184df0dd6096415f801d00b60e7c02883691022207412c82c7027e05ac1368ba303aa00cc0978845017602e404c400d903e039422f800d02a2171423183bf10121a241d28d9f01d20ee4017851c80a322b453480bd00bd00763f184df0dd6000c1b383a70b0629a4687801d15a1008e0018009103a0b1c00d81030f0e041c5eb80fb1026205c011803b8006205c00e4023903e003401182bf005f041c2e28023020a1bac10280371746173c10081b10a9d008e01b8262801b207c2e2815108be199c1b38da907be2cac29e81fb159209dc474400981f6000c028800906ba09ac043802e8013014400680fb1026000c40b8cab022e204409c814f00d2008c409881100d20d9c37588a70012016a011c4e1004500be1ae881302861f8c26f86eb0cce204439f803b06ce0f741f084710bd216fc52686f5005d002640f80eb0011008e02e802280a303ec0288107020a204c0a18667011a1c241ae800300da09b41de40518f7a003440b8051029604e408c8155010b207c02dc0030039014640b87bd000601440aa802280a32044001881709d613b46798a290047207c00ec0370045003607d8813089e006c0018571001a137c1ae8721003a) (ReplayFast.packedGroup 5 0x8cc00580030466040c00284630f022f5c4918dbd198620443f084df00fa14ac3e9844510c217b4406806b0db20cbc203870706d21edc25c84c514e1002e3e984450bda285c0ea812f01060da44d6820c800f207c022800d0bc22acc0818a371446204c263800b157e2d3c59d85d510ae000c5278105020e2f5c4908259183e1a8c4318c4b0df621bc002895b00fa08cc2a38705000e2e8c542801b048a11140ea805505720aec0978a6f06a6277443b8b0f0fee027c00b80550006091440f8259000a01f4081849108c2108c16f80130ca5005e00b801d181a11ac2f086d910ae160c1b381af148233443c2804d173e258c2468073174e27b45c586d303ce078c00c8af0803b0b7c3298c190025006e40f8003008a1c145d1846b000e2a142a3800d0bc2204c36c8ab3020628dc51184c700162afc5a78b3b0baa215c5eb892104b2307c351886318961bec437800512b620444d8858306ce1bcc0d78d5b1b8e290443b8b0f0fee027c00d881317f20d9c2f081430eda28540128a3511fe1504480401b981a00446a58785009a2e7c0398ba7011e0f1403f401988e6193a00bc8130eda1504173861280270a6c4bd8027050a00a401a80e0802320441b3858309be14ac23488a7073a2b441e187dd00c500360018a4f020a040c5eb800509be08d40c982c7031e361c50d87871746094c408846b0b060d9c6858cf30e2e188459586bf0d720df401e869f11ee20b2005c6a310c635ec694400980fa024a002c00310d62f5c40b80fb102600142f081030f02000c03e88610be620441298da9142602aa003c03713ed0016001881f102e00dc02789f6800700143fc80030fe62f1a001c8170006001400384e70ff2002400180470009002640e88310f7a1c043d8866106420742001c00b01f6001c001881d000a2494409800919da23fa004c817020600144098bfb1022052c001881d089e157423f87bd09ce1fe42eb80070e02230c3c08991022e00246cc8983192e206c57e853680170014065400381f600140018103102e00c409b80070ff2204c49a83e90055000e40b8003006e041c131400381f6000c4098005102e157423f87f9000e00c42738d790f6e1ee4163828101a6204c2f0872f092e1314260884c800f03ec0034009800a000c4098bfb010e2042003c0051026002440e80068013204c002800b0006204c0028bfb103e0964163881100de1fe40a588c3062600241ea855b00ee27f2005c55b102d00260028813000f0d4c4e64005800603ec40980070012002c0088005001a070411c81290c8e2e8c1728075007a04440ff81f8801b004c00b800c802720743de8813102e)) (q (ReplayFast.packedGroup 3 0xc40c84e7002a000e002800310d5001607d8103102600140048cc31022000c003800a8013040c5eb8003000e0014409800b102206bc001800700162044379810317ae204c1b380050b06290440f8105020e0c1c26f826b001a002c408858304da2e8c3238008801b1b64006801300220cec08b82fb1ad5004e2f086d90de60d9c2c18a41103e23a46a5833912d61f343c2829301b620142608b11071a0ebc0768aef0da21732006c811166a160c1d086f306ce137c3c6879b0676136c47482c912d60dec191400b8466074c50d81a100ad001e409800519c6204c0038103000a118c3c08bd7196e041466188110006) (ReplayFast.packedGroup 0 0x1902a000c0008d5e8007))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 7, ReplayFast.get4 done.1 0] = [0x804000800a000000080002000000004000800009000000010080000000000, 0x804000800a00000008000200000000400080000a000000010080000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x804000800a000000080002000000004000800009000000010080000000000, 0x804000800a00000008000200000000400080000a000000010080000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 7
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000000080002000000004000800009000000010080000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x804000800a000000080002000000004000800009000000010080000000000 (by simp)
  refine peel_all [43, 52, 84, 87, 107, 122, 157, 175, 205, 207, 219, 234, 243] 0x804000800a000000080002000000004000800009000000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a00000008000200000000400080000a000000010080000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x804000800a00000008000200000000400080000a000000010080000000000 (by simp)
  refine peel_all [43, 52, 85, 87, 107, 122, 157, 175, 205, 207, 219, 234, 243] 0x804000800a00000008000200000000400080000a000000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
