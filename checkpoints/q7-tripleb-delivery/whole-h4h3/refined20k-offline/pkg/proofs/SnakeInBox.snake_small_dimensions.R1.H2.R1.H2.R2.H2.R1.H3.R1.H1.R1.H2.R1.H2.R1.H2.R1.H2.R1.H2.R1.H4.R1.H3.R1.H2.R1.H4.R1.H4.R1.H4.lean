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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15b6af292)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ce1a433827) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb355f2bc)) (.fork (leaf 0x14227448821) (leaf 0x11f637270)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x18c7112ae)) (leaf 0x79072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd2d9e33a)) (.fork (leaf 0x1ce33c638c3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x16fed829e)) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc3d802fe)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdfdb824c)) (.fork (leaf 0x1a233c64851) (leaf 0x144858))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 48 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 62 7 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 54 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 5 5 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 104 [103, 100, 40] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x164ec2298)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1d21e434867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbc5712e0)) (.fork (leaf 0x1622b45582d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12581a)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17def42a6)) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea1d432855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcb58f240)) (.fork (leaf 0x17a2d45689d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1422744d88d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x128820)) (.fork (leaf 0x1ee3646b857) (leaf 0x15069928c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 51 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 58 6 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩,⟨(up h 107 [108, 123, 43] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14b8e6)) (leaf 0x1d6394718c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11b806)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12363f272)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2bf)) (leaf 0x12620c09803)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd65a5348)) (.fork (leaf 0x1d636c668cb) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1776e72a2)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758730c)) (.fork (leaf 0x1722dc5a899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe24e)) (.fork (leaf 0x1b635c6a8d3) (leaf 0x14c691520))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(start h 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,⟨(up h 101 [102, 109, 117] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 56 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 105 [106, 107, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1696cb29a)) (leaf 0x1d239c72869)) (.fork (leaf 0x1da1b43284d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc05792f0)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1422741081d)) (.fork (leaf 0x19e27c4788b) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdcdb2362)) (.fork (leaf 0x3b86f0d019e3286304e) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1857032aa)) (leaf 0x7)) (.fork (leaf 0xee19c2b837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xcf597242)) (.fork (leaf 0x1ca354628c3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x14227c4e899) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe75c738c)) (.fork (leaf 0x1f637c6e8db) (leaf 0x1488e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 52 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 6 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 119, 39] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 60 7 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩,⟨(up h 109 [110, 111, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15e6b5294)) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb5563234)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2b7)) (leaf 0x640a813024043084)) (.fork (leaf 0x2022043c871) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd4da2246)) (.fork (leaf 0x1d234464889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1736df2a0)) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11f88e)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x16a2744a815) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe0dba24c)) (.fork (leaf 0x1c2344668c9) (leaf 0x14968b288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 49 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(start h 3 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 10 4 (by decide))⟩,⟨(up h 100 [104, 116, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 55 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 104 [102, 100, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x165ec4586)) (leaf 0x1e23a4738e5)) (.fork (leaf 0xda1ac3282d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11d80a)) (.fork (leaf 0x1822c456891) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x19a2744888d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdbdb035e)) (.fork (leaf 0x3b06e0d019a3286204c) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1816fb2a8)) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0xfe1dc39857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcd593242)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13783e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe65c5388)) (.fork (leaf 0x1b235c64859) (leaf 0x15369f28e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 51 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 4 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 38] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 59 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 3 (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩,⟨(up h 108 [107, 100, 44] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1626bd296)) (leaf 0x1d639c718a3)) (.fork (leaf 0xd219c32829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb956b236)) (.fork (leaf 0x1d22a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1322240c809)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd85a9248)) (.fork (leaf 0x1d636c678cb) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a6ed2a4)) (leaf 0x1ea3945a875)) (.fork (leaf 0xf21d439855) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x120890)) (.fork (leaf 0x1722d44c839) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe3dc024e)) (.fork (leaf 0x1b635c698c3) (leaf 0x14d693524))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 50 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩,⟨(up h 101 [103, 109, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 57 6 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩,⟨(up h 105 [107, 109, 97] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x16c6d129c)) (leaf 0x1d239464869)) (.fork (leaf 0xe21bc2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11e88c)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a228448889) (leaf 0x110619430))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12689c)) (.fork (leaf 0x1a233c66891) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x188f0a2ac)) (leaf 0x5a034)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd159b244)) (.fork (leaf 0x1ca33462845) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb155b2b4)) (.fork (leaf 0x1c22844e899) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1298a2)) (.fork (leaf 0x1ba36c6689d) (leaf 0x149862))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 53 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 13 1 (by decide))⟩,⟨(up h 104 [103, 102, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 61 7 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩,⟨(up h 110 [109, 102, 78] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14a8e4)) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb4561234)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x139842)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2b3)) (leaf 0x610a212422843084)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x123896)) (.fork (leaf 0x1ce35c678c7) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x150870)) (leaf 0x1da3ac6686d)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc4d82302)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2d44c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe05b924c)) (.fork (leaf 0x1e234467891) (leaf 0x148689288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 49 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(start h 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 5 7 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 104 [103, 120, 72] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1656c3584)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d21a433829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbd5732e4)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2744688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdb5af24a)) (.fork (leaf 0x3b0680cd1943104604c) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x154878)) (leaf 0x1fe3ec758db)) (.fork (leaf 0xf21dc39857) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x121812)) (.fork (leaf 0x1822fc5b89f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2844e88d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe5dc4250)) (.fork (leaf 0x1ee37c6b857) (leaf 0x14785e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 51 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 3 (by decide))⟩,⟨(low h 102 [101, 104, 98, 118, 70, 38] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 3 (by decide))⟩,⟨(up h 107 [111, 123, 43] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x161ebc296)) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21a433865) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb8569236)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x18620c21803)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x124898)) (.fork (leaf 0x1d63346588b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x152874)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc8589310)) (.fork (leaf 0x1722dc5a839) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xea1cc32863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe35bf24e)) (.fork (leaf 0x1b6354698c3) (leaf 0x14ce92522))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(up h 101 [102, 117, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 5 (by decide))⟩,⟨(up h 105 [106, 109, 97] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14e86c)) (leaf 0x1e23a472869)) (.fork (leaf 0x1da1b42682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc157b2f4)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xda19416825)) (.fork (leaf 0x1a224446889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdd5b3364)) (.fork (leaf 0x1c2344678cd) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1568fc)) (leaf 0x4e01c)) (.fork (leaf 0x1021e43b839) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x122894)) (.fork (leaf 0x1ca334648c5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x14227c4e821) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe7dc838e)) (.fork (leaf 0x1c23746d89d) (leaf 0x1576a7290))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 4 7 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 12 7 (by decide))⟩,⟨(up h 104 [103, 102, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 61 1 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩,⟨(up h 110 [109, 112, 78] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15eeb6294)) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb6565234)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12263d272)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2bb)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14622c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd5da4246)) (.fork (leaf 0x1b6334658c3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1518f2)) (leaf 0x1f63d479873)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc6d8623e)) (.fork (leaf 0x1822e45b8b5) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12789e)) (.fork (leaf 0x1c234466891) (leaf 0x14585a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 49 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(start h 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 101 [102, 97, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 6 4 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 14 1 (by decide))⟩,⟨(up h 104 [102, 112, 72] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x168eca29a)) (leaf 0x1d239c728c9)) (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbf57723a)) (.fork (leaf 0x16e2d4598a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x19a2744680d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdc5b1360)) (.fork (leaf 0x3b86f0cf1943184704e) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x15587a)) (leaf 0x5)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xce595242)) (.fork (leaf 0x1ca324628c3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba354668c5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe6dc638a)) (.fork (leaf 0x1c23646a899) (leaf 0x1546a128e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 52 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 5 (by decide))⟩,⟨(low h 103 [101, 99, 111, 119, 71, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(pinD h 60 0 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 15 5 (by decide))⟩,⟨(up h 108 [106, 112, 76] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c868)) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d21c434867) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba56d236)) (.fork (leaf 0x1d62b4558a3) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19222424809)) (.fork (leaf 0x13623445883) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd95ab248)) (.fork (leaf 0x1d633c6584b) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x153876)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xea1cc32855) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xca58d240)) (.fork (leaf 0x1822f45a89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023f44087d)) (.fork (leaf 0x1b62744d88b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe45c124e)) (.fork (leaf 0x3d06e0d81aa34862094) (leaf 0x1468dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,⟨(up h 101 [103, 117, 37] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 7 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 122, 74] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x14f86e)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc357f23c)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2744a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdf5b724c)) (.fork (leaf 0x1c2344678c9) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1578fe)) (leaf 0x6604c)) (.fork (leaf 0xfe1ec3983b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd1d9c336)) (.fork (leaf 0x1ce33c648c7) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb255d2b8)) (.fork (leaf 0x1822844e891) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe9dcc252)) (.fork (leaf 0x1ba3546689d) (leaf 0x15a6ad292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 5 4 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 104 [103, 100, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(pinD h 62 1 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 16 4 (by decide))⟩,⟨(up h 110 [106, 102, 78] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14a864)) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde19c31847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11a804)) (.fork (leaf 0x15629c51883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x18ff1862e)) (leaf 0x2102202402803004)) (.fork (leaf 0x1f61ec3983b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x123816)) (.fork (leaf 0x1ce35c638c3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1706d929e)) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc4581300)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2744c895) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdfdb836e)) (.fork (leaf 0x1c234467891) (leaf 0x1448d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 49 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 63 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 54 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 5 6 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 104 [103, 112, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1656c3298)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1d21a433849) (leaf 0x12c828))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbcd722e2)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2744688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12589a)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x17e6f52a6)) (leaf 0x1fa3ec758db)) (.fork (leaf 0xf21dc39867) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcbd9031e)) (.fork (leaf 0x17a2d44e83d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2744d88d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1288a0)) (.fork (leaf 0x1ee35c69857) (leaf 0x150e9a28c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 51 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 58 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 7 7 (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩,⟨(up h 107 [105, 123, 43] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1616bb296)) (leaf 0x1d6394718a3)) (.fork (leaf 0xe21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb7d68236)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a844)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x63e)) (leaf 0x14620c11803)) (.fork (leaf 0x18624c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818)) (.fork (leaf 0x1b63346588b) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1776e75cc)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc7d8830e)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x20238440861)) (.fork (leaf 0x1b22644b889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe2dbe37a)) (.fork (leaf 0x1ae354698c3) (leaf 0x14ce9228a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(finish h)⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 101 [102, 109, 69] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 56 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩,⟨(up h 105 [106, 107, 97] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1696cb594)) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc0d7a2f2)) (.fork (leaf 0x16e2d459833) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x14227c1081f)) (.fork (leaf 0x1a224447889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdd5b324a)) (.fork (leaf 0x1a233c668c9) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x15687c)) (leaf 0x87)) (.fork (leaf 0x1ee1dc33857) (leaf 0x103e00260))) (.fork (.fork (leaf 0xae15429843) (leaf 0x122814)) (.fork (leaf 0x1aa334648c5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x14227c4e891) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe7dc8250)) (.fork (leaf 0x3786e0db1a43284d05a) (leaf 0x156ea6290))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 52 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 7 (by decide))⟩,⟨(up h 104 [103, 102, 100] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 61 0 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,⟨(low h 109 [110, 111, 105, 101, 77, 45] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15e6b5568)) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb5d64234)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2b9)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x12622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd55a3246)) (.fork (leaf 0x1d633c668cb) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x173ee02a0)) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc658523e)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xea1942a845)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe0dba372)) (.fork (leaf 0x1e2344668c9) (leaf 0x149e8c288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 49 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(start h 4 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,⟨(up h 101 [102, 103, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 55 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 6 3 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 104 [102, 100, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14d86a)) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11d88a)) (.fork (leaf 0x1e22c456891) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdc5b124a)) (.fork (leaf 0x3b06e0d019a3286208c) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x181efc2a8)) (leaf 0x1f63ac6d87b)) (.fork (leaf 0xee1cc33857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xcdd94242)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1378be))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe6dc6250)) (.fork (leaf 0x1b235c4c859) (leaf 0x153ea028e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 12 5 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 70] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 59 7 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩,⟨(up h 108 [107, 76, 44] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1626bd578)) (leaf 0x1d639c71863)) (.fork (leaf 0x1d21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb9d6c236)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x15222414809)) (.fork (leaf 0x11e23445883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd8daa248)) (.fork (leaf 0x1d633c6588b) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17aeee2a4)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfa1d439855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xc9d8c240)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023e440879)) (.fork (leaf 0x1b62744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe3dc037e)) (.fork (leaf 0x1b635c69893) (leaf 0x14685c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 50 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,⟨(up h 101 [103, 117, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 57 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 6 (by decide))⟩,⟨(up h 105 [107, 109, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x16ced229c)) (leaf 0x1d239454869)) (.fork (leaf 0xde1ac3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc2d7e23c)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xde19c17827)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdedb624c)) (.fork (leaf 0x1a233c66851) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x15787e)) (leaf 0x5b036)) (.fork (leaf 0xfa1ec3983b) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd1d9c244)) (.fork (leaf 0x1ce324638c3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1422744c821) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe95cb252)) (.fork (leaf 0x1ba36c6685d) (leaf 0x1498e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 53 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 104 [103, 102, 40] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 62 0 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩,⟨(up h 110 [109, 102, 46] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15deb4294)) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ce19c31827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb4d62234)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1398c2)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2b5)) (leaf 0x2402803004003004)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132834))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd45a1246)) (.fork (leaf 0x1b234464889) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1508f0)) (leaf 0x1da394668ad)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11f80e)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe05b9370)) (.fork (leaf 0x1a233c48851) (leaf 0x148e8a288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(start h 2 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 100 [104, 108, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 104 [103, 72, 40] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x165ec4298)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbdd742e6)) (.fork (leaf 0x1822c4568a9) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbe15c0f817)) (.fork (leaf 0x15a2744888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdbdb024a)) (.fork (leaf 0x370680cd1943104604c) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1548f8)) (leaf 0x1f63cc758db)) (.fork (leaf 0xfe1dc39867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x121892)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe65c5250)) (.fork (leaf 0x1b235c6a899) (leaf 0x1478de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 51 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 4 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 70, 38] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 4 (by decide))⟩,⟨(up h 108 [107, 106, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x161ebc576)) (leaf 0x1d639c718c3)) (.fork (leaf 0xd219c32849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb8d6a236)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12222408809)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd7da8248)) (.fork (leaf 0x1d633c658c3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1528f4)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf21d439865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120810)) (.fork (leaf 0x1722d454839) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee1cc33863)) (.fork (leaf 0x13e2744d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe35bf37c)) (.fork (leaf 0x1b635469893) (leaf 0x14d69328a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 101 [103, 97, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩,⟨(up h 105 [106, 109, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x14e8ec)) (leaf 0x1f23a472869)) (.fork (leaf 0xe21bc3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11e80c)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x15a29416825)) (.fork (leaf 0x16228448889) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12681c)) (.fork (leaf 0x1e2344678cd) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1887092ac)) (leaf 0x5702e)) (.fork (leaf 0x1021e42c839) (leaf 0x131832))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd0d9a244)) (.fork (leaf 0x1ca354668c5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1822844e899) (leaf 0x138840))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x129822)) (.fork (leaf 0x1ba36c6a89d) (leaf 0x157ea8290))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(up h 104 [103, 102, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 61 6 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩,⟨(up h 110 [109, 106, 78] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15eeb656a)) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ce19c23827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb6d66234)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x122e3e272)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2bd)) (leaf 0x11620c05803)) (.fork (leaf 0x18622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4346)) (.fork (leaf 0x1d6334658c3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x176ee62a2)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc758723e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb215c2a853)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe25bd24e)) (.fork (leaf 0x1e234466891) (leaf 0x14c69128a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 49 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(start h 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 56 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 6 5 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 3 (by decide))⟩,⟨(up h 104 [102, 120, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x168eca592)) (leaf 0x1d239c728a9)) (.fork (leaf 0xda1942682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbfd782ee)) (.fork (leaf 0x16e2d459893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdcdb224a)) (.fork (leaf 0x3b86f0d019e3284704e) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x184f022aa)) (leaf 0x85)) (.fork (leaf 0xee1cc2b837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xced96242)) (.fork (leaf 0x1ca334628c3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da394668c5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe75c7250)) (.fork (leaf 0x1f23646a899) (leaf 0x148860))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 52 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 6 (by decide))⟩,⟨(low h 103 [104, 101, 111, 119, 71, 39] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(inc h 60 6 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 6 (by decide))⟩,⟨(up h 108 [106, 124, 76] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14c8e8)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbbd702de)) (.fork (leaf 0x1d62b45588b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a2340e80d)) (.fork (leaf 0x15623c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd9dac248)) (.fork (leaf 0x1d636c6584b) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1538f6)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ea1d439865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xcad8e240)) (.fork (leaf 0x1822f45689d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023fc4087f)) (.fork (leaf 0x1422744d895) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe45c1380)) (.fork (leaf 0x1b235c63857) (leaf 0x14fe9828c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 101 [109, 117, 37] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 14 7 (by decide))⟩,⟨(up h 107 [108, 99, 43] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x14f8ee)) (leaf 0x1da3ac728cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc357f2fc)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdf5b736c)) (.fork (leaf 0x1e2344678c9) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x18bf102ae)) (leaf 0x72064)) (.fork (leaf 0xf61cc3583b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd259d338)) (.fork (leaf 0x1ae33c638c3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1c22844e891) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xea5cd252)) (.fork (leaf 0x1ba3344e85d) (leaf 0x15aeae292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 4 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 4 (by decide))⟩,⟨(up h 104 [103, 100, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 62 6 (by decide))⟩,(filled h 49 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩,⟨(up h 110 [102, 78, 46] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xb44be4a118b0601242c24a0f8bc2178c18082fb11d9283623e839307f20a941d048b188ee02fc45880c2941723b447c88ea941311f41fc847d05560e341d04a078272054c0904a0586e60ea2501c351069e25e2500c3c5091927fe1d683b1055e27dc47683bf091927de1de89f693fb0b041a049fb867a11e24fcc311067927de1e188ec93eb110421e49f385ae0a8c15049f1871610fc21e49ef82da0eec23e49ed903a087440f49eb88fe1084278842293d30cd423c49e782de05a447549e584be277c23f49e384a212024f0c411082623a24efc45908f1277617988ec93b70bb423a49d9872e0e6c47449d7806e11da4eac217043223aa4e9c1f103de239a4e8c41f08fd273e17e82ff09192736217842b085210b447682f705f212324e5c81d0862207a4e4c231088a11f24c0c115014626024cdc1751335271e1958329091927161c688e893870fac1f488ec938312e406249bf8832105c47449bd8cd219f24ddc1db133d26e623b8991097625f24dbc3090609240e4228903108d26d626080fa9327044c4c949b38f8206ac3e149b18f361eb24d7c7ef12021fc24d3c861134d26b608a80749357079412549a989a2094a482c90510d5269e4828868934b10ac214848c93470b6417549a187220e824cfc25d04a92676098837908fd266e12e824e933311dc11f897c932f207410d881e932b21541308856920b21944828866931b263423a499381be03e24c8c0c908ed263e1da83b70919263617484e505cd262e0fb84cb03f126264828278930f093c2404985828e05144734973829e25ca4c1c8f3060e0c7418249818206130c07e497f83520694475497d818611da4bdc48109ea113a4bcc3b9076623b24bbc39d08960eb24bac2ef08e925ce0a588e692e311ec136804301d125be125896d830a060c473496b82fe05f447349699106224a499c9330e21259e499870e92cb24cc386496392661c2a4b0c9330e11247648e862e92bf2474316495d923a18aa4adc91d0c51256648e86269237246c31049579236187a4aac91b0c39254e48d861a92a3246c30c490d921a180a4a7c90d0c01253648685fe929724342fe4949921a17ea4a3c92d0be5251648c859c928724642cd49419232166249fc9190b2d24f6492857a923f247c2b5493b923e15a2490c9210ab92456490855a919f153446789150a7d24e6467853a926f11fc1ba842d084124d647882bf07ae0aea499c70511ea1c1a498c34d069e0d441a988ed079a0f3c24648d1817e11da488c5730aea242e1648478921b17dc47985f89237185430b8917813211da489c605096e181a487c6310c6602cc23b491d8c4623ec312492b8bc617842db84b10b7124be03285cc925b24b42ee85cd124624b449389190bba24bc2c6859d0b5e24b448c89250bba24bc2ef85c50b8e16dc2dc85ab0b3624ac2c549238b4212bc2d1492f8b9a160c2548584925b24b449789190b3e249c2c889230b02247c2b8891d121e244c48b891b121a242c448888f0a01242e485850e921b243428e491b9236149a48bc9170a69244e4898544921f243c2aa491d923a158a497c919124e249448f89210b6616d42d085a30b3a16342c785830afa15ac2ae892f122a244429e853f0a7214b4468852a925f15340338546925b246449389250b92172c2db85b9125216bc2ce858f125715ec2b984a50ae924a62dc85b70b4212ac2d148cf919e14a4477852a919f244429649198b2623e42ca4927924a248c2bf4925924a249c48c89151222153c2a885490a7a14fc29c852d119e14aa493c9210abd249648f856c9247248c490891d0ac1248e48f856e9243155c47b8558923f15944788566923b243c48c8552921f244c48785429227245c4898532922f246c48b85249237246c48e888f111a13fa48ec90b0a19246e486851a9233243c48a8540921f244c48785309227245c4898522922f245c48c888d111613f248cc90b0a15245e4868518922b243c488852e921f244c48785209227244c48a888b111213ea48ac90b0a11244e48685169223243c28f89111226221c44284f69227242c2824911921a144a487c90f1222222444384f89223242c283490f8a2a24362388510921711b428149098012137c00549078012137400549058012136c00549038012136400549018012134c00548ff8012131c00548fd800a127400348fb800a126c00348f9800a126400348f7800a125c00348f58002125400148f38002124c00148f18002124400148ef8002123c00148ed88e611bc24448eb88e211b424348e988de11cc24248e788da11c424148e58712001a471c387000d238618c800691bf0c0c00148dd85a6001a46dc2b9000d236615b800691af0ad400348d58566001a469c29f0005234614e8002919f0a6c00148cd800e0a6400248cb800e0a5c00248c9800e0a5400248c780060a4c00048c580060a4400048c380060a3c00048c180060a3400048bf80060a2c00048bd80120a2400548bb84ee002245cc275001122de0508004916b027c00248b3813a0012458c09b000922be0448000915b021c00048ab809a0012454c04b0009229e002801f000d2296002801d000d228e002801b000d22860028019000d227e00080170005227600080150005226e00080130005226600080110005225e000800f00052256000800d0005) (ReplayFast.packedGroup 6 0x2734366495192a226dc35c495192a22804352495192a2289c347495192a224e433f495192a225243354951921e254432b490f92b2243c3224895912e22544778031130a0082505c16f07820f1c0b48a0a92af255c4a04a1192ae17445088a1f0bd125664ab8959127a174a481c90313292a3e4818a8e951b2a345474ab1903220a2557c81b104d2ab640c8826955720044074aa990022032553c7d712752a963df87ca95471ef43e54aa18f361eba54fc7730f112a763ba878895371dd43c54a9992961d7a499c6d512652a5e36b8932952b1abc3614a938d5e1b124a7c6850d3128a65148674929b28a433949418ba225624abc957128216a24abc5a50b7d25a6436896892bf21b4438495b92b6197a490c95b0cb928a64ad8a290cc1256e4ad892112be255c4a6894f0c21256e4ad86489523256c323496990de25a2482c863120926564298994951f21444ca4a3b909e28ea481c83312052a364188902922b20bc48a49c9905a245249dc7e3127524463f08910935f1f7c4d789c90fd126be4d787f295171e7c544c791150f1dec4a3c765143728843a8494b8e42252a4a9c71f12a5255638e895494471c644ae4a2192c22884511871714361c9a511ca230e692886510874292671b9c49949678dca259a4b2c6e312c9289636f896292c32a144b08a250dba251c3764a25944a1bea542c6c9139b1ad44dbc6a114031a2c513c67b1273199c4a4c65312a3243c32049598bce2842487ca1f121e25644a886090bca2522487c90f0c69287e2e7893d8b4a16ea49fc539127d287629b893e92d325a450e893d10f1287650e888092d325a450f893d10ed287e50e887e9207240c4218a1f1075240e481884a922b24544208a1f107124564818848927724ec4e487ec927726bc3fb4911922227243f54911935e1fd24a5c94b1222286c397491194461cf24a5ca210e95254e4a9894b14361cb24a5ca230e75254e510874892ab25544a98a1b0e55254e511873892ab28843a3495d92ba255450d872892ab288c39b495d94421d12499c93312ba251c37a495d944a1c0a4b3c96712ba251c379495d944a1c024b2c96512ba251c378495d944a1bfa4b1c96312ba251c377495d944a1bf24adc95b12ba2534306895492b7243c31c4a119422256c4a9894b0c1528464878636927f24fc50889111276245449c8a2693ef0c4c23c49ff869a0d441a9834f13fe0df447682af075e27dc500496f890209ac4b74a0791ea281a4cdc48102ea09744cd84c304a927ce47789f291e723cc4db49cf885210ac4e789cc950723cc056809501152a060cf84a7033529fe24082550986093a4c5c98b08fd29f6125848094f709542404a79869611ea53bc34708f529d619d847894e70ce423c4a71869211ea537c34508f523fe47f836894db23d41b54907920e0a12535c2eb08e929a647c82d494cf23d40904a65875211f2531c3a708f92986479808a94bf24040ec4a5d91f60c6a478c8f10071296e477802094b3031423b4a5791fa050a52ac1fb08fd294e0f9847e94a307d423f4a4f818211da526c8f30609292e47f811e9493108423f4a47884611fa521c42508fd29161d0847c92470e9423e4a2b866e11e248fc24d090128e647882ba92132424143494d929a28e42f585e30bc2247c51c85eb125617842f185ed05ea17342e885bd1456168402e85a2923f01dc23a4a399472247c2e68923148a28e45218a2b0b7e169449f8a11122224ec48a8a27127214dc24f8538948b28e423a85b90b7a290c51549238b6e16f44918a2a9487168402885a293871f044e187c29483054c0ab88e6947f016402a88e6947b0fb41f7848c944f289c2a5491f923e17524cac99510b528ee4ca88589473247c2eb4911922215da508ca110b0d286623d80470236286251bc479058a28ca51ac3a308f928ce23c8351067528c63bb81650ef128be35883550d6528b623c834f061a0cfa467c8fd11d5251e37581190dd124be35f86c10d621acc35384c50d3d24a63bb83bb0ef124661a1847a940b25e450288ec924f031c23b4925847e029c113492d863a0c7c474494381ce0394473494591de0a82486c47d071610fc1d4491b88f20cfc273833a923b0f5c1ea88e89227069c0d1848a945328a4489891d1236253c309890d128a250c4968925124e24642f985e10bea1684494892f0b4616842f185e10ae615d402f82df08e924be2bd858f125e16842f080610b0524be2ce858b0b3616c42e2892f0bb1250e4a185ab128e24ac2e04945928e24ac4a285c50bb624b42fa4913921e18f2514c64d0c9628a4489863e9453253c307895712be2486487863a929f253c490891f0bb628a44a285c6924317c448f85d50b9a17bc2f184b30bc1247e51485c30b8224a4515c9410b4d28a64a089430b5925064a08a291456247c4908a27119d28ae4888578945328442c44a278a8e275c2a44a258dee23fc37c4a238e6223f43994a218e7e0e7c3a049c98fce07543f24a1f943e272423f8837089220d250fc47d106a08d441b49c9906a272441b4995932a215c4ef8854932b265423f493d90e6241c43a4a1d90f6242443e4945928616c44a28a11124e16324a1c943143a244449e4a1d9422162a488c5730aea244401e847494371c940a08722943303a423d4a1786220cda50ac093019a031a509c47701a2)) (q (ReplayFast.packedGroup 6 0x1acc355869f098a1a725b1cb6304ba29fa55ccab908f124ee49d8b2e955324ec554496592ca25524adc95b0ce12cbe597893e95cb2cbc40549af935e1f143e8495392a62b944a5876096e3254c3ae4b3192a61d6a4d7c9af166124463ea891096df11e41b1810b08e92ad61bd8ab496af231c5ab4b6987fa2da2514ca2908f52c6658c8478962307745884b0f86b62c3a5b6c35b06c602a407e499f882a1204204841b133e11fa5a2c1e916892b6e1e089e7078e2b6a5a0c81d103e27b45a04abd83ce2af2566cacd08f9279614189e5089a278a4aec9f712b929be537847a96d70ddc21f8a4496d30b1c5b44a638552298a5b4c37708ae0f725b3c7d312212d960198a5a949b0c2c52648c5918a23a25b1c1e103c6239a4f4c47913d228aa4c1c46108ba29fc0ed8480918b2314460832d13052d86029805711cd2bb65768aa896bf1d3c3ab49ef96aa27bc2454b5d8f8e2d6e59887cf135d2d6621a881e935b00d44d64a6d8bc601ec2f049ef8eee27bc3bc4ab5956a0db45364b5793c20dc45364b558ef21ddc0b58b53925211f25a8c777099a1de25a7c48b0472034c4be49c5872627124bbc38512ed2d3603b82fb08e928e616d82bd065e28e24f4c4eb13d12d2e23d869d145e1a9c35d4b1f88ea16e458f4b499046272250aca1508ed28b623c836114592d1e1ec83db11d128e61ed82cf14712d160be8125028a2c32497c6c1125e1a743534a6b88ea0d845354b4380ae296a4a2c2a312892d06110848a94d711d41fc82ab14d52ca63588b290d652cfe02288f0967b2cbc4044b3b827e2a0259cc4c903212af60578abc966f0504540499d825e267423e490192021232485c03d12152cd659188f711d52cce1c18a6c955711dc52c84a1124d29e608c8a78921f046c46848a980ea22a40384a918ec61e043c189290e9e26da471c47d06ee10fc53288d711c623b2581cb0301c211ea4eec2f113b92a9e0b9813d11592c7e58f895895b723ec4764add95ba2b6a576caed154d26be57689ae93ef27dc5484a2595ca28924aacae512a9254e572895295332b9454c4aef95de27dc487495b93ee256a50dc9f715ca2bbc50d4a2195de27dc5728a2095172bbc57289f71515251e57789f715ca251c3c9495195de27dc4a8495993ee2bbc4ac495793ee2bbc4ab494f929a253a543c9f715ca2bbc5434a8d95ba2a32481cadd12052a3e56e8a8e922b2b7448a49c995ba272249fc93f15552aa649f8aa892232bb4488493b95da1f6449d4b31927e1ff2597c93f0ffd2cb605680b111cd2cae49786870d212ca61ac835711d92c9e1a8891a94171ddc5058778961705240a688e6943b178c17a85e094231e744d98a1092332074591881e94df29bc275891896070ccc23c4a2986a20b2c53b4921871610f24a6c9f7129a248457e864e92432484514493f8ff22afc3fd49f78c0a27dc302808f0c0d27de23f89f70c0d2b7656e847695df2bbc49f8b0308ea0ab450e4aef88fa2874014893e95cb2b94577847c95db1f743ed8aed161611d2592c13f047608424ddc48104d626ea591c43b087223b256bc04f15ad2c8609b81a515012c7e2f180770bc1260e47489bf062e260a58ec47f08fa23b455d837511ca2992564c47505e60aa45648b1b89c629aa564cac908e92c664fd84e3156d2c5e011802b14b52c5611e8226931b11d41b082ab13192ade23c834f156d27ee23c834f061e27ea589c385084d2c460938b0c961f0d8c05180fc961b04ec5334b0b87fe070c23e4b09804a296a583c47d12f223b41ba8a64960b265c4114a118f4a24ae3da87c692af255c4958a1096072874013893e96031d5c3b54aff903a10ec40f4afd8cc603543324afb8f8206c43e14af98d121a4257bc13d04212bd6123847695e705540a888e695e3043c07e4aef8e26267438a4aed8fb607143ee4ad9842a2b62574c34d15d12b0623d834f1581243623e837712192bae121890895d30d4c2464ae78f721f22572c713025e1c52571c81510452b861c2844b07612b7e0db88ea95bb20f4123883e95b72a344e489051476257c4d3896895b3084c2454ad7820e260256ac35111d92b4e1a88a6895a305540a88942959f1a443534acd946a13b449148db88fa25e4476837512192b1623a847d055228d456288db09c6276a470c9d111c2290a565c0f9097e03fa46bc47d087e0ddc52288d714c92b2615482f313b52b0e23f843f08122b0a563c2291249286623d8271012e2862562c8db11ae29aa561c47f132a2aea560c31514f12afe20e81ed09012af604a8a60957711fc5218a4706ea0c3c4764ab9940625e455bc30f14e52ad6206840f11d12816502847c9567035c06d897e932b10b421788ec9217242c23a49c188ee27044be48ad824a299a4ddc9bb090122be45788ad14f924f606680d112fd287e0f581e911cd250606680d111d5277e4ef826108fd25261bf8a6c9273070c1fd847c950f2a1c3db4a278f421eda500c77d0f2528865108766936f1d4c3b34a238ea61db2512ca251445273635b86ca950b1adc36849638d1a1a8a4b0c68d0d51243e487865a92bb190c32d4951921e1952544c6430ca92a2e5438a8b0f652a1e5438a890f452a1e4a38a870f29251e50d89470efd286e5108a1b0ed12886510895112ba258438d4a2194421d524a8c95112c62a14370495192a2) (ReplayFast.packedGroup 6 0x22fc4ec4b33881a2cca531ca6308f926a624089a914f92c360f48b0c912f225c5414afb95f61f02511ca2308f923ee47d89c291bf237c4694bf1837e06ec49f4adf933a063257dc7c315f62b7a519ca3308f1284e23b8115142522a60e6803511512fbe23e8979071628c446d4a678246299a491c4e1124528ce1608a3293b3112c4ec4bdb97b6293e25e8a4e96670dbc5994ac988ea0fe4564497b89020cc422d897a97db11dc053823d1642284c5f5c477128223ac0498aaa95f3025c08d80ea96cb275c1d649a188fa10fc4d04931890209ac50f8a7e97c32f841e48930930b239c4c28b2d16c92f7e23b80a317bd2ce659c818e96571a4459586ad15f12fa645288a1008225fc0ce4ba988f20d845d44be788020e641c283ac97970b645e54be582e604f45404be38556111c1924bc187fa2f02531c3b914c52f3e3a68bce95b3275456c802d022201f403a4b5797162d5c4744be195d20f2c4984bdb82322f6a5efc93f124d2f7605389410195285e1638a1697b7245c4684bd98126032a5accb5910392c961358b24973309a45cc4bd7806a07341dd816092c31a1c348896108f12a865988aa097ab1e145cf4bd392521d3a5e8c0e700a62b2a5e7c76312522e72503c3bd140d23f647e8ad496971a445a54acd88fa0e2c5664b0d82a22c32597cb2f0bc525a60a083df033d24463e3891092db2dc43b749d393a625b25e0c2c307ce0f724e8c30b13a125864b08bc0920b24144b4491f89ae247a5e6c895168a250a4a4c41112912a863b7895f8f0a2e8a511c74d1445254e0ba891303392ad65e18a80918f1eec3e44a23944624a45da497181c611ec08d8970970b2e144104b35903a2cd440f4b0d830e2c32541c0e511362a0a461c8c3118e2ad254bca9712a524ce4998952953324cc54c4905920a257a5cfcb9f15412dde5cf87aa97472e7c3d4495b92b62e8a5d0c66f17412b36566847c96c72d8c240494987a625224f9c8bf13e52d5e4618b56949b103c5264895815222524a3c14d014a251a5e0cbc116ed2f2e2018bc6979311ec18b832d14ed2b862008ae093b30e144ec48d391a623a24dec9bd12c12f1e27983f2925724ac488495592aa2e825d2c78317492f065e086ba978b04dc5404bc3826e23aa528c5e30102178259fc1d1167d295623f8a55096a294244ac05711292cbe2f08083165d2f06517869e95df2b9440a4a2b80ba0b6c16e8a2a949b0cb45264b798eee1de45bc8aee9523256456b85b6976718fc23b865115fa2eca5a8cba516a22a425dfc76b17692ef60b88913033d2eee47d88ea9773043c08149678da6259a5bdc81d16f6207a5dbc66d17412cfe0c28b3e976b1e045d24bb3951226f25d8c16314ad2cfe0228196959b0ff45664a5d862a10bc187834f14b928fe51f8b3e929726f43494963937a258a512ca2512952ebe3ac876a975b1e045d287a492cb1b3c4b24bab937a1a4c3534b2f810a122a571caad167a2b8c59749f1881227c2566c979159928c61548a3496472074591881e949b0c5c5264ac388fe115c561496d92da239a5c9cb931436252c518874c973b26dc4a549d993b22e7250bc47908ae285a5cac6b1172a1aca5d4c31113d128ae23c88e908ee0cb41858a2b13012e9e4a18a7c940b0b344ca494986e22522522c3fd06ee2912566cacd05522812545cb931295288622b8b1895df0f044764a01820a043407e4add87a210041f94af1820a2bc24d3c48104ae098c53d4a0786a20d3c57483bf11d925b64b68a06947728ec4d34b2f965e2b724a5c94b14012a864a58aa09363252c4d84b8f971e2bba5c9cb8f172628825b9c94b17262e3c5b98a8a92a32e3c4a84957971e255a4decb931379253e5c9894e929b2e4c4a686850d352a1e4a58b93171e2dcc5434905965e24124d3cb2f134d2e964a5879697472e4c3414ba197261a025cfc94b0f312e7620382b107592b561a78ad4912b009444a4947804a296a50dcb9312962e3c50d8a01172e251a591cb7b11f22c8a542c963150a25925cdc9d711a12e660e7890894c302440468a60972f2d443b14b2f90ba09cc42f492f8d5a24ba559cab3165e244a5cac35501ea11ea5c9c677160619e2595c47b0d3e1aac5954a1d8902287453e4b8590261f1c5c24b91967a2052512c9b7139b27345124b1f8d6203c43594959971e256458f4b8f8b4201742d14b778d261a9c5bb4b8d96621dba5c5c38f072a23a250ec4d513c525664ac8957143a1732541ca1f1505279e3bb89e70ef12e264b286bb0d9d2b6e3bb8adb0ef12e1e0ba8b80970b2d6c4034b83832e133c0cc4a1194222d6a52fc07914bd2e064bf8b21033a010447548ab831a22ac0c9496596e62592512cb731449259e5b98966952f2dcc54b493396e624ca50dcb73143528865b98a20928f2dcc4a34b7f88fe09740ed8a5494b701640178a5a96fb096412d893e920f096c4834a79837a05c40dc4af98d7e24bc5178af8936b03f44da8a7896f7088c11288ea96f31ddc1e3877896ef1af43438962966b08941118b3494572dbc5154b7588ce12025b9c6db16de1b624adc95b0ca219624a5c78f02ee1e32529c12b14a5299e0998a66927f034c067848a92ab18fc4ae866d0cde2bf43278a88936b26d407e49f3918627ca597c0d901ba25fa4f9c92d13e52a4e07d84ad02012a5654a8a930d62))) (q (q (ReplayFast.packedGroup 6 0x272c4084ad795ae119c2404b1781a22c5a452c0a3022a28544524b17822a2c5a5d0c96d174122d608a88b49763119c2404b05954a2d7457688071562204c4128b0495af11a456b4b5f90562722481c12311d52e161b283670919245648a8a8e958f290456348fb964623ec5c24a8f951e240a5d0cbd5174224a45af4997932e2ec2575c1d315d5265e0d981b509152d6e4088823104a207440f8aff102608945ad4a95900a2a525ecc94117b223aa542cafd15092c165468b04920728ec482495795fa255a54ac80715292b8e5518ae715da2b8a582cb0512092d265a48a3a960b272451d4a95900a11fc54a8b05139228ec4828903132e2cf2555c80715292abe3b18a9f17a62cc24d7c7c7135d2b965728816967b2cf45574a95967a205a4a6c94d15292a364268a8c951f21345474a3b909a28ea5a7cb4f08ed234e4698aaa93d727ac56f49c19382296245cc8b9117522be457848094c7298c23e4a7f82ea29fa5f1c36117c52f6e5ed8476915b05e44564921889624824abc957176d23864708b1c96fb2df44c34b95844610e41128b94977f11f43a68bbe96a70b0448d490984ce04744844b5996b22d4c4808b4094b329644be8917023229ba4b8c47b012e25c2555caab13222bd45b24adf95be291a4fdc9bb08fd22965098b8097bb00b45ee4aa18e9a11f43b1892915412efe3ab8bbe95b726744e948a391462b6c5bc88a513f6277c59c4a9b95362e5c5bb4ab58bc60c042f048bb917603bc0798ab494c307ac5304b17805a26e24afc76312da257a579caf3162d2d463ac876b16a1276e5e98a8a970305c40e58b8097472b5453848a39142228c4f3495f92be2f4c5b84ae396ce2134571497383ca25ca457c8af112d2b0623d845f158127f656a89fd11d92b665da8b7695bf290c4ef8ade915b05244564b7f84022dfa5caca0b17292dc63ab8b7091a3082410688d091572df445549d593aa01fc56c4b7196e22e8a4e8c47f08ae0f5c48e89e113a12f8e1888be294f7120413581e514f52fae0208079039201ca512c2bd12352a76105820f153924f623b80a3127a26e25f7c47d07f210fc5f74b95972a28925adcb5b100d293e1c088d4926725fc0b881a0917f112c5f34a7f84ca096453f4b3393be11445fc4abf85022afa5a6ca8912c627343b18b9d169a286a4fac3150866109a5edc2451161247e4ef891e94e329c45ed8a7696a7207421b881e93cf279c5a94ba197aa2e5c5cf4ba392be2e8c5cbcb970ed525664ac8ba10ca22a2255fc05b022a03e254eca9d08ed29f650e8a7d08fe2afc4fa4b5b96b62ccc3e348b188ee00d408a88b0978b25045e28941035a06bc49f4b3f84d604fc59f4b8f9512258a493c1d508022e1a503ca0715a92ace559892712fa024c016897e975311e41638457175125be23e82ab07f228d25eec23d17b926de4db894a929f253c4b74a0386a2280a4abc957171d2e8e3c38ba296ef1e1c5bb4b9f8f0e2e7a54dc78516ed2dc65b8877096632cc454d495b92b61a524aec95b0d2d25364ad894c92b325644ae49f792b227da5d9c2811765285e50b84789333266423b4a3f859a28fa44ec1811139229e453847696372c6c23a49078382241a460c8c1117d25ee205897a92df2a544b7893293e70e6c4f9495792ae27da4f9c2b113e527660f289d897f711ec34e8a2f17f52f3e5e7847c919f1d8c3b58b5097b711dc08c891717b529465368a51119e283a47fc35f11fd243e23b8245012e243c08d8035149d2e9e5d3848091ab23541d64a3f858a0d441f38a68936f2bf423b4b5196a22ed25d2cbb5174a2e5c4db490983ae0904484490f88ee00d4122890e930b239c0128984913710244fa491f88a2247a44ec89d113628fa4ccc0351331229e05388a7114a228c11e8bea964b07945924b1b9636276a5d9c1cd00b605ec0dc4b4d8bc617845368b4d15b527e623c836113f12a7652788d096d72dac23e496f9656259a44cc2491731227e44f8899090207a44b748fb91f62bea483c10904f608cc4834a9b95362a745cb876e970f09ac5c34a91933a04a409589a108fd2a264ac8a8892ab255423b8469152125564aa8bb312c1280e23e834f140628c4583490f88ee025c4874b2988fe0dd42168a4294c7298c1dc82a916512d2e3638b4b12c92eee5368a511776283a542c659176d290e521847e92c311e4343896101be2a124eec47513ba268a4cdc48104d6076c4cd4add87ee2b725fdc6ab0d7d2fe6240826b02ea29fa5dfc76312522efa4ddc48102ea26ea5fbc48101be2d1a5faca1317d52a0e1028a829707019c0358b82935726ac2404bf3890209ac4d448e591ca248a524ca4908ed235646a83b0916b11dc01a8477012a292612288d0968f120413689a8938b23a44e28b46948b291423e4a439486139c5244b3992fe2ce245bc8b7116a234a58fc2a516d52ca62778a34972b2e5459448f782ea25fc0d049ab84d626aa594ca2f165211ec47b8b1f11d5234e23b8927094626425a5c0df08f21a1c5a54b33938623dc57d4b47968e2cca542c47b0d3a28bc5424b2184d605d459048f1807600fc47849938902250c48f4973845a25cc4ec492594822492596cb2d13252a0e10388d093c72d6c4d987c692930e5c4a4491f8902247c4f1492388fa248c5324b17962e239a4ecc0a7162929e60e58a78917f) (ReplayFast.packedGroup 6 0x11ec5078b6b08fe119c4dd4a0f941e119c5368bd7098626ea507c47708fa11fc5078409087e2fb4487892108ea29b45eb84c307f20e2c53180df08f611e450186c70b6e27dc343895b17f6259c3ce8aa11056119c49487630e9a2edc54c8a9f171a2f54581811511b6130c1908955177e24ac3e6826b1149236e52e88db119a0b042e6891b131a2c3c4aa890c941f11dc5eb826b102211d423e8a6d09860fe4487838b08fe298c06f847b087e11e450188030d8e16dc4fb868712b62fec4b3879d154226cc5f6882b08ce1ec449487630e9a2edc54c8a9f171a2f540728b03141e1734569891915c622943e64a0f97ae09ac40887b108fa243c49487630d8e1d342db89f714da1a1c5db8a99153e11e406f895b17f6259c5c68bd513661e74550880308fe130c5f6882b08ce233457f8ae3114a1f32569c11505820b2c569891b03562c3c5f28b60919b045423a847d14da2f5c26183f9121e0e2c53180df08f610fc23c8a030d8e16dc4fb868712b62fec4b3879d1542119c49487630e9a2edc54c8a9f171a2f5458188db119a0b04507891b12ae2c3c5a5890d80b62efc3e6892a96d711f423182c707f20e2c22b843f16d624345018a75157229cc15283b706ba0c2c48e8b6908ca28f25c7c4770ca22e3a5f6ca6d17ae037c0ba847508ce11ec2618b0304d626ec53d847f13be2c645f788f908ee04545f648a588ee130c08a8aeb01462c5c02d88a517022bc44c08237019a04244dc8913005e2f944a14bd788ce1202487c469121e2f5c233899a97af11e423d847517ae0b1c23e83fd14da2c0c23f845706ee10fc5ba8ab7113226841c88a0d13a205d45b481ab11c628dc1a888dd05c629cc49a83f3061607545ab826b12d1226623a8a6d08f22f5c23d8b750986226423e83911472235a5ebcbd714da130c233848097af11a45eb4b6388fe076c12e80e501ce2d8c4a14ac788fe076c12e805716c22d8e4b58b63024e2b1a5ebcbd708ce26ea5ebca6d17ae037c23c847711762b4423f88031796173457e80a308fa0e4423a83f9006a04545818bdb162e26e406988fd08ee00d408a80a311762c5c5ed824508f229b45eb80e501be11fc23e843f15a20e4423a83f9160601745b08ac502762f1c0e888f691fb260408480bb0c7e23f456887cd0d8e11e45368bd701be16dc4fb868712b62fec4b3874d0f3a11dc3288a8516962dc43ab847b145e1a745448963139a288c3d28bdd16ce22ec57d8909176e2a6459889b1133a119c23e843f072211d41fc882b08be20445c883e307ca2c1450d83f291fb091401a813f03a2298c47bc47b04d623dc024804114e223f45ec4bc787c60f945e34bcb88fa10fc1c8847507f22f2c231846508f211f423a847b05a211dc1fc803514da2c0c12283e3174629c41ba8be114c92b465eb8a6d15a22ecc0df805b039a11dc08a898114b62c3445488bb17ae05ec53680df08f6296c12e898308f20b442338ad1176611dc4848b10915322a412e8477121226b2586cbd714da11dc02d898108ea11f41c8843f1619296e23b805b17ae2604536847508fa0e4423f843f161b11dc0518ad1006a045458689b914b6250a588cad102f611dc05181db048a2c444d3894317e200cc4e048bb96762f5a44cc4770146045444c81d1006a05d407280e715a2016c5d988bb15e206fc5a788bd04b209940d38bbd17d204d409c894115e6264447588b711662622495cae7163e1e743d2892b12761ec43da89b314222d244cd880296932d2454a4ac783fe29525ebc467090126764ce8a6d01ca039c2618bd703be2b1c23b4bd7933a2f5c0f2847514da039c07284c3148202ac23e847f08ee08fc21f8adb173211e406f847b14720e64492846713c208ac53f88b108ea29b407380e515b611e406f847b147211fc581847d05b22b241688b2508be27145948bc8964b11ec168847f164a2ccc48b8b1915760b041a882f114520f8453448b19162284c08a8035133202f449f8b4317d6274c48188e6974711ec23c8a6d160611f423a82d915920b445d14bc995aa2f225ebcb3b13392b6e4778adb14192676233848095cf1ec44d98ae6971f2bf45c74b0d848a11f4586813b133a2f5a577cbdd16ce204451389e315de26cc4dd880316092f5e5eb892295f3011c1388af8941311f4223836f141129b653684670901275656485cc935b11dc4d68035022a028c12289b913aa2fd405a80b914a525ee240845112f52b4e16082f115a529b62348a6c93fb0dd44fe4a6d88ce29b255dc47f08fa2aec476837511c92e6608b8b9894db11dc14181151596015c5e888e1943e2fca4e8c47d08fe10fc1fc8b6b06ee0a944e848d787a2235a5e0c68716552c5e0518b1697172d8408a8aca92571ec44d9892a91af11f41fe847f08ae0ddc21f88d717162f044704b3b82ea09ac23b8035022a24f459d4b47943e2d1a50dc47d072211d41fc879d0e9a16dc5138a1b027e25fc2f18a6d165e0b84475821f146a2a440b38a5693c7289c4f14bdd9366231a58fc9b315492e2e23e83fd0822104c4748b8b163d22864508bdc963b122c4a9c1c912a522ee0e388ba92df11f41c8844312dd296e05b8a5a976f256c4a648bb837606e25a4c80715ca2b7c5828a8d102224144e58b4896a32d443d24a5992be2b8a5adc82313962d6a4edc76313b6286a56fcb3d1562)) (q (ReplayFast.packedGroup 6 0x8f45c58a61157a025405a80cb1142275c4934aeb84d611dc58b811501462bac5658a9317ca2d845308897012a2e1c05a806b13212f9623b8115027a2f94559893d046e2e0c5dc4af995f22e544dd847e923f247c4f44b3f967e2f3444a88e0972b2be45ca847708d2251c23d897117ee037c5a381e900ae2cb250bc475142e243c4518b79121628b24a3c479145e251c3e684690d8e16dc4fb84770ca22a144ae811515f22e54408890f08ea241c0518bd10d0e2cac4a78967130a1d8c5f98aaf1606037c0728b4b0d3a25cc5d0896d105624c450f8057005e2c3c4c08a0113722c2459380bb0c7e2e3c4a4879d019a241c08a826b02ea266c575880315361ddc5aa89e702b2056c4554a1f97e62e544a188f508ee045457c846917a2287c23c8475128e16dc40887cd145e243c483898501ca25cc415893114721b1c4fb8651150a25743438b2b12ce253c5578b4b1742037c34e8b030ec6028c58b839904d626cc4cd8aeb166629fc4018b1915ba1e744af8b1f15da2a9c02e80f708c6233c31f836108820c4449689f9164e0d541a68b7908ca2d6423b80cf1496018c4dc4b5996b22ab45468905147627244118b9116ce231c3d28bb50ed61d5c3a783f912f20aac5f18a6b075623644fe48cf8b6e27dc23b8651150a25745958967129e2abc5d0895f163e2bb43b18afd1022243c5c789cd0eb2233c3d28bdd15de2d9c5c88ab1151a241451d89c9104627b45918aff165e1d3c4ea89da954f266c401890f154e2e5453f847715f204541358aeb11ea20ac5e889850ec61b1c2db89f70ca22a144ae86871656259c4b6894f155e2e840518907145e11d4587898114022c9c4f78a9b171e18fc22080bb125a26e44eb894513c223a421e8af511e525264a4845715b92bd657a891715ed2a6e3b18811139a1d644678a9b163e2bb43d28bdd15de2d9c5ce8b910e9e2ac40ae815f151a241451d89c9104627b459a8b411226072452f4add87322b741638a2a92631d8c36389f708ee1944542895d022a1a1c5958967169625b44a78aaf1742037c34e8bd101462c5c3d8826b02ea26cc4cd8aeb100624c402b802f130228044dc80bb178a18fc0208b8f12a627345718759119e2a6a498c99b100626cc0ba826b0f62250c4988be50352062c5bd8a5897e72e5423b811515f211a45e88acb00ae287c5f94985968a26124a3caf908ee016c5ca890f014611dc4a38b1702f6045413581cb14f222bc0a488e713262e9c4a1804511e222745e18189142a080c0d04a598f3a29625dccbb91225254e13589ed12a62d025dcc1051771249e1358927170e25fc0e88b3707592be61418b9497bf09b423b80a3022a2c5c5ef8af9008e08dc54088b901da2c72540c477097609ac4938b8712fe07245408b3704062df44694bdf88ee025c08a80a3142a2c5c5c38af9039222e45ef4bc3978624ca4a2c2dd1289227e44f8b8a96e72dcc4d989ae972b119c24049978252265a57fc81d103e2bfc5ca495792ae11da4c2c477014622d45b0898497431d8c5d04ab3956611da545c47b0d3a28bc545490f88d2119c487847914da2f5c06f847b16d60d3c5078b0308ea28e44fd8385062a117c2258ac117ce282408c89d701be11ec18a84770146039407384c3160626e45418b63158e23bc4da89bf017227d4563898b016a26d24fdca6d17ae119c26189fb15521f34233895b12de200a4adc81116d62bfc3a6890f0ec61b1c23c8a6d17ae037c2db89f70d0e256c5fd8967171a11dc3288a8516962efc3ab8a9b08fa11d4581847b14421e743d28bdd12522edc54c8a9f17aa2c7c5b3893b155a2c644ef84c31722208c54789c9105607945fc4aa99552119c4cd496f94da2f5c26189ba95532dac5078a6d17ae037c23d847f131e11f448789290ec61b1c3a685b713ee29b45eb8687176e2a6454f847901be256c5fd8967171a2f5423b8651150a2d2c5df87571536283c23a847f163e200c581847b16d628843ce87a517ba2aa458c8aff08ce28bc34e84c310222ab44b78a6d17ae037c23a847f160611ec5b58b1913be05ec23384c314f525be4158a8d120a28ec4e48823172228e44b7863f171e27345e78a27136624424c7c31508be2826217844b08122c4a4b7c45308aa11f44b78a09125a11945f18327131d2dae5b58a6d17ae130c23389ba96d711fc5078a6d17ae037c23d8479160611f423a838b087e2dac22b8a45159a28cc1728a3e96d72dac415846708fa243c49487630d8e1d342db89f714da2f5c3438bb715322a7c23c80df12b62fec4b38b8d17aa283c23a847f0f3a2a8458f838b100611ec517869d09862c0c1fc8b5314c611dc5b783611386260431f895500b62e3c5df87cd139a1e945768bcf17ba289c4f18b6716912c9e1608b2696d711f448789290ec61b1c3a685b713ee29b45eb8687176e2a6454f847901be256c5fd8967171a2f54507847508fe1e745508b1f10062dac4aa8bbf0f4a2f74554863f08ce10fc1c5847b145e1a7407284c316060fe42008bef16a6298c50188f9059a11dc5c78b6f138627345e78a27122226040ba805b16c21f340f789e3100e2b9456f8b5b122a229c11e8b1711d623ec533881108be25dc4eb8a7096d729b45eb80df08f611e4581847506c22d4e23e843f07160fe45f78a0316a5283e23a8a6d160611e45eb84c301be) (q (ReplayFast.packedGroup 5 0x25245da8aed0f3a2f745438b7316ce2cf259dcb3b08ce120259dcb3b0b6e19445428af91512119c1cc844b02ea26542e68b5f145e1b1c23a868714f22e245a58957159e178c34e826f08d6118c23289e5133e287453e847f09d20c444e74a7994f22be42338409133611fa4e7c9cf148d29e6233899b121e11dc0518a790f9a2bf44838af9151211ac3d889b30b6e194454289f712ba1b1c3438b2b129e259c3b1896d173e119c1cc817508ea0d844ca85cd16be28bc23f8803139611041888ba915da1e744af8ae716422f7c5758b2716ce1a745818a17167a2d743da8bad16a22c044e6874f12c624dc5dd895095132a24233848095132cec233899b121e11dc0518a790f9a18fc2db865115122bf41cc8467120e25645af8a2f0d8e2f7c34e8bab17121a1c40187b1136616dc4fb863f12b225744a6847715fa1944544894b0d8e259c54b876312da2e7c5768af908fe272c4ca85cd16be28bc4878475171e27345d78ba515ce2d9c59e8b5d0f6a2d444ed879d17262d342f185e1156a1d3c17d8ac297bf05d406f8bdf04fa2baa5cfc763173e2f545e98b00974b1d8c5d78ba4932b265459d846713362be44bd8467090205d45af847513e610141cc844b08ca0b6423f84090882118c44d88c913fe11ac23f831108822be4204847506c20c8c1908b1b14ba289452188c506da2c9c476497b88ce266c5af8af908fe25ec233846b121e2cfc2db89f70c7e25644ae894d16be2be423f897b02ea119c2358bc10d8e259c54b844b09e61014232846313fe1d8c4e5880313661ec4517890f08ea09ac3438477022a028c53c88af0f9a227c58180df16962b4c34e896d127a2e3c58789cd12362ebc48582c7174a2e7c451879d15ce2bb45d68b670f6a232a53cc1150502016c53c8abf17a203945854a25865e289249ec06d00d201bc49e8a9d0331232e5ae8b3c919311fc188847506c20b6457c88c911960a9c17989dd12ea0fd449c890b13d610a421589a5170a2ba44e388fe967b2cf45558a8c932b119c2404b1b95f2118c23a8465139e0e642258361163625d41f882c1057a2654527892c96bf2d7c23d80df143211da5afc46709012a365468b5f147611ac4824b518ec62d425d2cad917a62e924edcbb517a6276a593c47905822c9c581891e916b11dc05688b4950b27dc542847696bf208c5af4a8d90562a325eacbd515452e7e5cf8aa2954b2f54552494b929624ba5d2cba516ed276e5d287a6976b2ed43d34b939726276a593cb2708f1255e4ab865112a226dc4de8476952f2a5c557494f92ce253c55749bd95fa26f258bcb1708ed2be62338af8952702ac5498b21022a) (ReplayFast.packedGroup 4 0x46a8ad708ed235646a890f04fe2ec2487cbb1121e079446a490f91aa243c58a814f0296250c4ec88d508ce26a40ca89aa962b235423b80ab121e08b458a49d993b2119c24049d991aa11dc234827f121e27640a5814f12862be42258175073e2a4a4ecc47711aa243c116827f13b1235623c846911aa2cec5d8847f03b60974487812d08ee045457c80a3045e225452a8b7f117e07f45cd48d591aa119c4cd48d590062ec446a889588ee00d448788950146241c08a8af9179a2d1445a898517b62c5c54e8a4913722e2c5b0896b11e223ac10080cf01a609f44cb48d595f2112c1cc8b3b070a100446a88bf13ae2d7c4c784770146119c08a8bb108ea2a0c4688ae111ea0f64461828315aa23b40ba89a9058222bc5d38b0312362d845b64ae195f211dc0518b3b117e275c08a88d11506112c1cc8385080223545708b5f08ce102423a8a3908be11ac231846513522fdc5038b0313ee237c5898a0514ed27de3b186c70b6e27dc3288a8512ba1a1c595896715f22cec5d88477022a028c45f89d7150623445af846708d626a45a5896d17ee1a74487898f13720334505847514a22a742258399070a100446a89c3129e2bf44e58a39145e29344f8889b11d21d3c31f88ef11822c044a185cd15b222b45458aa50f9a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008000800800000004000000000000000008000a000000810200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008000800800000004000000000000000008000a000000810200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008000800800000004000000000000000008000a000000810200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 59, 85, 87, 103, 174, 207, 219, 235, 251] 0x80008000800800000004000000000000000008000a000000810200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
