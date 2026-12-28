import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xd1d9c336)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x13ae6e280)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1328b4)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x154878)) (leaf 0xee15c1b817)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xed5d3254)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1488e0)) (leaf 0x1e638c69873))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11fe38270)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xdfdb824c)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x145e84506)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x13583a)) (leaf 0x1ae31c61847)) (.fork (leaf 0xd219c32829) (leaf 0xf61cc35863)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xfbdf03de)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1686c929a)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x12f65727a)) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0xc357f23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 9 5 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 17 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 31 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 13 5 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 42 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 21 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 52 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 36 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xd95ab248)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x140e7a284)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10d613424)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x2b3)) (leaf 0xba15426845)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xf4de2258)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x15e6b5568)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13b846)) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xe65c5250)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x14ce9228a)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x117e2826c)) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b435865) (leaf 0x17a2ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1025fd260)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1736df2a0)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13f84e)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 11 6 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 26 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(start h 1 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 19 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 15 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 29 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 23 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 55 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xd5da4246)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13d673282)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10ae0e264)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1568fc)) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xf0dda256)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x15a6ad292)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13a844)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xe2dbe37a)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xae15429813) (leaf 0x148e8a512)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x114e22442)) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xff5f725e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x14f86e)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x13365f27c)) (leaf 0x1181d9)) (.fork (leaf 0xf21dc39837) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 10 6 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 25 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 18 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 14 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 28 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 22 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 37 4 (by decide))⟩,(bitC h 43 1 5 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xdc5b1360)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xc214427849) (leaf 0x142e7e4fa)) (leaf 0x1de39c63867))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x110619268)) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb215c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xf8dea25a)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1626bd578)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x13c8c8)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xe95cb252)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x150e9a28c)) (leaf 0x2023c4778d1))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x11be3026e)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x131832)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x152874)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x137e684ce)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 20 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 16 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 45 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 30 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x123896)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13be70280)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x109e0c264)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1558fa)) (leaf 0xea1941a825)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xeedd63aa)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x157ea8290)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x121e3c272)) (leaf 0x1a233c48851)) (.fork (leaf 0xde19c2782f) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x12781e)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1448d8)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x113e2043e)) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x12f82e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x14e8ec)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13165b27a)) (leaf 0x1b235464859)) (.fork (leaf 0xea1942a835) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 25 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 17 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 28 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xdb5af24a)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x141e7c4f6)) (leaf 0x1ea39471865))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x10e615428)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x2bb)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12d8aa)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1616bb574)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x12964b276)) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xe7dc8250)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1468dc)) (leaf 0x1de3ac678af))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1378be)) (leaf 0x1da374688cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x1ba36c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1035ff260)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x176ee62a2)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x136e664ca)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 12 3 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 41 5 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 26 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(start h 5 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 50 5 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 15 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 23 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x124898)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13ee76282)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x10c611266)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1578fe)) (leaf 0xea1cc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x12c828)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x15d6b3294)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x125643484)) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec39863) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xe45c124e)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xb615429813) (leaf 0x149e8c516)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1368bc)) (leaf 0x1d63346588b)) (.fork (leaf 0xf61ac2582b) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1005f93f0)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1706d929e)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x13466127c)) (leaf 0x1be36c6985b)) (.fork (leaf 0xee1cc33857) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 26 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [25, 26, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 49 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 14 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 22 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 54 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x12689c)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x144e82502)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11161b268)) (leaf 0x1aa33462845)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xfadee25c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1656c3298)) (leaf 0x2023fc7b8df))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x12d653278)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xeb5cf252)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x15369f28e)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11de34270)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x105e04406)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x153876)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1408d0)) (leaf 0x1ba3546685d)) (.fork (leaf 0x12622c41803) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 42 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 27 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 21 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 51 6 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 35 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 16 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 31 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xd2d9e33a)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13b66f280)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x10960b264)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1816fb2a8)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xee5d5254)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x156ea6290)) (leaf 0x1e634c59873))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1398c2)) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xe05b9370)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe214426811) (leaf 0x146685508)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11361f26a)) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b435863) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xfcdf225c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1696cb29a)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x13065927a)) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d42a835) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 9 7 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 25 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 17 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 47 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 13 6 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 42 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x12581a)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14167b4f4)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x10de14426)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x2b7)) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xf5de4258)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x15eeb656a)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x128649276)) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xe6dc638a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x14d693524)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x118e2a26c)) (leaf 0x1d636c6584b)) (.fork (leaf 0xfa1b435865) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x102dfe260)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x151872)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x13666527e)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 41 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 26 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(start h 3 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 19 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 15 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 29 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 38 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xd65a5348)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x13de744e6)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x133836)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x188f0a2ac)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xf1ddc256)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x15b6af292)) (leaf 0x1fa3d4798d5))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x124e42274)) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61dc39833) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xe3dc024e)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xb615429843) (leaf 0x14968b514)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x115623444)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xffdf825e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x16f6d729e)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x133e6027c)) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1dc39857) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 10 7 (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 18 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 14 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 28 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 22 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 37 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xdd5b324a)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0xc214427811) (leaf 0x144681286)) (leaf 0x1de3b47586b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x110e1a268)) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf61cc2d853)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x12e82c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x14c8e8)) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12c651278)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0xc05792f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xea5cd252)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1478de)) (leaf 0x1ee3d4798b3))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x138840)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1da1b43284d) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x105603262)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17a6ed2a4)) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1386694d0)) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 12 7 (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 42 3 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 16 5 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 24 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xd4da2246)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x141852)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10a60d264)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1857032aa)) (leaf 0xde19c17827)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x12b8a6)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1498e2)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x122e3e272)) (leaf 0x1a233448851)) (.fork (leaf 0x1021c437831) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xe25bd24e)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xae15429843) (leaf 0x148689510)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x114621440)) (leaf 0x1d633c668cb)) (.fork (leaf 0xf61bc3584b) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xfedf625e)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x16c6d129c)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x13e8cc)) (leaf 0x1b23544c859)) (.fork (leaf 0x1ea1d432835) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 10 4 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 25 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 28 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 22 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0xdbdb035e)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14267d4f8)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1348b8)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x2bf)) (leaf 0xa213c2684b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xf7de825a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x161ebc576)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x12a64d276)) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x129822)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14fe9828c)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11ae2e26e)) (leaf 0x1da3746688d)) (.fork (leaf 0xda1ac2682d) (leaf 0x1be36c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x103e00260)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1776e72a2)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1376674cc)) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 12 4 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 41 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(start h 7 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 20 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 34 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 30 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 23 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xd85a9248)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x142854)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10ce12422)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x18c7112ae)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xf3de0258)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x15deb4566)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x126645274)) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1288a0)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe615429813) (leaf 0x14be9028a)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11762726c)) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0x17e2ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1308b0)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1508f0)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x134e6227c)) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc2b837) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 11 4 (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 26 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 19 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xdf5b724c)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xc214426849) (leaf 0x145683504)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x111e1c268)) (leaf 0x19e31c61847)) (.fork (leaf 0xf21a433865) (leaf 0xea1cc32863)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xfb5ef3dc)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x165ec4586)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x13d84a)) (leaf 0x1be3646b857)) (.fork (leaf 0xea1cc32835) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x12a8a4)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1546a128e)) (leaf 0x1ee3cc59873))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11ee36270)) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x106e06262)) (leaf 0x17a2ec5989b)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x17def42a6)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a66d280)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 13 4 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 42 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 21 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 51 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 31 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 24 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xd259d338)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x108e0a264)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1548f8)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xeddd4254)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1566a5290)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x139842)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xe05b924c)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xc214426811) (leaf 0x146685286)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1358ba)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a433865) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xfc5f13e0)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x168eca29a)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x12fe5827a)) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21d432835) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 9 6 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 25 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 47 4 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 13 6 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 42 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 36 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xd9dac248)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x14167b284)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10de14266)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x2b5)) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xf55e3258)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x15eeb6294)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x13b8c6)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xe65c5388)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x14d69328a)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11862926c)) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b43584d) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1025fd3f8)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xd619431823) (leaf 0x173ee02a0)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x13f8ce)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc33857) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 11 7 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 26 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(start h 2 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 19 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(prev h 15 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 29 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 23 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 55 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xd5da4346)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13de74282)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10ae0e41a)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1887092ac)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xf15db256)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x15aeae292)) (leaf 0x1f23d4798d5))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13a8c4)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61dc39853) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xe35bf24e)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x14968b288)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x11562326a)) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1be36c4f89b)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xff5f73ec)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x14f8ee)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x13365f4bc)) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc2b837) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 10 6 (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 25 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 18 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 14 5 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 28 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 22 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 37 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xdcdb2362)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1438d6)) (leaf 0x1ee39c638a7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x110619430)) (leaf 0x19a31461845)) (.fork (leaf 0x398370680ce18823026) (leaf 0xee1cc2b853)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xf95eb25a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x14c868)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x12be50278)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbfd782ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xe9dcc252)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14785e)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x11c63126e)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1318b2)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1528f4)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x13866927e)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 12 6 (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 20 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 16 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 30 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xd45a1246)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13be704de)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x109e0c416)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x184f022aa)) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x12b826)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x149862)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12263d272)) (leaf 0x1a233464851)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb4d62234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x12789e)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x148689288)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11462126a)) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61b43582b) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xfe5f525e)) (leaf 0x3603c0600b11582a048030)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x16bed029c)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x13e84c)) (leaf 0x1f23646a859)) (.fork (leaf 0x1ea1d432855) (leaf 0x11f80e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 10 3 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 25 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 28 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 22 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0xdbdb024a)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14267d284)) (leaf 0x1ca38c62865))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x134838)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x2bd)) (leaf 0xee19c2b847)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf75e725a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x161ebc296)) (leaf 0x1fe3dc798b7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x129e4c276)) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xe7dc838e)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14f69728c)) (leaf 0x1de3ac5786f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11a62d26e)) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b43584d) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1035ff3fc)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x176ee65ca)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x13766727e)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 12 4 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(start h 6 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 20 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 15 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [117, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 30 3 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 23 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 38 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xd7da8248)) (leaf 0x13e23c4580f)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13f677282)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x10ce12266)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x18bf102ae)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x12c8a8)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x15deb4294)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x125e44274)) (leaf 0x1b635469853)) (.fork (leaf 0xf61cc29833) (leaf 0xb8d6a236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x128820)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe615429843) (leaf 0x14585a)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x116e2626c)) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x130830)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xce19431823) (leaf 0x150870)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1346614c0)) (leaf 0x1b634c6589b)) (.fork (leaf 0xee1cc33837) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 11 3 (by decide))⟩,(up h 71 [69, 79, 7] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(inc h 26 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 29 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xdedb624c)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x145683286)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x11161b434)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21a433865) (leaf 0xd219c32863)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xfb5ef25c)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x165ec4298)) (leaf 0x2023fc7b8bf))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x12de54278)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc32855) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12a824)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x153ea028e)) (leaf 0x1ee3cc698b3))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11e635270)) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21bc3384f) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x106605262)) (leaf 0x17e2f45d8b3)) (.fork (.fork (leaf 0xea19431845) (leaf 0x1538f6)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x139e6c280)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 13 3 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 42 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 21 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 51 7 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 35 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 46 6 (by decide))⟩,(up h 121 [123, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 31 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 24 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x123816)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13b66f4dc)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x10960b414)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x181efc2a8)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xee5d53a8)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1576a7290)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12163b272)) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xe0dba24c)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x144858)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x113e2026a)) (leaf 0x1b232463889)) (.fork (leaf 0xf61b43582b) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xfcdf23e2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x14e86c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x130e5a27a)) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d432835) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 25 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 17 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 32 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 21 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x12589a)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x141e7c284)) (leaf 0x1da39471865))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x10e615266)) (leaf 0x2023045e8b1)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x2b9)) (leaf 0xbe15c27847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12d82a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x14b8e6)) (leaf 0x1f23dc798b7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x128e4a276)) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xe75c738c)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x14685c)) (leaf 0x1fe3bc758af))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x13783e)) (leaf 0x1da374668cb)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x102dfe3fa)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1518f2)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x136e6627e)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0xcbd9031e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 41 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 26 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(start h 4 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 15 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x124818)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13e675282)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1338b6)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x15787e)) (leaf 0x720dc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xf25dd256)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14a8e4)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x125643274)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xe3dc037e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x149e8c288)) (leaf 0x1da3ac5686d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13683c)) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1ee39c5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xffdf83ee)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x16fed829e)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x133e604be)) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1dc39837) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 18 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 14 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 22 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xdd5b3364)) (leaf 0x117195)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x144e82286)) (leaf 0x1de3ac6586b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x110e1a432)) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1b235c2c857)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x12e8ac)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x164ec2298)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x12ce52278)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d439865) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xeadce252)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x152e9e28e)) (leaf 0x1ea3cc718b3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1388c0)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b42682d) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x105e04262)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17aeee2a4)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x140850)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 9 1 5 (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 51 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 35 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 16 6 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 46 4 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 24 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xd55a3246)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1418d2)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10a60d418)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x15687c)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xf05d9256)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x159eac292)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12363f272)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61d439853) (leaf 0xb5d64234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xe2dbe24e)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x148e8a288)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x114e2226a)) (leaf 0x19e3346588b)) (.fork (leaf 0xf61bc3582b) (leaf 0x1de33c5788f)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xfedf63ea)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x16ced229c)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x132e5e27c)) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf21dc39857) (leaf 0xc658523e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 10 5 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 25 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 18 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 48 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 14 4 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 28 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 37 3 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xdc5b124a)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x142e7e284)) (leaf 0x1ee3a4738a7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x10fe18268)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x63e)) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xf85e925a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1626bd296)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x13c848)) (leaf 0x1ea3746a895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1298a2)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x15069928c)) (leaf 0x1de33c5786f))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11b62f26e)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43284d) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x103e003fe)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1776e75cc)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x137e6827e)) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 12 5 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 27 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(finish h)⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 20 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 30 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 23 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd8daa248)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1428d4)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10d613266)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x18ff1862e)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xf45e1258)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x15e6b5294)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x126e46274)) (leaf 0x1e635469893)) (.fork (leaf 0x1e61ec39833) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xe5dc4250)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x14c69128a)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11762744c)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de3ac578ab)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x101dfc260)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x172ede2a0)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x134e624c2)) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1dc2b837) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 11 5 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 26 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 19 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 15 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 23 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 55 5 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xdf5b736c)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xe214426849) (leaf 0x145e84286)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x111e1c436)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xfbdf025c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14d86a)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x13d8ca)) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ea1d439865) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xecdd2254)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x148860)) (leaf 0x1e638c698b3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11f637270)) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x107607262)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x17e6f52a6)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x13a66d4d8)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 42 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 27 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 17 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 31 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 24 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x334e16b8cd299cf2b6c6068adc99cb291c1498a4899c7093c1d54c2198421b22670ca1b145d302e53f8c0b1501337e334864499b72bf466d4cdd89e61b3265cccb9160d336e65c8b049987330c36a4cd98c0a0b4c3694cd78d521a943714cd58aaa15ba669c3bb076133461d88719074d333e354851f0d7933361dd83aa99971b4c1c2821e99930f0409783ac998f0f041d64cc58dae0f6c6524cc384de1c941384cc1896a12dc3714cbf95660d0c55a4cbd95e20f2c5794cbb825e0eca65ccb01181e2c0a65bc5670ad2160a65ac4e709ca2fca659c5550bc932c627184e117e532be2408644995b18042f24cab894e1d642544ca986361c9418e4ca58dae04bc6524ca78d9e121c2834ca5877a0eba651c3330e560cd2650c51b0a05327e36684dd0d5e13b264ec5a717e5326e32984810cd2153431f4c998da63254394821c992f155431f4c9584421b4a649c4dd0dad32461d586d6991f078c0ee8bf0991b0c5c18f8b89067e2fd2641c1ef1905322e23684a699130a441468bf4990311ec6404c8785ae0eca642c5f30bda1b8a641c1e717e13206236861f08c931fe2588755095531f61d38c7b84ce09945f84c7984b209545f84c7784ba096c5f84c75844e08b45fa4c73963e2cba60acc15131d31c660a898c98df30544c54c6d982a2622635cc15130d2f0e5e188a498d32f0c4514c6797862282632cbc3113d318e5e1889c9833306444b4c619832225262fcc191125317660c889098b730644474c1d983a21e262ccc1d10ed315e60e887498ab30744394c53983a21c2628cc231041313e611881e989b308c40e4c4b9846206a624cc2f0ffd30a661487ee988f30a43f64c2b98561f8260fcc2b0fbd30ce3e88c33183e1f0a622cc330f7d310e362847498831b0421a4c3f8bc61db42f34c3d89621d3c2574c3b889a142261cc26317e130de369837d178b071c10c4c1b97f610c42cc842e982b260c5ff8984982f18843118bf2984b1b441038b5f041d308621e80790d9930764368bfd10dd3066445888d184f11cc07186cc985b21ec383887c97872264602889a986b30d44248858986b30d45e18c23104630c440a8c2d100a30a43fa8c27183230746108c25182e30545968b2b0f09305660a8792982f305c3d04c25984a1eaa610cc210f71307660e87c8983330643ec4c27984e1f9a5e1cc23186230bc6148c2b106a20dc41388211022204c40488010fde1f845e18c1f18361f043e187bd0f622f143d74bc38fa22f0c3e64c359072211a619cc330f5a2fe43d74c3398361ec25e1c4570d91308e40b8c03103130c66178c2d100530be6178c311846307c60d87d30faa1f343e087c30f7a1ec45e187ae986330ac3f14c2f98521fc2616cc2d1856309c3f24c2d98521fca615c7db18021f72614c7e917f61faa613cc1918461f5a60ccc1d18321f1a60ecc21183a1eda610cc2518421ea2612cc25184e2cac5948782984f30543c84c25982e1e7a611cc19183e1f1260ccc1d18321ed260ecc21183a1e9a610cc2118462ca45938780984730543c74c21982e1e7260fcc1918361eca60ccc1d18321e9260ecc1d183e2c9c592877e983f30543c64c1d982e1e6a60dcc190f46306c60e8b2316421dea60ecc150f11306e60b87969833306460d8b2516461df260dcc150f1530663cc8c178d861e5260ac6bf0f0d304e00487490015304600487470015303e00487450015303600487430015302e004873900153026004871f0015301e00286f3000d301600286f1000d300e00286ef000d300600286ed000d2ffe00086eb00052ff600086e900052fee00086e700052fe600086e500052fde36286c10dbd2fd636186bf0db92fce36086c50db52fc635f86c30db12fbe35d800a97db1ae40054beb8d6a002a5f4c67100152f9e2a3800697cb15140034be38a5a000a5f0c52b00052f7e294800297bb149c0054bdb88f2001a5ecc46300052f5e221800697ab11040034bd3887e001a5e8c42d00052f3e2158002979b10a40034bcb884e001a5e4c425000d2f1e2118006978b10340014bc38816000a5e0c007081200125dfc007080e00125dec007080a00125ddc003080600025dcc003080200025dbc00307fe00025dac00307fa00025d9c00307f600025d8c00307f200025d7c38d00112eb60ec80049757075c0024ba983aa00125d3c1d300092e960e880049747073c0024ba1839a00125cfc1cb00092e760cf8000973706740004b99833600025cbc19900012e560cb8008972706540044b91832600225c7c0f500092e360798004971703c40024b8981de00125c3c0ed00092e160758004970703a40024b8181ce00125bfc0e500092df605b800096f702d40004b79816600025bbc0b100012dd6045800496e702240024b71810e00125b7c08500092db6041800496d702040024b6980fe00125b3c07d00092d9603d800496c701740024b6180b600125afc05900092d7602b800496b701540024b5980a600125abc05100092d56027800496a701340024b51805a00025a7c02b00012d3601480009697009c0004b49804a00025a3c02300012d160028021000d2d0e002801f000d2d06002801d000d2cfe002801b000d2cf60028019000d2cee0028017000d2ce6000801500052cde000801300052cd6000801100052cce000800f00052cc6000800d0005) (ReplayFast.packedGroup 6 0x39c628286ce9cdf14043674e6d8b6a1b52735cbff034139a62db86d49ccf15dc3684e658aea1b42731c5830da539865fe80b89cbf09a436a4e5d84da1b5272dc26f0da9396613986d49caf09c436a4e5597f60182729c0970d8d394604c86c69c9f026c3634e4d813e1b1a725c2070da139265fc802e9c8f08143684e45980e076a721cc0501ed390608b86ca9c7f04443654e3d9802017a71dc10d0d9538e608986ca9c6f04543654e3597fa1192719c15b0d9938c60ae86cc9c5f05643664e2d82be1b32715c21b0da538a610786d09c4f08343684e2584121b42711c56f0da138862b986d09c3f088c3694e1d84321b4a70dc68d0dad386660986bc9c2f1a1c36b4e158a0e1b3a709c68f0dad384634586d69c1f1a2436b4e0d87521b5a705c45d0d9138265fd842e9c0f11643644e0588b61b22701c5030d9d380627f86ce9b3b304c1fb4c298086010436884150d95315e62b8c2910ca20e43648849109e20f46ce8825089e209a614c849185137fe36785010eba14126fec10f0d9537ee0f981f917e137e636b86af09ba35926fbc3e101c2355a6fac5e10ed2179a6f9c8db097223726f8c2e317e137be5fc854f083a103a6f6cb6117e937ae3318de98c821dac31d4d999b321f3a614cc2910a532f665e8af69bcf32f457a4d8d9b1a1fea6becd7d10153796368803d16c608226f1c16702ca1b445fa81ad1a86083a6d7c1e903da077c6d7863a9bc315c43684ddf95a20e2c5694ddd82961c240a74ddb8a6e16ea6ebc0cb1bad37661008c7503fe032c18a8dd7971e05326eac9f7045e27e26e9c92b09ea24b26e8ca470b8a29226e7c5ff0d912f7e2f18bdf1a5d37363688207174608226e5c56503ea178a6e4c4c502522fdc6038bf49b8f25a46cf89669b8b24e449d892b125a247c38e89169b8727dc2c289f89b83171c3714dbf89da1b326dec20b0da136ee28d84fe9b73113427f4db7838e0cda6dac6d11b67083c37b820a9b63037c28b86cc9b5f19a43694dad83620f2418b4dab835a0cfc18d4da98d8e028437b809c9b4f1a2c2c986d49b4b1b340b1815e9b470e1407e835e9b4310442b74d9f8a3a1b3a668ccd10dad30ce23884a69847087c3694c318932126c5f94c2f85be0d9c18b4d578712355a61acbf9081d313e24a848d17e52df65be8b9d17e131462cc859517e5307632686111ac13066147828b0dc12f0e4fb823b13f130b62f2876f0bc1366e6cd8c2d1786306462c8889183a31446278c35185e30c4611886910d620e4619882510b61fdc04986c698671ffc4098c33104e217440484550d9130ce410880f103e20cc421884910a9313e627882f10722102628c83918a2210c42b8c3510d530b66c588b29b37231c4628d9b116a30b445b4d9b98b222146308c691857362c4584c5998b230ac61488571b3631444224c2b90ce30a442488529853366c41c88409b3b31344154d9b989a313c4184c4d989a366c6ce8c29185636646194d9d9b1a1ff26cdcd7d1019366636487cd08421f2a604c975181225da6cbc9af180e26c26cac9bd0aca26fa6c9c6c914e6336453a4d91958e34545644cbd997a2bcc1df8af0997b32f436b4c49961e30445884d8f962e304c58c4c51989e20cc6288d7d18622042627cc4f1b1e36346244d8f9afa203a6c6c7f70d8e01c43fc4d8b914e1b3c24e88a89b13268c0e489a09b0f059c0a58d8580d21b1a6c1cc9d17e6156c2f04d8185aa32326bfc92b02fe24b26bec8071842202264fc6cd08e2145c64f4d7b85c206a41904d79838207cc0d04d7797fe07940d381a09aeb091c2c286d0979b12ac5ed8bcd17ed35ce36a8d730ee216e26b9c5b10da92f6e2538bdb095535c6124824117e935be290846b094d35b6366815f02ae01d45fa816f02da1b82694c6cd1a5235ae03a8bf49ad3291c5248ce50b961b52621c4a70956309c5ed8c429acf04a40864d658dae1a1c3b8868c9873097c61c4d6382c21b326b0c63d0ebe190a6afc3ad0dad3576364844d1ab7146c22c4d598dae1ab430b86869aaf071c1964d558c1a183c5f94d5389121b3a6a1c6d102c605940b48bf5047a350c3704d51825604b45f84d4d8da2083c612831f062e2eac6a64d4f8d2e18243474d4d97122fd26a5c513030a1b2a6a4c6ff0299351e0b280c7029d35161e281690295350e3688363047e083a6a0c12d00c134fe1b482e1062d34f619f834117e934ee369822319b21b2269cc58b0b1a2fda69bc6d50a6e17c42cb86971a5d2f4e364845b17a6116269acb81171e0cca699cc75041134c6025821e9a5f16cc36a4d2d87760b7c1d94d2b82ca057a694c15702ba2e04693c16717e9349632986570362081a691c5130d8e0b0c690c06f0131347e0c485009a3b17242e68bf69a370b7431d4d198b92171c2e68bf709821b8a68bc1490df6053268ac3750caa1b42689c1c70da534460df833f1a1f0cdc3868330999b093c6664cbb87ba32ea686c5a908a21782685cb7f17e932762d48c9c9a1300c43634d0789b61364682c55117e5340e2d385510bc532f65788af3197a1a7436a4ced86fa33b2680c4af0e9a12b267fc6cf0a3213742824cfd8aa6188431e4cfb8a6633e61e4826a99ef186c30c8bf299eb08743694cf391c223da678c92b02d624b2677c6010bd533b60e3822499d714c42dc4ce98b761b52652c2df1949)) (q (ReplayFast.packedGroup 6 0x3cfe700875b1ce13cf609a81331de53cee365836d019a3cec0818dfc9e771b2c1b680cd034e3cd46fe4f398d9a059406a8e2c9e6f123c2458bf29e6b04045f84cfb99f61b525e6ce751cc62f945e64f33890a120c5f94f31882230d2797c2db05b22fc2796c0331a413cae31282f30dad3ca606080dd1cc13bf6131808f1df93c9e24886690c75389e71287231c4d3c96366816700ea38ca791c6d508621a8c790c6d50a6e3b9266eccdd0eae39f26b1c1870dc138b63668e2d0e02358a78fc3c10796383a78ec4870c9e191277bc1e901223bda6f8c2e11be1348636381831a413c3636a8f0d1e0601ac6614dad819a0dcc0d88dad0e760c5278dc033012203ec7244f19838a39aa669ccd30dad332666486d69e2f14643664f158dae0f747418f13827204dc5f84f11835239aa787cd9f1c013c3608e811f19113c2e0c68e709e130bc41778bf09e0f1b2c1b980cd1e0b38ec3888dfc9e07047408f8bf49e0301bc73d4eff8da206c41b98e4a9dfb01dc0328d409df71b2c0c180c11bf93be636b86970c16383a77bc035020e392277ac2c70bf21b52779c1fb03fa2fc2778c06f0da93bbe309861517e53bb62b185e09dd73bac2fa82c50da93bae2fb86d09dd317d42f886d10d8e0db401f8e249dcf06cc29c86d09dcb1b542f88d2e9dc71b3c23e850d1c293b86367848f08a6380276fc3e101be0cb265ec06b1ce5362e54c8aa89b1b2a3c5358d8c9d4b292c52e4ea7944628f2756ca23146d31b64fe8a1298d727444f34d9793a227b2604cc091b2d319e49889469d5724c44a64d89920a246a6e3c9051241314e62988f698c7318c4694eaf9176234a758cc6311993ace45d88cc9d6b365475a8a4c9b2b36547598a389b2b36547588a249b2b36547578a149b2b36546e389fe9b2b36546c489e89b2b36547558c6718d626626cacd9513a53aae7558c6d1d5a257a755cea91d562522754cea31d5224ca751cea31d4e2472751cea31d4a241a751cc531d4623e2629cc5b18a6238a62dcc6318b6233a631cc631b1622f26e4c4bf02463722624c6cf091e146c22484fe9b23149421b4d7d8d6e1332630cc61109e35f46c8886298c731846318c4910a1339e6738cbc9d6f339c75b4edd955e2af276dcab115753b665578aba9daf2a545524ed5952a2a8a769ca63183d3b465218a589d9f291452b4ecd9486295a765ca1b14613b264f98a089d8f27d45044ec593ea282a761cc5513b930564a98c149d83255460a4ebf925224f275ec92712793166494893e98af23fc4884d9b9b3623ba626cd9b11d931866308c4d10593186414883e98e72c246394c6996122c3275dcebb11ad30ae75d88d49b373aec6cd88d898cb319445f4ebb9d7630ac6348c6118ae31644434ebb98ca230a75ccc65118131ce5858c7299732bfc65c4cbd95de32f275bcaed1979379e5758de69b272ba46f34ce7958a339a6cccac31b3131165608c44983f29c460f4c4794de311a605ca6d1816364c53c4c0b98162a1275aca351d672884758ca111d5f27ec6e3c9e51b1336544e74c55933e315262ec99d18b9317e4cd8c5e9b2f265c6334d9598d636546cb89951b1226926cbcd97136536566ca89c0982b259460a4c7192c631c2637c96118dd30264ae8c6c98d73ab46358c0912b6371c4b54c09981225e2756c9451d5724bc754c9191d4f240c752c8f51d47237c629c8cb18b7362c45c4c6390c235f26c5cd911b16318c62d887f10be314a6c5cd8b115536464268c49905220ea625c7bd1895363e3dd8c4a98e731cc6c78c491629363e6c78b1c98e731cc6c88c49162536466c78b1a99cf339c56c8d91159d339e6738ae29b33366456b8d91159936666738ae0988b311456a8d91159531166738ade983f307c6c98a7c983f302c5444c47988e364c53d4c4798162a1a6c6cd8d1b2629da6c6cc0b1505315662a8d8d1b1226b26c6cd97137531566ca89c898bb317462a8d89135531566cb89b898bb36544e34c5f98be31746c489a898bb365c4db4c5f9b2a2712633cc6718be36244d34c5f9b2e26d2633cd951385305660a8c671b8e25ca633cc09130131c66388c671b8e25c2633cc0912fd31be6378c671b8e25ba633cc0912f931b66368c671b8e25b2633cc0912f531966328c6718ae220c62f4c659b1622ba6becd7d18ca317462a88809afb362c4564c4b989635f46c68c47183e31146cc4ea194d2299c7508a67058a29a2750c5f50da9336666c86c89a87059c6a14e9f82121b440858b8b1a6534662e58d189b4f0ef41e683c91b4d31f636b83dd18f93a765fe810501b602e26e0ca47149235a46e04e9b97fe156c29d852e9d332fec219842e9d2f2fec03280609d2b1b3c28d8db89b6f0f646db4d7997fe35e2749cdb90d9d35260b280c71a92351a666cccd0dad359e365803d1acd344e331866b0cd2344c19b4d4197f635026a7cd4f0dad34ae36680d51a55304e60986bc996f32dc3694ccf9826333a640cbfd19013a46141872b0509306e22884d318353a3e2f187530bd12eae5d18bab06353a36602834101ae047406480f69d171b2c088870302253a2636b83af0e6a0eaa743c5030d9d300e601808c9d0b0ebc36b4e83874e1b5a740c3b10dad39fe27886cc9cfb13bc3664e7b84d61b5273ccbff0a5d39de60686729ceb16043694c1198220fd2739c09d0d8d) (q (ReplayFast.packedGroup 6 0xd9c74d853d065a0cc41a7834d1cc20c146a650718da607846d98d4d20e21b4c0f083051cc204041a786cb20be345c0e48b8f20dd41c618e80bf20e141ae062906aa0e34134699506f98ea34ea699c6d103c234ca836c6cf089a1b22835c5311dce30bc3685069817a059468b4ceb8daa17c46755067818a051a82ccb89066136ce5d28ba91b65411629f8e78a0a7414c822839107320e7c82c50658a1a031482a50618a7e4182831c0c116f3060c0a350618a820cb2818c2c32061416e2f08eed20b54166367905920c204045bc86cb20be051c28990510d91418682c9061018a398282fc6cf09aa14346ff4da58cc63ec2830c6cf20c23694286905ea0c32ddc36781471a96417c36581830d8d369636784d51b4a143c6ff505f8d9e121c6d88e02a0bb158c82dc56119693ec62aa8fb0a0b31b3c22686c8a0af194c3224da596f62ddc8078e3716fe322282ac189028d414e82286cf07ce0fb41c88397073e0da4365905320aa36945c88f3f089a1b2282ac36118312e4628d86c89b4b135426e86cd1b4a058c5c8814aa0933fbc79f505396ee414c1b486cb0d9e143426a9048a0a705240a38b9506c23062828c6cf209f11f4650504d80762fd2771cee30d9d412e36780d11dc61b32824cdff0d9e11343645047889a1b22822c06f0d8d410e28b8ee0a07f1ac481f5041889a1b22771c5171dc540fe80b86cca07b034c0808e60a077114c64e5039889e1b2281bc6af1c2d40d67288b6d1c9d40ce46d88dd024604a45fa50318da206c41b38e4a9c7f37f45c28e3e970f051c5c3814aa05f1b440d58e28a05b309c2388330a057107c7025029975a2fd27a6c51b1e99409e2ae8d8ca04b2dcc5b68144a047212463050218892121472fc4191e61407e36a901f1cbd3fce36a806f1fe60f2480fc7311cf53636300844d0bc13b4e7758cd9053a17a2650c44d1941339e6028bf69bbf377c6734ea19d423b4a7bbcf771d423632622cddf1889302e7508c0a9d733de475c4c099eea302262fcf7518bd31767ba8c5c9d873dd47614c2b9ef230aa632cf7918c9318e6c78f7918c53aee7bc8eba9d473de46c78ea29b2b363c7ba8f791b293ac66c78f791d613aa66c78f791d52251a629cf791b1e314a62dcf791b1e316a630cf791b1e318262bcc4d18ad3ade6ef8eb69b33377c6cc4ed79eee3b5a76acf771da9311e7508c46983f3a845328c1ea03b3ddc548501b9eee2a4a80ccee7036a1b5280bc0df1cc1405622385a90bc1404e5f88c39038a09f2808c6cf1892146c2488bf3088a3802807cdfd16ba38da6ddcdbb0d9d403636382bd16b5402e1a58d150c7d402636a8bf3200614c4697500799e224e2802ccd90c0217fc36981c704f93df629d8f7c9cd339b43b38e68a00716742cf8bf2a0032e945fa4fff8d9600fc0c18f069ffb1b1c15e80351ca13fee36880351c4d3fe66cf85211c613fde495817d12593fd60f281eb17e13fce36a806f0792397a7f8c6d709ba1ac470b4fef89ba1b327f6c6d50576330a717c6cd07c203847174cff8d9e13743678cff0a321d6c27f4feb8a3612c27f4cd8f1ef2316c6f98cf29fcf060c7284fe5845208ac3704fe380de01c46974fe18aae3f7e2f885e29fbb1b1c72786fb1c993f6e0348167029d3e961e48fa49fb31b3c7018e15089232d27ebcdd513d6272c4ea4d9b99b2180470e4fd18c9a190a7eac06f0d8d31367bc8c4d1faa23247e98fd11b353f566158d9a9fa73e6c45a4f7795163cac5464f7990f6033c43e4ddf9bbe1b4c3348ad29b1f363c3634f759eea3de436a4ea18d8e3a847bb86d09fa3319475d4e09888e10e47044fcf86fa0d7a7e6c44b082e3cc27e5cdf3116d3f260e38fc786fa0cb27e2c6cb00660da47e1c0cd1bf9334e36b83d919a53efe5f98c4f1f7d3f0666c85ff050d3efe225841718693ef602586c90c021b4a7ddc1c7059a0a1a7dcc44708962fca724c0331c913ede7058bc71c0d3ed668480451c913ece1bf835e9f2319347c84c138d56304a7d8c653195d3ebe0d48faa9f5b1b4c334841f1ce93eae0e18e6a9f532e345fa4c3d896611a461e4f739ee6399a7d3c23317e93e960378f889f47035c1a08ca2989724ac27b892c98c320e46304d8f9b1e30a46254fa193aa27aa7cfc8db098e23725adce7316b639427cec6d500d60a446614f9b91b6048446e4f99948e0a645244f978d962fd478180391e953e561f081c704fa1cdc1444f9386621ca419a4f918ca634547c086ca9f1f01a40b98ddc9f1b24044844f8b80663d2a7c4c0cd028d3e1e1de83b29f0b18847be4f83925613e44964d1d948e34745244f81819a0c72609c66518253dfe329863c97ab33a45ea8d2e9efb14c473c4f7b83ee07c45f84f79932206d44c94f7794ce3bd45344f7593223b9c4c94f61867a3d827b9c74b1cc93dc620f86c89edf217442d8f6d815202bc5fa4f6b838a343a7b4ca3f14a53d9e0258f1a9ecb192c32886e29ec710ec3644e198cce38627b0c33b0dc13d7e484891e9bc337843b38e209ebb0f047064f5b86d2368a7acc6cb180204a42654f579d060f743664f55811e02445f84f538da20db401f8e4a9ea338cc3858e309e9f2fcc79b8c349e9b143423e85089e971b2c71f87051c813d2636a81af051a39627a3cc211c0d3d162738f331e6232d27a1c6d707ba33427a0c4931c01) (ReplayFast.packedGroup 6 0x2fb636883671a65412e8258d5386ce1b425c8cb5f16c2394a791c2c10dc137966e68de517e932a680d8a9ea0e31b2c08090709de317c477890489893340c2f18557196936c60378d369a9b0dfc19650538d8e0e741c883f320a635346d88c489ce3114c2288bf29dcb01bc5f18ee4a0933bac2f88e5a98931a043678c4908a6114460b4c498da2312477585f10daa01bc72d4c498aaa178a6d8c0c51b6235343418c490d9136c66a686cf1b62124c3418e950d9136c66a68399073e305c34186cf08a239843678db1209239c4365818520e135363678d4d089a1b226a1c4b918fd35366a686c6993f0a0c39382809a9b03146a68c9f1a8632a45fe8f23193a414c367839107320e5c1cf839d17222ff41f98c9d0d9e0f9c1f6839107320e5c1cf839d20920d646a9905f1a2e2fb465a9073050e071c36990010d912fb63488f3f1cde2fb428b851520f241543668ee700de2f8c7f18e6d17d6378a5c8c6cb020239845c884d50d2240fc1438b9f1bfe06141b48e37201e342a5c8c6cb0202418c0c1806f17c641c436a86d11dce3b92800c55b1b1935366a18ca917fa0fcc7918c9d20a61b3c1f383ed07220e641cb839f073a03146a6905f1a2e40045c890490da22dec1a38359184a3bac37b8c3f1b7a31d436950018d9e2e846a685f11a0632d48008f3e9a9b2e845fe8c9d0d9e1b2c6a681010bc630fc73085650da62dfc6818cb517e61a4481f82831bfe30840c28e991836051a5bfc6cb0da200fc1b68dbd1c722dfc63a4ba18daa396437e8e5c9a8732a45fe83f31e4632741f383ed07220e641cb839f19b237d42f085e70aca3bac64f8f530d962e440628f530d961b3c82f8d17184a2dec8244c259cc20d1c1a78e29184a350c5fa86cd17423a6c1964b918d9e0e441cc8397073e2e445bb869120d2143405e8e6f1aa6398264fc6cf17fa3c8c64e8ca907220e641cb839f193e2e44348903d20d1327e1f986cf17fa3c8c64e8df50da2179c77585e10aca327c8328367035a139c5fa8d8320e941961f98bfd1e46327465486911bea1b442f38eeb0bc215941c8839f06ce06b40d88bf50daa00ec6998e250da609141218b611b06031483283f30d9e179c79f8eeb0bc215941f383ed181e1b3c79f8b951ca63a6427581630d99303e3708c0f17de1b3c28b85151bc61b32832d05f1a2d327e36886cb020200fc1b68dcd17ea37940618e38a07b02f481e905f0d9541a683480bd0d9a345c3578b81171e0cd41a78e609723135426e8b90a0eb00ec83a4ca9a0a60e441cc839f073a19e46548c9f0d361a5c0628d1720ca1b3c23e8dbb0d914196365810106d2060c730831d201e2e048324ca9873e0e441ce839920a619e464f8697018a0c5c1a3836920921b2a832cba717e9378e0b181691dd617c464286d1181a0d9c3708de30486412a64fc6d5193e1bf472e90650d3206bc82f8ca8993f1b540378e5aa0cb1b3c83186cb20ca37fa654c6cb02020da40618ca91cc22e0c5fa900f030a37fa791c6cf07320e7c79184d5193e3bec3654f239e46414c1f9839107320e7c1ce86850d8e1b3c836906b00de41443688fe10aae3c8472d506b8d9e137436690690daa3f8406286cf09ba1b3436886d318ea41ac82d4c9f976a2ec464f86cea0f31b1c36a8fd520c93bee08080c11df6398283bc5191b7d3bee3678db11dc13c8e367848f1b761b22790ceeb0bc5414616181b104e941ce2ff86c8a097412c368506b8da6078480b834f038e34ea836c55f1b1a1b22829c3f30d9e0e441cc839f20a61b542cb906d20d641cc26a84dd0cf232d436686c720a2157c6c686c8a0a31b542cb8fe1018a41441a39016a0a31b5436886d303c241a463a80c50b2e36cc5fa803b1b7a34cc7738eeb1fc6418c82a86cb20a21b22839c6c720e641ac83683f320a61b542cb8bfd0d9e0e441cc839f1e423f845f98f2320023cfa790d06d073e0e648398f2120da1b4477d8d531b761b22790c6d120923bea800c6cf0a361b22791c6d50b2e1b2c0808e611e46345c5c09063030640045f186971e413c8e36a85f10b2e1a6c79150759a661b4a5c8d0690d993bee3658101007e0db477d5073a0da41cc3678b911e7d41ce06086ca97c701c436350018d960da48079001062d3c8e79184311a5e0da47738316a0e31b2c1b690709a9b1b2c08085f10d8e1b4401f836d1df5410e82186cea097389c01d8de296ef2ddc5c0904b1a2d327e2868f331cdd3c2e2f38c3f1a7541ae83683f320a61b541c88399072e0e7c1ce906b0ac23c2a74dc4dd0d5e1a42830cc01052e2fd2785c535176a2ee477785970bc2178c73c85f10d8e1b447858cd90d9e2dec0808359069e1b2c830905f03920cb413e8e9b18421b4c69d8c9f20d231d2785cf0b16ee35342f886d11dd614d45da8bb91dde165c74d86d303c22f8a6a6c3091f260cc429e86d29e171b441b38e610da21b3c80b8db10d9a137479f86cb1e1641c25f1c6d1061e0c4c05f8c751c51412673086cf202e36c48245071807e37f2835d06d07e6414c36a859707220e64835907117c617842f18eeb0be21b1c3688367018a0c7469e8341007634cc36986010d9141c62b0906d07e6414c36a859707220e641cb839f0bc2178c73c8eeb0be21b1c368836720e21b441b38b77185e0c745d28b8317ea00ec69986d30c021b22838d0710da2)))) (q (q (ReplayFast.packedGroup 6 0x1b3a899c73104fd2dce5b98bf498df3aec6374c099d763022638cebb18e13b0675d8ec0982b3aec60a4ce799ce2fd25f7cbb70c462fba898c4910a3612aa897c1b91cd544b66f8836706bd44ae0e38db717060cb2894c6d30c022f32893cc7b19212fbe3348beea24b094c2cd86d4a24733647e08b6b17294486367848b1d29341e2ab8d06a23f038419c511d82aa054c6ee511b8bfe30b25b5c28716d609f288cc0cb06820c727c6cdd11465371649c8dc51ba63e3288bc2611d0144561e48146a2270f3434c8146a22334543138f2b062d443e77582bd0586178c2cb86d4a12f157c84b510d91b6132446e510b883e146c5ed510993ee16244fc510787723042882c5f10a9617a2771c4cf1dc5440e1948aa6978727dc4fc8bc31f4d440628585110dc543fe77585f11ea543f66038bf69e9b13547a650fb96da36a27e3cfc706fa43e65c18336985f30bc1b390f4a1ef05940a650f597120c7a879c6cf09ba436a619c4171865332e3698c75199535360708d4ca1e305a40b186e0a0b3036482c50ef8aaa17c47474d3993ee34e44fc4f2385923c8a876c5551fbd43ae36b90c71c2d3aee4ac90b112ad3b5e76b8ebb21d2234275dcebb11d143a646d88dd0e2a2322873ca0f141a094c2cd86d497531b4c0dd828717523252872c45f08c22fda80bc12b05da405a871c06f0306051c870c7170289437e5ab8b531c81437615d8f20a1b71b3c28b84931c0143662f88eeb20922e9473d50d78da20d9c0d38e4a9807155430386630c9a1912652cca50dad2d96222844917e52d1e5b68b4716ca300a6abcd570712071c86ac73b065d3e6e45b8eaf0d9623944738f9b11923aca869c53118a239e2868d039193a1782867c669195d43363318caaa197108436450c980de051a863c2530b2e1b52862c41b08323872861c41b083233d2619c521186543062d185ff0bc1396649581791259395e36a8e570dfe396285fccd91bfd32c62b08563196142f628c8e0098b31b5c1de907a9d7f3afc62c892b125a248c48b871d122942ee129824b1be942e62f885970bd5317e2b1863ca03711142248c1696bb0c6c71b8dfd16ba34f260fcc1f203531be6378c5e985730ac4744ed79d7623aa80dd01b1dad315680d8aa098bb31747ba8c5513bd42de62e89daa16b31744ec4dc199ca1b5468e84c309823702859c38b0cde1b4a858c1890d8d3eae59b8faaa10f2ee48434efb976a2ec42b18efa9e2337ec5f88df11e213ebe0f882551f5d3c0636a83c91e013f3623f8fcc9fcf1b1c20884131fce1b2a7bec5491ef942be33186690da6071c1c5832ca15b0b647d74f858aa63e1267dc53119f53d5e26a86d709ae133c7ab4f2981f23ca2855c6d70d2e18243444d4184a213746a080770d99350626e86cd00ce35026d9cdb30da137be2088deea1530b8412681a91af139a673486d49bc337843684d7785b2097c0e28d769e7f3cfc3674e279c4e1b42620cbe318813abe75c8eae997b32f436350a78ac615845f950a58d623842851c6970dad428629b86d0988f2984623509f883e129a84ec66317b5426e36b8563182e385a7d5cf091f55426630586971c25425e20e8bcc9a97185c36b4ed585ca0b9c5f84d559aaa3582750cea11da9423e8478d4b019a1b2a849c6cf0a2e158c2488dca96cf15543684c5398b6314c6798f9b11912d965b28b69029536a636380691b5139ce2ad855f20f9302e527901da03a297c6054dcba0fa380281ec1e1207a372a6a5cd4b211e39cc0a18393071e0e6c367848716ce423484986cc9a9739cc847814307260e3c1cd86cf090e352a7a8cf510d9939ce1c7839b168e0e6c1c78b6d1ce601a43634b4796e22dd40a54b6d96da2dcc0a54e738e6a41fc73985e30ac615848498b470d99425628c8508968f1b3c83e85171e7d39ce84780c507360e3c7758d851ce62d1c24386ce968f36141c9838f0736352c5b3908d21261b32739c14b16e6394c7398b4718f5424e5a18b3b1a4e01d4601507d89b613645f94d4b8d9e2dd45b58d4a96cf1b3c5b98b671a97052c6a5907ca1032d0c5a08f6f0d8d423e84786cea113157430085e0a11f0e6c1c7908f2112420436586cd181e121c84650918a321b22847c38f07362d0c59d8d271a2e1b1a846c6cf1a96422e70187631cdd4226367844d0d91421e6aa85351cf142163698dc30da1420e4fb872f13f135d66ba82390da53a967528f7696df1b3c23e85171c2942061c7839b21022dbc0a381830d8d420668b86c6a0ff166c12786d4a0fb1b3c7018e6f1b3e1d8c7184d058aae341283dc6d71c1a1ccc7424e638da6180420f8e62a0a3114c2288cf6a0d71b243008e06a0db0d0406c8f929df7198c5f7cc4f0c753d867b080a7015a34f25cacba917e9303e0a38b6f029941d636689151ba6247c49a5065879201bc0a8503d8be21b42834c039023e0462693c1651a4d2dde363803f0306394a60dc3c107653cb636382bb0d8e02447964e99896611a42574b7f8dae0f6c0978e88984b16842d28bf296f700d47254d0b8d9e2fcc65a84511c0136061e481af1b01371649d8dc5122a247a6ffc6d303c230da81fc5f10b2e3f846818bf29bc7093c1ee8d2c9dcf1b4c611872719e93c460e0824d1e213f7e2cb8fde9897312c7c18bf69bdf11fc6f750798312328665086cea0e71b446de87211c49) (q (ReplayFast.packedGroup 6 0x47fe2f885550bc54666365803f23312f2636b83d91791481e0558f60a37f253c63851f58d921b448fa91bf1aee1b2c066920723fe482490586d70d9e42cc80d84910d9d406e31d863f1e56188480d911122fa0c9c77c86d70a3213747004ef99b76460465a8f251a7a00f477c917f02363c1c09f8e2ca2ff146c8bf84171ace12aa77cd17f1df146fe90486cf216612449015209a3ea481c365856524121b1a77cc6cd0d9603348ff8dfd237a00dc6a851f5a416481c36786d10d961b1c01f91f50d961b5c2b08563196a3be48df84910c4639c46dd86c8a3eb1b248138e8f0da63bac8fa51bf819a1b5c70791bf22a20c8c18a520ba1661b2c90391fd0d9e124490185650da215742b085630da6478c90586cd0d8e060c6da82271a4e4834366812f1d3e456a906ce950d91456e066915aa417158c2b0849120fa3a54364517fa16245fa904c6d1007e4732903c6d106e61b2a902c8e5238147d68fa8e4aa40718fc3b9863aa4033fd478c51ff86560c948be51fd85ae46d2671c3c119c537266e488dca28b099c8a251bb86e646ea8fdd08f18e947e650091c4a3ef01a463a51f58426391a790d1cd1e42392a8f9c23d21e147c6099813517e147be5b48b75193d47b61138e44a3d70524381814aa3d333cc4854cdb9bd2444431f4de78a36427a6c4ccf31b11339e5238a491f32339a622cc451bce336a673c5cd19cd467e8cf8e32a3cf27ac51d91e5940247145134f758d2e3dd2625cf77180e312a6b5c287050606ec6b54c6f929631ba814c28716d640a28f1c6d1007a08b46de51e1838239aa7e8c6071fa1477e5b58c74a3bb0dcc8da4bd58a6e1a5c5ea4d638302358a8edc44d0c02475282bc617090e415a629cc5317e1476628b86cca20f061c1649106a3af460470051d58be215542f551d38a3636ec3b08e02a3a337544e551cf857e3042636cc6b18d941162989044a39b1b4415e8e4aa3970f0c7f24d958d9e121c26a8e6ea1cf439c6ca8a331ba23a928e4cf391a51471e3528e12997303147304eb58d26384282bc54d20ad38d62358e3496f70af45bd4f798d9e121c7374f1d8c0e3c726c7ca47052e2922830ca4714923e648308d1ca31703448c54f758a6e34ba6a7c3e507ba353a80bc0c1202d3dde495918512592f261308cd0978f2f1c5e484aa9ebb1b5c12b8f5c9c8703647215151819a454275dc58717ed314e63d8d789b27364c66d5151879a1a5c18b5183a306454462950e7a1ce45448c18ebb1eee3dd46c78f791d6a29727f4d18322a23fa2636d0e718d93b2e8738eca99c3439c6704c63a2a2318a751d15123063a8a6cad0e72306454475d8d949d6345447584ea9a2a2460c7544c5ba2a2316a630d15118c133ce8c18cf298af460c62b4c4da306313447f8912a30f461c65c4cdba30e336a8e2d0e7142d470e8c188fca383460c47d4b5da1ce28628dec31b237a2d728dfc3cd077a383a8dec3271e4946ee06683bd064146e636b8e810e3638328dbc0c31cc146d606683bd062d3d4e36882bd1ea546ce7958fb2a36333c448a51af97160532889d1a9222546b632784870c7946ae64486d4a3531a5c03786d4a34f1b5c2cb8ef89a9b0f846a64bcd883e2f4c5e651a582ea1b828d1c5fb220137ae30b8deaa343107c33484aa9d573aac637519f984e129a882c6012209467668a863ca33733642ff827ea3330dcc6fe51978c9a182c31e51958d9218048155193975a2e3c5fa519198ea389a8c7c43922dd44a65e99128a31b14dc674518b817639828c4c6d106e6391a88ac0cd22293fbe1ec83e11fde1b5a841c9e12106278a8c3caf907c62bea8c2c17d02f22fd28c1c8f1230223ca803c6cd122e248c80351818d9e137c09886cca12f1b5c13083dd212d45068a08c58a2ff1b3c8bb8e02a12f1b5c84b8e82a2fb0c7c384831aa2f7349c6ee517987ba450a8bbc51b0d9145d68588e02a2e700f4699517199522aaa8b7c55b0abe2fca8b5d16b0dad45b636b83bd19220c740628c7aa2d70b7c36b83dd199945a61618b7aa2cf12446f551618586458279ac1031e6945966338c08a2c71b445fa803b17d9458601d8210a2bf0a143808286a2bb32241278274a2b70ef40a65159819a45528abc2df077a3e028aac1831fb544ee161913a9c33180c70c4e9d818a3a728a9c6d3070a07d470e5023a04645464129039104d453e2f8914d98a23a3a8a5d0b513dd3e061b48f80a293154c2ac8bf2a28f03348714cc987ba093c1e08c910e8233228a2c07704f9450e16f83f304c23e1a84bc73d1abd3a7e26884d317e5357616f8c58a283137c367513998ea05cc7f24ce98daa17c46744fcd8aae3f3289bcbe300de39b289fcb5916a636f289dc6d503623fca6d5c1ad1b561c2418f4ce7852e17246734b578d9600e45ab8e3a97df2fd40d78c8ca26b1b2489a8bef0b52313c89d867f1d292fbe81c913b1e5644d45f78669227e313c5f9863f083a30d436486010bd615b436386c9226e1b446bb82b30c02345420e9139207219a46148f550d9e45048088ca1018a357428d86cd09aa04c485884a318422f4c1f080df1cc238cc71d8fdb1e0e1b2c74f9096a2831b3c26e9042a27f44d45d886cf092232d474a86c89ae327dc6b889f8a27b31bc49a894aa2773c9c3675139a0723bac1518c3ea26f3ee48445133a26609f289ac6211e4e) (ReplayFast.packedGroup 6 0xb7c5cd51d79fc23cfa5cdc44d207a121c5cd4ccb826604d46fd522fa16239425cdcb9b245e11346168db909b2136c8534bdb889a30b46dc84d909b6429a917cb9b245e11346fa86d117b62d145a18b9f204e332a5edcbdb070a409c61d4bdb8d9a04bc5ed4b9b973614642268e9b23ae2e6c28c922f0c0233641c28d9b039233d42268e9b1c0636e48468f170a1a136426d8fe10da208b485392331eb2421c91a51d7a3ae316291acbf920f948ce368822d24612e6e1c2922f0c0233645cd844d0d9a04bc5ed8c3b23fe1b42917c487245d3c5e8c0812f1e2e3cfa5edcbdb0d9948be91786cd246646046dc52339d36316491786cd0a32012c024844d1d36380c8468db90a1a3f843688f59246139865cf8ba31a753d661de8313034e06b468b8c0f1eb22fd45f88b81020a3982918c6d1077a1c8c0d6922917ea423c90c4fe189b211347f08d07229d368e1b68da2a20f0dac883522f80963a6c915522d9d5e37cc902522b825e0ef474e912787ba449a74dc2df1d361b22914c0cb1a2e2e3c18e5227820a04cc06e8cb897372e7c5d18224a25b05948d14e9b9d361134896839707220e7c67f8b9b0d8d44b674d8597089a40f41c2912c9737121c226859723fe1b440d68d2b8d9a11342cb91ff0da2409c81e83851876349c7a8807517ea34ac0658f0f09aa345a61dc049045a3b9a896c44d0b2e47fc36883bd0e460d7c0838105225a33fc09a92110d993a6e74d86c6a25b069c896810517e13a6e74d86d1057a07d41f98c3b17360e8417b8f55059a0ada61dce9b0da207d41f986c9089a3e8c1c28723034e0d7c0828cff17e23bf436651a38196345a7d1c04b1ded3a6e13082df22f21b3426e85f103ea0fcc2cb9019070a121c329855521223a6c2cb92130d913a6e16682b70406399c74d8fa31b6e071c1ec9029009208ec1124e9b8aaa194c24386171d3619143498be90cbe1b2424384dd089a14648ea91a318753df630e8f7ca44b38443bc8e0ea44739bc3a88e14a44324d4638521f818e2fd2900d20117e14876795863aa4170ed490550778d9a1acc83b521b981e2fd266eccdd0d9939f621d8e7c9ba745946e991b0a4331b5c16b83d91921370e6e189cca143428471152178a6e15e28c7c1f123c137267c18ff71b9135be36985170d92113420f8d6f231e44a2639c41f1ade42f27e1c1831f853dc67b8906aa3cf27548f351cf878e473a8c3d18718e548562aa863ea4271134904521187ba31ec1d94e83a3021354741520f883e2f4a677c44d19dd44a636986c90a3618048944e9fa16e27ba5f3cbe717ed405e08090169ea71b440f48f52a41b1134364518f8d92463c835514587ba45125e3cbc717ed41d683a8c6e998f12ec25e86e29ebb3d7439f8cc6a2a331847594e2d940a470a8bfc26122fd331e12b8cc69e0f0f04037814aa2ff0f647414bad975a06ec13f4ecb9fc6051a62eca4114a52dfe16b83bd16fd46c64808ea322ca46c475451a58bfe11342f351f3a1e2090c8f95139a27205c47f24d7f925624b46bf91a49b93372446d50d38aa22eec8694ec19d82317260acc1518b93b0e7608ec298d330547615187a30e31a25aecb5d1d953be65ae8a2ca3872d745154c2b9856470a76bced7238531c64a88c70a383239c8e051238bfe448a85ed0bd0d9d475e24391d69f7f429c7df4f759eea1b526dccdb90d9d338e67186d6a3a7474c36750578cc2415a5eacbd50da945a68b486d09993332436b5179825e45e27a6c44d1e9942fe30090bea1271584849511185220f8412582cd00ea071c1445087976a421a7d5cb351f5536065a18b3f1b013ece16a80fd06d23eca608c3e9182138662918e189dc73b8c3674faf85b23eba810c54f20413e162ce8f84a3272dd48c94ea7a03a3a9c527507788de41da7acc13500ca051a872c85d10b643947b750778d9a10ec83b4d7d877a3832735c1b71cd5302607d80f917e13aa67548c0897bb157431d4eab926a3aaa8f9d1f31a4d310e1de8ed51c192f6e1ee91c8a41317fc8ea4f89877a3e22679ccf31b8d476e2f885550bd1336e2ff8fb90bcd38e671b86f51c713e6e7cd91c0a38b280c8e251df838e477a808c6d30c023eb28dec31f0e0a0c62608c371076e0afc0c58c10a17b2d9485e4c6798ce3022872cc0721c92df601e9188a12f1b5c13090971e2a04e45be51fd8aba480a6dcc5191b713aee62a8aaa98cf36246334c6d939a1b4436989e31baa31b2884c9f713f2442475d520b879e32428fad1f5241647f48de86c9230242cc6f486210c4640428dec6c9237a482c8fa86cf23fa336c36683e123b642cc6f486230c422d9430b8f2b0d96482406686cd071241b4808851b23a6139c65a8e032292105c858863f20161b1c8988bdb188619248be8fdb17ba11dc19f8d7d17e9476e8ed86d29afb35f47ac51bda41642cc8fa86cf23fa37a43108623237a46043648b651b7546f63648cdb23ea1b3c90591fd216637a4311862116ca3cac3659209019a1b341f090110a36139c7019149216218fc68a91bca3fb1244367520ba4161b2c8fa86d7216615548fe520b89221b3a8fed2030c7e34548fe5091a122406a66dc6cf19b6137490591f5216637a431186210a2e39c4700501ba0723802905c4910d9d4826859860b092237a266dc6cf23ea1b2c85986d70aaa03341de849119b5))) (q (ReplayFast.packedGroup 6 0x354e6a9921123020b7c5cd83852396166c22682611d06143426784d109a61b347ab86d11fde0d9c2438db506be429c114822d044e0fb41f383931e42380c01a8d9f1ada31ea741c44d2396354c908918105be2e6c1c283bd1d060ef41c291cb04c211342cd8d532422460416f8b9b1fc21b441b39107090e0d7c1f6908d24813a0e366912d1d061b441b38db523f60d7a6b6c0db1ad93d5e2f88d051d1d3a0e130844d0b3647fa8e5d21123020b7c5cd91cb0a1a133c26884d31d061b342268f5707e60f9c9188d05229e2fe4242908aa4631b447f78367090e36d49188e03045208b41138d9f07ba35b406a8c7500ea47bc71851cb9aa648448c082df17360e141de844d239611341de921105be17c47bc8f17089a48447bc8e2319b20e1416f86530be20ef48c084dd1fc2341c26c84db19223834905859518a20f541f38f3320421044798908d218a06ec6f08367242e3f949148f8f18e937868508de1047608dc6ba86e11f1e2fd41a492289e2f1b3478b9232a3971b448e58367220e06042438db506be423411383f307da1b347f283d11a563242915cc6d1d593a0e26786cd07da0f5c74151cb8da2441c1de836723020b7c92091cb07da1b3426e8e0c9aa704140838c7b1aa5422e226908b0d9a11342f882df1ef248ac78bc6851891354e36492111ef20d741de921123020b7c6a98e0c9c4717c416f85e70b2e388a7bcc3bd23020b7c1f98e0d09ba45e43665211a4221b1a87ad0f5062d4846364844d242214347bc5211889a484479f85190d9a0b7c5cd83bd1e2e347c2f892350b36430a91ac6cd0be248cc2cb90c29a3f472c2438d1ea4230b7c908844d246a354e16f83850b2e354a908c4871b7245e436651f7839215ec70e52418da236d49208d171bba032c8fb4d539aa6113478b83bd05be041c0828cff24221b326a9c35f21de354a8e5d12d0da20d9c6da822d044e3a6a6b1c04b17e134a665a8e0ea293097c8c74ccb844e332a766cce11d993fbe1b1822b1b692e4e16682611725441e1f39106a483089c1169240a477146491d50c387e615547474f459a4e08d4878523b89b63cfa90bd021082208bc90b524197b644e2665c1bb1c3d40868108ccaa45b408c9165055a16241527b9c5ab0b5a3dca911d1f11af92e6e5cd86d7244615940fa81e10da2165c2f88e8f0d91488e16a92229e3b429c78e52238d921b1c9119241089a2e6c36b923b070a3d148c084e509ce13746d08c3b2186012c74e81ad034e2fc469380771fde3d42861c38524462e6c36b8f4509ca490422684e71b4230ec26e84d52302165c91d90c31dce08ac11484872292349c79c8bf51a5201a41ef83d31ac637728a4c44d1b3e06440c78e87216245241e391ca9e8b121c74a5149889a0e148968e9b1876363461f854b23453a6e6938e9b17e9488e5cd86d72482165c87786d0a4831b24920923b1d3a069c91f86c6a23f0f8488f5241973648ec6fb86d724821b4491186c70da22e6c36b924109ca400c5fc859d16ca48ec74e84e7059a0e1477e8bf1172e43148a48f44a44748dc363923b17361b5c9208e9d059a0e1477e84e709ca452491181c9172e3e147d152239c3a432c0258bf117fe2d947a24fa397e22fe465a5241890e48ec74e86c71dfa49040d38fa2a48348ec5cd8df72482488c2859019089a1b4432986d7244a1a5430b8be91ac93a760958e9c97d31b442f891d50aaa17ec733864517d2335a88fc1c7223d490e5f88d511d3949065cd85970dad48fe77e8fa39f462fc291ec6d70c2e37e291dc4870d922e6c36b86cd09ba36e2852c6d709ba4292806cd27027a40328bacd9f22e948e622685ff1a0a42e291bd0211efa32d282ad0e120a9426684c86d6a10f2e240a24e65a0a637ea6d0c60122de30b25c9cf55057a0ada7acc5ff089a37d2918c5ff089a488c61684d1214d2e6e5cd86c89ee73dcc3684bdb82f605dc5fa4f2982663ca2895c3d92255398622984511ce231448538e789d2f04d474b4b9b97361b1a861cb9f1746308a74dc069168d2e6e16f8b9b07e63a6c226923497370b7c2268e9b246a2e6c86185950b323ccc3b7859b1d360d6c7304b9ba1862e6c5ed85991b3e11346168f3f09b2429a5edc6cd1d36166c16f83bd2465430e16f90c2a3af0f647e451a39dd6361c8969162a187113474d92351d3611345cd90c3035a468c2438d9f23ae380c8468f3f1e2e143426c84db17b60f9c1f681ad077a07841c286011876429c2f18eeb24620c4c7ac8d17181e3fec5c98bf502ee3f92918c38503c230ec91851a383c20e1424383bd1b3e1b34097870b07ba3c94701850d204e30ec69391a317e9430e22691ff0da1475e22691d697370b7c5cd4ccb9e62432c7734b9b9d362e6c665835b18b12e6e5cd8e9b0b3616543b785991e6639841de92330d9a11346168db909b2429a711c59b077a48cc36685990b2a3ccc2268c2d1a0e36e2730c3bd24661b342269019070a33642eb86011cc248d41f683e71e2e36e48468c91099e41f41e78bf91c461c8c61d8f5924522fd47c78fe521863cc49184e23877a48cc366844d246a36e483e86d11c4619646d04e238da20ef491986cd089a0fb41f38f171b72423464884cf20fa0f3c2088f311c4639948618d15046e35d411d9229210e1b8291acf1718b1421e7c78bf4a46704bc1ee8c909737) (q (ReplayFast.packedGroup 6 0x1b242268cff0da6432436a847d1e9a3a5427284e7207e1b1c83c86cd07220e7c59f91a2a1931b3c364844d24621b2c86486cf0a361b22864cf3f0d06432282fd2310d961b3c364844d20be2d0c5a08b3b24621b2c36786c9089a33fc3668391073e11f465086c721623a6a783c6630c2e3ec26a9cd5317e93f1e0e38fc6991b2fd40d68c8ca19f305c32990cea03b294480e4e31a2de36327acceeb187d30be0d88c2ea1932de436783f30d9243248008d8d0abe48c436586cf0d92113465a851b1e7d432636490c907e60e5c1ce86d30d9e11345bc8df51eb238c466c92310d9633fc3668391073e0f9c1f6847d20be3f346508e950d8e32d48588fd518923c1c2a88eeb2092058c6938cfb18322e4473c8379039244cc7328d3aa1931b1c36890c9073a01bc1c882c3036239ea864cb7924621b2c1c8839f0d9e0fcc1f383ed2192135427384e509ba1b347bc86d308fa1b1c03786c9089a41e47ab903d0296351436891390586412a7bcc6cf09ca139c5bc83f322de363436450c9a4621b2c8648f3f0d9e146c3644b5b96b63222864c6cf089a1b225bcc5a70b521a1484586c8a4630e7c1c89231019a2de436a90c90d8d2de69188391073e2de49188f7922ae1d041b491b5174e35b41c8839f0d8e48a40348bf500ca3cd46b68b3b20a6488c3a08f7906d246d41f990191a12165c367856503f21b4c6c686c89a131b1c68480cd06d21b3c0c18fc302322d8c23e902ea4472fc403286c696f32de4363502f8b2e3ba43648fe30cf23a528f9c16502ce47cc11f824517e93de67bc86d106da48c46b68391073e1b3c1f986c9089a40bc1a7834d24462cec59f803d20a61b1c83986c70da200f459f8b3d16761b3c226836d1dd638946f28d3316e63a2c369806f00ca180436a8bf1185a2fe42ad8cb50a363cfa839d0730b2e30fc1be86d2a0e71b5483982c300de2dca911c6c9205e0d341a783f31ef21b441b69231073a0e441cb839f07ce0fb491186cf089a1b44363803f235e37346d982c30daa165c61f85e70da633642ff8ba8a35f1b1c01f8183235e2fd474d8b6d00d21b348f58b7719fe2f6c0b982c11d162ebc3704ba99f82085c5d452238d9240bc1a6834f1ef21b441b6923107220e7c77592231b9a38943638b73030601a48d78bf4a4473de4368803f0d8d40be36783f3089a3de4368836d24620e441cf902f1c461b3c27384e5214d40be711868509ba3a3c6c686cd1dd61b4c0f0902f22e6349c9118d8517ea031c68b86c6a2e71b441b68b3b167a45ca817c6d1044e06ec81786011a7540be61685e50daa3bac8174e238d9e124474a4f17846243c27bcd23107220e7c3638f79073e48c436381831f493de669b8be316f138c614681bb1f8143260c190c8a20b409c24c849b193948c636784d50d92124474a4c5398ea3ba2732c07700ea3992845d08b0d9d35b66b686d518a601bc3634c539ada2ffc1ce83910d9e0fcc3a08c5303521b52629ce7b18a648c42d486852209314e59c8b35166e314c369508b9e6e3a52918ceeb187e113436451058d9e3cdc74a86c89adb35b40d3910496e71b1c0c18b8723d62ddc5c88b72a20b0fcc3679105089a1b22882d0ed0da135b61ce87411ada2ce459b86d119063c626b6c3f30b2e0e746b686d3220a1b228fdcb83205134fe0668d3ea483152c85c523da47a1b5a8e5c59723961b5a883c72d1c55335636885370da2193466a4fe18eee18f26b6c2f51af137163318640a29b429c8a650079212401c4928dc49c731b2c1b480cd1e0603f471c4f85883e41aa721cd3d17ea349c72151539a2a194c71b4b6b859a071c5b54d4d838a0bac6a6501387c23bf480b9012a1a71b5c2cb8e0ea46f193c31e4d639dfa405c7794f4b8d96047c01c8f4aa0073bf49214ea9922e3aa271cce390d9548fe0328b789e1f0b5469e8f80a48737c49214e2fa0fe165c1ec8e80a06740cc6f986caa06f1b5c26e9036a23f137470b5223a30213548f54d598dae168c6ac4ba1a18e0a345d04fc39f861b2a7e2c6cb03063f12818d0310da13f7e7978d0ea35f031c8d7811896df04bc366918116dd37e68c08f3e9d073a0c0f086d103ea15946fc8fdf0dae0b7c74181f303f2078436881f50aca37e47ef86d7207a166c1ad92229bf31134364523d87b632426a9cd3d037a0cda741ce830d912e6e065834106313a0e24382d50d8e3a0c3688b9b06ce36d41168227070a354c226923d1bf21b3469386cd01c2447c1f08d3d00ea3c9471791811e1d37e636b86171bf13a0e741844d1aa61b5c2cb91fea47b11346a986d71bee33fc3664e838d921b1c7418d53247a3cac17082e31bf21b3491f8e831aa648f47958df90d9a1b5c80182cd1dfa37c45fc804b1ac619ec65a923721a6454a6b1cd630a363cfa91fd23f0da1400e7418d53247a3cac6fc86cd05c61b5c6b28efd1be22fe4801523d9d06354c5cd923d0d9a3a747c286d1229248fa7c2cd531d0648f43668e9d1ac61b5c5cd848722920b3477e8bf117f2012c82b915303923e1465a8dbaa1a707248694fefa25a3a6a741c2d51bee3a0a8e7c36507d6061c8e74e839ac6354c36b8cff0d992de60668b789ac711343645003996a2ffc272900309ba1b3491b8f8503920b3477e8d6322a5354e6a986c6a397166c2cb92329aa7354c3645211818a345a7d3c23b1f4d) (ReplayFast.packedGroup 6 0x198c78e4d45815e394a63ccc791a8946767958345233936ce61885550c9a3f8287bc0cb21ed466636580cd233146be2488cf58cc618ea894c6d3083e44a272ac6531ca93f3e1b38fce9bb3376467a4e8b9a2a0d9c3204e41815201ac7294eff8da20b0c01f8efe9e931b541258f48995b152c6564e6b834639aa7b5c1a3225d3c6678c82ff1ed5437e86f8c9916c639025fbd1f5066d419e1de9066978f15747bc4cb785d232da885d10b178d2f2e6108f718d92146c2268f7097a72f4c7028bcb17ed465e2aa9196a2ef1b3c2488e94a157165c855518f8d9e46042488e9499771b3c2268f3e9f733ee468285e49673031459c91f1077a303a89dd13b0da9406e1be82e91b6d40be1278c89051146e628d86c89dab3b545f88c7b23c3069c8f04c8787b2321a6e5c5171b9535ce80c8f529a830f341e483bd0daa165c9124d099762341479850458c32411272ac5551ca93e5636784cf1f2939562438fe0a22f1b5c1f791169f2b1b3c2438db8a12b137484a5015a02a305a6f6d0351bda389a65bc36d03c23f3a72dcc170dad2d6e5ad8e5aa36f2fc46f891b6a1431b442f890a099bf157466f4da39d06368c3654fe78c2e198431d4de9a3020e8c70b5215a30213547d24f31890a3cc26f5d1cb0d99425e60b8f7e9917107c3368c8aa48318049204f858dae0ba41f98bc8993f448464e4d6b859a35aa6cec3f11b39460e64e86d69b3b0b3c6ce4fa583063e9276fc1c71dbd432609b81391bf5481e90390c89fd33fa48c186caa023071c80851ab96822cec86385972356327a7a7d1190e462e6a6becd7d0dad3e0e6788f830d99369e1de8da70dad2fce5f984171e9d34b65bc8d2c985730ac46d8ed718ca22dc45a871311b9433e2a690ce9727077c5c9500d82824032900cc3924013fc67f886c69743165c5d04c4398861b5a893d1270dad48262c7920899f733ec36a4ccb99961b4a91dd23b0d9d48ce91986d6a44f0bc49134da383c2368a61dcc3b0da53d767ae86d6a2ff45fc36b50458b2241128c6d18d0da9399673286ce9a371a3c36b4e098b52382274ec2e31d3947de66c91f69ecf07dc7b34f7d8b3a3df25bfcb7f0dad358e59f8b3b206540461f0827e999f180c32f8cce9ca330a47284e578daa0a3472b8b9f05093ea618e8fa91c6d3c560df8330973b1b3c5ce81e90da207d436981fd03f60ac4155856506aa3c54808845308a2433c3638d630d9540465ce81f50d9e0aac152856507c240425cec56505560a945ce86d103be1b3c3698f2703d60ac40f286690922346c78a86210c4639c41f090118da61b24808841f0a36072483585c31f092e765ce86ce983b194c7a1c4810c7d2e7615882ab173a3d0c2488c1d054a0a8415582b30aca425c0e38f7b1bd62ff485992151bd2188473886c90a36380433f84e70cee32d47df8fe70ada15ac7f186c69bd73dec0fa849103be1b440fb8f2f1bd63b7a84bc4910da63c9c33486210c46485473890970b4617f42f58cb7083e1b2284bce710da60f847c281c920221b227c2c27d18421b2428d8f84983b3bf43634b9d854a0ac415582b30aca3cac5ce8c1d1e4e3dfc6b086d30d9634540fb8f2f0e760f840e3909700ee09f47ca85a300ee124472a91811d2a1b2272ace5517c634246a086d51cd217c41e680cd1ae6406418a4d0989223a543644b599c3e2d6470e4f059e0a1b2a6a2cd450da9447e88f86d6a0e7158c2b090730d9e121c6845073a0e60abc15a86cd2372158c2b086c9205e18e43678cb5203540be36685dd20e60abc15a902f197640bc36690730aba1b4c2aa86d10ac2158c15785dd056a0f948c786c701221b3c8bb8d289977384c1de8cbaa3731b5c1de91b8a2ef47c47c3518f834e463a817d02f0cea40e48bb502f879a1b342ee85630ac241cc15782b50d9e32d465d8e16a0e715842b190730d9e32d481751df8da6477c0e38e1e96e71a7c35086e29bcb42cc3205053a0a61b52839c6d70d8e02440478ed4a05f40e48bb4d098d9e41f48484d299a521b5a5b3c6d3192a1be470f5225a44a1b5a8bbc6cf22ee3cfa911d2230aca368c5b352238aba1b4a80dc51b2035414e1e0812f0daa01bc73d8e5b170e2e9474d4e4196be390269fc3c9035234fa6b6c3370e1e0cca7adc2df1eb54456033812d028d438606683c921c244526adc6c9082e11246ad4fa9a01e3ea289cc6d503623c026a2c1a51cf5481e0fa86d29ec33d8490380a51a7938d62358e35093e12ba909c58f24253d5e09790f102993de6226860118592f76330905117b9399670187611c0130663658183019a3f0c3888e3a9fc33f8431f4cfb80da0a4472d505fa302137426a8d470d9940fe327864d0d9600fc3684ff19eaa3ff45f84df599b20b346fa51ad8c1646b2852c6d70b4642943ba8ff0a1a71a5c86950c98da60b3461b4f7f890e3dfa640c4671901468e3268d609e9b124c36750f9a1f20cb2824c4870d9537163038dc496fb1b441168b7c9c13138c70452318392150c1404b7987e61b245bc9231204e1b3a918d2310d961b3c1f986c9089a2de423e8e9509ce139482492310d961b3c364844d19fe3d3436386cd07220e7c89691a307e6432436a8eeb24621b2c36786c9089a1b4c23e8e9509ca139c81f8b79207a417c1a486d10da631d45fa81ad1c51412685385e2a3470fcc91886cb0d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c226851b06fa0b5476f84911d263a1c8e984e709ca2d4c2cb8c9d222a1b545fc80771e212d4e1be83e11aae124428d81c705aa31ac8cd8d3d1f92309c9238b53059a427c5ac4b53889a38c45ac8cd91bea179c3688eeb18ea389c5a98ee6a22b42c4272844d07c20b540e38c6b06fa3b7c2cb907f193a1b548028bf907923c4488a8067060a39ec7dc86c6a3370f84367849123362dc45ba86c9247a328474a90b1230213546ee519ba33601d416681c707c20a2416a82ad06fa3b7c61c90111aae1b3c2488cc31f92309c7e792130d913f3e3688fcf169a481c36486691bcd466e36483e1247a466c5b88b751911466e661859700ea0f840e3919b222148f636b86cf0922146c2268e65247a423c6524c898d9e388c8c78491194213548588ddca2231b3c711844d20b5330e3648cc30daa444416a83e1038e491c59d8c8921523f24613837d1dbe18dc364902f184a2cc4128924f1e263e72817cb3b00ea1b2481791330dae430422686ce99871b5488882d507c2071c9238b3b191242a403a8fc9184e0df476f919b19862fc46fd8bf9234a46ac8b4836706d21b443658555202a3ec28b4d1690bc2113436751698aaa45a436351a585aa33348c08e2299871b54598806304a2493c6618eeb1e2646943674f138b4616fc2e086d71e263332612c3e100ea466c36a82d517e22fe4612907f0bc211343674c2585023e742d18c25199a46048904f9d9da63e74363504ba09647cc3684d218d8e0aec6905023a04648148e090e91d653fe67fc919ea4db31d473bc03b1c4d476625b91d91ced49ae8b290331b1149a6679913d18de499e6788d089e030aec7804d858bf617bc2f54bdb8da6077c5ed50ad8792438a8ecc62d0c5e12ba635c37d1ad939a62f88e6899c71b5c1ec824f19c631ac8ec8df898ef31dc856503d83c21b4481e8df51b093d1636b83d919c53c5e78b8f4498d70f6c0978c6a9f373acc6c44c1598f649428b5c3f318593c4e8c08f1322d5342648a8d88a2d71b3c6dfc6cd0a2e36fa8f6c1ad23d92fce18e872306313b16367925b09ba3802631c5970dae0ef48e551298d9211348944c6198c248148e090e922a148d675791e91be622da62bcc572469497e92f8c62a387281c8e14ef9940e3be25aeca0716b942de85b8ec49b8f42dc4f850b5a16a3b12638c93718e131be49b8c6e985730ac4864ed79dae2432626ced718993fa67f48dc69d5f3fa44855023a0463aba75cd0231d7131866308eae9f730aec7dc50f583fe43d26e5cdcb0d9d3b566478ed496cb2d945f94dd39ba61b3a75aceb50dad44962d191249bc7378c8b550d3a1a61b5a8f5c5a323d547860ee91e096ef0af45bb4d5d9aba1b5a5d9cbb31a1142ae85586d6a357168c8d55037a06e1b5a6cacd950d9d357e36b83dd0272099c6af4de99e5637a259ccb33167141162a99044a25344a43644d0d8aaa343291acebf246a30527cac48124cb194c2aa863c9d7b12448fe525f98c23ae2931c6d5058606ac80f4c69928231a49318c4d24be3af475f890d120249948118f951f3549964258c611dc63e6a931ced720463ae2905c6cd122e33c49054d5781c2355a930c1ad1b693af648b86cd189a33c475e525f989a243c75f50378c2e40da862c4d909b6431292ec2d51d8d346e1e683bd1a353bee30b8efaa47f429c3224c8b8916322a6e9c48b1b75322e28d8c8a9d473a8c6e94d958a1a365287acc75040243d2754c12f2259418e03783c10266418a6e9cdd31d5145a636881b122d12cde59b8b3123e248fa92dc44d0d9149665c78d169f53495c7d451b79e6a46da8dcd1b9095d495e5d38316a4ab04bc7c35253a03214dc7a95021889a4902643c261190d378e5bc8de29a9b3534810507fa0fe431e86386d6a47b1b5c1de82d7025e48f2635c3c11abe2de417483b2a38b47e48e2908318d544e636a82c322712ede5dc8bb1176e1b3c2488e711b95494636b83bd243133e636a806719f1493e0398280a49b1b3c83e8db8a497060c6a35249984e11c48ebc2e923ad491e06c834106614916367848d09ca36ea66bd0391c012fa627b816b0d993e8e52385c71491306e1278c1aa3a3278c3698ec51d92474485a515f9ef62d626bac1ad17e948ce1de9232978b1b4c1668bc49ae701946a34e7d8d6239f27bac6d51eea1a5c6b951b381fa0da48d94eb58d4e3ad26b9cd731a5d47d6368803f06da0af40f48dcc974b0a345d291f50da9449689285971aea457a90bd2170d9d430e4648df31bc148d680391be9a3f0c2c18891cc9abf357c3a08c909a5700cc63b4db3a3fe16642ca8db29aeb0a3436a4f8f83c230ea7f2c4910cc61912814d029066d300e2488c029d8f06f419f8d6c9e530bc47944ec59d8a3b1c84189eea05740ac3644eb3a0463aca90bc4911d2937864689204a18b429c67b91aea09f413c3674ded8b3609847474e4f9c9e37346f6519f9ea2467a6d8cbe31b61459e30b91669cd3152c6774e6d9cda39a46b95021a02e2fc2628c6690aba18fa7e7c1e11f9d47f633491fca417248c49c51a38aaa468a669c6d7049e334a706cb6916ea0a0a6c2d1330da92ebe3698c951c5642cc5d4509f8cd2427a7dcc2c31dd61b442f38d030b523ee25edc2cd19952dde16186d51dd6165c2f351eb80ea46aa5b6cc2d0da92ea62b281e12405306e1ec8c1a9e3b) (ReplayFast.packedGroup 6 0x49343664fd39fa637825deca3b177a479292fcc611fa6497a902ca9b2409315662a8aac995332a476d520599522ab2746ca4114a93b4651f8ed09d7f28fc52a4c4d989a3afa75bcae51d6d364e5728d929b872b9c75b4fe995ce364a5adcb5b0da936761ef8d9ca20f18048834e819d021b5a815d02b0d91474e8e986ce9993332436b4eaf9d5e3fa25d9c45317653f5e7eb8dc29d5f408c7574d359a6a3a3292fd25f240932366708ecea1fb113428c8f3e9d8f3cac7634d9d83223672886ceeb057632b27cfcf9f221a43f2663c6c923a712448e94fa399b20b346164d699ad23e8c6634dc184c2093c5e386d4998f331c6e051cd83ca473288cc3bd223232326e1c9e10da63a7c6e151cd807e0dcc0d391cc9a730ef47a75119877a44625f4c92d17d224aa5decbbd177e34e26cdcb3b167a2f0a6e1ce2d1b86371a87ed0fd2065390672086c6a20f1b4c66c91071b354626368803f058606c477f872d2311411e8238df499e733cc66251c5a38a289a903c4d50dad39de36881df045a39da7adc1f507e63d6a77cd1f91df131ae24386530c7d3f5e74f8fd69b8f27546e351e9a3d233ca6abc3e11aad3a061ec82d71d01371e6e38c6a96fb196c325863e999304bc66451e3a3c63ecc5be5233a4661b5a818c6cb17e23cd47e25109a1660df4884502b8a3640aa917c6cf245e146c364522fa45e0b7c81892070d9a318c09783bd21e61b441b386cf02061b2c5a78b4d16922d447a68e6524b61b3a732c3531cca380c363912d2162466c7278eeb057a179c61f8cd91bb21b4a903c1030d96041c903922f0d9e3d347718ec523022dbc22884710a2e198c82884af1c6a128491f4ec586ba3d3491786cf0a2e0b7c1de8ec520f53b8e36781030d963d3428b8b5116922d3c91790f320621b1c77183bd0da20d9c16f8b4d17f242346e58df921f616549148e4f1dd60af461f85e70da6336487a8c98a06343cc5a48b510daa40c436350f3a45e43cc36a8de302061b2c367922f240e2fe47ea86cf0a2e3d3476282df06ba45027ead0db08a23f526f1c6cd025e378a879c1030d963d3491782df0d9e2fe4364851b089a3a546fc90f31a0e1b3463191fe98cf1b3448b8cf118cd341e68384d9229d43ce1de82df0d9e0fcc8bc907b0d9a496c8794fd599ee36928e1c3bd1fdd3f5e7168fd723852cd66f991e91669481e90386d51faa0d746694b359be6250459a8ee320ea245c48f8cc599e244f2903c35d020e3f549178b4d16a23d3490381030d96041c7ea922f05be1b3c5a68b510be2331436683bd1c5e39a41be8d2d178a30dc66c85550bd12cd64809268a40f0b7c36792070cd22cd48bf86cf178e1b228bfd17f1ade04bc3664b3596662cd436892070d8e1b3c5c98bc70d91481e36786d3240e30dc5a986c919b21b342269093185934b616f83bd1c5e17c42a5851724922f242f4857d0afe32aa734c6cf245e1b4c36482df077a38bc7344cc59faa48bc16f8cc49fab48bc7a683d91faa34b48c08e950d913f563678f4d1faa13746dc86c89fab3d345fc922f0daa3f542cb86cf0d9a2d4c3698bcb196a40043644bcb9e9a3a543644fd59faa1b3c26e8db90d913f568bc86cca45f3d349178ca10d9149761be925ca45f1b3c36b81030d96041c5a78b4d16922d445fc8f4d21621434363922f230232d427384fb09fa13742d386cd1faa1b545e585f10aa2340c29890b9239e33646de8b53038e3df470e8c9506f20e0478b8ddd17c601a47728ceb079a43dc63a8fa71ee536f636b90cf0da52f2e36686d70d8e42c4368836717961b441b386d50dae169c363850d0a1614448588dbd16a6187469183cd0e12346c7ed86a90d4a2fb459e917b17c62f7c8e690191fc617542f68c851cf2330432e863323712f7e35286a90da21b542d38bdf1dd63214713865d045e192c8ec4d238d8e143485886d721ee466c5f64bcb8da6156c5e5910f1c9e059406c8d22a45f3d3474a86c89a470f847194bed97da1b442b0910e9fab13f43638fd51a4648bc3688eeb057631227e4cdd1146628ea5f7d11917dd474e367844d23a5344616b8d10a3372d0c5a08b3b2162143474d86c6a10b126431e4d718aca336415285e0a213124431d4fb38aca3bac15085e29ebb1b5c8f88f5c999b060c066836920d303f48344d2d849e0b7c6968ccc990f0ef48bc86cd16f2321c8c08bff026a47c47d986c90d9e145c2438e929f671b2c79a8fc50d8d3bce7798fb29e033c0436a4d9793ae365a843c36923692e3e5c79086a01f1b2c1b4900e9a7334e488486d11baa1b4a5e1cbc31ae24212802c44d0d9131f681190c3116d39de15e8e76a19337cc8a88d8898d738b48e1908313d53c266478f091dbd430622690c09b7b1b441b38dbca4c31b4411392609b7b1b4411381ad1b792d4e16a837d1dbe0f843678b530dae31ac2b281f91bf6432463d8077199a31f436a90050d9131ae5a986d7038e0b54635919b1a7a0df476f83e1248e1b247e4913f0d9e427c36482cd089a33645a983e1234a15545b6513f8da20d9c63a8c23008e44fc76a83031abd4016802844d22d5427e0e382d518d6466c69e837d16b21b247e4c6cf07c2355c24882d51f92309c28d909e96a71b241f086cf0a360df416a8edf038e11345a985651bf62e748608bfb00ee40f42d38f371fb2422c8e9911496a7)) (q (ReplayFast.packedGroup 6 0x45641b4818322f62fd45f18fe3201240645fc8df1229245f45c191b69f1f1b4c1c28f8ea2e3193c8b84edf8da6071c1668edf22be40a278acf2b0c2e34f478a4ea39bba05141e691811c2137361e68f0ea1f743ec81c908e9c8b0a547224ff58da20af45f88ff5006a3732722c1ad1c8936ae68a86531b561b42742cd150ca63a143684d978b461b5a7f9cff30da9383e2f8854b0bd1384e36b8e131c1e46041f18d091e49318686e901ea14330a401f90a0a2a30ef446488b522a224043658c611be6365c6338ea310ba216c8408461015e312c8b290c9122a3aa45e188c922a231846f991e51b2e3e846338ea313c630f48724e8583be49825e6c6d30cd22f3289bd137079a46a47424dcba3d23fda5f0cb8901962fca88fc6d71a12447a879c6090cc6429c87950ef8b2e43ba77dc491215e1b22821c4dd0a2e124468490430922185c8d78efb206e2f842ed8dcaa087410c363806f09ba145c653849107922d0459e8b8f170a3cac3058f4f17de1b440658d150aaa051431f8b812166328a5c2c4dd0a2e1b1c6538b8509222d145a08b3d1a1243ac6b2911f1c861b1c2aa91390da1390e31e80cb2272390c0a286d102f2454c73f90db08d640ea821d043176e385460b84e91c3541260c190491b912e165c292669a131d9490b86c8a1ab00ec1168cd9208e1b24713844d16ed3fae7f590d522613b2636889cd1baa31a47644c6198c223246f98d0896cf2d9c5ac8b94994f42c40c18ca70d953d0e73886ce97ef3cac363860b067e44ec6d58d1317ee34547a14f1985b23c625aeca97229628cc5ae4f018daa06a478051a18392071c7d64cc199824682933cb8b02894436161910d0da13fde48092211fee499a816d02d19552d767d08ef916ba3a847688eda9eab03047aa80a2a2e31b2c0c18d15207e3c127dac1fd020e3ed26a2c0391a893b66365836d007e38ea5d2c6cb06d23f0a92cc3c91e1d34fe3658d3f20612cde1de8b3697132e2492c4ba7a2ae2e9c8434cc7998e1b3a79dc6cb030600fc79d50839fae420c71650c9919243225d6cbad17493b466239061a0c22ef2766cecd1da132366468c5d1d42311c76c91711b8636647f49186a3a7474c3644bbd9f4228cc5de502987c2491c8144ba587c206fc13f8ba51ad9350e8658d42a3231b4415e803f03be4642728c6210c4639447df4bf7835a06fc5fb526d87b60b5c836926d1d19416606c90591ed20cc2757c1c71d5e43e27b4cb8d1c75371e7668dc71d423da46804bbd977a2efc75f4d01988e3b6a86acc2721a93b6e5538cbf1db52f665ec8d00a1af30a486b50c98d9622d48644f0983c63c2281ad0350bc53ece01f837324c206b47d950359dd640d469950519b4a41448ff4d9b8ca6325a7c6ca97197e28cc50e8a5b1fae3e846708ebf1d423e3275fca33143a1b547b48ebf1b36339a7cac5551f2a30747958d12977b28746e38fa1143a1b547b48ebf177a3472684d15119893ea61b480cd1f523e02746d06d1aa5483e3648601241d30f62908c3c9f9331747e48e8c998b47a46628d0918dd40765198c0b203a3e646c78ead206630ca627c663189d3aee6238ebaa3cf278c51989cd0d9a33c448b913d23ce28cc605901d24d648aa768cf691da13aee60f8ebaa40b32a490291c49f1b3b646238f8c9da33a846238eda9f1b45c48e2cdc31b323fa48c34d979b2e47128f0c2e504ca4782767cecf1f1a2d7276dd17119523adc6cc8eda9a5f18a43158d2e9d5f3b7c63d4edd8da60dec1158e1e9d773aec76e8dc3230e3fa465f8d98a4bf240492f8eaea1ab198c86a50afa15e1b3a7e9ceb91fa631f26cccab91b31362e54d8d8a988b2afc6224dc3957e370a75bcabf1d6d377e55f8dde96bb2d747684ce199c23b42767cb5d1d9d47e68fc8a289b9342c47374e519ca21b1a92fd25f1b9138a6714916297d32fa436751c7a38e1b5a72fc5571cbd43f687e86cea4d349a436751cda39a1b4292fd25f246943e687c91dea4bf497c63e5061946633947b44e178c16468a7a4c6d71e92385a72cc6d70c16385a7a4c7751c21376e36a86971bb547760e38b58a10b183c8424f838936156431e4ff79fee3e0a792cb3b0d9a2d0c792870b239135d606683bd181e35d48ee4d9d8706367267cc6d5036233e273ece7d0d993e7e8228c311fc149a627284991cdd316e5539170a137071c1ec8338996332c484d4eaf920222d481189090d963abc62d913d1fee2404934913d1f073e0c7cf4cfb8daa092c1e48cfb1e922fd25f4c491194142be26e8db89b3728ec6cd91e4a24b06ec8924d759aea032c6eb8bf2a0bb1b3c82e92169c531b441b381e1035a089c71450d5a16643548574c15982a1b5a67cc2b919f130ce8d88c6ca38f1a4c8e34c4f989e30ca7cdc8c91f353ece7d98e469b5b0f246d6526b92023e646c7926b17d239648304c8b99163682933d22124ce31c27cdc6cb116a37cc7cd4ff9a1e23fe262aca9d18a943ce3278cae9b9337248798cf31f963aba5a7c64f090219025e6c6d3179a1b22879ccc51b9133e636a825919f1372648a891f0d9a44f46e4926898fb3ae463e4e45847a39127f9c1af1fe545861169160a46f182c91b4edb9b26461a826c0d706820ce26f0c3131bc136a67ee8da920993f4e7e990229b332afc6cc4eed88963bb272fc44b1cbd37861878db4a49b) (q (ReplayFast.packedGroup 6 0x31c82f8f1f21c548e691c8c031d262f4436b86c9089a450c3638d430922374c71190af179e48543668d050da948e67498bd10dae1b2424890af16a61b32682cbd10dae1b24226914318421b1c6829239217233648094e938d92146c22686d31d26398c3648f1b0da6146c226920f232a2f048854e638aba1b24369841f0c02398c73a8be517a53a4e33486d29ba713946e94bd19f0a3c6c5e8914309221b2436986010a3611347498bcf09ca45bc5e64bd18d8e474c0c183f30d92146c2268bd1193e455c1b483bd05be033424891b5203209846be8e9309ba19e474391810d9a41546078dd71dca464264fc6c723a6060c1f983bd05be327c8c08f8920f6033436381832302303c7d284dd1e7a44b43664f3d97c61b545e88f3d0d8e36c47ba8c530da1327e90b86c89afb0b7c6be8491230238025e8c6c917a2327c7c24bd18d8e450c6108bd11f0a1b2428d85dd0bbe176483f85970b4e168c27286d5196a2d9415d806f082e30a40c1905f1c0a34847208d450552395c5fa5143a2861b5c74b84e51dc217646ad8c9c9dc31b1c8a186d71d2e13540c184dd0d9a139c27291811ee21b4c364851b089a3cf477086d522aa2cf45a2905f02ca031c0328d17079a3f8c36391430dae3a5c26a818322aa417c5f18ee1018e460426e86cd02ca345c1e68e6d180a1b5427386c90a3611349298f750baa174c6ad8fb71c1632d47778bd717ce39e27f1cfe30d8e174c2f890ff1c0e473417d90cb1e6a462c7248bf09fc73f8c80c91491ea5455677086d50d8e450c36b8e9709aa137436684e709ca1b2422691551eaa301c8fa8bab0be2341469b8ddb17aa361414b909917d6173c2e88d9118813d568a186d71d2e137436684d50d8e3dc436982cd23023cf48ac8bf523bb1b4c1be91dca2ab1b1c8a186d71d2e13540c184dd0d9a139c27291811ee21b4c364851b089a17fc91c8d5b1c161b4465a836d057a00fc5ff8d3300d245540548f549dc33a5c3639143242a1b5a74bce230d91450e8a185171d2e11ac7c284dd1dc2321c2488d0a9d2f450c74b91791eb93a5e8bc826107e63a5c6df83e305be334274bd1811ab93d7626e8d091b7d450e366812f07ba450a724c10301223922885c51b0cd212448854f3d83ea1b4c7b886c9056207ec0fe86c71e7a1b547ae9215242d3cf661081f50da607a436882b305620aac0fe86c720421b5c79e8e9718853c6e78d8f849f6b02447da4f1b8d8e331c78d8f5b0d9a3bf46a68f490daa165c92e83cd244a2e0c6638f5b0d9a3c6c3638efd1a9a3d2436a859724ba0f349128d4f018e492c6d88f030d91353e7ad86cd1e361b1c77e8d4d1e921b542cb925d079a48946a78f250d923d2c7ad86cd24121b1c8d98f490daa165c78d8efd1a9a353c364925d079a2cfc8fa918d20420a5c6b586d29e972fd47a58e830da640840668f0297072eac5c18d4122b238e45ff91cd09ce32d47418f330da6397c3644f4b830603f47a5525d9e921b547ad86cd1e3646cc92e8cc70d8e3bf46a68b9d030603341b49179248637c483490ab1ed6447a92ecf490daa331c3638f5b0d9a3bf478d81831756497406692430e2e05148e680691c723a0c36990210d9148968c0812f2449447e8c08fee9c6f03340a24f499eb61b3466386c7030601bc8704c9f8a363b8464f4f5b8d921b1c7ad86d5057646cc7a48f0d830603f406683691fe63c3471b4f4989ba43f27adc4dd0d9243f43648cc709ba34242cb8f5b1e92033470883cd223e3cac8d992090d8e060c07e8fa9233201a43688ea320422dd45b486d3208e3a427adc6c909ba1b1c87e8f5b030603f48cc4f5b8da240847ad86d29e3746cc07e86c703fa00cc0488fb51e361b247de844d1872414c67f8ba4a0a70fcc3638cc703061b3409783dd1e4a414c91191f5243e3c0a61cc6c70d9207f47b386d3198e033461c86c9089a3c6c8658f670da62fe468484dd0a3241ac21c9241182e3592920cf2d0da930e63668f03204242b436a50538daa0aec82951b38d8e331c0c1907f05560ab4157826104961b5c36a91b3223e1b3461c8f671f6a1b24369844d248247d48c78f03018e3a6c5fa83cd1c2530e683f82610dae0ab415591b3223e1b3412586d504be1b1c0c180fd187235445fe80c11706434c27386c91e06408468286d306d23a0c32690a11bf948267c292090d91488e16f92232171482690486cd09ba146473e922f1a12168c3638cc7030603341b482d51b4e41a492b90a51b620fcc7ad8f89028a488c36983a5230a43646775257998e060c1b480cd20d20b5492b9185028a01a4787522fa4121b3426e86c7030603f436886c921fa46625c1c6c7198e060c5d580cd06d2490c834806522f5482636486c7198e113406690ad1e06482436a4d8196762d045a18e9aa4bb1b1c6638183175603341b490691fdd3c0e368803f23ea474c0c1836d01fa0464781918f1fb52eae1b486c70d9e47d45d5925d16fe360436986d520421b225d5c6c723ea1b3c5d582df17061b5c9178fc51a86415c3694bab97561b1c8fa86cf174e1b5c92b8d4109ce139468283c90daa318c2f88cef0d912eae36982cd03760da406681f517560df470f525786d2033492b8f8097071b1c77e8df09a870da4066818303ea48bc7b380331f8a0244364811908fa392428d8d42a29345e436b8efd1f4a) (ReplayFast.packedGroup 6 0x343431a921521c23c3463986cc9a1b1b243008def0d96450c2ae85e1220a34347538cde9a1b1b246f786cb2286408436a86c7221a01bc0c186c90c0234348828cdf19ae39426f7c4871bde433c6dd86c8a19f3e2c8674ff38daa43747f951298da6157433491289777481c90b4bb9890e060c3654e03889a380a5dacbb517722eec6c150fda0fa43f27d9c6d1044e3eca78acb43167e3c5436b52278d8e0fcc9134bb1976a2ec46275187a30e370c75b4e478bea17c472386d10e5a392a8ded1bd0d8d319e8e98c66a3630ba48d88ce2977b2ef43634da99b521b1a85accc7216936ae3278daa97c32f843634cb19a1232c269fcd3f0d8d38be7178b9ea22f0f548d891169b2b365436b4c1198221b1a6e5c9011b95497e4648eb124bd461e8c38d9323623fa2667cccf0dad471e8e386d69e3f3c7c36b4cf599ea1b5a77dcefb0dad33f667e86d697ef2fdc36b5043a0861b5a6d1cda30dad32c665886d69a13342436b4c8da3623232728ce510dad3e368d88f8ca46f48dc36b4ebba3623aea6e1d1b11b8548168d892049c2f385c36b5125a24a1b5a934d2690dad417682e86d6a15f42bc36b4c15a36230528d6d1ad0dad33268d88cc89d0346c47405233a36248ca7a2d1b11e89430686086d6a42b485436b4d0d9a1a1b5a922d2450dad49468d892509e0f3c1c36b5021a0421b5a8cbd1970dad47ae8f586d696ef2ddc36b4de99bd21b5a7c2d1b11f0935768d88d5ca12f425c36b5095a12a1b5a7f3cfe70dad320664086d6a0bf417c36b4ba197421b5a704ce090dad441688286d6a19f433c36b5219a3624862893d1b1224d2dfe8d88b7e979346c45e451a9a3521b5a889d1130dad45b68d8916ca26b44d436b510fa21e1b5a876d0ed0dad434686886d6a17342e436b4c59a362316282dd05b0dad402680486d69827304c36b4d839b061b5a744d1b11d11475631086d696f316a436b4ea78cfe1b5a7c5c4e70dad2e7e2cb86d697b7182c36b4c91a3623242642c6230dad3d9627286d6999f165c8e34cd78a36335a8e3d1c7089a1b228e3d1b10c2e471c66784870cc63d9428d86c89ecb380c700850b09ce139491f90a70c963d9464285eb0bf61b22667cccf0d9137963698e851bca2f6a5cbc5630ac234a28dec6cb1a1e46f45cb8b9f18123e5a5cdc6cb03060d045cd811d1a1e2e5c85a8c091f1534461ec8d10a3cf14643644c678da21b4c6ea89e3139a1b34678913d1f4247944808c6723ce31b46e88ea69e3f01bc77d8f1f0d9946c636791b12302485c36451b1a362474c5bc86c723aa1b547d286cb090e49943418e230d9146c636391d522761b428ead1d50d913066365803918312ef615e8da8a16b2cdc7948bf09d9740641898ecaa3ab47543674cf58c2e33d2634ca1d120223246158c652186401c8df89cd13c6452c7168c69216a28cc6708ea11d6633147d08bbd23ca311c51d91b1203a31b462a8ead21ce3a9448b8d1d0a423a6262acca918aa362c6cc8ab71bbe31148c34daf8d8e125c2409198a3ab124485791d51b5e2f1c36985970d9a474c0978daf16f21b1c24890790da211341de921720ba45bc82d90c1221e46bc31d8cd91b0e42cc0e3926d228a3c226d7d1d316f21b1c24890790da211341de82bd242e4174857916f230246bc793863b0d9a36bc36990b324da01a40b38b46a3ab11342cb8b790be240848ff855523aa484c3698cd91bda459c16b8491215e45bc88481c70d9a451476f5227998e489c59b8ef296730ef416f8b390d9604047d44b798d9e2de436684dd242e1b227d4c6c70d96060c7d4522da45a23244a08eb3198945e663a8ee696f32de4174812f22f2306c36a5179a2f2405c36586cf24b6165c23e86d10be21b24367844d18923a5292dc6cf24b62de41748f8722f2405c36586cf08fa0f6c2cb86c703c21b2483c8dd322ee32dc1be9119038e165c2738e3109ce43cc82d912b20dd446688c90d524a932de8e9812f16762d0c034917a9b471b3c26e90ef8a2e380280bc6c723a6405c7c390ef166e37ea877c6c922f2474c0c190170d9e165c0978f8706fa0f6c1748b79178e113487786d11b46124465b836d007e36ec8b781030a36417433e905b1d1e3084860910f1e42386466c90bf1dd23abc8b990192196085463d8fe5224635d463f909d1f82191c6a38d19226d45be3418dba9f0f04bc1ed82e916f23e1c13086cf025e1b4c1748b7918361b542cb916f1b1a1b228b7c55d0da544661748367223130862f98e8ea1ab07846e090d523b937363648dcd0d9a1b3c7c28c2109ca139c8b791811b3a3bf45ce91fb22861b2c3008f010b2e408467786d11dd6473c74e904b06ce30d465a83e117fe3d449218ff51f6a3bdc8e490cb1b3e3d1a61ac6cf17f2121420c8c3521ae400a780cc212302331c6e686cd1dfa1b5415d824b07923c04921912d1f6a33ea610c6cf23f6450c3658f3f0a361b226e6d1430d9e47ec7c286cb09ba145c79f4e59996a1b5a908c12b242147ee364844d0d9d475e369901b23ae47741ec81c723f5450e8a186ce96832d0459e8e591b9a38428a1c6c7228630845e886d71d2648e436891f5057a45cc871918109ba1b346938d4301b20f847194d43a4721b447498bd10dae438c26e86cd23021b1c15e917323a647d48ac8bf4a1c7388c3644d1fa3a6347c7f74f1f8306)))) (q (q (ReplayFast.packedGroup 6 0x387c5d180cd062937968a185550922368c1f08d131f2218fa7cacb9d07c20cfc3698f950da2498477e82bd0e46089c6f28ffb1e563c5406f92009b471b342488da2a28749948a186cb220a1b4c6a584871b462d4c3664d4ba4ca1b1c6a591430d96333c89d8f070da1352e6a591af20ba1b22932d2650d9a1b1c88291890d9643b4369922d16a644ec78386d0a45b333c5a95265a3121b2c2438da2a1db462436584870d8e43b4932922d23121b2c6cb92371a9632fc5538a9721da287c36a86c71b2a240445a8c651dae430c8038df31192313452d910513c63acc6e58ec123a23a7c841913b19ca1b447668555146643043645265a4ca44ec368522da3121b2c6ca8901116a365c6f9922ca46f46243658487246e158c2b08e591b761b22876d1890d96121c5cf90ed17b648dc8518b96a1db43b4368910513c646243658d951202365c4e686d31d9237546e88a5b199e33c42438da299e322d46328ed70d96430c80386cd122e33c47af922116ba3e6c7554dd1a1da273488289e323121b2c6ca8d971be622d463290c312023b5c80388c91d66372c8a591e91ba2333c2438a5b1b462a5c36986d11baa278c76489cd12021b3448b8cf11b123aac7d08ef91d9e3a8476d8c4718ba47e4636894122c9365e88286d31b2e1b248658e010d8e462436590af22761b442aa8e551e62355c84b923b0d9942be88286d323121b2c66786c9090e355c85786cc9b2f1b1c88286d31b2e1b446848d970da21b1c5cf913a9a1334243639105238e1b4a684c6cd1a12324c708913b0712071c36491070bc2179c65885af1c11471e36891c72275365e6cb8a331c0246243658d951202121c45a91050da6155487691971caa49946358a97190a355c3668915211a37d48c184a5176537d6363913b13961b4c72a81c70daa33940378c6b2166287c6328ed7189a296c6fa90dd1fe638ac8118b91200e3d7c7bb8ec3244247446e389412279365e6cb86cd23121b2c2438da29b2f365c6ac905b0bfe1b226acd1050da635646ab4e018d8e441436991890d963a0c36a83c91c0244148c486cb20221b246ca86d31d061b540378487231e380488291890d961b246ca86d31d061b54037848717422e1c8c08dbaa31f1b448c78f8f24c62fd45c3cb8722ea3ce25d0d011174244148c486cb1c021b343698e830daa01bc1c28bf51f1e012480f90191dce0d546fb8d4b1b493b9e8c486cb0ca6155488286d31dce3e9c5b08b5f1cce3884775841117223934858904924d23e2c72c918321a2396c8fb8e78a03f4414369901117422fd48c486cb1c021b3474186d500de407c7758cb319b247741aa8df71a9636925d0c555220a462436586d31d061b540378ba123121b2c88286d31d0606bc36a4ba197423182700d1890d961b2424390aea2f31b4c0f09178a023462436591050da63a0c808913b0da140468c486cb20221b3464984870a2e3802808d1050da646243658e830daa0a442aa86c900ea430480891050da60f848f55011a08e40428c4d1890d8e1b4487686d5242a485c36451c79ffe471c6ab5189a3121b343638b8d220a1b4c66380cd1ffe42b436a8ccf1aad46262488da2971b441436986c7171a462436a8b9f16ee2e34863910521c23d947c590a70bc6250436986d11baa28744e689e323a633c446489011856324c90589170daa3f4c7af9221229638b42488f651f16429c67a8ec914b644f47d091e51d9e3f246238c1f038e1b1c01f83731db6391c54b8bdb05fa0c1c8848d6ca1c312446dd86c8a18f12446d186cc971b1b1c87686d5242a485c3644b7796ee43b436a8b8d0922431c363818300d61b245dd90e0a18f368c3664b778da22ddc5cf90c722721b1a5bbcb7723a61b1c0c18b8d00d240dc36681671c6e0f34912915896ef4414369849116a6368c3664b8d971a43b436a86c7242a12446dd86c8971b44143698b8d06fa1b1c8e981830da20db401f91050da607845bb80c71f8e060c01f84911a96198c66786d500de36b478f82c31a4a417c6408b79247d3f1e7e386c723a6060c77d86cd204235227e3c6d5173e3f1c3668d0919262d025bbc6c70da6071c36986d103c22dda5c6c491171a1b1c0c186d106da00fc88286d320b234cc36391d303061b441b6803f220a1b4c0f080c71c7e3b641a98103024644c40e08f351aa235ca898d1052262432c70e8cd90d924174922841723061782898c66322621b22699cd33221e158c2b08e5923323d0428d86c8a0b31b4c36881e10d8e071c1be83e116ee38fc1ab9058971b368c3664fc7838e0f8406c8fc7065e0d5c5c6811896ef34cc63a8d3b16ed40868c786c8a0e31b2c0c180c120e14416882855d0d8e1b44248913b173e40846678fe70d96450c81386c8a043441436386d122762e7c248855d20421b243008cef0bda17cc8158c93211a3ad428c90951826436c66091011b9a2df2815d0210d8e1244366902b1b9a2d4c894502b8d9a0f842ae91050d8e1b4489d86c90c0240845cf84910cd240ac83c91a1226a3c9c90e924717ee3db45de50db8da2436c8cc5021a20a1b1c368913b173e409c3645105a20a1b2430090210daa42ec363910d177601bc6f786cb03060f2487086cd0d921b1c81086d500de1574821913516b54416364860120421b5485d86c7221a2eec0378def0d96060c8a19105176a) (q (ReplayFast.packedGroup 6 0x158c36490f1249931668e983bd17d20b5c62c925121f60f6467681c70d8e34f45fa8d39019605345c08b8b0662426c30390b31b5e2d3c6e28e8b207e38ea5fac3bd17d20b5c62c925121f634f46768bf518ea1b24844844d0d9d43ee8e990faa113475416b91d324a241fc8ff81ad23761b2c5f483d919da0ef48448dab071234c406e909a9b5736ac0e391ed04ee1b1c6d78d130c7e15949308ccb1dba32541b7838721963fba5f4d0b117d21b227f7cfef0a4240b27f7c6cd1fde47b472282791ff13aee5538eba9b9f47542c78dcf0bc133b636786d323aa2f1c3644ebda3aa2f1c364508f8922423c75e81e119d9423e0e38bae9a630e2463d81c703c634c2906d20d211d3ca63658f29199a331c7ff80cd166e1b448b88bc901fa2e947e290311bf6401463b86d497931b3c66686cb198e03348b88fff0da22cdc1c48f2903062f248428b7f1ece3dec39a86cd216a2ffc0e18fab1cd60c341838c191fbe181c7c1907d181e2fd406b909aa10b3ffc3688ccd23aa14dc36580cd22e20e240c18555210a428478283011b6e181c7e88db30c6239825e4cfff0da233348ea86cb019a45c45e485551c5e47fc22884531aa9303e39a8cc7019a060c0348c0f028a0e540be91e723dd3f7e66380cd1fbe34d41ca921aa00b15548504ccd8d8e3ffc3688ccd200a1b3c90986c8a00b331c80283bd1f521b2c3638183019a0f641308e8116d601a4812814516ea2da47068281054e0a6c0e280a3006642d25b5c6c7198e1b2c7d48b6b200a0f6459b826124a2460416b83bd1736344488b8e8116fe1b3460886cf03063e5c5fa91bd01fe302460c80391ec2424478c829f1fb92dae7d48cc7200a1b2c3638b371e520b5c1de86cf1ffe1b445b58fa9198e401436583bd0d9e1b1c0c180cd208a2cec5a18069181e05148c0918523cd411666686cb1f521b1c7ff86d1208a40145bf86cd244e0b5c1de86cf1f223e7c3649077092242f25b5c3d904c22dac7c88fbb0a9a489c2488fe09f771b4c1c48f7b1f76071c166904d16cd2dae6638183019a01a43648b6b028a1b4c5ba8b691c1a15349188cd91f59479e5bf86cd23ce3d8c66e4f9fa08a41f426d85591f3d40163679005224933363658fa9198e1b1c0c180cd0daa475403783c90576333492c8145204a2dd47f682af19793ea63678fa91b2e1b227d4c6cf0d8e331c7ff86d10d96060c06683bd1e522cdc2aa8fa916762d0c0349025181e470c0a291810d9a2dd47128d3f0b2a16646188db90d9138960c18e251dea17c47788e531a561b527d4c6c71ffe1b441de855505ae3ea48ea85f122763a3c3644d3f8daa34fc8ea4e259d1e1b2289dc3bd05ae3ea48ea86cf20fe318c2ca85990d9a30c492891811b721b227c8c6c71a2a3e4460c8d3c9f531b2c07e8fa8999b33343634e0f8da60b5c7a286d524a241fc70786010d912f3e3698bc70d913dc6364847d1ee22f3c74a52338d96060c59c923304ca40c2646ca97197e32327d2c3c91f49475636391d522761b428ead1d51c4a1b2c32985551ac23cac36a86c9242e46047a251d58aaa389436586531ac247543674fa59f4a451c8c090ef0d99389671286d523a60f043638c85228e1b32642c6cf0daa474c3638fa52302321422686c8990b124487751d5a3aa32147384e258d9e449422686c89b2f11346cb4e719ce2449289ec941227943c6368803f02d2058c8788f2306ee38928e1c12f23854496363912517721b1c83c86c8a24b44946d18d4b0d8e499488286d317b6450c36580cd1a4e1b2c8d18da30d8e499488286d30d92124401c8bbb215a1b5485c8cd9038e2e745ac90df2166402c5ab8c991c75349e69390651f5e46048e98f651f161b548ac814d22f617c45fa83cd17c601948048bf91e5e0f848365065a42e1b2264ccb6319313ebe0668faf20ca3cb46a85143a286485c364514397b6468c8a18f7f190a194c2438cfd1f1639642088fbf0d912f6e8d18bdb224a368c6a586c724ca441436986d123a639dc6938cf9173e48449328da30da23774095812d027635dc7f84ddd8e12441436992651a961b1c6d186d123a6449473b8d2703be37747ed806517ea34f406c8f9307c2368a7c9cf931e5e0bec17c8b7aa4233fbc908806917ea34f406c8f4f1e5637a488483e3038e0cba8d1c5630ac2396490b86c8a4231b1c7f7812d1a4e48446bb8ff099f31b5467c806f07923ebc9088ff097b744946d191430d8e49945ed91a30da2474c15e9049235a441436992650d8e368c89291432346412477f51ad8d96121c8d6864f20e6317c2b085dd1a520f3485191a91ffa444c806814a9ffb1b540958ffd18f2354277fc6d1007e077c73b8eff1a3e1b548c091a6a3472f6c8d15049a2861b1c8589049030649a47c586cb214e46b2892cda32286352c3639265220a1b4c89290b1177239bc9348f8b214e060c3658e850c7e18f48598ec6a24b352c19f91050da606f46d191430d8e499416683e1224a12447ca86cb1f6615546f28e170d962e7436982cd1e560b6416d919d2212387477e8bf100662d347e14e179a2618fc68a8e17240e485c3644e1787c20cfc7c983cd0d8e44943658fb31c2e3fcc1e4917d217240646748ee50b7a44745d64de59b46441436991430d8e4994166912509223e543658fb31c2e15545ce833f037a3794795919d2212) (ReplayFast.packedGroup 6 0x334363818305be0ef43688f3b23323b6483891bb1e6a040c7a08c8318f644bc8c08db516c62e228e1d1d30d8e470c3658b3719220b7c36792330d9a42c48c086c9092236e2858cc9123a61b1c8e186cb166e0b7c8588b392062421c5cc83bd2431470e64886c923861b4c3678f8523aa2f1c36a4f718d9e1b242268f7119153f3628d8fcd1a0d470e36486cf238611f42268ca1224e1b3491d92492126383c3318bb119ee3a242508cae9c1f3e14367844d1c1e475436a91270d9a424c7d1911b178e474c65d82df077a478490b91f117c20d440f091d707b247749068d52a24f470c367851b1f0a475436a8bc723a632ec16f83bd23c2485c8f88be11c1e0d441ae90b10d8e36048938b5322f232e48658c272199485e707835119760784367836705be475436a90b11f0a474c1de86c70d9211345e3921717c2472c7c291d319760b7c1de86c9242e2f84367851b23aa1b545e3844d0d8e00d45fc8367216243f468390930b2a40d47d18b4b1bfd472e3668d81239645e48ff804724c1383e6ae92170d91470e36491d50daa1b3c74186d31f0a2f1a930d261238532ee36786d123aa1b547c283bd224a0b7c65d91cb1c1e41445a94e0f9f0a04bc7074cbb8d92475436a86cd0a2e1b447e68d079f0a341c65d51d5a3aa1b3c7c29125185e1b44364851b1f9a32ec6648d070d9930be367912505be1b1c03783bd06ce0b0c61781b11e8a07848b0915c9e8b1b3c8ea86d31f0a2f1c36451d58d9e475422686c8a3ab475409786cd0a2e37e28ead1d505be3d125e7cf85179d42c636486c70d9e060c36590b10a361b3c2438e029f0b1b3c7c2912496b31b441b39260a24b3244892844d0d91336666c8b590da5446e226911a96b3071c5ac4d81825e360290dc44d22492e265c4921a9d13124428b84aea42f460490b4c9187b20b5c64883bd1d12460436784911d2a1b22648cc9123aa2fa436885f10aaa0f641de82d70d9247547478ded1bd5324624886ce9bdb47546f68db9230232425f4cbe9230204bc36786cd092236e43644be997d2474c4808eb91dae33b46ea83d9038e0ef452d91d50d8e0b5c65f8f4524a2287483f8c591ac6456c61186cb116e3ca48cc80cd092e0dcc81188c90d9e25046b3900718ae3acc8df91e9198a42dc7eb86cf23aa2f1c3644fd793c63f5c74f86c9089a485c7f591ff23c6105c4e683071f422a5c8f28ecf1f923a846238ca9240a461c6338d99218a316a611c48119da3164116925120fe071c8ea8c23071201243678c3b178e1b2261dcc3b1c561b242268d70984749448ea8c230aca37047758ded0d9137063648dc11846159463e88c924a241fc8ea8e8f0be236a43678c230aca47548e99039185a17fc301890110723ae476b8c7d200e33b44a091bf1f461b1c62c8b3d167e3dbc28d8e031d92212492f4ec999da37044f191d524a241fc611856505ae3a3c2f88ec91baa3d1450e89cd229638b45198ce10be6456c62c822d18020f640e38a5b1f4241848f28a3b1ad242cc8818ba91f1935a671590cb1fd612846b48fe118163aea6d4cced0d8e278c76489cd23a6240441c8eb91dae401c8ad8c59167a2cfc7b7822d1ac630045f482d71e8a071c8ea8da916aa212475891e91fee1b3c59a90411b9e3e8c715908f22063e326e0d2510d9237043674c2399da316411686c7007649448ea8c230aba326c7138eeb1bda1b22611cc23182a2ff46768c59045a1b1c01d925120fe071c8ea8d3b13c6474c4808eb91dae31f48038be9077a308c60a80c517fa456c19d86c718b233b4116803b1802494483f82d71e8a475485983872206366c4e68e271d923bac16082c91afe3d5c48a86c91ebe37b4910856119b644f47c68301192d34ee69d86c923b63bb47138eeb1e16111c8a64c23a2b60cf419d86c718b22cf459f8f6f19da08b401d8d6323a6494483f82d71e8a287448088391d723b5c6ea81c714b6078c0238c2319da2ccc62c822d24a234c475e86ce9847232463e90071846078c363822d23aa157464d8ffb1dd637b43644c2393c6308c64a90b3070e440c66c82771b361b244248a47139a3fec7648eb11dd60b247698f2323d23fdc2f38f610ac2452c2268e3d17b238b44a18125169e4544646515b99da3164116925104ce41fc16b83d9038e1b1c8ad8daf0712343c84d86cf1caa03742488c7b191e34c47fd8bdd1eb136be8ad91d324a20b5c5f483d9077a36bc6898d9b22da0dcc45a906719da316411686c700760b5c8ad8be91b5e0f646898d9b22da345431f85651c4e3bac2b08c511d16494483f8f45077a2f8c04a8bd9008e30540628d2f17e5419e833814718f60c3c54b8c6897b308b40e38c951c7a336425c85e70d922f647a1516d85ae474c8ad8be91b5e0f646898d9b19da316411686c70076494483f83bd192e2a5c5f9916d019a22d4634cced18b2011c0f191d317d236bc11686c724a20b5c7a288391baa475465f8ffb1dd60b041648c690aba37b43644c698d8e2cf459f8f6f1ac6300483f81c714b647546118c95070e0dec66c827b1afe179c364884918d241044a14c979b5e1b1c3278b4f1752325c3148db51c4e3bac765515b99da316411686c70076474c928907f05ae2fa41ec81c7077a1b2c8cc80cd092e0dcc8ad86cf17e638ec5ab8d1323fa049c5d792031752411c16582d10ac2))) (q (ReplayFast.packedGroup 3 0x11f483c83bd23861b440f08b591d521b3491d84d91e3a424c1a8901b185a33641848b889d531b440f0836705be3e148e983bd23863aa46318d811c5231d477582c11bc236d42f38f571d96180c2fd8c0d16e53a0e8928e830d923de47b88e7316a61b325e7cbcf20c52cde7c291250d92113428d86c723a61b2c59b8f3b20c617c465686d320620b7c8e182651af20c1c601901aa063474c36586c7166e470c8188f3520e22e946148cd4a0c71b24226912523a60ef436386d500de093c83191250daa1b2422691b0a0c71b2c0c18b37019a0da48318fa5028a40c47a68d7b0352403c8c98e5c9e774494365836923a6) (q (ReplayFast.packedGroup 1 0x486c367912523861b248318b37179e3e147e686cd18062d4a7c2cf85224a418c59b86c9089a146c79f8bcf1d06474c6fc8d5d07ce0fb4827850b0d8e) (ReplayFast.packedGroup 0 0x6cf0d92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080000000000800010000000000000a0008000000420000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080000000000800010000000000000a0008000000420000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080000000000800010000000000000a0008000000420000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 58, 87, 101, 103, 156, 175, 219, 235, 250] 0x4000800080000000000800010000000000000a0008000000420000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
