import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ea1d432855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622bc5588f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3646b897)) (.fork (leaf 0x15e2444788b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x5602c)) (.fork (leaf 0x1e62d459893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e891) (leaf 0x139842))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x11b806)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e6354698c3)) (.fork (leaf 0x12622c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da39471865)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1fa2f45689d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x16a2744c895) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15229c52889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021c434831) (leaf 0xc758730c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3983b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd219422825) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1a224446889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12620c09803)) (.fork (leaf 0x17a2d452895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xc05792f0)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3646a855)) (.fork (leaf 0x15623c45883) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c4568a9) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45b899) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xcf597242)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc33837) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2fc588af) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1b62744d81b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be35c63897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c62ac51883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xbc5712e0)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e635c69853)) (.fork (leaf 0x19224444809) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239462865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1a233c668cb)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c6589b)) (.fork (leaf 0x1ae2644b893) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc5a899) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1d22c454889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0xcb58f240)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x110619430))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822f45a8ad) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b859)) (.fork (leaf 0x13625c49883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xc3d802fe)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e478881)) (.fork (leaf 0x16e2d459893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ee39c63867)) (.fork (leaf 0x1c22844f899) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746689d)) (.fork (leaf 0x1b22644a889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45a899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd2d9e33a)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc39867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1762744d88b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5583b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x6a054)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728a9)) (.fork (leaf 0x16629451883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb956b236)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c69893)) (.fork (leaf 0x18624c41803) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822c4578ad) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca38c62865)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1da394668c5)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c6989b)) (.fork (leaf 0x16a2744a815) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a452889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x120890)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233464851)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x17a2844e89b) (leaf 0x134838))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x340580a012223846010) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d452825) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11e88c)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2444688b) (leaf 0x129822))) (.fork (.fork (leaf 0x101147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456891) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1de39c71867)) (.fork (leaf 0x1822844f89d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xb155b2b4)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1722644b889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45a899) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762bc5582b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd159b244)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e434859) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846e8a1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11d80a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea354698c5)) (.fork (leaf 0x11e23445883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x102145) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c457831) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1ba36c6a8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822e45b899) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762bc568ab) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xcd593242)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043e841) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d2394718a5)) (.fork (leaf 0x17a2844e895) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b859)) (.fork (leaf 0x16a2644a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2e45b837) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11f88e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c698c7)) (.fork (leaf 0x15a2744680d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7)) (.fork (leaf 0x1762d459893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c48821) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xb5563234)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3746689d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce19431823) (leaf 0xda1ac32863)) (.fork (leaf 0x17a2ec5589b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xd4da2246)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21dc39837) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc5582f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1762744d893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5589b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1762dc59893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844e821) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb8569236)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c698c3)) (.fork (leaf 0x18622c41803) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea39471865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1722a453889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf61d439853) (leaf 0xc8589310)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1a228448889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2d452895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a472869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10c16d) (leaf 0xc157b2f4)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3646a855)) (.fork (leaf 0x15626c45883) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b454831) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14227c4e899) (leaf 0x13783e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1ee3cc738e3)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13225c4a889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45b839) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1762bc558a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x122894)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43b869) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45788f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4d893) (leaf 0x133836))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1de33c5788f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x12223c46889) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2d459895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a473869)) (.fork (leaf 0x15a2a4528a3) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xbd5732e4)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e636c69893)) (.fork (leaf 0x19226444809) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622bc54831) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea39452865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1be36c678cb)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c6589b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc5a839) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x121812)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x13a26c4681d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45689d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xc4d82302)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44888d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5)) (.fork (leaf 0x16e2d459833) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f891) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xb4561234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22844c889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45a839) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e638c59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x123896)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e27c4788b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x73066)) (.fork (leaf 0x1e62dc59833) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15629c51883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xba56d236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x13224444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1de39c678c7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13e2644b893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19416825)) (.fork (leaf 0x1822e45b8b5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a452889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xca58d240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e234466891)) (.fork (leaf 0x102a03) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2bc5388f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639471863)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13625449883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xc357f23c)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2744688b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4e821) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb255d2b8)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1422644a889) (leaf 0x131832))) (.fork (.fork (leaf 0x10aa13) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63cc71873)) (.fork (leaf 0x17a2b45588d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd1d9c336)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d81b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14224446889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xbf57723a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x15623445883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10d1fb)) (.fork (leaf 0x1622bc48831) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15e2b45582b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xce595242)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635469893)) (.fork (leaf 0x20220438861) (leaf 0x12781e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422744681d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xc6d8623e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c69897)) (.fork (leaf 0x19a2b44680d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x4e01c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e899) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xb6565234)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xd5da4246)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21dc39867) (leaf 0x124818))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2c4578ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19e2444788b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x5a034)) (.fork (leaf 0x1762dc598a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227448821) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb7d68236)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1e635469893)) (.fork (leaf 0x14622c41803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea394718c5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2b44e83d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1aa2744c895) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba15422815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1622a453889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16228448889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x128649276))) (.fork (.fork (leaf 0x10a16d) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235462855)) (.fork (leaf 0x19623c45883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc4c839) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762b45582b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x122814)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2c45782f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17627c4d893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e636c698c3)) (.fork (leaf 0x15226444809) (leaf 0x128820))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea39462865)) (.fork (leaf 0x13e26c4b81f) (leaf 0x115623444))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1ba36c668cb)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c6989b)) (.fork (leaf 0x16e27c4c897) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee19c1b827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d22e454889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xcbd9031e)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x17a2744d88d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822f45a89d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a625c49883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xc4581300)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744888d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x14227c4c821) (leaf 0x138840))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11a804)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1722844c889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722d44c839) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x140850))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x123816)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62744d88b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x15e27c4788b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x72064)) (.fork (leaf 0x1e62dc59893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0x1c629451883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb9d6c236)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0x18628c41803) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc56891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ca38c52865)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be35c678c7)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a452889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xc9d8c240)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c234466891)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422744d81d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394568a5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a859)) (.fork (leaf 0x12e25449883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x15222414809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15a2744688b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x1622b448831) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee39c71867)) (.fork (leaf 0x1c22844f89d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb1d5c2b6)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b22644b889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x20230440841)) (.fork (leaf 0x1822e45a839) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd1d9c244)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2e45a895) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11d88a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x13623445883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x109145) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1e22c457891) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45b839) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x15e2b45588b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xcdd94242)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043c841) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239471865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x16a2744a893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc59897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xc658523e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19a2744680d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xb5d64234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13e2744d893) (leaf 0x107607262))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xd55a3246)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc33837) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1b62744d893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e27c4888f) (leaf 0x12b826))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6604c)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14e29451883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb8d6a236)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x14624c41803) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc568a9) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba354668c5)) (.fork (leaf 0x10e1bd) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63746d89b)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1d22a453889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x120810)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x1422744d895) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a22c448889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x16a2b452825) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11e80c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b23544a855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1822c456891) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d239c71867)) (.fork (leaf 0x14227c4e891) (leaf 0x1378be))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1422644b889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd0d9a244)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43b859) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc4782f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846e8d9)) (.fork (leaf 0x17627c4d88b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x14224447889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2cc52895) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2a4528a3) (leaf 0x125643484))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xbdd742e6)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822c457891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x130830))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4688b1)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x121892)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f841) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2d45689d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xba1540e815)) (.fork (leaf 0x1722dc4b837) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11f80e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3646b8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12a824))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x85)) (.fork (leaf 0x1762d4598a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f891) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xb4d62234)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b22e44c889) (leaf 0x106605262))) (.fork (.fork (leaf 0xce19431843) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xd45a1246)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d81b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x1c629c51883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbbd702de)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x15224444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc56831) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227c4d897) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0x16e2644b893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4778ed)) (.fork (leaf 0x1722c454889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0xcad8e240)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a233448851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e639c718c3)) (.fork (leaf 0x17a2744d895) (leaf 0x110619268))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1a625449883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xc357f2fc)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44688b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f478881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844f899) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb2d5e2ba)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1722644a889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xde19c27847)) (.fork (leaf 0x1722d454839) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2c45688d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd259d338)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 9 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c234467891)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2ac5382f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16224446889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a472869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xbfd782ee)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x13623c45883) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c457831) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc54839) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63d479873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xced96242)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b635469853)) (.fork (leaf 0x20220438841) (leaf 0x12789e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da394718a5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc678af)) (.fork (leaf 0x16e2bc53827) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xc758723e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x13e2444788b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x4f01e)) (.fork (leaf 0x16a2cc51833) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744c821) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xb6d66234)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x132834))) (.fork (.fork (leaf 0xd619431823) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec5983b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc558a7) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xd5da4346)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8464d444d864232621b4c3691925112e1b48c9088930da4647444786d23232222c36919150dce1b98c7488870dcc639444186e631c221fc37318dd10f61b98c6c8877002c632443986fe303221bc37f181510ce1bf8c0888630dfc603442d86da2faa1bbc37717b5109e1bb8bd886f30de45e6439d86f22f2a19ccbbd073a0ce45d74421873a2eaa12aca7504a9042e53a810a883f23645aa88dc8833283c26386b2882f2a3451987ab12e91056423890111ad101e3218b150c810f7e2d9864087b7191c2cf85f887a715d42bb8a9c87a32a2c3c8898712b90f3e3c889870f850f1e0658a7e878736040008d82878331dc2d38c78877f1b3436786d10da60ae41ddc82b105a2a721d9c2250b7a1b02016ca7f018e00b4066438180de01a21bdcbe317ca0dd62648a8286e731a415f8c6a86d3321c2df8c88866f31dc5678c788663328c652813f827e17745404321992a0b0c64b409b81362a1205dcc5518a6309c5648c28816b30f405a8c3e8017002c6278c3d187e0c7c005837d06fe313c05d8bfd181a307c005837f06da313c05d8c51186a30dc6138c291836302c1d98bfa863f30445638c12817730fc61e8bf3157a2fd2005c3bb01760dfc607837d18020dec5f8837717c20cc4190833706d20dcc18f800b1e8e3d145b8400b80162dfa18fc31f17190dce1b98b9686d30da45d24337866e2ed2190c32117890cc61ba8bd281770dfc1be836d06ee0de46118c251822304c6068bfd17fe2fcc5fa8bed17b62f3405d833906622eb45d78ba9173a051c5cd40bb977a2edc5dc80bb07010eee1bf837d06da30e461d8c2718520e7c60f8c0d17fe0ece5f58be315722f921cfcc29184e30445618c12873b0e745cc82bb17350e761988b9c8703154453f437f98060b04602437d86da0dec5f7436d86fa0dfc1b6833906622efc5e08bb9175a2ebc5d48b9d02862e6a1bfc379179d0df61bb8bdc86f70dec1bc837517a10dee1bb8bde86f32f1c0018bc886ef2f5415e8bd686eb0c841b68bc286430cdc1908bb2866f0da419b8ba286d30dcc1b48b9486e70dcc1ba8f451e862dba1bac00b16f90dce18f8b8a86db0c8419c8bb086430cdc1908ba0866f0da419b8b9286d30da41b68f431e822db21b6c00b16f50da618f8b8886730c841988b9e86430cdc1908b90866f0cdc19c8f411e7e2daa19cc00b16f10cde18f8b8686630c845c78331066e3cf479d8b66866f002c5ba4331863e2e0a190c32106623cfc79e8b688663002c5bb4321970a0c7e53c8b80801729d45b9400980122c2400542ef80122c1c00542dd80122c1400542d580122c0c00542c780122bdc005400780122bac0054005800a2ab400342c3800a2aac00342c1800a2aa40034003800a2a9c003400180022a9400142bf80022a8c00142bd80022a8400142bb80022a7c00142b994f629dc54c42b794f229d454b42b394ee29ec54a42af94ea29e454942a1801629cc004429f801629c4004429b801629bc0044297801629ac004428b94ce002a144ca6300150a1e522800a84ff290c005427d93a2002a13ac91d001509ce48d800a84e32464005426f8f82001a136c7bf000d09ae3de800684d31eec00342678f72001a12fc7b7000d09663da800684971ecc00342478f62001a122c7af000d090e3c1800284831dfc001423f8ef6000a11ec779000508ee3bb800284731dd400142378ee6000a11ac76f001508ce3b6800a84631dac005422d8ed2002a115c5d3000d08a62e88006842f173c003420b8b9a001a0f7c5cb000d07b62e4800683d7171c00341e98b8a001a0f3c5c3000d078e2e0800683c3164400141df8b1e000a0edc58d000507662c5800283af162400141d38b0e000a0e8c4f7000d073e27a8006839713cc00341c789e2001a0e1c4ef000d07062768006837313ac00341b589ce001a0d1c4e5000d067e2588002833312bc0014197895a000a0cac4ab0005064625380068317129400341878946001a0c0c4a1000d05fe24f800682fb1274003416b8936001a0b4c499000d058e24b800682bb1254003415b88ca000a0acc4610005055e22f8002829f1174001414788b6000a0a1c459000504ce0038457000904be0038455000904b60038453000904ae0038451000904a6003844f0009049e003844d00090496001844b0001048e00184490001046e00184470001045600184450001044600184430001043e001844100010416004843f001503ee004843d001503e6004843b001503de0048439001503260048437001502fe2198008817b10c400440b7882a0022059c3bf0011029e13a8004813f09cc002408784de0012042c26d0009020e13580048103091c000407f848a000203ec243000101ee120800080d708fc0004067847a0002032c23b0001018e118800880bf04b4002405d8256001202dc12900090166093800480af048c002405581f60002029c07b00090146033800080970194000404580c60002021c05d0009010602d800480630164002402f80aa0012016c053000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x16ba290ce171c59075e11e82b2836729f42a285070ec6150c33681b30b6e16c41598551047608dc2ee41b3950215c453e85450a0e148454582fb03ae2a241fc8543150e1f1c3f988130b8a1b2436081b314820fb20dbca8514fa2aec0db8a7f0b1e07ca384ce85058e3a1a37fca91004e00940158029006a00e40188a87006e2a04060859114fe2aec53e82bb0006138c542822511da19b400685430ae21f1c28d87f30a42204c2e285cd0b7a16dc3048a8d056608dc5478a8b05e619ec54582f307060eb448085348b833c4c37f450d8f262a2a0ebc5710b82143415985b703ae1b22383ca7f043e032a382caf507d91c0e17d83e68e0314043e388df16be172a32bc6571e391bfe32b8f1a8dfb10ac280884711b90b361668a888df726144c18a9c8adf175c2dc84f4818b293c53440c181820314270803514fa1d7c2b746f987f20fba37bc97b15191b6636c855c8c372a1c134826d0fdd182654086090c3617d2372c4bb0b0d1b865438245048e1fba36ccb110abd1a8e0d986d91505094e12986a28db728d42da89748db31b3c36446bd8a5e14e42ae46b98cda2a1c15c879115161ad617983828d471e5c54541ed950217d40f685f28d3b2a344bb8b6512f5128e0e384a28d33085c0f785f08947128c15c462d8c5a2a022f3c5e70d1213da33bca330ced15be48a84910c0114ee29d8a7c89f713ec25a4255950e2bb4545879704a914ee47685c90b19030601b8035007200a40158003057614ec0608a8f096f2a4425b8425150912de5488a81150e29f42e388ed0b9215c454184bb098216642cf82b905661e1c33644a3950e150413587ee833312dc0cc82b90f3a2272060c53b14fe03042718a8f12222a4401b8a81150e00d453e8039005200ac01380030576178c2e388ed150a07c42e481b30a8a150c2b88a830946141c2cc8551056621143d1889c8a7700dc0148035004e00e453f84e3018200ac15d856f151e2a1c53e853b11da1784542453b9222156c5408a8714fa000c28286910cda2a140fa8743150615c42cc859f0976150429d82b28adf1a645478a870ade17845424699951e29fc27180c1006e00a401a802714fa00e4542891115022a1c0158003057607d43a18a830d322a1c01a88ed14f91a662a1855b0a0a15c42cf85990aa2174451b889a859b0b3457682ce8a83071c2a0469191da2a1a2e7ca810c8e16542fd456f806a2a1c4768a7c8ab72a342b787ab1466156c2e7468f8c92193454e46879d820d5476146859502183c31085f48d073c1c2008f088cf727341c14679901e2c5440646778f562252336ca870fe22d443f7465b916e2a7232bcf1705ba3c62322c7cb10a61e1c3c245eb8c7617ac31c46378b7a25d22c8c59114f918063008a7e8bcf174451b85e68c5b078c0f385f08c3f16dc2e8461991da172a308c4ad13ed183651a85bd0d7d174642785d08c0f2a1c40b89ad0fe5181642384f7146e13f436281e9057118062ab8b1f0ab117fe5188a9c8bd31a2c34482b28b1b163453e45e78d7e225434586890f460aca2f2c5070a89074e0eb81d30d91178e2128a848bc310ac2efc7c70a2d1776480889c8bb32a140d481f08ba7074c2f9459191da16422e8c84d0565173e2dc8a330f560acc42688948b9b1b245a186c08b97140448588da8b931cdc54145c7936226e454582fb070917160e581ef057117065438a7d0a8615c40e581ef095617022e1c815102e2a722e0c2b90f1e1fba286c50d150d16be5468a35138a1afc3458689095a0acc3d289748b232a1453e81f5078e163e3a1858d8a8a2c7c2a1458b8e6e2a0a2c4c1cf0571161e5408a870ae216642cf82b305721f2c3c387f08ae32a042f98b350be114ee3d1853a8adf2a344e287ab146614742adc84f1129154654381cf09560ae413387ee8a9b28945178a9c8a931e8c402432b86522bb419545059372141457e83848a83099c15c453b913a2d7444b453784de0ae229ac80716a22012282c9b113721414545453195022a1c2f887f3042e12aa292c79314162562291c1f51509127624e8a888a432a1c2cd82b30f8a1e2c3f8451d951a12b420b41f183e22a1228dc8550d16141c25a4517908e2404470451390a60aca0fdc1fb1509143e17d8301082e2a42286c7c50a131e243f8450585e60e22265c2b909561e74406407380e6132c54444ff950211d432585fa89fb2254125889a89ef28dc35f44f5857e19f42cc859289e71984333849a89e31e9c44a44ef83f62b9c0fa44ed913a2d3c44d44eb946620d444a44cf899e1dc2274c5d7092d139e5248a09136e2992272c009149e27045168a6889a32a445038a23095d133e37484c98dce12aa259c7310e722a72258c809169a2032257ca9113fe2d7c4fd44ad925e24c415944ab9032204c15c44a7950a10940d7815103e11296543847510321fd2251ca830b3e1b3c35844a18a9229f224fc8fd12062a7224dc8a509351276230886f093722a415c44998a9a29f224bc5b91262164a24ac643166218f2207c40d081e1b1223fc0d301aa0ada23cca21141e0fb2232c833106e0aca231c301125a2a2a230ca8910d6099c43743fd87fa1aa222fc2a7054a0aba1dcc3b90719117679c8f4887870f0c6c6445b8786362a22cc3c31b11115e1e18d8688ab0f0c6c2432186423282229c321193d11461908c9c889f)) (q (ReplayFast.packedGroup 6 0x2a0401380250056000c01c80bf0062004406781f5150e141406888ed151e0aec00684b70ac219b4248875f150e0ebc1d685eb0b6e0acc3e28237121620122b0c6b90aca14042a545398a72158a2adca7d0aca1c4c2a5455189561fca25bc4d90a35034653e8a8711da03442c641f5951a271415d8a8d03ea009c0128031002202fc0678721095a16f451a875f006e2a04001800f12ea25f412c858f0f4a134c15985e905721654274423b99ba33ca0fac0350072009c0128031002202fc067802b14fa2a1c4768029006e2a042c5858d00060aec24881f50a0a15c4542859104321d9c30f86470c5a168431d8a8b139a0e0a0fac027004a00c400880bf019e000c15d890f0ab506663a18a8503ea087c3b2819883a7134c36241998a7214bc35e8b130ac10346251884709be28dc487889a819f033c53f40bf802200dc5408a87006a29f40188039000600a40158025004e0aec05f8a910b5e17242b880d10b3e2a0a068c0d1150e2a0429d84b7151d03463868a87150229f42e488ed14fe03445438a81152216bc2b881d304762a1c54085af094615c453e891103320acc2cc8a8283a72a1c54885af14fa150c2a885450ec61a6438f81b503a6141c1594699950e2a442d784ab0f8e1fca0ccc195033108ee2518a870cda24443c3823b03460ae22a8ca870cda154448886988e1b2a1c5408a910b5e29f42e488ed0c3e1c345424723951e0c1c1d687168e3721cc544470b93920e0a37cc7ab138a14d234cc7870e1608ea348c2f50df11a365478307075e1c5a30fca8714fa1f1c28087f30a8e159425545e7913e2c7444e423b8f4608ec44e455194fa128c2a88542818b1e1c11d82b909ae225205fc5e70d222a1c01a8a7d006e00e4014802b004e0aec05f875f09be187a05fc2bb0d22009c0158029007200dc01a8a7d150e179c0188025002229fc06887630c3e1374540868d0a0a1bfc15987a3017e19cc54140bf85761a442f385b1146e009c0158029007200dc01a8a7d150e00c4012801114fe03443b1861f09ba2a043468505122202fc32386990d8e1cd43a081ef0dba2a142fb871b0bae0acc3e280c5137e272c54e85c311e21fca062ca870f8a141431d80c50ffe23b43f940c5950e1f1440780c50b851c863af84d90d16183238ac50710aa237a37fca810c8e175c2ca85f68d1b28dc2d8802900560aec54684ad0d1a17a43d3871512ea262437f468d951a28dc2d882bb001e1b1c0f7822b09d21a3237fc9c907062a2a346c7150f4e0aca30fca370b622a0435f86c10d161a342f481ef04562a140f987430ae2141454687a70e29179e348861f0576000c489875f09be179a30fc691002200dc5408a870062000c014802b004a009c15d8a7f01a21d8c30f89b90a0a2a3c1c28387151a118c4e485bd146a25f44ba82590572135c39084f68c3f1a440148031004e009401a8a7d0072004415d802b00062a1c53f80d10ec62a3c48886ff0bce135c15c84ab0f3a187c3e386788e431e9c2f445ff944e17fa38fca7d0396070c2a1471d83e62a1230fca87053223b435c45e78e3a187c2f346ff8b1e137437f45d383b6174a38eca3709fa226c44a82b90f4607442f486c48e3729fc10f80d08d332a0431686990d8d1c662cd859287072a3c1c18af9070d1ad654783ad0d691c5e1c18a8e8e2b2a3451984ad12f11c3e77882d51de51a460138029006a29f401b8a810b16004401880390056009415d871715022a1c53e80030e32244c34885050ab51a462b88a810d22167c54146919226156c5408a8f0e2a1a4433d82f31516169454146919226156c5438a8f09221c3c57e86910d711c663868a848e2f00dc540803514fa162c013802500620044542870d150e00d453e803911da1632380c8ed0e011c562608a828e27068c0e085628e232b8c0f9470f85721e7429a82990705156e2ad84db0dfd1c3653f821b01a114162828a8e8e1706d415c46ff951a156c4e287ab146612b428e897f0b7216cc2e8889f0a6f06e429b46e585f60fba2e6c7c711bd171e7608ec3132e266415c44e194fe089c06841b781a229fa061c2b90f1e21ca060c90509d900460618037005200c40138025006a00e427180c115022a1c001802b0576171c061803715022a1c01c8035000600a401582bb036e16bc5488a83004e009401880c1019612440158029150e00dc54082bb000600d401c80c3036e2a3c2828a8d13720e1c4e689b115160e141808a7d002212ec2b782b30f8a214c3d28785121613822e3c5cd0b5e2a3c54885050b8e163a2e6ca7d150217240d98a828b8f1d7c3b183c68b232a1454081f50e8606cc54144e18fbe2042065ca7f1576032a0dbca8114fa162c53e8a8303672a1c47684c10dc9030e0138025005600a401a803900622a1c01b8a810182164453e88ed036e1d8c27182bb01862a3c2e385050b1e2a42061c027004a00a401a803900622a1c01b8a810182164453e876309c200dc01a8a7d150217240138025005200d401c8031150e00dc54080c10b22030c2718a7d11da06dc542800305761bfc0d98027004a00a401a803900622a1c01b8a81018216442b88a7d11da150c271866d036e1d8c00182bb001a1f1c28d87f3102617142e685b70b620acc2a8823b046e17720d9c1b3151d138653f84e10922243c30045af8b8e2a3a2c7ca8d0b7a) (ReplayFast.packedGroup 6 0xe361c68a8e8fe3257454547ef92be2a2a2fbc5f7150117c62f88a808bf317e454047ed8fde2a1a2f9c5f315011f9e4b08a8a8fcb1fc454347d78fea2a1a3eac9fb15211f0e4ff8a908013002453447c193ee2a42354c6a915051efe4ab8a8a8f7b280454847b193fa2a4233fc9f91521031e0638a7e87cf0f9c548455f83ee2a120fcc1f9150913be2778a848abb157453f44b5857a12d22abc55714fd15662af8a7e86bb156453f435786ae0d7454d447d857e19fc2db859288832a0432689ad0bed0de65a987f4807f00fc543847d15010c7e220831f18ba317c62a8c5301761ec418f8c5d0176314c62a8c5f0ada29fc61f8c43185a0de4608809b18251ec653e80db14fe30f46218c2d06f210ce608851f18250c7e3d88433187e30f418f8433187a1efc3d887bd06f230bc60a84310eaa0dec213839d0ede10845d38ab117511efe2198c3d0f6229f46148c2d0f7a0de218fcc27185a0c7c1bc47bd9822023c60947bb9c8a009c723417382e62a023dcc27904f60aba275c7ab09d51ede46b8b5311b91ed666b864f19b114962928a8a85ff0bfc15744358012108c21a40cd819a29fa233c2bb0f92123c23343df8c8e0f7a3b7c76f177510ce2198c46806300c478647b380623c2a3d8c43318910dee1bd8be68eab1d545fb47af95121e4c47b886a8f2f2a0c26287808f071fcc543478195061b44356477f9a521b54695477d951e0e5c1d882f307151dee54186cf0b3e1ac23bcce451156391a3bbc8ed006e23643e682b28eeb1f4c46c47738cba068415c8005056d1d966b382251ac91cae69b8d2915d234aa31ccdf3103637d21d8c9c707622a32293c4ab0e560ae221dc8a711462a7221bc4df09ed10b623787f0844b2a14112876514fd0e7e54282030e3907ce542820303e60dfe0d881af055d0df626f855686e716f431c436d950e05f40c587ee86d30b6c4558a8886870d0c54643378576119a190ca830d622cb435642a38b3a1aa205ac5b50d9e1b0a058c83d10720aca04ecdf3054637d2005c3370ee60c841b48377190a0dcc21b842d00160db41be837f18ca314c6338c11073e02c46098c1118aa314c5f18be5013a149c53e40b197d62ffc05a8c13182231546298bf317ea02c42a78a7e816b30345fd8c0b184230d405a8c4a885b10b460d843b017630c221bc43b017610dc61a8c4d0016319a3b9c331195d0cde6618cc10ee632c419b8cb28ee70ddc640844b08a6110e1988cac86ef110c3b98433189a0ddc21b8c368ee7318c2198c47187a30fc6308c551596314a219c377186630c41cf83798672305a1bbc339085a307219cc4330ee61dd41bb83790ede0ce23bac37b17d11dce3aa8bf88edf2edc2498bb88edb35cc0038d748ed736b40028dae8ed336ec3e98dbc8ecf39ec4838e7887f72a1c1fd8a8b1dbe26cc76e43fb9dba0e6476f403180623c242f08f0680632a2c0188f0907f63c1a018c03115211d8e79482ef1e5510e679880091e6510de2168c2108721d541be8bfc885b10dc3b1837b08591d8e3aa8bfa86f72f8c5418be506f601cc53e433186622a123aecd9f0f5a36823adc02905661f3c46b4759950628343abc5a50d511d565f984e317e91d4e6298c550ea3160c2bf82b88e9737b47008e031be637d46f38af31bbd1d2654387cd11da11b43f84743950e11dc476866c8e8311c42fd472f8b6618fa396ca8b04b209144ab472b8f1e1fe2394ca870fe61fe423a824505711c9e1fd89db07dd1c9636886cf09551c8654185a51506283439d86ae8d67130435947138d5e2a0a386c5a50d5d1bf640f82b88d7b206c543435b9d820d6c76146b994fe06e40e785588d4f19a437485c28d3321a454446838d4e2a0a334c6ed0de212aa30fc75f0b6e18e21fdc3fb0bc22a2a1f5c3eb152117d62fa8a808bd704fc54245e1943e2a0a2e4c567057116463d5889e8a97152c53e458f864e0a261a88353056d09c6138823505122a722c5c09101260aba2b0c31506260aba2adc39307362a6a2a8c829105e0ae229dca890f26239c41d8a0b0a7321ac544452f87f20bec1f8451392b22a2a282c89f0a6e225225bcec113163b0a1ccc399151d041e083832a88c72a3c1c58af107090f26542821f026213ba1e2c3c9078a07c20fac34915a20d0a0d9c8ff12122a720ccc4630709034670d88611c3902fe3348667153900a642a8512802300a45488011151e109454240398f960aca01bc8530f96236201ac50710aa2362018cf071e121a0c5088a8880572a1c25582b90f0e1fda014ca8f006a29f40088a85150e23b42f04027917622d415c402591da1bf2008c03715022a1c01a8a7d006200e400180290056009401382bb002202fc06780d1152216bc2e4853b14fa06cc54140d1804e00940188011017e033c015803514fa2a1c4768037150200e40018029057600343af81f50a0a1244547866d01a219ec1798a8b0f221e2c48585010ab60ae437f85a1056615c426c8539096d034601c8025005602fc0fa8027006a29f454388ed005200dc54085050cda2a3c0188011019e12443af82bb001a034432385b10dfe18ec1d78383151616843c58571056613640cc84b681a3009c0128031002202fc067802b03ea12440148a87006e2a04282875f006a29f44768039000603442b0852f12161f1c38985508ac300a401a8a7d006e))) (q (q (ReplayFast.packedGroup 6 0x24ac15949858ce62a0a36bc5c30dae12aa4c1c92912ff1e8c43448ef91de2a1a121c23f048620ba3cac795150d139e54488e70a710bbe47582ef0e72139a4beca7d015e2adc054497b94fa03ac4bcc071015525de7508eb691ff3a8475944579d2a39c422b48f39c963972464c75d1c7523167108e3a9187388471a48ad9bf2383a455c4271bc522966e78de28ed3373c6f447658eca1da2446cd2f1a89222e6978d4a91031c3c68c487f9a0a34623efcd051a3d11162228cf2812302446674785996e333a3b9c09119911dbe65b8cc88edb1dac4648e5e8ed71dac4628e4c8ed71d744618e368ebb1d744568e228ebb11544558e1088ab111c3b68dfa888f109c3b58de4884f1d74213844708aa365a3aec75d1ba1109e3b18427114a35723b1c763111a351a3b1c747111634c23a3c70f1102346a387c70f10fe341a387c4450ede33d2226c0010f4a203c3ef8784888b0e042268cde870302442228cca86630af4009845f070102461fd8331197101a615e809100de069c03444fb8caa066c3b9443d909e12ec15e868109b613ea176c73905de23cc4db8a1b14c908be52f8746821b08bc086425b85da096a19cc33911fd0e7619c8c43073a1d8c62d43fb867210f43878c4480630fec01848cf919e00c2478c3fb11e125d646788f092e33afc76749619d7a3b3a4afcebf1d99257675e8ecc92b73a6c75649599d363aaa4abce6908b525567218e5892a7390472c494b9c86395a4a2ce411cad24e670b8e2e926b386471649339bde3812496cdf11c09249e6f78e06923f37c4703491d88a2376a1e1cd510785246e6a983c29233349c69d49179a4a34ea48acd271a79244e67d8d10921b33f4689400b801633aa483c00b19d123fe621843c867323fc19c8c1891ff305461744399e4210e2229cf1f0871112e7908f2488873c7c792431f863e334a210c31f19a1002e18f800b19a90dde2108cba863f23fc221845308960c7c1bb8c8291ff108465f48f9884232f221ccf230871195e78a865680633c1401848f19e0600c23d9cf010f65234677f87b287f73b6c1fd48cf9db20fea3aaced70ea91d9e76a87548b533b4c2d4445b9cee116a22cce7508b11c2673987090ece39fa384c7091d15232672488c59c66230e70f88ad9c1a22ae6fb876d9bc21dae3ae8dcc88a33674228444f9b36113a224cd9908911da66ca84468ebb11543b4876b1b261d746d1476b8ed636c23b4c7691b7d0f0e6b183c2887f358421f44319abe10c23b2cd5b084d115645284550eda35643b28d688edb1db46bb48a59a862236696888b9a2e2206681887f99e21dbe66d844d998e11161988cb4887b31641ce43318ec60cc4226844518f6315c21e43318662329a3b1cc410e1f3054615437b97520dea22ecba706f510e622e84390ec63cba21cc4391e6d117622e870f0ec63cb2387c4391e690fee3878eef07f63b92387c70f1df11d563aa8eed07f63b8a3aac70f1ded16a62d48eeb07f63b822d4c70f1de9116e22d87671d05116e3848e8e88b311643b38e8088b31c24746445788ae1d9c73e44578e123a22228c45108ae1d746d544578ed636e2228c7691b8d113e22784510eba36a2228c76b1b6d113e3b48dc488931124227875d1b4d113e3b58db488931da46e14447888e11243ae8da488931dac6d944478ed237021e1c3c3088e1d946b844478eda35fa21fc45b087e1d946b7443f8eda35f2218c45908621d946b644318eda35ea213c457084e1d946b544278eda35e2210c42108a20c7c63f844888430cc4655439d873a113c223843f18f90e761988ca886f710c43aa837b084e0e74210876e861b16a45414301861a2a341808927151521ee77383b11dd1031611b80c4899f001c267487780021f3c3d287848e5f2a1409e839e85f3191c39740fd857e0be408180fc8e832a04325874090e70af4044807900d11b9654883f90dc91c6615f8718820f2a2c1a9810690e30afc0a2811d01f9191600086448a1f0bcc287451b857a146a351c1a90d450f6e1ed8a808767086c1d943cf800a0f3a437ca91141a24a44fc4497857e125a274c2bf09d11ac61348a8704da0de430d46af91b22c9447041f7950a1c7456c81f687df2a0c3588b190d5d0fa654883ef15ce0fa22e9c5d31501032e06580ce86570cac545456f926215ba1f6c3ed15210f961f28a9090db0fbc548433f867e2a32356c6ad15051aae3558a8290d71ac45414771800e1dc22fdc5fb15010b261648a8890d300043c242d585aa2762430c95b1515217e4bb8a8c90bb25fc546485b92f22a32428c2dd148d20be4ba8a8c905725f4546442f85de10ba055c0ab14f915162a28a7c8a87150c53e45478a8e29f227cc2c109f120a64388a88903f21b454444e592121392124c0010491201e4378a888953000c25447ff858e247a3fcc7f9150d1fde3fb8a86864b0c9454547f5857e03f2165c2cb15110b461688a8885e30b1c17842cf859e2a222eac2c30ba91fce15e8068814b029453e40af815e29f2054c0a914f902b60568a7c80670aec0194277800a09da196c32d15150ca61948a8a864f0c9c545434186822a321a4c34915190d1e1a38a8c868b0d14546417b82f62a020bac17515010186001806082ef05dc540417982f22a021c5c38b151d0e161c28a8e87130e245474387870e2a3a2c9c2bf0b25) (ReplayFast.packedGroup 6 0x2aa647786ae93ff2a140468aa88f3727fc54547878f0e1e6c4344bc198aa036c629401194fa0d4c1a8828908fe00444be4bbf95162a1c3c887f904da1efa5deca8b0b462eee3c585129773065c0a382b2976f29fc5dac5150a320aca5d9c26b048e225a01dc04d0075099e1338245113d2ec651b8a4110d900ee01d803282d305a40c3835c975f23bc46f4b178aba058c2ab4a7984b229e2526ca7d0ace11cc526856b962e151a2b4c5690ad62a72526ca4d14f92eb6263853897572e9c58b89d6975329fc2b284d30ab9163653e873708ee16324ebca830d9e275a5d3ca830d9e168c3894ba58f5626024d9c9b30e792e8e54089b10b4a15c239ec39915151cce399873d0b852e7e1278b9e84bf1e0c12f87e4974304ec54041ef8d5207bc3564a7195061cdc5384b9f84c6092247dc8fb150d2e7605382e1056d06060c581810a85180653f84df0c012e6e32385b30c750fce1f983f097332a14101813d0a452e5e547813d072e0e1255fca8709562afc15c4b958c8e16c42034b1b950e12ac58d4b93872e2a2a5c8ca8709560ae43c887f8971f24843ea4b1196221fe25c6c3b1101126e6543881913710a7614e82b6971710341f8406980f201a25c4ca810c8e167c1ed8b0f0bf52e1e1c88a9a95ab2a1410c8ad4970b191c15c41b9912a2b3c44f81b905712e0e51b84df11292e0675d897115622dfe7648ecb0d0e3abc75a4b7d9d6a3b1236fcd290dbe34aa1ceca830da2131419cca830d562ca435641d389561c940e940bb867202ec1ce4b7b84062c145414b7988ba00fc1bd4b779ba6379a332ccd70cca33625bac59f08331cdc20c4aef9d8226a4761418d99ae063466c4343951a0d0c5778346842f2a0c540820901e2167c10b85f896e722a426a889a94eb3a8c75a425795121e5453a82569643110c229437386e616f45904b7199ae197466c4b6f9a023422306c60d15192db610f85228dc734a43718d2a96d71b140f486be96d32a0c2cf87310e252d9e38d81c70a712d663c4886896ab06940d382ae842b08542914b5390122d2c40549b9950e11d44dc8a9696a32a1410181310a452d3658a84ca968b2a0c36780f0968738747124b4199ae195466c4b3d951a3ac4343895d1d723b245584b399b1e094c6c844139466104c54642e79cda0b9c7374aad9b1e1e546c8434f869e2ab259bc89f03722252599c79312c52c9e1038201153516562ca8592964b28dc26f843703d21b12590c1690c812bd63668af496370ae4293878f16232c3c3fb4b09892229fa583c5a313121efa4fec6cf13f92c162d28a809607080c54082090e1a2a0a078ca830412080c389859f150103ae62a8c5301d603c415b4afb8b260aca57cc20b0e252bde3ce88a095eb1b4c54e4aed9c7a394a321c19102d6190a575ce531cc92b6e26e82b295b32a1410f8ad5829607c2568c3ad07190996132824882fb05f40ae835c959f1e7444f826b101d2b0e561849b11352b2e10d85d8959312ac15c8ac78f3a203a561cb1d09ae29aa55fc7910fad05fe2f9817f0bf12af67538abb9d723b2255cc369056d2ac64ba87670cae234422185c108a52aa65548a84955b0d3454d4aab82d6062c1ae4aa984060f22553c1a914be2c743514aa58da20ae2551c21b14fd2a862eb85db05652a7e6848d1c937726ec5474a99950e206409381290cf212244048a8f139a19ec1c6813d150226e43944a978f062d1c3eb4a95897e12d2549ca8f075e289a53dc7dd0cf129e6137889c94ef124437c458994fe137c44d84fd0b121572539c4c510e929c62cf86a894df1b4426b86c494d329fc4878a6894db00041bf4a6b89360ae43ce889e94d329fc26f84910aad299e53e8a8708e61e0c3d7818b162e152a532c4bb0969298e54281f115aa157a530c4750f0606442fa446988d20cda52fc5b10d9e1b1a52cc22b03d61b1a52bca810b3e1b3c1f74a538f2629463f281810ff1030e544849d093613140614a4d88e6159c2a54a4b89360ae43c78828948f2a3c09e8a45951e0e5c2314a4394fe159426a855c94732a243c98a1d0a7128865108a8e94632a1c23b89b10fc928b626d84b4945329f447a847714fa131c39b8544944f2a3c0a5871694472a14100821309dd28860a583b70e2d287e54282010422157a351c5b10d4528462de84df147e1afa200ca2108022a22410ca89098a139a3d7c18b0302151a0e1c6a903861c4a37eca8b1392278a37aca89143a1eba375c6eb0dde1bcc41046eb8dd61bcc37a86ef0dfa2a72410c821057128061d883b7100927fe2d189a90f7d27f62da86c6938329f401e80f101511b761fc89c082eb2a040ba8acd02f51b5e1d883ad100903d625586dd0dad03ce07a80f3153527ee26985650ac527e64e2837293ef11b419b49f5839e07443b849f388de0cda4f4ca89097e2874273ca890f26139a3cfc2b909561e7c40749e395161f9c3f787910b460ae24f0c7ef04d2144a4edc8e511d61bea4ecc7250956275e2d186aa93ab248c49282b293a71e2c43445278a4e2a1a4e8c78910ed273e20083f90f6127264c389890571271e18082f3060e2a2c4e1ca0d0cfd0dd61ba8a7c9383100433f49bb870a2b6c1c642ff85fa0bfa348c69115210c3e188830f055d23de0c28189056d17861fc83f083eb07d454644018bc2100454542e785ce23dc544498f9252)) (q (ReplayFast.packedGroup 6 0x6a45c543058ce63072052c0ad15820292181c303060a0aba077ca8301de1aa263dca830e7616940778bca98f3290451b83e905ea2a4261cc4bf187131de04b8099055d28c63c98a30956729fc0668ab3019d0b9e17389588cbf197c16a4c759b96374a639c4b7151931c61c08445047606346624c6798ce1de45444ab594fe033455a81b698df393c636cbf71cc21c22635c99f1d851c1e53f804f0e0d2c2e53e84a11616152a5c2c64b170931a611482b898cf39141708e4698cb008400f8c5518a603ac06f8a7d0ada29fa575ce3d15d61162631c6870b8e2a3235ecdf30d7a37d2630c639150d2bce6f98af31be923ce479845680731f3401c4809921612444044ac792022b1a214c4291509317e53f890b0aad31763628b2f0d8510062008a8282332a341a981190685023e0478511182602ec61f8c3d0ada023461383fa811f29f4614808f18262cf262dca7f0436033259dc507097619c461c413b826e04ec15740ab815629f2077cb3b0d0503a61a780e901de0a2262ccd150efe315e68e8d3297cb2a0423b8be498a329f46148b3c957b1e5455e4c4f9d921d9a626c90b14fd302e2888c0a9647105459185169897239c5434c4991c22c8c46b4bad941e2eb2623cbad1511021e19f8087068d1dee54187370ef5311654585a10a25310e54186cf067131067888a411e1d1a2e58b8b6b0b1113de26e868b09ed30ee4228849056530e642484dd09690d5e53e808d017225f206bc0d701b20d5c23f4b87872a2e1a395cd390e56345468e46438f06097c32182b8986f07e456081f0986b211c48287b68db31b6453f4c1794fa1cdc60b4c33813200ca235c48f0bb611ac19b46e38dbe1b8c15c436186c22a6a233c5db08cd305e53e88ed08ee151a2d3cd290dde34aa084c1090b4e2a02044c08901160aba1b7c35506de2a3415b8997182d30c63ca8ea6985f047c1a14c2d89860ae2615ca8d075e0cfa4c5ca8d075e0d1a1b1c36313162a32612ca8904a22ada611c4e311290c36545830d0f7d308603980ac983f240444a4c1d946e280a168c8ef05a1094e1298a86956f2a241688ab705950b1e1638a9c96572cac545485b951a2174598885a86eb167c15c407380e60dd260dcbc700060ada595c86116561f9a60cca0f0d51305e00182b8982b1e9c434475b882a24043e8875a981f240437c4c0d9252274a3d4c7a70f51302e47688d893a71f2c4e947a98f520cfa604c9c5082d1646480859097772a2c159898f1775301e47788e70591301615984ad0f4e300e3e58868980308943634bff924228cc50147998f3219125feca81021205da089c11302721fd2029c3c700a6031a084c109061a2a2a047c08f0a3e29fa516cddf1bfa37fc31c8dcb114909ae3fc8a5104d60ae2209c515145906865488413108e1ec20cdccd719b2066c0d082b68b9315942e44bfb8f8e23b446d4bf981ae036454d4be982261fd2381ca9107f21c0a5c0c42b084a19fa308ca91146a184259ec0bb07f62f0461e4ab191de244447047c984a61f244344971937e205c5a9445d92e211745c049719516117475d897117d22ac24abc45d1679233e22e8ab090f7117446742e785ce255a22bc87b05ce115a2d4c45d0b511c26173870891f30f0447c476591f61d92213c3c111f60dec2138de8889323ec224444f91f6113a48ec8fb123910861e0842086ef0f041bb409186f60f04048431f87820c7a3aec37b11f60f043ae8e34888f0f0447d837b088d22ae1bd83c111f622aa440c3c106f622023a3c3c106f61d1a22ac37b078223ec22a8e0e8ee70dec1e087728ec70f041bd8762888b0f041bd844487030f041bd838087f70f041bd83fa81770f041bd80ba8e1f0f041bd870f1a3d244e0058912921b002c48648c9878223ec1bd88c892eb11744ba403188ba00c2478c45d11e11d5622e87548ecf11743b3495b90f6256a4acc87b12b11166173845888b70b9c735845a97ef21ec74b479590f63a62129c79504a62a220a4c11f0fe905160a28149055d210e54482b310861e2429c4bf582a2054c15746f387122b741c646ef8de61bbc15c4b598da20c82055c0ad155e02aa5a3c7a516b1207e40f8b47100d210e420884305652e3e5058b8e97e72a042fd8b2b0be92eb64748bac80e701cc5414bf1946a16f4363456d98aa15b46294bef885623725f6ca85029608640fc4beb915206d444d4be99d923b2c25b8eb11d692f9e540846b17cb1cdc2f94be39d822f1c7614be1950a086c046855e97bf0dec1e083810f6a08ea5eec8e90a1623625edc38515fa0e1a5ecca85040604f40fd4bd78f9a239c46c4bd5843207ea5e9cde71b92374a5bcc6c116761afa3e4c7c50f920aca33ac67515052ce636884d30d85241e4c58365151918361d6860c80170f044838b39198a2ab45e9800a967310840054aad831a32c243dca8f1d220c0474943c198ee21ec63b8c79155a0f045414aad82122a0243dca8b061a31e222ec87b151d0dee543837b16f229f423d845c91f72ab45448b39150d0b9e7378e6d11f60b9c54348fb91f629f25e9c377063d292e5258a8889b3145426c84b497a32a14046821f16a10e3e09e83ad071d27ce28c848b13e52f3e3da8cb2979b0eb419f4bcb84122dec3544bc9848e09ac44e4bc79352269c15c4bc595061b4419c81a30d892f0e17182e51535) (q (ReplayFast.packedGroup 6 0x2a2c1dc8b9715090ee654382a50a76322c54488e709060f5c1e583e307ba212c70d806700f601f40408001150224043e385df093a277c4f38c29100e11844548b850772042419289b919a629aa1dcca8711ce24043e38a851982147c2ef89ed13ce27c44ef8a81151e396c5988bb514fe30fc10b85eb0c1a19ec0fc8a99168a2b2210bc95b19da30446588a810f6a33141bb8ccd19c233dc59e876f0476342c5e0870f1b9235042108cf91a1e348c3958d4d087e1cec5428e9f15162a1c7688a8f18820ee45468eb10d0e1b7c1b98afb028229ac2df89b3080e085c65e46df92b638c43bc8e0b1b92108467c890d06ee33346708cf71a1e24541e1891d150e18e44968521128a0b9c4ae8ddf153237ac5358e011c2a38a471e8e53190230c475c8ec90ece00c432b8b210b821ecc2d48ec51d6a3a8c6368e4f1c7238947098dfd1bce374c2188d490dbe34ca598c5d70b2a280454c8b1a961f2ed415987cd11bd0ee6542808d151e0ee41d88b31071a26cc2fb85f9028e083c1598be10abe089427b43b995020ee410786418bf62c3c2fc43b9950a02342af82250b7a19021b9ca85011a2a04547864b08ea13fc2fb820f1366157c0a083b9044a0dcc5464cd38b3e2a0a24bca8f092e17dc54689b30281334608483248c1b2a1454785eb0bb62a8438b8a970c1a32fc541460d844a303453f821b09ba1832645c49d14f904260848a82949704ac0978a4a9403125c5008592988f2484292449d854a2a2454388e707ba212c03e80810bbe277c5428c4710962a1c1528a8911ce3304285800112021f1c38a82b3150a177c4f689e713e2277c54783d707ba01ec03e80811542165464585bf0b722bec19f8a9907622b3c24e4c8b89ea2a0a623ca811916311c5414ccf91ce3302326c5b90a3918f6244864b0c79127624e8a88893f1924326849e9997001415c4c1b86c6306a562c05906910d2e1d6834a89db126c56284d709d933260468a7e985b01741964b0b9616150c28f8c2c998717cc0fc4c2d841e157a24ecc2d09392f3610786a895f72f345464a01951a16fc5e6411b8222046c2eb859b0b6e2bea241c2a5151201f4040800119920f74425848307ba2a3c1f18931150e330c28f8bb51401120e2418a8499932a341ee8a931509280656c8a7e890728dc5478a93144e0ec448087ab09d6105c42e84dd0b7616d428282b30fa2120c5004cc7951a04846154cc39096239c660c9010b9901de03b8ab4997f19f434082b2997b08942af45519be615446fa4cbb8b3e1b3c32385d49973023453e4cb78b76164a551caa314c532d628c891892b7355c1078d54863f256c18f8ae119990c7e18f8ce495c3335c66c8ae119890dbe760836f1d8532be5418a0d0d512bee4c78afa995b2a2c2d2879315a31efc5b085128ae715cc2bc82b886630ec41d6882a814f137c58b408581060214167409f814e027c1674141860e2b4201dc14100750226044833090c32a2c4308b490fdd32ae25e84b4995322545ab8896991b2a0c50787370cfa323251dc37f06061fd20c6ccb30f0a2a046708ce3031a33143b74711950a1c4429149098ec2242451d800895972b2c5424c93946a19cc4fe8aa50d8d321611282190d8922be42684f08cb722bc32d4ae99502191c2d085f8958b126c15c87a1113d180653f890f0c012466423890511ad07e6542871d158a07e248ac919122a34a46958d2115d234521f4c30307f20fa25fbca8b141a144a5eaca83141a070a0e0c547038215125dbc1a917c1295e542814b17a9276653f8c3d086602ea4acca5715050e661cc8a8a82e72a2c194817902e60104144479593b22a0a22dc45b0f29112622d8958886310c42244421884233924adc31f19cd1e563ca895a8edb1e5475447098e12392c731445188ae23ec1bd83c10ed9113e22788fb08a2377239fc44f1bb11cee2278dd68e131c245fb44599cce1162281c09b0a0629fa28fc09b0a3e29fa107c73b15061cfc1078a7c8e772a0439d8a82930708dc4c14095950a0254291821f176d31fe0948c7e842f080c10b4aa78cea2a9a209c831097e104a5d5c8f5192519161898c84834324bc3d08644822710340d040ff81fe044a4f9c5db13e50826101820916f617e201dc08b00752d1e3e28b468be7080c1048b7b0be52e3e5c78a90973f2eac54142f785ee2e7a5d0ca850e7e1cdc5d08522986f21344c149d190722742198c00d06613036424841288cf214c606436188de119a1adcec11d860d6c1b0436f86e20dba54bcc371509207e40f8a888de71bcc5474257952e2a1a09fc675027e07c212ac25504ad1e1647c8784994f0894277451b897a137428d48dd91d2140446e497992f229f2652cb81151d328e3d88ca188562a3a066ca7f00ee033261cc6711871327e112821b16f10e9651987bc821b04341d24c9d950211dc2b889b113662a2c17f84629937283c3d842af86120c2c1574c99812e1fca64bca91084a0f9a64aca91141e19f42574c93898e323a648c4730fed323e3c98a1d10e932362cc86a899172e5c5458c898f262a1a625c7d31896237a643ca91106a28cc5c74c8595220c041848a8d190728cc257451191be148c288809514f93206732845898ff2a2c4e485a310c131f62ce859298f3192c31f45ab947e31e454645958b5616521ccc327065a04241cc85f2983b) (ReplayFast.packedGroup 6 0x33f471246f793921bda6a2ccd719b2066c160865499eb342c67a4005800a1d4a67acd1518b2347467a4d439a9210c23b2c23b1a163472072c0e515351d8e3b187649a7b25746188abb9576233a69dc4730f0534e63c98a0b16cd0d8e76083631d8531f632385a10bed19a62dd8c7c899319a42644d35951a16d44cc885e9a63167c1f74d2f9436285c54e48ad914a22b2696c66f0ce20aca693c8a9103d1d5e5418a1d0ead1b5669486d51a55018e0f880630e3934960f5885c8b2716dc2c94d1f9502191c2cf85fa9a37089454b4d199a322a0a4cac995093d346650e8d178b4a03ba238ca810c9611c42fa4d138a022b2c53f497f998a25fa688c90b11bd341e3398a82854728741514d05841e0c824bfc7731a091e363c6897e90db131c436495780621ecc4ab4d0584762f3c04d4a4394860ae232ac6550cba0ae2681c2c1057110165078a8287e710141f948ab915622b2676c50b08da1512589c80b1626203a638ca1d173d11e67138e38865f100423c832f06592be64cb82b892e7207415c495b9062240446f4215950a07fc10a48fb8f5623ea4abc6570b822c8247dc90f09be28fc65448d191a2170246ec8e910621dae28086ef920a237a22ec831120a237222bc7a30cf111464b98af90ddd0f2e57c876d08ba255c1e5409b99da026c63843c192e6026c676845086f725cc04d8ced12b6115c47d837b07821dac72e4bdf99da026c5ef4cfb95f2255a467caf9119d22b64b988ac884f33b404d895b084d24e64b989388a4325cc2904091813602423aec973013633b44ad875c9157026c67688aa9103026c67688808e8f026c67687468ee7026c3b94763813633b43b14445813633b4222438181360e0205dc09b017508ee676823a8e1f33b404d870e922733b4489400b99da002c67d8d12919325cc676809b12b6232232bcaf90cad170657c85c099fb25cc7094cf999da33e267bcced19ed28e64b98e1490db23d451c4455921e1234402432186421152353c32d065e21b2264c6a70992170a572ca9110da2b941f34cd1951a16cc4c4882a954b1b3c55244558d5a0fbc2008cd0888f33b44b9809b088e22b4677845486c70d8c1608bc6800f001c54d4cf59a6a340443f4cf38b3a2fda678ca8f0f721ad2445c88b086132f63c98cbc99372a4441d8c9a99df2bcc6ef4af99e1e290478849739c12212c70545c59a461caa24cca831026206425584c10b8a12621a1c5bf148225cc1a146dd87f22a4420086dd16ca1ec224cc4a1161a1262354c22b15f1171635485c50d5933b6676867519dd311e71c8eb51c9e311a675cc311d7133a63e787d105652236446876499cf2a1410d8c7714c5314628588ed0f9a236a235c50b0fa211aa123c24704da216a0fec21b027a080c046842503f9092e125826f10b5304e33a8a850856125a608c09b14fe30fc5e08380912f22645ad8896870f02041c3456d856630ec4344433813629fc61e856d07010fee04d83fb18a1026e6088c130866026c53f4ce5848a09a442d4cdf9216204266ec73b1bd51a6654488f5098e1a6266dc3f905f61c0c572886c980721146014cd590961c0a1fdc3fb017615b461f4cd3951e0bec2128a46997b2a24473871a991b2a1433a8c9693e71f344f94b4f919623542ab4871841e07e2187c30f10e120ae37b8b4f1055322e23a85f694231d7c5084c7994fa035456049f78a1627da634c4311a6635221eec3e307ba1c72623cc6d1d451ef63de87c0975b2eb4544411f82060c9207ec11f01f910c64ad843088a3256c228476592b61d9221fc95b087d246e4ad891a8787256c1e1444792b6111a455c95b115511564ad845498832a2c1fc82f50659306e51b86730f811ef659f87bc91c7140447688e2980301cc25a868115052fb63e38a86971b0eb45c64be18d5a1aa42a181630b892dbe54184c719192d86542821903e12cf61fb842e96632a142128496958329f401e897c957b21844f0822b05712a6654782f314d30e5c1c44935950e02041cb825f08ee2a02486cb5f11bd1c064858700904729f447a84770a89201e5488a0f106a1f52377cdd31bda1d2c48f8e15126a38a44a28e3d05ce394c4ae8c81157a233a36fcd370e561dfc5b7467b95061c941f7466b8a461c44600460d950e12ac293847504ad0d8e1b18907056d0c061808a8e8bf3122463c449d8dde2a0a24bca8517da2b0456a448399ae19ac66c44619be6208c6fa43cb9d3a3a8a1dcc907183505fe0bf8c690bf10dce534875f14fd085e3e8848f100902064d98a8680f72a344178b6110bd019e42582a500ce01ec03e808100020f741f183cb07ae120c64583b9093a30a45418a871512239c6608197151e24043e3851f0e5e2a045508a850bbe27b44f389f113be386c72d84c5042e1694084859f064a26e458d421786e62cc454c8b0f177229ac53f8c3f0c8e085c4d885f686e72a2425f8aa108f22a144738a8f08c21834325847509fe0dcc34a8a7f092e14ea306ca89097e2a8426280c30c8e2e2434d860d0c8e2a842b785b3056617542378989133217dc4d9832c8c1b2a3457d83ad0b7e0d242ea8bc706aa2a2a29dc905161d11865478407027a2e5c5468385151626cc623436f8ebe16f4365429d9d823b0c4cc836e813b37cc6fa809d0539101e547814115ae1c8a1dcc2a5150e0f7403e80810a76))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc6f58e01127236140968b411a6a08ec566887f07f2223470d8dd519ee379c4a58d5f1c4a38fc72984491cb6238464089ed1dfa35b26c2cd871b0a26aa2cbca830d9e19bc2cb86aa9b4f2a143978b99044a2a9a6d2ccc90cd534462558d108b77349c25585ba9b47100450786a69b4305743fb4d9f8566167438940e581ca315253bc90f14ed02a65fc80a891171dfc4454d9b94de26aa693c4c51a4d16ee5a988e70b752d9e5b3826b0e35362672784589b0b126c6c448738e7e37aa2a8ce5108b1027604e8550835b06b44394d118912202a59eca85027a080c0fe84530e2108361068b3c963b1f1c4738a73920229cc583c5b10d9e366a578c533151e0ec46894533951e2a04299813d150914ce5438a8f075a1f1c5418a1d0a66239c3c983b11a922a045428b0715022a141018a83143a1e4c0fc808d173208945784b0794fe1d7c48588df0a3e1cbc578c7c711ce24045538a73935626be4548a72935712ac564848916a51e5658e86c88b77122406144c3898622a443a4533951e29f454388e71a9216ec3e98d1114fe2bc454088e70fa62a1409e83b1198229f454184c717561e5429945bb951e2a1c1d88d4915022a0c6cf830106262bf418a82fb0b760bec180831506262a04542813d1b411e565418a1d115224043d1880f09561e542d1859501dd114e28f84528a67131c50e88e70f26142c28382b30b3a19bc15186ab0a661c943fb45bb951a29f42638bab150a239c3c988a3160e30546c288dd135626bc2398a7f0fee31dc0c58d7d0a96142c2dd4da18f961f345468a7d17562a1447388a3160e36144d589af0b7606a463f8ce7149a29fa2ddca8d147e16f459d807b056622142dd8b790ec22bd26cfcd9f14f92c1e3c98a1d160e29f43a484c711ce22a4135849b0f9611cc1b68da10a0e152a6d0c2b313aa16742894d9f950a04f41c280811756239c3c987c70a1a29442638a1d12b6126c29985a301dd34462808d10989b147c63b8453989a237a221c44308a5344e54685bd1a252e861128ba09b3b16cc42f455d94fe24142ae4d9b8d922c7452f465398b2350a2b9cc550ae6314a328c6510ca62a726cccaff07cd365e05d876e9b2b37ac6c9ce0119ed354671888c29a733a9475a8ecb0ece00c42218d3908a50f2e6f58e01127225141e540f398aa03cc6294d4f9abe33f423088a50b4e2232300ca7f09221d7c30043cb9bce33dc6af8e3d079535365418cff0efe35426a4ca8f084a2a1269cc5c10b523b1476386870deb3a7447f40af9b9228e2054c0af015225f403986f49a272a3451f87ab00f52c6671f8e5294771eb40fa419d99ae067466c4a398ed218e46af4829963220a227dc4fb19ad0ee676083b91d85195666b865519b1260e67f84469237005c0098a3a861f06bc009830e8113004c00a8088847f08fc426898282370494344811a889f246c22743c38786113a48ec91b1239195e1e1891c8897195c22544438cae110a49cca39127133e651c8e2a99ef28e47144421884233e218fc31f19f110fe6a7843e99c7338c67b4499893229f21cccacd073120ae4158a90955f2abc5484ced8602118a1f4c3e9152131f663e8a80906734e4544478d90661e3266dcced14f931fe28f8d1283fb06a40fe4bb799b62a42525c133149505060a08a8e8a1b2a1c04083970a1a19b24fbcbb715092596180842b071524260968c7e90e3272c48447c9824604943e44745841e1d1226cc83d09b119a6492866890db21b454445958cea21c2185c7cd13ed06262eb859481ff0c2c07f410b8212042a01ec03d01aa062402380608ea33b04761896513321412218cd4d1a9210fc2184469890211a2070ca7d0a86292c3a84049809203841e34d6d9d5e2a344e48d6c9b23097412442a385462a0a54ac4dd15292ea6699888a95cb29e415c485d9c6238e2415c3f908be2b922ddc5bb0cde1b0a2e4c30307cd157653f84df151a28fc5d4855d162e2724415885d0b6a1e842e44d8f8a0e142c1594d8d8b6a126a6c5c1590565362626b88a09b0f206424488109577257455d4d8599a2360e24d8baa9b0308ec3ef4d7f9202085a6beca85043606a45314aaf997e201a4abc7670b52255a36cc4db0db105e651f84df0ebe16f45bc417782f22abc0bb418d831a33da67ecdff19f935ee54185a30f7e08ac3554d79990235de6188cfa9aeb1dfc69949d993b20fec5e88c268f67195c3d94d73895620226b8caa50d8935be62a80e118a5357662a8c531aba03aa09dc13b03f12b36545832d159a0c9a29cc40107f214e26b6c5c71d3e34f26b5c489095118ee3c788130fed039662980e381c603920c3c66b041e1ab20b1c18702c618ea04ec2c30139024e5428a9709de024c1bf4d698e9a1bea375cd290dd634aa6b3c76d1d7119a6337866892e737cc6fa846112e5196632c87709acb27641fd89ff184d358e542858b073d28b667e8af3145935866f38d5e81db03b407443cb9ca638946408e3908b631bc1e54ce19a9a10fa09bcce119ed03f609b80fc89f713ec66c44d9897e13626afcdfd19f9357616185729aaf34cc6ab4d5b8ede08ea228c8e70d5d10c639d843108a1356601f87e489b319c426c4d579bce35242188dd29aab16d44c485a30d9e17526a9c23b1a152c8611d887e8f672c842d485c18f6617026a8c87f1119352e71c8d479bfa) (ReplayFast.packedGroup 6 0xd9e5488a0b06cd12f601c88e288f312f4411436b888e11e21b3c98f0cfd016e47380390d5d01661b3836b17f1015e02c832700b6015c0c1405f985a0c9202cc05f00b2060a045c4fd154900ce0458032992b26742b44c898a42251252ccb170b1108ae115879514b129865308a869427304415948a79062284c4538cbc98d7192c2fb4c57941e030a622ca870f26282c2dd826b08de263c6224a5394a62a1a05fc8a7017d28c654388f514622a1a626c081071930e650e8c388eaf131c3ab4c39951626c4656466d91ea11dc3364525951626c42cd892b0a49262e5468121131502fe451849b08ea02fa0c7c18f15352a6609a8a9898232a1c3e6842c886324742184bfd906226ba534c13514d12df65468eb10d0e2df25e6c03904d52e86040838c9053030c24d882896232c445434b8f8cc610ea5b2c0d905e12d5e7688766968f045c4c54b3d822e060a05fc0bf0be92c766358ec08b4316845454b1382fa05a42fb45a18b421efc360c1eb04561b02162c4db11290ad616282b507cd2c266848c571a852bf63c287b5026d2ace2568c14924f1eb444a407794fe034c03b481d925e2d1a371c7b116ca19fa230cddf1266249c6f98df508c237ac40e873b0dc62abe699843e94bb1cec6ca468387f61a0a52dc2e71af1101626f86c4876329f447a840480fb01f404ac3b1151d01f603e8095075e2a3a4e6ca7d185230424ddc67514c505ce33a866a812b2a3c04a883102e51a665ab86988a67380449c409580fa2a3c1db8a9110762a3451a8a81150a2a0c3398a0f171e1f546518a8b06022e5c3e985330f5624c44978a850262080c5e8809514fe30e44dd453394fa23a428d85329377115425647459c8e0f2a395c88d0efe2a0a353ca8311021a9a364c6391b951a9e3bf888c8d071e1409b417582ea2ff45e645bb99121f922d3c2fb148901f6418807c8b2f083c10186a719b5134e0468b9888a72a140d8809714c5105e2008b9e880b336c05843219bbe18e445642439a1231620ccc4df113500264818a3d0ec2002203eca8706422a3c03e83b11522114c5428a8d147e06642028ca30ce62a0a0ccca8115160e5c5488a85027a2a342de8a3f04862a04545839715222a1409e8a8d147e146c20b87d30072066464a8a82882f2a4428d88e7151a16f42998416848729f426987d304861f340cc8aaf1505134e5408a8b151a2a0c542813d152228fc507867302f21f5453f8301011a29145cc822509a514e65488673100d134e48084d28a6712b4285895a88a72a445468d07190d0c861908a9100fa2a3a190c321151e29f447489cd075a14cc4808a8114fa28dc4748a5508a6256c28f8d07080a2a1c542813d1506131c2698b2f030e1b4436789aa8a67145c229c7c7150d0c8629c832108a614ca29cc321152114ce51b8d07080a1ec2229c453085214ca229ca8f08a62a2c5408a85139a01f41d68afd152224046018b970fa62a1c5408b99044a341c51b84d3150514ce52a8a908a5338c471e44d3960e366a229c9cd0a662a4454783ad151e29546838a0b150e2a045428c03173208943c98b1d1505112e68a8d4c88732c2462f43dd811a114a1e4c4d30d910cbe2258438864305cc547422f91362d2c44c4173950e2a045788a8b05f60e5c541817314fa131c6a4807d075e26ec3e98a8d076e0ec43d58ccf11ba240428f8a7f101e2b641e487250cea34120b9cd4915022bc4545839705f601f44dd822f00fa0edc1d78a8d0f5635245408af115160e5c17d89bb0fa62a0c1d88a3f17a205cc53f8225121e137c5898b79114220646c6423589c62aca117ca85043205ce5e88b5114fe147c4858c4a80fb01f4543410391d231fc4ad407d99660ddc6628ccd063e002c5408af115160bec1cb8cff1a1a245454183b11a92239c5428d41027a169c5408a85027a239c6a487c700fa2cf453e8c7f12b501f61d689010f8e16ec5408a85027a239c5788a8b05f60e5c54183b11a9214e454088e715e22a2c17d83971506352426288a90da2135c27c832115022bc454582fb072e0b042dd8a85027a352410181730212040c5408a8504062a0c36884c509ae22a427c89010f8e239c1c2807d198223842888c4d1ac614ac11283dd0cea1b14355886b147a286c11a8a5b0e8a08bc52e432194fa2cec66085290a160c8433a866f065e1caa29cc9ab0d9e14e45428c031b4d14e653e84c7167618041c2807d1982147c28585391506131c33a8aa706fe2e841904539865e07e42cb820f05661a0c3c481090a720c922d3ca8d1da20e1423187d31bbe29dc660863912021eac53f8c3f0a3e361c33c80bb1596204c3b78d150b4e338c6908d091a6e338422789331a69300e28f808d06e51cae1598789135d1a9e2638a7c8b772a04542813d1a82239c6598377198a333418f800b15e22a2c17d839719fe343448a83b11a921cac48087c715160bec1cb8a831b46239c46f88e10a3e16ec6d38a7d098e2cec285859705661e243d18539180627b435345bb95160bec5418da3075a0ec42dd89ab07f2131436883250d4e042433986aa8e572a34768838508c61f4c6ef8a770c72240453f8c3f01761dbc6718d091a461cac670844f126634d46be851f11bd34d63e98a8d0f56361c54582fb150619e440985a70c72377c3bc8d4119fe3a7c68a8c59147e16f46a1885f105e)) (q (ReplayFast.packedGroup 6 0x196c1d986c50462134c291822d16f617c212ec92113ba12aa0eac3610b7a2a042878a4680f72a14046872f0bb62a0202cca8f08aa211c2ac8a7d00b22714542821b011a1f443d58901021e04445ec8a8108de01ec56e842b03f61d6c470820f02ae056c40887e303da3714255407b908e156453e8455150a023402c821b17b22a042378a83138a1f443d58901152e157c2f5820f091e347c4088dc50955016622a8a850436211c5a3855914fa02343e88a330576043c088867516aa06a465e8a8315162a3c03d842b083a108c65a875b1936055c54489c5049e1eac4808a33108e2044402881b156a37142c884ab058611fc12e805880f72a14547845504361f443d58901011a134c54089c51a4a271422a8a8504362a3c269808d0576069c5198cbd15160bfc4238b470fa21eac480820f03aa01ec1078a8108de2a1454782bb16aa211c3e887ab120209e4407880502b2055c66087e303da3714255407b87060e1414c8a8108de2a3c0f6815b02b201ea14cc2991b8a12aa14cc811101e124c24682989a4b1c442f5814b091e204417c8dc5095501661b4805904ed1566476850b19810a6614c80c688ab1f443d589011466211c08a810f022229fc65a8bb5161e123452a8559138a29fc2468a850f56115440887dd0fc612ac6a88a8f0f5628cc36d89dd148e0bcc692850e9aa30d845404d3598da35447284cbd997a2a0a4eeca8b131226040f187f08db70c044908a47151515662ac8a7e8d5316d436d869d13ba1aa203dc7ab100a28cc36b83610b662a04604807b0602291454545599a6a13540e785589aeb06b454543eb952236641f54d4995160bd41284d2791ae3124470851f11de1332128ca8b056e0a2412846bf8b7e048435f4bdf951e0ebc183838a844f089c0278182961b2a2c1cb8106899b29f423f8d85056d12e65438b0d0ff112d625c84cd096925fe1fd897e81372f7c04d8a808ae704bc0968bc10ae629fa688c4ab09612d1e2718b46997b28344908daa95bf083c38e44218842335c18f8377196632c456f8cd887432a1c4d983a0817f02fc540488b91162a0a414c829151111162228d48941711145054a6194c22a022cbc8e70b2d32460948d109567048c5594c8d9af62a2a3f7c7ef151530566d98a808db71b6c5464bfb97f62a3257ecd75151d2a664918c14952b3244543422b8ce632320f5c1eb045529a61d78a98923729a4547420d85ca083241bc8371529229e6938a888f8732f454441ab801e246a0a4c31103560522382ca910e0a0f9233fca910f862d7433f406f854e01ba3cac7950d8d155611285549083229c544481d9082207201dc27b00750c3e007830e95732ae47224a6595fa06321d2c3a51521007600e8019033501fe42a8a6480d701ac03f833e9aef2a2c74f8d769bc729dc5464de1938a1df45464ad7951e1c5c56b838c8dfb2a2c4908a0d0df91c9e52087268c23184454840af815e2a1a308c5e90c21116622c8e4f1ca21de470e88c2937b26f416a4ddd85861eea4bfc97f1ab5376e5b187c09bb32fd438b46e38dc62a426ebc7d307092b4e546834915a60d126e8c8190951362e0ed8d8a84a3094456642c984a60b2255cce4718ce2ae23c0c369033503b65418a0d173d03a63c08a8281cf03a407680e705110616540859917c905de540813515160bcc1cb832b02ee0d440c2409f81a625e2042c09f010a0d126e7c72518b92c3658687d68f0313043c04dcd8aae036c2b14dcb9516169450689e0835b28343ea406f80de06b26e3cb7b17a937164808a330f56211c59b47ef8b4a28343f74dc39d923ae46188c81136b217472a473d936a1cf21c2c081070937064888847189136fe5418a89141e29f451484c716de142c28388429b7b04dc3da818c9b7717ac1c24d738f8e35ca6dcc313062a0f846b14d5b998a2a0465887b51ab536de3dc8722958b2b1419f47399c8e391439887391b6b22c445c8a9c985f2a342068c2e9b671cdc68f453b822a043c088853a9b63290451b83e4982b1e2c60a4daf93e615bc1594dad94fa23b45264dab8cea06a4257475d952219cc51a84ae86f71d74479837b1b531de470e4da7951a271403d4c45884a2a12505cd491a8520ce5448a8711ce2a2c50589b1197a20cc6224c239202179a5a3c9010ced29ee54682b705122d1a0dbcc23036d21a63e389010bbe1e8c53d88688a9324042a44da39ca231b26cac289151936360448a7c89e324142784c1998322a0a43bc4ad056600a443b418594fa061447b847f1b0b01c40554c05908e30125d6ca8910762eb208fca8b072e047c5454d79941a263c5014d75876e29a26b6ca0d17ff211c5ff4d2383861aa415c4c2d950e1f1c30643bf985a20941df4545841e080c2a24d179a12348c36f4d13951a271468948e995061cdc68b44a194fa131c47484a09a9b10946514d4987f623e466681371a161c3c6ba8a82898723d42614c9190323242445c747111534d648784d5114105de0bb8a809a670c0417d87d49a0f29fc61f8bc10ee5341654782f3075e0e2a190cdc9064127a6544883d13d12fee1838c2a833324140cc419b83361ed4540455589c6155406346ab95062834355490d921a2fea656ca7f120a29fc52084df14b11bd65be86f51d8d30e661c8a8a985b2bd441383be91c72a1c4d885ba904729f447a84770a85) (ReplayFast.packedGroup 6 0x36640068e5b1c62147c0478a651a1e245469086df19c2113c0288675035e1b145418cff1b0a33c46a18d091c3a2a1c6ef8d1d0c7224043e38373011a026453e845f1a4a16ac0258dc90e7e374c230874480a32a145478a91084a1c0c425851f150a2a1c1b9808d1a4a29f2025c87910fa373c33c40159b0a38746e4804a801b2a44212800d002a01441d2404b9a822a443ee800b150a2a345458a8f0fe2023c5328d0f122a195c2128307195a345469086df19c21cec1b3804b151e2a2c5488a65084a0c1c65682428097350c6e98ded123e1d2c49c8e311cb61a1c74f8ed11d623bf42188e451c8e14a45428a8f15163664548808f14ca10941838cad1a820b8416d82df05ae2a0c67f8d0918b2350c6e9804b150a023c28f8a91054a0aa408081af18ee0dca080c19b04762a145478a8b1b322a441fc8307084a1c142048d6902020adc08f8cb11ab634141d7811d170e084c0c98a97030629f461380470865012e38181af009633c42258a868a5333dc7128529136a255452d444b9bbe18e46b043679a822a443ee800b150a2a345458a8f0fe2023c5328d0f122a195c2128e311cb63a7c1838cad1da23bf46858cf5089617146a18e451c8e1de4670873f1ba622d470e8ded0e96247c49c8cf71c7a25541738cfb186232044da83671c49112e5468a91150a2a3c21287f1151638c472d86871d3e0c1c6568ed11d621f7477e8d411af636421b3cdd31a2a2a0c67f844b10fe1da41b38d4e9b332a44212815102a6079422f870294cb2a3c2128a651b3204f46584d9991f22a3c5328dbd196233341cb8bdf1989364670e800b1a1e342c67a89150b8a10c26c2c7a1150d35ee3d08a869ad30a9463b8372995b2a440d48b2c86fb29fc3af837c944329fc3af8cac8fe32a2454387a18a3e20c4667461f9542187a125c24b15151d6e2b08a20879f120c3ad430d8f8e2e42125c109061a2d8c3f84247951a1e841258247079d354613684b8800f391472382d7000e36d2692c8ed1981346e53e89010e2e0e2c54387d3010223b453384ca9a0705ac4074cd589be241427e4cbd85722a9426b86ca882f105c1f34b5b8ef22d0a162c84905892cb6548840d0e091156159803908a9236e72282d71c8d1f9e3f38b2d0fe1236646d8b5b11b132d66da8e468a1323d42844c23812a0e2a5f4c9b10b4a2f925ecc7031511237646e88ed151233543b5410182022fa2002cc650cca00140cd4b8f83262a6a5bdca41146e0fb207ac4ad01e92d7625d8c0c849b09346c84b51948228dc1f644f389e62e3a1afc09515ad0d664d887be81af035c1ac835f17f107a667489011009078e0f181e8967f17ac38b4b1f96921e0a0f4c1e90e2528ee40684b11475164e550859294ab31145ef436799de357a083c10706ce008426649f9951e04f46f046b994fe124435c466d8cda2a1a4eeca7d14521cdc2638b1f1045238e23788e2919f2a0423b8ba28903192c240863e892b12143258494917b26646ce48719a362de23f9ca8f0f7228823f1c4d7115222823eec31f08420ddc47c8cc51aca32c23e8ca8f0f721c5a278c4df147e13c23adc6651a06066a1aeca7f0922243c3af84df06b91b9642380f48d8b06a4121ca8319fe090a217c207085d1aa615987a30ad91a7650e86d3117a2684428467f8f76000c55c462b844a148a2f4c081012a0e2a2ddc49b0f3a20c4611407580ea2a422daca6f0955156604084628a1f290451b870488ab30ec54c43b382360aca1d2ca9106fe1c0a03ac98f141a19fa036c06d00ea1fca1b3c10704a10a665208b5d0dc909763e9868c84632a441bf83ea845b1e0c114cb490fed07b61cb8d0483ab2a4441d836682ef2a1c47385ba82b317a451b868a82332a3420682f50231016602c8a8682af389471f895505ce25746e188ce829f29fc11284df0aad03d651983a5167e1f0202cc9c5108e2404547805908aa15643e887ab021e04440a780f5029e211c4808a8f00b2156453e8455150a1f443d58a33149e292452a8157027a052c540848f102227e417c88170461055e0ac8a8b150a02343d58a3302ee05645458a85011a1eac519821f130a2d442918a811506083c23781d503da02043f18d051982055c40286a908c612ac287862b14dd0756247881082ef123c37c85bd102227e40ea850f044a051c2318a45152e148c0408675041e07b454140f58eb623840ab88ef11d623944738811151208a400485bd04ba29f4542808d1202211c315881714fa1eac51986130e9a2a7411684ab01ea264c2ea89810d3a042449081770b3e2a0a114c9010f5620444098817108e23844738a8911d62a1453e808d146627e443885bd044a1d3431f822d09562e1416182291502260434e820317b231e46938301124219d40108a8b139e094212ec8131032324c54142318e9a12ac116c4d70cb622820f6c8170bea07b425584d714de2284118865a82b32a14519892104ba052c4c287ab05322484542808d0f5628cc40b815909ae22840e8865b07661b14291822d1b8d056640c81588533123c408425d8f56123c2de881113f22e9440a8d6882b312ac4e485b51301053e4238901151e016422a8a850ab229f43e887ab1466056c0a7815902aa10546608811149e292452a88170fba1f8c03d867504ba1eac40281d515090976545825d150a023426b88a103a2))) (q (q (ReplayFast.packedGroup 6 0x34b42c942ff85fe2a3a2cdc59b10c10fd609283f48d5333a4354488b9b6e2a3a222c44511151d5e3ab8a828b7324c42dc44358bae10d2362c5010d89215642a8a868b4f169c5474061908a018225ac5150969295652a8a8e8a131424543409f813e29f22ddc1330b7522f645e8a8c97cb3024546414f843e053a372c6e51521134e2698a84970f049c64840a5814a29f22e8c1150ba11ef63de8a90898b135c262454b8a9629f2162c905058929a65348a8e906f19c441b441182521042387ca7f187e2f043874155827a05545f24b2f8b4a27243c98a1d12c52a663e5884515312cae5c2859f0bf92b463ae8a8c8dbf24843ae4643922a190a36cc2030dbd0f0e36c8d4115a2343c1e18ce119fe345a58fcce10785190e32183c2960b02ec47c404b9a2a1dfc025436f89be28fc1b74aeb863e2b460058d0f12291d1e54682f304c11cae3a3872a86430c845434abf9d3e252c1738aeb1aed19063208a80957722a40da822e8bf327142fc4ab3810206122dcc5b918112ac60cf82b28c7b16cc0dcc80503710f7e4e2863d07be0ae20dbc3c7122206da54ac4ab045210c2532c4ab162129165458c231489296e5c3838a948b260441783550659017e23f8b8700bd28b654387d70f06094c6034a218e621dc203bca7f011a086c03b47358e6a1dc24fdcbf5152d174609285d1156527662fa810901020c923a2c745152126d626f89051129268e23a85f4930f02043fc49099516283449086fd05722d2448448059a06201227cc7c71355131626286d1115213e232eca83098a34621b1ca7d08ee070200eccd719b2007432e836292ff28b46af49558a3e07c22c9c2b30b32164a496ca8f084a3762452cd5f19fa33bc452491f8ebe16dc21b488994fe24141be487989562a1a42ac8f515291fc654389b1157d009e013800317391f9e50683ea8b372a2c2cd8b2b0f160aca258c4ab09622714244879e8fbb2a3c09a8bde8b9b242c2e646d9863e10841bb88f9198a276465842ff85fe29122b5c6d914fd152e2b5854a8edf18f459785f88e97083c2af44f5948228cc382449d888610ac19744358b6e13d2208c13309390bae10d83ad05d6104421a470d95061cdc3864745860e2cb209dca8508a604ea38dc4850951101651b84048d8b1d7c36246df827a1c4236bc37f084a1cba362c491121627ea326ccc50f6a0d9a321cd1719c118ee67f8d168c532a3432688768bbb138c2ee460b874e0eac54d403591da00d225ac8550969180e4bf887e8adb33cc54545479516313456b8b0501fd14fe3d3856c8a7b377455c45298f56271410b44b9996a391224cc7ab183d0986546826106a22b4a230c91115623124055444f923e24b46778dea887f168c00b85d4882f33fc68b43f592161e946748804848b2a3c1db87d083270fec3b7418d831a2a04547813d150906360c680bb187e242c0c983fb18520fd420b8cb306ee2a043af849113f62a141e58d6515ce331466681370caa2a1c3e384910266204c6b98cdf08c6091404084b8831b06341e544338c762a1a218c431150d0fd620b8cb306ee2a0433a8a85079606a4573818d07ea2a0c05d89d9187e33143af8ccd026e33645a0860b0c2a137c3ca86d107f6309c61480bb187e02540c989050ac614f429f8ad70bd21f4c3214431895634ec5c8423b95161e444c3823a882f105c54582fb151d105e54783071a250fde54a881908e62c7a1fac6290c06331466c836687972a146a086c51a850d9e66681368487338421f86c51a7d08ee3f38a8a832702ec1fd8c3f0a0230a2089ca0d022635b4546411f85ea3072080ca33106a280a07fcad11515038e61f87011851023e54488310e35018648087a3112901463af84df16f1012e6908d36802f26744d18a9c802b16c465d400d950a2a3c006813d15022a443f881e5151a0c1c2128a83195a00542d2850f0e0a055428f8a8713622f9453e808d14fe1d7c26f89f316f216c42db8100801b2a1c542851f001a212c1b98d25197100365428a8d15222a3c21283070fe232b4541877f1a2a1f7467f8d0d1a4234dc0058917011e147c72d8dc9150e003474e80151da23ac477e8d410f8e0dcc3d0808d0132025c70e8a7d11da349402585591b6e1c8c2318293050a299c15f8017035e30ec118870503f211ac23683f507ee38c4204820f150206340e0854701fe0e4c0af816d1a122f8c0718c590862018455c404b950e29f44768dc91a822a145468a91151e10941838cad15061dfc68a87dd19fe34346908d3719c21cec00589170cae18e449683730f8e24047688efd1bbe047c53e8a83150e2a445468a8f060e2a142128675009628ac4448a3d0e4e19e43998b9f0931012e33a8ddf1b923504541877f1a2a2a443ee8cff1a1a348469b8ce10e76002c48b8657150e18e4496804b1c8e38c4028411f8e0a07e471884090806083c46781ff023e19bc61d846b091e06346848c591a86374c1e58e451c8e0b5c43c855b0dae0e2a08fca91151e10941f3840114fa1f1c4808a83082e03a44d58095162a346a080cc3b144101466f58e0119ee14844a582e714fa37245438a91150a2a3c2128ed11d623bf46a083cb1c7a374c7298d4319021b14618818d157626c439b84771d823b0c53381c1178d00365428a8d15222a3c21283070fe232b468a8ed10fba002c77e8d4107f2) (ReplayFast.packedGroup 6 0x198e33187ba90ef21cc43b49239c8a0b7c72345459ba61512002cd53000a1e12484ce451c8e14f416f82d7171d241e6a98d808cc7198c25c48ef8ea61a9a2a2cc070a89238e2cf8640917b073c13541579c3a055a2a3cdd31902301c2a345c1936231321accb3b06b116a62e08ed10b511f16094812d026624223b9ca95150d1dae0d881af0f710c0e54583030659032e47788e080871f143b5402f805e010c065447b998a155c3b9847a8def0bec18386f71515177624d85dc82ef05dc75148b78f123012459c84b198121de5e98c1e8e8f054c54240c39062030a09cc40908062a6a009ca8d075a1d1a007ca8f0026003c09c82fe9017315c54447a58096340468b463d9ba62cba1fac1c9039a031a1acc2b318761e9c4e9426986b22a2a11cc5011869068e2a181b518b905fe0408d0482ab135c62e412583622fd2091cdd50ed1045611281f080532a1409189c5005229fc24883f480532a1c09281150b7a24bc4e287a5146a2604134823904a600a41838001103a2e1c3c58a8915160fe41aa8c41159a0c9c040810915060fe42de8a35060e31143398aa502aa086c60e82a717ea05fa0aacc4519261b0c11284e302fe2fd40aa8d8c82ff2a0454b81f914fa083c23b8570824b04542de892f138a1e9451a898104d208e41298029060e31140008675035e06c40d483cd18ee2fd45418a87170e1e2c6498aa51516291431586c306aa02041cb820f064e04242b8886b0fc2068c405862102fd045608a8123024a21da014c7a5125e045409280290f9e27145198be5120218f231bca350c6d0d06546834115fe0d1243cca85011a2db227dc87f1642319427d47e788021f9a428c9c315211fc654281fb15ba157a3b5c78b186d1d2676089a51d851ba62998541127118fe1c6864d196517be6cb8b208aaf331437445479ca638f42a2cd93183e15066778de68a13083c38e448f950e00e428482b2890323b43b5447b9aa62f3c3c243fb88f62a1a1f2ca8d10be22f457c438d87f604dc6718ae103250c26483817685f32a0c3bf8c68849322340cd8b2082ef31b433f8e4e828704dc55680ba82770c241318afa81ff2a341d68ad2811326c4599407b8276137403d896d12d235fc4ea407b8276050c03d8a8901121f4c5478a8711ce03fc540848f106205dc1808559027a2a120bbc177028e333a0a1c4dd13a903fe4718a8681132a1409d808900f62a244b7848f06022a4c4b48a8f075a2cfc56b8a8109020e3404081430276135c2dd82b8811313744ea407b84922a145438921091e0c04382833d02762a4427183e509ba275415d8a8f075a1504543813b12420f9426e89d5091e2a3c1d6830101122a1c23789b1152210044a183eb0e920a9c1528a7d17ea01ec6614089811204f41c5816f03f1022609d89211522138c1f284dd13aa2a3c24785db08de26c454185a50576135c5d185f717ce083c5c28a7d03f21e44044815101fe2fd43dc82f88a832a04203813d071607e40b282030fea29f43dc845f0a1623b42368c9900e6151217cc45f05ed09265418541150e092409d8921152213744ea82bb091e2a3c203827906fe2a12124c13b12422a4426e89d505762a3c1808a810b4a26c4542837f04f2098c15282f705f209222a0c13b12422a4426e89d50576123c54785410276248454884dd13aa0aec547854704f20dfc5424547950a0c04247813b09ba275454783ad167e2b5c49e84d712de24944b48a930902050c543803908de1fc22a0ca81080e09e41bf8a84891f24845478a91084a2a121f2ca7f09be04ea0a1c14315010be612980fe828731f40a182f886c32a442128cac866f214445b88b3057104ee4918925027629fc5da890b12d6126461d848d0ebe155a10bc737119d071e107815b88de2e8a09dc92115222a3c542842512da25bc4b5892512d20c0424c8cb5106230ec6748a83151232b409d8675016a1b0c368848f120221e4408413b950a24845488a8f084a0c044b5849910622a244b78a83193e249465a8ce91876212c480896d112e31644b48c970802123c09d881102b6147c2858bb314c6157c56c8a7d150218fc63d81c7170904ee490830115222a3c542842507ca0cf464b84010e062a0c4b6896f12d2085c2478337151e2a142128279150e0d845408453027604f43dc838b02ca1fd219bcad7167e2a4c2a38a81066e17e431f894705f217bc2a080ee9977064c5904cb98f26239c3fc4849920221244504cb59092126246bc9011092235a27cc90109f13166480896d12d6316444a4cab971212c2648c5071955316654783ad12da24944b48217187523a654184c7143a23a2626ca8708ee23b43c14b1f9a3a2aba05dc0bb026e338c5708d968de332c46cb46e9960a3334671864d1966365a34cc69915111a0e5408cb10f6a1a0a34cc793143a1a6443646439226190a0e5c7df126224540258b1e83671ba40e581d10de22a740d987fe81232c140484c1f9c0633da604ce0319f124e670189388e7f380467c444f8e7e113a603c73f1bd91cee39d844e965f1cec6f6442188423432595c4211a1d002e210800a863f0c7c6864931863e343a3efc31f0015026e04d87de90ff026c43f47858136342a1fdc3fb0f0923e61fd88f8817702ec3c242a193622cba14dc12d16550a5e14d829705422a1c2e187c7162103d607a8a908b27)) (q (ReplayFast.packedGroup 6 0x374c2258e251c72324422480570bd2201472d887d186d015e4678e9f187e29fc4ff8cb101762a3c542808d084a2b641e58e1d160a24c40a5863b04862ecc1e1844f0a4238c44a9821f15162c746e48dd30896389471c8c9108920bec1d48ed10f562a245f683f90bb219d42778a8112d639147238c67059221f445d82db076a04a400184a5029a0adc129849300ad30de6408c6f05c125ae6c482e11cb631ba43eca3f150a29fc10f808d1c8e1eec29e887d0169233e5438a7f151e2c7461f89ff196202ec542808d084a2b641e58e1d160a24c40a5863b04862ecc1e1844f0a4238c44a9821f0bb212dc3bf8d1509de083c67f88cf12d62c745428a7f043e0234547814b09de27fc540842515b2169454c8af90cea01ec55089b10be632dc61b496b9d5e3b445428e1d1a8237246e9844b1c4a38e46488e5b0492320422d8d670eda3b24434876712d530de2378454963b30fc53f89ff196202ec5828931150a2a3c0a584250c76023456c824307860f2c22781b1043e129c5468ed111162a1c6e48e5b02ae38745428a8f084a29fc0468ad90362087c2538a8d0296222c5438c3f13fe32c405d83cb1b92374c2258e25160a24c431d82431766396c76883c3089e14842ec877f1a2a13bc1078cff119e2b267588a8d1a822a1471889531c7232441248c811ace116c4b0817710d23a7424e8a9b8d0e33ca467ccb1119d25ae3e7849c8387083c5a281c315910b66446896b02ef38c47588e3919223204675896102ee13ca169c2d305b22a6a43ec87d16390b267228e4705ae0b7c59340a3986e230a050c0a301420b243a14ce392ba33d21b2cd6719c505de7588a8d1d923b2c7608ec315de3ad41b2817685c33a7c17042499c3a2a246378da31c8a391c63388c305b6092419040878802021a67bc01f0042349a59ecb7d19ed23de47b8b3d056d33f61df8b1096cb252c58c895e850b0a441428b64955b2ab41b34ccb9d3e2a2c71c8c911902332c6758ea312c231bc4348e47088622ec627c7cf053a313a484c7cf065d063e4848003031d13ce43484f299f71f3c22141379da204dc5464cf981762ab40484c25868a045c6124cf78eaa1f3a170cea319950b36544807105c20b32612c2b705b6309257fc94515da0b9c57f4cf590d2338e76484f399c6110a05fca81017e167c279864083732cdc0dc8a6b1372308a679cc4f0f9d338e3b387ce866f1b4c19b4cdf91a2110a665ce9f1516332c5bf87670f9e110c018c03112c230c43438eae96973a8c6654ab99bbe24cc364873a831f39147238ab905be0b5c0c748998f462e0a11acac3093624445a58235113133663008c2892bf0b9c64088e392ba33ac4ba8ec908861d9c468466195021eec33088e28e13393c38448ff91fe3b1a3b6c76d12bd33363b68eba986330c44af4ccb98623aea648ce3f1ca9254e71e8952922f38f472a47df8fbe245a005c00b122d244e4898916922b1f7c48a4a95801624524bacefb12e923c677d88f091a33bec46848699dfa25d2408cefd11e11f3e77e88d083d707ac54540878dc6021a3adca9515151bde18086f68a7f14fc1594637909a21a220dcae70eb50a6e099829a83db1f3c4084135826a07b21fbc3f7150d001605d800480ff141c03f429f8c6e2a3214bc29f052d0a66425829885cb1074172420d8836083241ec83d192104ee09d8a8c97b72f6c547409b8f0a026a2dcc5b9151912d634084b48b7704ac2dd4785871a1e12493c7ad01fd0d1e4938346963b29fc06a8047036d1ece76487671d4600c45be87b28aab28fc2aa410798f2041a09bcdc902ad02460488136934b27244d282b8901b14844a546638f462032330c7bb0cc2198a375ca871b921baa4b5c0af1c49233e46789cc901b243c40649279482249c56945b5947e25ac2da41eb8b4607ac3df481192021e8c408400993960022218c8ed08610b1e58e8749058e0d6a0a6c9010f8e3442019c04f029a09ec0194cc398521caa44ac4dd11290ff603983fc963f170c5a94abf9a2a1dfc58f41578c72377c66e85331d622a2c3438e9f1dfa374c225854102ae1de47188abe997331946b78d48885f02041c543a987220ea41c543ff88ea28b2172c39507fe0b942174cb5810230b252ecdc9150e377c31c8a5c985b2a1c4738c2c8dd7374c225420d87360832332cc290d4d120e375888c87630ec45d5419b8cca120c0cd45418e7e15046044c6d98aa160c6294c59963a1d2454e4bb39bbe21cc5d94c579baa379c4bf4c3797ce22b2208cd2b082234a25f3c127025225ca5e9c12f026625ca043ca8d15221ec44e38a41010d2ece6c986c90a892e3e65c8a868337332c0cd4b878efe34546a98d1d175233fc590416b82d636825b6cdc9015e1da4604475b951e06c43ad455592d6155405a4b3399fe1d8a20bc931082e090a0aec16b02ba1fb2597c88d06410f2636883c895ff320477e8d3c915732cc4554183875e04d40c14af9947e137465a4ae1919623041354add844a25aa54acbc713c52a4e43089e11a4529164188d828bdf2a0465886650bdd27f65488a33100d270e507883510e926963c8896292df360417c496d914a38920a1cccd028525ae51f89fc92d326b42fa49478bd22b22359caa50d65078e0f181c30571250e3bf8aae8d671acc15c493d9abe3022405ca89106a202a492c27905ed) (q (ReplayFast.packedGroup 6 0x11dc392886b0e26130439384310c5a1b0a08acddf150a2a3c212814b151a2a1c31c8dc91a821dfc68a8cb106ee1f7c32b89331cb600cc26f8bdf01020c1c48783c518520e340a68115029a2a2c6a08cb106ee00cc5428a8f084a052c5468a87078a30a41c68931009633846ef86391b921dfc68a87df0cae24cc5408e5b09be2f7c0408307075e243c33a83cb026e0f8c1e68a3707b22e0c0cc8cd50f5a0d245fd8ac5063216fc3618b390d9e2a94616800315122e7455b4115822a2a5c28f808d0f42089412b8b171512143c20d41159a8232c41bb89310096338454084df150a2a3c0a5890f03e2142456c811519fe342432981370ce628dc21b806104ba1a2c23a85d317690536542814d0a3e02341b9414d950216945428a8f084a052c5468a870c72377c6e48d410efe345465883770fbe195c4998033078a30a41c689310096338466e85331cb6137c5ef8081060e3b444878e3107aa2a14547814b14462a042d28425151a2a1c6a08d1519620ddc01983c518520e34498804b19c2396c5ef80810d1a1f4c33a814d150e27cc540414d82b22a1433a8a8f0296288c6a08cb106ee00cc2128a8d150e0f14614838d1262012c6708a811cb634545ef80810d1a1f4c1078207029a083c33a8a8707c60f3451b87210eb233543928aa500e60ffa0a6c14d11ce25640fa415990f2329c14b867509be243c0218159075210da14bc39511ce26e43c98b8f052e0f1c40a83ef0cf50f560f8850915b2045412b816919fe342432986eb0386254c20d8a3707a9106e0308d2d04b90fbe5158a3d09650ea62db8bb4872b0e341e58ddf150a2a3c212814b151a372466e86eb038638747128e311c72324454386391a821dfc1bb87df0cae24cc29989531902116c5ef8ed1029a05dc1ca8e9c829b0e341e58ddf150a2a3c212814b151a372466e86eb038638747128e311c72324454386391a821dfc1bb87df0cae24cc29989531902116c544868d0fa60c1c5ef8ed1121e05340bb8e451c8e3a7445d82d707520c7409c875f09222a9c2558a3a87ab143c5448e1b0ef205321e3c4df19aa35c21e2c5011a490ed64088cfa86cb377c375814c85833ac44b08a8d02ee21a474e8a9b088505f67648e39102231bc2218ea3167905367588a8d1c6221dc5768c8108b6389471c814c82d305a40be85f084bb022c6424257921e1464246814e846b33ac25b8ce28467145446b40478f5a26d2019c233008e00cc53f89ff15022a1410f808d151e129c0a5842515b20edc0d887d105f630e4543423394fe011c542808d151a2a1410f8a8f094e052c2128ad90362222a023ca85008e109454741f5950e19744d88a53172106e63d589010fc5020e63783211189011e0238a8514fe023410f803313fe2a043d58a8f02962b642778675041e020c51f8a8718720bec41889010f8e06e2041c6cf1a61011e5468047151e2a1453f821f011a052c27786730066283c1078ad907c627fc11a83b51515011e0198a8514fe087c0468a8f029613bc1078ad90cea27fc54081f5187e29fc4ff8cb101760f0c6a08b0512622a14046821f19fe345c6708ab9151e2b641e58ddf10e60d9401987791c6225140a5842d078a0f5441f85d909de083c33a8a8d060e0ebc7588a810d0e2a1c375825d0c7205fc39f895915da011c53f89ff00662a140468ad90cea087c0a584ef041e2564540865d0835011e74f844912ba106c3cb8a1714363a7c5438a8d0d0e1de4718877f1a2a3ac467f8a8514fe087c0468bc1187e350416088a9098a1b4406d8abb07de28f40848083008e0f1c48885e70f5a30ac2df87950466170c12b8477185221fc44683211c4e38e46c48ceb1d92204424e87cf0eaa2df47518e5b18dd07d65458a1d0cba2e9c54389b11859020e546828914f607d40418326885b29fc4ff8a85011a087c5478ad9029613bc1078675151a00cc11a8a8b143a0ed220dccb507150ed65d38a810cba32d45ef4235950a29fc10f808d029613bc1078ad90cea0c1c01989ff15022a1c12e817f12b230b409384c50f2e1b4406d872707de08d42cc846510ae216421641c38e7e070c2a043658a661ba40e1c63918e905360bb8c6f1d3a359c3438ce280af21a46378364806729fc542821f011a2a3c253842515b206c401983e10fe62a3c019805700522a1453f808d084a27fc56c867515022be402c82b30b3213a202bcc3f14fe27fc65880bb151e2a14046842515b20f2c70e8b051262052c31d82431766087c02b8a87151a2a2c6e48dd3089638946a085d90efe33fc5e08d15150213bc01983e3079a05fc0508c2910fe223419088c5192227343438e9f1d620f0c22785211c62254c46184490aa225746758ec91da2255c72d8b7d04923a8a02bca8d150a29fc10f808d151e052c277820f006627fc540842515b219d43ac80730e421b3c2d28bd5141a0ebc1e683e107c6240452a8a2701022a1c3e98725145a11d42658b15038500ce5478a8514fe023410f84a7084a2b640d8814b00ae0edc3dc803307062a2a019ca87151e2a14212814b00ae29fc4ff808d15b206c410f84a70f7213bc107841b006600fc5d14057950e30fc53f89ff196202ec5478a85011a109456c83cb1c3a2c14498814b0c76090c5d983c3089e14847188953163a1eac10f8901119e2a2c17d8bed1d3e19d42ec8ed11b92) (ReplayFast.packedGroup 6 0xd3e62b8e2481bb03741a7441b950e23d423983f70a1a1f4c5ed43ff8d8a10c21f7c9c51735042e751810b12ee12dc76243e789ee2a821eac5d7091d0f1e15282a717e90ef65438793136219b21dacc2714fa2c845a0887f09f604bc3a943b38ab6182c1c543a99ade31b429e43a19202010c47687c70e2a0e8216bce451c8e0b5c16f860a8217042c54643a39862258425b8eb0874311ac1d9410b9d62042a1cac68718e5028e051853c80633a7c5458ea3199a2dfc3b388d1006212721a4c9c50b7a14721a0ca37138a1eac2de84ad13010c663628d72862f122448086f88623137462e42d19c62254c71c8c9112bd0b3e47c863e852f2a443398256852b11ac2c9425d9522214c437425b9522211c60d42579522211c51b8ca284432a4451b822084ab2a4451b8806844320d43d842138842012a071c0bb01c60e32103c19301c6365a0fbc8f901c62c120faceb1151a2a2c74f868711c507ae468849c83cf1eec0018e4518ce0aa42c741e39c4a320471c891683b72a140d28b60837328dc44a4169976a24620a7ca810e7212e43308667134505361a7829515a5043618983150219051641880c8821b04345424137990233ac08ec94b18de0b9c75189611d6a3b2c27941158ebe10e2086c58b03e5042e4b08d38814f241405340c9947e06e205bc3cb16ed02ce1ce8c2c80cb055c5464033955a0e32013c033004e2a3c032817881430d9c5844085908a13c202ec3f90b91009e5428027084a2a3a013c05d106202840198905004e2a341de8a8509be021454b822504322a3c3468bdf060e1f4c0408a8711ce237c28f81f7073e083c54080b30142021454680270d1a2a3c1838bdf077a02dc5208b51062e0a3c1a440b7810a2a3402e8a8501422a5c10c821f00662414418868d0fa62a1c47388df0a3e0e7c540853b17be020426f811500c234b2059ca8b143a2e3c52987930cba2f2415c879b0b4229041478348810b2a140a58a8e80bb2a240508033120a2a3454284df010a0a9c1528145152e086402e839f1ac6147c188814f0a1e18bc438405d950a02845448085054e0a940a28a97109600cc4828027151a0ef405b8a8f17be222c183811d0fea143c4da87ad068202cc02e80c90e3a147c401814e8193081c1d0810d021502de54280a11512021415382a5028a2a5c10c884b0066137c0138a8d077a0bd42878871136a16fc3d6834117be33c418d87f4810b00cc26f8a89014224145468a85026e2a5c10c8a8f060e143c4388085073e147c317814e810b02840198a85026e2a5c10c84df15122a3454783070a1e21c410f8a8717be02040648a8b0fce08944828a810b4a0534042884504ae34b461d8c8503b607d2042c03309be032454680a115161f9c5428a87151e04dc5ef808115120c1c2878a810b4a053454b821910e216fc013868d04f21f4c1098221043e089448283bd033226d43d6834117f602dc0598bc303ce2a2c54085a50b7e0204544820f040e31ec593816903c60e8403982d704560e8c04281eb059d079e38e851f029e237c3458a590ce2079c2d0878b0fd2362c2fb41f596262a920f5c25b04a9077e76481598eaa0ed20a6ca8b0f221cb43df826f112d032654280a1026e2a5c1098221043200cc26f8a89120a009c54683bd05ea0fe42f0850f07ce100c43888470ce62e0c2df825d0f5a000c1a080c9069a2f0a09bca8502962a3a050c027151a2a140d781b10142222a08ac22509be32a45b9825d16d62aac39441059ab225f207ccbb50f6d03de33f8aec81932a2454682f507f22ec44da81990f5a0b341448c2481432a140a58a8e804f2a3c032802702f200ca032ca8503522cc2013ca85151e10940a580a113fe03e46ef8a85151e10940a58a8d150e18e46e48d410efe345405089ff187a2c143ef8657126604d474e8a8b1cb61a343e98ed11c6233fc18f804b19c2337429980271062211c70e8a5d12a60b9c0bb8e250dd60f2c66c80c8804f19d45428a8f084a2a3405081351516080c0a58a8717be020434687d3004e239c3d08a1d0f26294c4d780f71721009e5428a8f084a052c546868d0fa62a1c0508033078a30a406483cb0dd618e46ef8dc91a821dfc68a89ff187a2c143ef8657126633fc18f804b19c233742998675026a3a7454582031cb6137c18383af1da2243c7188a891c3a29744a982e71c4a05dc1f183cd146e0f645c181990f5a0d245fd8ac50b7e1afc36182250d9e024c288802700ca0b4207cc39f0a3e0dca07bcca703d503264ff8c3d0066243c5428cf918aa314c2b985790ebe124455384ca8143396c68a877f150a2a3c212814b151a2a1c31c8dc917be02046ef8d41150232c41bb87df0cae24cc08a8831108e212c5448cff063e012c67080a1022a20c45448a85151e10945468307109621144238a810066137c0a58bdf0102243c2d28137022a20c470e8a85151e10940a58a8d1a8232c41bb830719fe0c7c0258ce114ba377c54386391b921dfc68a87df0cae24cc290884b108e396c01984df17be020434687d31da219d40a68c29071a0e541e58105019203dc07c8a230dd603cc0468e25187a0e045644137952e1f9c6d88703044a087c12b8871187634b40ef81db0b5a2f144f0815881432a2c09b870307f20f2c05d838d187a30a4050887882b32c4c15c414d950216945438737189a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x389c70e8321077a2234659887e81c3135c3688c5c816327143d58cd10b660c0427a8da680272a1c53e8a8500261f1c4808c491062212c54483f9151e0bec64b404990962f62009ca83150e29f45458217150a004c2128a8e80272a1c3e38a7d11da172c53f80131afa140c46c40139516344c53e8a8715062a1454580130f8e23b42e58a7f151e04f40fc80370c72377c6a08dc90efe309c47c8d150fbe195c4998cff063e012c6708cdd0a6608140ff820f1da230fc72d83070e0a10242018e310766240446c80fb11b63144624850301ca251461d884b10622b6423d866f0fce387432980e9173e12c41b24037841e2a2443684c70b2e20e40588d2d0545004e0d18a7d150e00dc47a8a83098e2a1419b8a810e6e28a44ee88230a0629fc10d838508f2336c54780e1141e004c15b81010ade0e62009ca7f0232004c3e38dc10091038619b8a81150e00dc54189dd14fa29fc4188a8503460e1439b847911ea131c66d8a8f084a0bb439e8a2918fe17ac5c481530436140c25382fb08ee20ac0708ab500f22fd43dc800102820acc54685990e821eac2ee4399916e32fa1c2c21715150cde54281a3006e2a0c5438337084a2a3a19bca8514fa117453f821b106235f422985030132302c5148a8f19a615843e98a8b15e22b5a176ca87150211dc24783d50309068e1c28a8b150e00dc5418a85034628a46698a8083472a0c53e8a87006e23d4285850710620e64540873708ee0bb42618a8d147e068c543883114fa23d43c487cb16221ff462441a3856634b455085cf0b32068c3a085fb088213b415c8649093e23f448189911a5e0cda261ca83151e2a142128a7d073200dc2858507070a2a2c41882fb075a107c3e989011891107e5438a8108ee2cfc5d08185091d0e661c28a8b19a62a121c2ca8f070a10945424385950600dc53e8a8711ea131c4188c8f0f2628742618a8f083e2cec54385030a162a1410b813d15be03bc2ce85a308aa00e41358a8d060e15620f1c17914fd00de5418a8714fa2a2454781e3070a31141cc8a8f070a31140f18a7d150e2a0c5428217027a31fc01b439995160bec1fc88470472043c53f84e90a06141c63f8a851afa17ac0a881531502117c39b847705de14bc08f8a41151a0adc2b78039056614fc62487a704a6216c0668995073113a653e88ed0f8e23621feca7d11da12d42b280390a9616743ed87d917ed00de4768037141a3114423810f0eea32fc3918bff15190e160f18a8f15122a0c5438a7d07fa13a454582fb176e212c15282a7070a31fc5fa8a84870b29f447688d90eea2a145238bf515020e1439b84770bca15c42cc803889d329f41fe81e3150e2a0c10b8a8f150a04f463f88ed11b21f1c54343fd951e109454243eb896e2a2a0f1ca7d03c62a1c47685de876b1a7c2b84229950e08a453e41e3950e1f1c53e8a8f150a078c545842515121c0c42589011891078e54387c714fa2a1c5418a89151e19b474e8e5b1c3a345461388f90efe1f7c6e48d410cae199c53f821719fe0c7c0258ce10e76148454284250ce2140c56c82cf1a12194c2a2855105ce374c603813d12aa0894283850b03f2083c61f8e311da213a42de8a9908aa275451f8b791a5a0afc2ce859309c60ed444681e311160a9c64c83fd07d513a67688dc9150e2a340bb83ad060e38941c58a3902de13a2338ca7d150e23b446c466d950a334c10b4667951e2a142128a89150e29f42808667150e29f45418a8f150a109410b813d0cda1f4c3e687cb0e4634b45088a8c8cdb29f454388ed0a022362333ca8b0e06212c48287b6846b0b9c71282350cc318b464041118f4e1e1c1298b3702210f6e53e8a4d1485068e53e84c10da2068a114c47314ce1ebc1144155950e2a0423b873716762cfc5d083db030a11c401c825f154a055415c4217842e2a022f2ca7d0976179232ecbe9150118fe1ca8e9c8c77231469a462d90ba32422a8ce3112a5028e6c480a30aa1015e640894b08b6257402b41e3951a12dc7578dc90ed225fc5b6895315fe0b9c3bc82351c3a078a30dc237105d184657c86108c17243c4268898890f04d4547444b890e374208eceaf151a3a7c5458c8119d62584225811c80472a4421288ed02961c0c4aa88b2803f007c01188f68bc330fc43f45d9908e28dc0cc44fb8a0230d454285d309f504de74f895305ce3abc09b44bd920a211c25e41379c4a04da2e9cca1150913ee54783b702960e0c5af87d309010a7654783b7029613ea04eceaf151a3a7c545829d013a351c5b245678ace192c38d45c9863e2452274c3b5111904465c280cc821f0444087850b0eed04de71c84e9163204da2d6cbf509f71ee41c144f3951a142c28382b709e60aca1a4ca8d15f211ac1a442b78a1613ea066c9d90c8101260668049056d16867578e9f0a82254c57f82e709d1163e4a9895f05a22d6c576450d8dc2186c42f40df85260a4406340cd94fe037c06644fb8a0e12b2279c7a7053d0f5654384770bb60f5223cca7d0a0e11e2278c68f12d22a72274ceaf151a391463387791686332a1b5c75306d51236344891e88cb30c467587b2885b331421643b5998a309c5408cb303260ed2225ce451c8e319c43488bf189e110a21ccea3199a0e8c08e88691d62110c25b8cf2846b2a347578234876b2c845e783b4885b2a0465887b51975) (ReplayFast.packedGroup 6 0x2a2c53e85030132025c11485610ab200da02ec60114f9015e18385e8809329f439b8a89098e208c20c881f0302073c1ba403795162a1c4f182b90f223542011ca85002610a45438a7d151e008c4768049006e1c0c15382a517ea31fc4594037951e29f454388ed004635046e48c2711f200dc658838d1262245432b8a8115061cdc00984291512386c08584c7106228a44ee8e9f1da2140c63f8c3f15aa17ac72d8cc517121ed40c98e311aa61de452585c50ea63384505873b1ba61514290894b15da0b9c64082e118de38e47128a3919fe1caa024ca8314fa2a1c01b82171515008e6a08dc9184e23e401b8cb1071a24c448a8657150e29f4540847715061cdc5478a85002610a468a804b19c21cec02e82fb11da179405e8c3f00921c0c1fc87051cb638c415382a517ea3b440118a8300262a3c01b842900ba0bec02483f916a23b445428703054e0a945fa884b1cb602f453f8a7d150e23b454084770e6e17946a08dc9184e23e4658838d1262245432b804b19c21cec26382b51452208c66d8503119a235456c8beb146233143da82ed0326354c4d985e90ca6118c19689ab00ca266400a40239c3a148402b8a8f006e01740248a85017a29fc53e8a87043e008a02bccc5042e1ed40c980050ca6374c2a280e5010215c4084859f0b3200e449a87e50ea6094c3538327015e389409b862d1c721a1c19a81e700ad03966e485450a423b44543846307161bac032833b026d015e7588056818b03141594049950a2a3c01b805d017a30fc53f8a8314fa2a1c4768a8108ee1cdc2f282fb1a82372461388f919620e3449889150cae012c670873b1a2a004c2148a891c3601242638a290a423a7c66d8ed10a06234c56c8e5b198a38c43da82ed03261de452589451aa626cc17386531ba615145768c8105c231bc71c8e250dd628e423186a70bd62e243a940bd950629f454388ed150211dc39b85e505f6004c214850113ba16346d68a890e060fe415382a510962d4446e8bf5033200e46eb86ff0945017601b8a83150e29f410b8a8a809329f41de8a88806f2a3c542801308522a1c53e813d11da03ec3e3803718fe040c0248cc0806f2a1c54280fb0f8e2a3c1cb82fb1a82372461388f9034633fc2e48657063e04f4009842903f207fc1028a7d15063454025877f19c21cec7688cd30716377c04a863919ba14cc01b870307f21c1402e8e5b1c62212c5a882cf120223746848c3f0ca6374c37581411b92374c6ef8cdd0dd6150405e8a870c72309c47c85c90cae1cec299868708060e9c16b833b01ca2bb475881570202015a0a0ca8d1a260c5c3d585bd0b421d444174037950e2a1407d8cd30c7235046e48c2711f22a3c0d18cff0b92195c541831f0096338439d8ddf19ba14cc09e801308523b443e381f914fa23b45448e1b006e297474f8e3102821de44a982cf15da342422486530dd6389471c8d8905c2396c6374101820238e207dca8f002610a453e8a8715062a2c07d810b0e8a344a085ca89106221b207dca8b1a2635046e48c2711f22a3c0d18cff0b92195c541831f0096338439d8165059e34243298dd3180e1ba46628ed114fa2a1c542813d002610a40fc8a8b006e1dfc68a8e9d03fe081410783070e0a38c42018409076603ec46d80e5128a396c173810b1cb6004c2148a7d150e2a0c5428a8f027a068c0fc8a8b006e0c1c3828409040a100c0ff83b301f6039446d850f1a82372461388f919fe172432b831f0096338439d8165059e34243298dd3180e1ba46628ed10efe345410788ed11aa140428588cd12aa30fc1128603111a2db40578177153201ec2de833b06b234b464f842f057e2c1c07084e3047632f425884730fa21e0c1538c9900e60602085c235096e05e419d8c3f15ae0e2c30187d302de057c44681831966335c5b680af1c3a111c5768e250c76230c6408ea30eda23cc666810b03bd08d674e8a7d150e2a0c0098429151638c46e48c2711f233fc2e48657063e012c670873b1ba6301c37489451cb60b9c76888ed046a2a0c009842915160c1c6e48dd31da2309c47c8cff063e012c670877f1a2a3a74107840708c61f4c0b7815f030632cc66b8e1d0326151459082d8846b0d943e3895b1c3905de74e8e31128a0b9c5458cff184e29f4758817715fe3894713801d1c3a111c4748cb282cb2a2c0b28d1283072a0c50e823482cb004c2148a7d150e2a0c5428a8f027a068c0fc803715b2026404b85610e0a396c10f8ed11a82372461388f919fe172432b831f0096338439d81ff0fba100c2048e310ab605bc0af81650d7a236c659830f071a1fcc6848ddf0ca61e8466e8e1d0a6625141b2833d0306124c607423594fa2a1c476801308522a0c2638a2909421e4c15a80ef00fa168c2ce842f117a0ec20d1ca7d150e2a3c009842914fe068c3e388dc83472a0c5438a7d151e004c2148a8b0d3208d43a28a8d14fe241453e85011676068c1be848b13a908d653f8a8302f22a1c5458a7d15061a6453f89050a0236b4547801308522a34183850f0ebe0df4028848b0b6216dc61d858883472a3453f890514fa1404476875f06fa28fc2ae82470c2a35541ed41318aa208d202ec8ed150a04c410f8a6308a6255404c88b300b905065428131043e25544ad4013950e29f400988ed0f8e145a08cc14b02fd04066138a7d1c4a)) (q (ReplayFast.packedGroup 6 0x140453f8503151e031c2e98a850202086c0f885eb02a2233446a850b0a0e025c54682f300262a4454783ad14fa2a1c53f88ed146e014c5d087b900f2037a029ca810e6e2a1c5c4847708e2014a06ec6970fa9031e0098a7d150e2a4447685de818b2a043e987cb00721bcc5508ab280a71f940c280c4805f2a3417983f500a600bc53d402d82022a1453e850114fe086c283850b0a06004c5488847012e2a1c036811101ea2a3407e8a8f072e1fc420e842305e60eb43e381ff1b821bcc3dc807918b6031c016828d01fe0374144410180262a444238a8714fa34940098a91146e19cc53e8a870202038448087c71676211c47680970a162a3c0c58a810e6e11dc0af82b7138a0c5c14a844d0b0d057e0098a91150e29f44768101012e057c0c18a8f0316177c2e98e5b1b92377c6a08c2711f20b3c498804b19c233742808c3f150232c46628193000a194c37581c3042e3a7c3da84770e6e3b4431c8d150efe1f7c32b89330a6628dc33980e10f8e2a34758868705e60b440c88e251c4e17ac70e8321171210cc477419192022a1c3e388ed12aa089458384ab135617a43c1418b946e19cc07088ed150a04f42ef85d312aa27e41128b0709f1060e54888471a4a23b45488503151e2b642e985de82032a1c0808a7d00262a444238d2482d72a3c17987c7148e174c46c410180262a4451b867301c2025c53e8b3b108e2a1c2858a8f02d62a0408085bd056e05942b7875d0b26174c60281a104a62e140c182f317c9060e2008a8108ee1cdc10b8673019a17ac4aa8463044a02041da8bf0820335046e48d15184e23e43bf87df0cae05ac34189310096338439d8a7d150e085c74f8a8100262a44658850b1da22a3c2818a370ce603845428097028230fc0af8a8d1d621a1c1798e5b02ee174c46a8ad9198a064c00286531ba6301c37481811c3a1514718810083032a1c54084770e6e2cec548867311da0954176843313662e1423185eb1712190458d81d903ae21520bbca7d15222a1c47685de82df02042c3416b802629f459d8a8f1522211c5438097150a05ac2de82b702ca174c52382f317c905ae0098a7d151e025c1cb8a85027a2a4454388ed151a0bcc23185d30bbd040e61382cf02050596548810f01e905065488a370ce629f459d8a8711da14046d684df02822a0439b847705de305c1b1891f18ba27cc2c384bd0da626b4527856882bf004c5438a9114fa29fc28088471a4905064828a91151e00943398a4705e628445464111950a174c523800f151e0bf4673410b94fa23b4540873708ee17943398a89175a131c507878f0f12336c4218aa10b2607645c487410d65040e67f8d088203254c6138a7d0b1e257c0578aed111a39147238c6707521e0444040fb91262fba074ca91108e28342e98ca5021e1ef433e8681197e00e4233888f18910396548884714fa23b45458a0d1b5a10f411c84810a762a3c5248a4f0fa61f2c1fe8039197e04f42ce84af10c228cc5128a8d075a0e1c2b689e10fb20ae464a854a812f004c5488a7d150e2a2c10b88ed141a2a1459d8673052e28dc2578a8f125604f401c8601012e07e205eca7d150e11b45428a8f027a19cc2ac8a6704be03b415c40978ce60fdc5068a87041e03a40768773172211b449f898f097632ba036ca850a061404551405d9522283436f40499c8a391c46d82df0ab500de6378da90c75008e12f80bc802700dc009802313ce27b44f78a8508522a0c5438a7d151e0124540873708ee017417d88ed0bca1c0453f821b01ca140c63f84a70bd6054c32e806d07f2117c5c58a8d0b72025a072ca7d11da330204bc039150211dc466850b05660444602406d94fa23b407d405d950629f40248a87042e2a2a024c037002610a45428a8f027a008c4f78a8714fa23b463f8cc0806f004c01189e713e227bc4ef842915062a1c53e80370d9e012452f822501ca298a024ca810e6e167c3894037950e1f1c009802313ce27b44f88a83150e29f404b8a81006e2cec48080e1052a12ac22b40379506025c53e8a810e6e2a3c01b82fb00ba004c01189e713da27c45428a8711da2cec02485eb02a2054c32e80e1086a04040018a6109fe03ec4d9810907f2117c192832b04a6093c0b58bf518ee0c2c0368c051b29040659d89ed020101260118013149e29245418a7d16762a1c4768097150211dc39b8a8f006e0bec4f389ed13e227bc4ef8a850852118c0408935189a1f941df825300920fe405e850b119a25541128a6f0d8e2fc42c98571170a0bb415c85bf151a08dc084882d0302062c35a889f035601cc3b8827b1b6a117c1654101950e23b423b802b052902f60e080bc81f736fc54040bd94ce0ae204bc03700ba2a3c009802313e2277c5428429150e29f409e81f9041e03a466989f909f100de54387c71516004c01189ed13e2277c5418a8714fa040453e8a8700462a2c02e8a8f002627c44ef8a85085204f40fc820f01d203ec009802313be01745478a7d13e210a4542813d03f2083c0748a8715062a2c4f389ed11da2cec5248a4f012e298c112803708e608a428580bd169215643fb8307077e2fc4546403795162a1c01b82b90ab20c1c12340fb9a2603ec218410195021cdc23b89b10b4a372c2f886b30322313207dc3070bd213e2072c5031a4902f654387830fca0efc3c58d9e812f) (ReplayFast.packedGroup 6 0x2a1c0028a831502277461f8a7d0e6e28a400986751b922a146a083cb035206c40d786571ba633fc3ab8d150f4a2a2c3bf82430e76301c3748e5b08f2142c5478ed1053a0bec3dc8cc5085a107c3da82ed111a0eb42d780af16da2a3409280011b1e15bc71880c4817b064c1c68d15170e1dfc6e9854515da32041708c6f1c7238945998a38804729f454380251506001454080bd070a2a4439b8a29150a2dbc23c8d8f151e00e43c480230ba22a3205ec00515062a445078a87004a2a0453e8a29002619d41108255146e0c04070850b11aa0602026ca91056e1d72012c02514fe00140098a85017a06a45488835034a069c54787b91506283c33a80e5004a29fc0028013150a02f40d48a91106a2a3c5418a0f034e069433a8a8714fa321c5d58a8d009a10ac651810f00ea221c41e40e595160e5c072842b17021b8c180811081cb2a3c5488a0f150a01345238a8d060227f2012c013150a02f40d48a91150629f4547813d150e001447a86750a02241401280e5072e05ac0a040e5950e004c54280bd03522a445478a7d120a0094072414199da27f454640bd950a2a3c09e8013017a2b9c0d881af19a6222c6898a8a812319d46138a7d031a0f2c3da877b012102f654280051506004c33a8a9104aa02f450783011516095c523411d8d8a178207dca8f027a222a062ce9f0ef2252c1738a8d184e29f42d08aed1d823b0c08e8999132e0daa04ec4c7143a275c5224099885601b2002c005151d02463a9809080ff142c234405395160bd41fc809918ee117c1f4824f00a5015621c82e080a70cd45664005950a00145448a83002619d45438a7d15ce06a40d881af0f72014c54084770e6e015454582fb07f2027417d83ad00fe24b204eca8d147e16f407088ed1676055404a809d136616bc6dd874717ea117c12782650606033432583e4813b2a0454385710a1a167c2cc8b85057200e42fa8a51154208f430d407f854a0bda02aca8314fa085c5434053800a334c002801315ce06bc0d887b9027a1c8c6898a8a808b274c2c94005950a2a4453e8a8711da00142e985de800b00140228a8714fa2a0423b88ed15061cdc2f28a9100fe008c5468a330ade00e448087ab138a01646e2851d0c52361c25685b319ca0ae2011ca8714fa2a0423b88ed15061cdc2f28013034a069c3dc83ad05e62e842b8859f0b3200e40118d8f000216b2022ca9114fa2a1c47680450ba6177a022c005002601fc0d281a70f7200c45468a91150604f417f82bb14fa1c2c59d85bd0a3900c61cb82f3071d001654280050ba605da002ca8300a629f45488a81150e211c062856f000a02541d684f31a49001653e8a9100a62a041a480130cea2a0c5488a3700a62a1c53e800503ca077402a807f028223b417981550f72011406f40059cb629f45438a8300a6085c74f8e1d1b92345461388f90efe1f7c658838d12621e9448e8a9115023504670873b0a4201fc0a08c3f01f633140c980050ca615142a882e71ba6031476887b5002619d451b80e10e6e11dc53f8b3b11da33fc216888d015e1da4712862d190200c431d844718ca0ea4636809d05e6118c02c816e81f72a0c53e8b3b150e2a440298a81018a15bc01c884702ca293c0098675146e038403f814b01f605fc1a440fb95021cdc54382ef08ee23b4626825f077e2e145f886250be9031670e8dc91a2a309c47c8a830efe1f7c0298cb1071a24c43d2891d14fa2a445408d4119c21cec2908ed1150e085c74f80130cea28dc070873708ee01fc0a08c3f167623b472d8a8d1d620eb434382f3018a33fc68486531ba615141688e2514722234216887f029605fc636825f06ea15c2029ca8300fe03ec5488a7d150e2cec02985d300da16f436d8be481f701fc5488a7d150e23b4546806d0ba6177a074c40104a101fe53e8a8711da2a4454180130cea2a2c5068a85042e061442380bd034a069c0b68a8d009a174c0748ca304ba043c49580751b1e03ec03f416d95222484641404d8f7204f41d68bdb0fa219141578c77009a1c440b68c32817b004c33a8a83152229f45438217150a28344768b3b052e28dc25780e1060224ac494898f1b1e00e405e418594fa2a1c5418a8b042e2a1453f8a7d0a022a1c4768a91108e24145f780e594fa14045458a8711da2a4454180130cea211c29d8b5d131e0392098ce1d0261060e31685511902116c758863b1ace0b0204bca91012e1f020afca91108e28dc2e98ddb04ad044654683ad0de504062e08a8681bb223467f842c818f18ec5a5409796c61ec2009c013150501b61798a46805b0b4c13b401394fa2a1c0098a91108e349453e8a8711da01b4540873708ee179401687c70c0e004c54882ef120204044238a850a02142c53f821b012e174c4aa85eb00f21304585857d0af6073c0da854d1135025e53e8a8711da1f1c0098517152101e65408737171224043e384ab09f219e458a87a309960acc2cc874080db004c5488847150e29f46928a8702021f1c0098a9114fa23b403685d30a2d00b60168a7d150e004c54888471a49014e548884702c900b608080131522211c53e8a8711da2a1428185010a16141c53f821b005a2a0439b8477018e174c46a88cd03e217ac5c4805314660adc2b7853f0566099c45787a709c62cdc55a8b85057219042c18b0b0d4a0372029c02d14fa))) (q (q (ReplayFast.packedGroup 6 0x1f1c04882cf07961bac6e98541120223b472d8a8f027a1d7c61f82250b62180476886cf058618e42e48657126614cc3bf8d15079a28dc0768b23108e24344ef85110a06061c10784c70e2601942cf8cb28047055c6388b9f143228542a88e1d0b860d947128023075222ac0c140918e9a1d842d88a8f0d9e18cc3098635026a2d4c5458815173e286421f406595161a1c74f8a891c3a32e4712887f165e3ac470e85510c5a18ec1738c8108c901565438005150a004c0268a8315ce29f402a8a8f05f6019404e8091150102765478397027a0e2c04a84f881232cec05740659da22a1c00286391bbe35046e48c2711f22a14009804d19fe172432b8933150606a418f804b19c22b9c33a8a7d09821b4426b8091150232c423b8737071a044443583cb0b32027472d88ed1202336c032854318761eac51f81cf1141027654180911502004c026867514fa13043688339150e277c0624091809a015454782fb1da22a1c00286391bbe35046e48c2711f22a140098cff0b92195c4998a8303520c7c0258ce115ce19d453e8b970fa6396c08e8091013a20c40648065151a0f2c09a82ce812329f454380130cea2a0c002804d150a2b9c0d4811d1cb604bc09387bb09823b4431c8ddf1a82372461388f919fe172432b8933063e012c6708cdd0a66387452e894b01c21b1451f8c3f01220d94032411d946e0382080ca8d1d621a1c4ae8ceb1c6205f202aca8700262a0c33a8a7d151601543e3809c80ab01543e38a8680ab2a1c70e8055095629f4545811d1c3a01540aa80051a822a0c0098a85009a06a461388f919fe0c7c0258ce114ba3b445478a8714fa2a2c74e86391bbe37242e4865712663374299813d150e12ac57381010282063418386eb1cb604c208ec0231501027654388f507ee027202ac155150e001431c8ddf1a82372461388f9150a004c0268cff0b92195c4998a8303520c7c0258ce119ba14cc53e8a8b14ba3a743bf8d1515ce19d4093812f02221eec3a98737196606343758e2500aa0c8408e888c80ab3b4472d8054823b309c08e8a7c80ab18b464085510892231431d805482ab2a2c0098a830cea29f40aa8a8b150e0014009804d07c22a1454181a914fa2a3c5738675027a059c3e3814082cf28dc0888a6f041e08942778503108e34920a0ca8711da240421883f7128d04462608b5882172d0418c410396de363a026ca8714fa2a4402685d3018b23b42ef404d951e2a1c009810315222a0c53e8675009a2a0451480c5056e27f2062ca87150a004c026810314fa23d454184c71522283c54084770e6e19d419c871f042e2a2c5388a8d05e62a0c53e8737000a2a1c23c80af88d60502026c01302062a4441a8a830cea2a1c53e80c5150a04f4009804d15c6040c54888351506283c53e84c7150e23d400286750f8e24040578c4b0bbe14445278a49041e04440f786ad18322a2c264810913f20e5c1798ac716a613e45f089af114e06cc1fd84770fd60cac0ba83550cbd02be0578a91141e131c543879308362f6c5228081072e3232062ca8d13fa0adc66740af97262f6a026ca8314fa02bc5408103150e2a440628a29141e0132057c1030026001454180af14f903165488103151e2a1454680c5000a2a0c0098103015e29f2062ca7d150e2a0c5408a290a06085c0098675146e0384002851b021611ac03c40af951e2a1409e8675152228dc0708a0f098e2a1c3d080af151627e427c86cf0b62061a057c675152228dc07080c5015d040e5488a85000a2a0c0098675150e29f438088ed0f8e040c2ef8847120228cc3d58059149e29246928715095a140c2688317181e19e424987330b86059457181b70b0a170c40988150b7a1d3465e8651099d05963a685b482ab2a0439b8a8708ee1f1c4768a0d136216943868bd50a61040e0028a91150e29f43808c3f0f8e23b472d8e1d1a822a1431c8ddf1506004c33a8dc9184e23e45468eb10bbe211c4808a4f14922a3c7688d250e2a142c0818cff063e172432b89330a4204445458e9f0d0e055453e8a91000a2a3c54680130cea2a0c54388ed0bbe293c52488471a4a040c542811115160bcc3438e9f1c3a18e46ef8d411b92309c47c8cff0b92195c4998521063e140c7688eb10e0229fc72d8a89027a085409a83970e220b3c1c582051a2e0b5c6708a5d0aa2257c7188aec82ab2a04658868308ee1cdc3da8d171a12338452e82d11c4a1bac4b781930702331462a8c5318da04642bf85868223140c54387c711da2a1410b8043141a04f46c787110b3a083c65787130a5a1324116410394fa2a1c0028a91108e349428585030f8e23b448087151da22a3c5468e5b1c3a2a246a08a850c72377c54180130cea372461388f91a2a1dfc51b87df01c2195c4998521021e2a2c03c8a81196604d41c6810312621e9455f8a5d0aa2044203cca8b05e62a1c3e38141160e00541aa815500f22a8431186210a910556545813d072e18ac0b3832a8283240454387c7135612ac4fc8c4d00f217ac2f4410f821e2a42088ca910ca628dc3758e250c5a320422d81f5021f28344c784ae81cb26dc58f40c58cea03b2057ca87095e13e401283010bd1009654387c70861008e54387c70201001601180050bc62a3a002c0231522174c0028a83141e004c33a82208047008c61388f9004a32c41c68931122a) (ReplayFast.packedGroup 6 0x6545dc8bc704d21fa446f401190f219cc21580cb00d62a444238901150e1f1c624809f151a2a3c33989c7043e1fc409083af00223a7c15f8cb1161a31e41288087099901ae5458a37012d0046547814b0ce62a3409083af0226262c18e8011071201ac5aa4195951a04841d7898b068e29040ca810e811728dc35b808a857f2a1c31c8ddf1b9235041bb85c90cae24cc18f8a9101c6345c6708a5d02aa337472d8a8d0d0e2a3c17981210f6a0ebc758828d05ce2ddc0bf81f519022bb40ee898b068e06fc26f8ad5139a10ac06241dd86a60d5400a867e80272a1c31c87c71b9224040138a91108e377c7588a8d054638745e08a8f0296350468a8a370efe19cc1608c3f00262a1c0138a910efe34546e48ddf1d622a346a0820f040632c467f82bf06ee0c7c5458e9f00961a1c6708a5d19ba0772009cb0510f21f7c215815f0cae396c6248a8b1d3e24cc6148687002624c43d28ce114ba33741468b7718d233fc54f42c18f8e01443af86310b62074c40441dd950e18e46ef8dc906ee172432b8933151e2a4472d80e303b90afe51b867301c21f1c4808a0d174e2e8c27c847516990aee55085f6856b038c54f42a9951616945d189b108ea2a4a151ca8f004e2a4441d8a0f05520a8c21586730dc50a8e1518a8f0296009c54882a91076283c4c286e3149e292443c8a8113fa0c0449782b508c6020405942b597da15bc50781e50f5624044e282b3101e12fc19c84c9150d0abe5da85cc85530a8c1548a8f029621e40138a91130a2a341d78a81141e0abc0138a3715210abe4038c9b12ca020405942a9804e2a3c2158a91052e2a1a059cb4501650a8e0138a8f17a22a442158a87052f239c2ef41dd83ba0a360ab82e71a8e19840bf427f95221a0442787d484ef32242a2823c84cb073c091824284bf262400a42438c5a055c0c3423b85ce05aa0c5c16f031612720d1c88d034505fe6758c3102fd077e6ef887303bd05ae4ae816a83d72d2c121416b82d6320411d849c82ff05dc0bf81ea8487091c1218eaf0d0e0faa12ec76109c909566408e3918de116c12342438eda090a123cd6712c205ac22188d1045b05dc0c0822d14e908ee11d88d0848705ac0bb8cde82fb38e46488c8108b631bc3b68d6702f908f65768186847733ac0bb41b594ea06d211ac177121108b631f8e9e845300cc54a422182862a52105c421152908165958a94806700cc595414382862caa0ffc19303eb241c17c41a195da18b43bc81a083e304443168e3908b107be282898083cf31a42a341e5920214a20efcddf026e05043648b7683bb2c245bb41c39a8e070c6fa8bd30905075e17a8b2c839f048c4b641c39bbe0d3a0e0c6ed132617520bac1751d8906de675896102de0cbc3e7817703023b0c577830914e906d676285a88367350454288c30e1229d40c08167093a16a476288ff15de25cc36a83c082fb05dc0be8908835b05dc0be8cfa8347048c4b68e38834338746a34199954a0ae42d886ca830f320422d895d02de061c24e41919a8e05bc71c844318de062e3e78a750301055e7188156830f33ac0c2c1770f9d060e222872b1baa109a019c8f900660b3a0a1c557160a050a0c0cecb16ad05fe76488f082fb3b2440841779d922d5a0bacea312ed05be768886882d73b444ba41679da221ea0acc53312a5055e49c895282ab14844a941418a66251209bc939128904d6299894a82631e142e2412f9aa6171208ec8a5181104564528e268223357c713409d948e0272086c4f1150103365f980cc816302c4546401f8b5a2a3a00cc01919ed001e49180068037006c00f40fd96020432036c06d151d03b608a8a7e814f029c53f40e58e1e29fc61f8bc10f0903260d280fc817b33843218ab8815f28145128a02812334b407040799d623a9475a8ecb0dea0562032c6730d9e2dd202accbf0311014e5488673035901365488a0f0ce60882011ca91146e19cc04b401399f20b3a002c0051506004c33a8a8714fa2a140268ae700aa1b3c5478aa70ec21d340488013150a01340d4805515062a9c3a687610b6229f40028ed1151e1b3c54386391bbe35046e48c2711f233fc2e4865712660c7c0258ce119ba14cc5738675027a008c3d58a3f1cb61f1c4808c0f0a5219e4310860f0c66205440b8d55059e0f2c6e986eb0a82019402984c70f4234bc0c340539c3a02bc0098a85009a06a402a85b1025a008c00287ab02522a3c4e286f715ce04f45418aa7150e29f433a81b1035e303c3078d5515160e5c1c5833306762404294862100ca37246ef8d41184e23e467f831f0096338466e8633059e0f2c3758dd30a823a7c6628e5b147e02d426e875f187e2d043008ed1058618e42e48657126614cc5448e1d0aa2014c03c83f918821a441738e31196632e41548e45017902be718813681232a0410b84770e6e167c00a8a8b1a3e1c4c2b8827f05f617ac31086231bae0392032c1a9147e19d405a84dd00520d0425682b3041611f2011c013150a01340d4805515062a9c3af8c3f0e9a1d845a08a7d000a18047688a870c72377c6a08dc9184e23e467f85c90cae24cc18f804b19c23374299877f1a2a2b9c33a8a8d1cb61f1c0488cc5059e0f2c6e986eb0a82008c6e480051bbe35045418013150a01340d48c2711f233fc18f804b19c2337453e8a870cea2b9c02a8aa7151a)) (q (ReplayFast.packedGroup 6 0x2a2c3438a8f05e63a7c0138a910ce61dfc06881210432396c1d78eb114fe052c423890509be0d1c1a9835101d6026c0508a8d15162a3c1d7801114fe24140138a91108e0bcc068812109be0d1c1a8835301d60d3451b8c3d160a32c405d8aeb1a82372432b8a8712622a043438e9f1cb63ac427d80d31c6226d466a8c290856108c3d683cf070204c40268c35198e338470e851f037e1cec52b82c919fe32240fa82e70a8a004a04dcddf0f8e1c0431c8c29126604c46708cdd19fe026c6348b77127a0a3470e8a0f11ce035c12b80df023202ca068ca870022009c5488a7f108e28dc0688041125224ac5da811281a3009c5488a37002229fc42389b501422a345478a8b01a2121c215825b186a09042468bb481a3004453f8027152228dc33982c1196235040088c3d160a02ec49887a519c2072c54580a1151a372439d8027152229fc27d8c290d0e3a7c4238a3719aa26d42ec8e310efe34547588a8f15e61f1c3fd80d10856035c70e8cff022d03466a08011187a2c1405d89310f4a33840e58a8b01422a346e4873b0d0e2a3c74f877f1a2a3ac453f814b004e341467f81171c3a03444318986822f02ec54f8c690c7a396c5478a9101d2055414682e7024605fc4468c8110fe2bb46ae82db1c89044e53f80510c5e222207aca8b1362046c4f98bba80472a44423802281bf10ac5af851081af20ec22840d3951e0edc0a584970706031e0d281a70f7102860088a7f09be009c5488847146a1262043ca91108e28d4339853911ce104c29d84ac80e32a1c31c8e1d1a960922029ca5d010d013e0278a90806b32c41bb8a8115da06847228e4718ce2ddc45d819b0141006e3398a0f0165004654780270022006c5408bd1085600f454340219b1e00d43bb401b802202340138a91108e006c01081e500a60084008802715223714547814b085621e45e8820f150e24044e28c0f062e1f1c3cf86271711014e07a86810dc62a1c0138a91140e28244238b470f5624046078a770f8e124c319861709c219e427280db099228842e1404f941a05b2010c01b004e2a44423801114660084543803d9522211c48080590cee1edc0cf80f48043087c547814b085600840d38a9680430234547814b004e2a442158c1303b600f414e83011ae9006e0138a91108e0044519856f0b7a013c00880271522006c372892f0041013e4e289010f562be467481e9100a2b3c3198c92805f031c0bb40219522211c02c861080370044013805d15162a3c1db81791522023410f814b08560e0c42389010cee138c06f4011951e009c5488a8d002200845408bd10ce610ac42389c70036057c545401b950e080c00d4021804e2a444238a8d151e008418082f300822a2a010c02f004101065488a3700a500be54389b1004e2a442d282ef108e2a3c0a58a370ce6057c011887917a21f1c527820f0e4215c41df847508de2a94087879109ba1fe446084fc8043004472d8dc9150e1ed45478a8d075e3ac41518e1d011a087c0a58027152235045458e9f05ca1a1c01082eb024233fc7188227007a10ac0208203004e00445438a8b151e0084100820f007a10ac0a58a8d075e0484113826105d60b94027808d043e034c3e3864f1522096c01782330c1601c40b440418fe206940d387b915fa1bcc658819507220ddc4988d170c86063c670873b19120b9c0bf8c8115da15140fa8847151a24043e380c5082a032c4e6809f0aa60d1c06b8289008225f2069ca8d05d20532038caa103b2190201ec08d043e2a3c0a58a9703b6069c122402199fe38c4547814b022e21e42158027152219cc5468a8b0d0e3a7c54388470f6a3ac41518e1d011a350448087c7018a032c04f816b1b921dfc68a89130cae2a4454381f7063e012c670873b1cb62a3c08980e90c5a055411d401b951e10ac5488847009e0ebc046821f0296006c48d87d3007a02b4010807101a6349c23089050e0d00f604680d5007a31e414082390e0d05ae6588c790159045e3bf8d15151a2a2c3438e9f0022396c6e48a87151e0ebc75882a31c3a052c0138a911a82080c6588cff06ee244c18f86570096338439d8e31032a2a7c634854502aa09a46e48d410efe3454489865706ee0c7c0258ce10e76009c5488a37151a2a2c3438e9f1cb62a1c54783af1d620234148828f01d20554173817f19022bb47228e4703ba0da41a285bf022e01440b5426985ce0e0c379817f08460e4464082c915d907b65478cdd10ee2ddc630828c832b32c434180bb185213ec61f416b88fe1c1a089c6730efe28dc68a8dc9150e03143e380e3153e31a40e7888d16422734246875f086e05a42488b0703a618c40f640e98a8a0ad4634401180222a34547808d004e2a4454082030ce6211c5e8842b138e240454387c7018a032c04f8c79015b057c12b8b0d01d1021e5bb8cdd051901ae6ab828c80272bb40b540119202009c5488847151e0a8c70e808d02962a1c3e3801319fe38c40088a8f00262a1c3e38901004e2a44423820f040601ac1018cb1002638c467f8901004e2a4442382a31c3a02340438a8f151a0bcc101820f00262a1c3e38901004e2a44423808d029628340218217174600fc2378cbf179601cc0ca835306a20c7423f8d05015a10ac06540879d3e0afa035ca8b0b4a283402189b1174611d42378cbf17962f5454983011256) (q (ReplayFast.packedGroup 6 0x59c24e85a91d8a29d467f807081a303842de89c50f5612c40788ba4819b00ac4f38a8b05f62a241fc89ed1b920044662877f1a2a002c6a086570ce6293c5248b5f0856387474f8a871cb6334c5408cb10f6a10d41bb836712621e94670873b01a22a3475886871c62038406a85eb01ba2f0406f8c3f01a631a42a2815505ce2574066862d1c723204675817702ce12742d48ec514ea31bc01b80a1185233fc22340d58056279c008867315162a242158b5f1492293c4f680d1151a038471886871d623724662877f1a2a002c6a0865719a632c41bb8a810f6a0d9c49887a519c21cec17d8e1d1d3e2a1c72d86b508c61f4c13d827901020e44059837f18d22a5c2a2822502aa2c1c173895d01aa07e41118cff05922bb46408ceb02ee059c24e85a91d8a29d46378e39039e22341038b20819b1dfc68a80d318d22a043da8cb11b922a1c66281cf0d4e30a423b87371676240423586a904a6099c5c280cc81bf19cc0708a810ebe137c482840519aa181436686d3077e2e142428475095215dc1e9810d1652110206ec673149e29245af8a8714fe1d7c26f8905164a10144da8a59077e23544638bb5046e2c4206ac673149e29245af8a8714fe137c4828405136a29641df88c70e510346075805380222a1c5458cd3150238c40bc8c3f14fe2a241fc80530bd6054c0a8845f0b7a240457c85910cee01643d583410bf209bc2c987c90a6e324c55b898d0e9a36d2029ca8b0d0e3a7c72d8dc9002233143bf8d150016350432b8cd319620ddc54087b506ce24c43d28ce10e7638740698c690a8a0554173808d17820bec3398a89150e1ad423187d304f609e4040839119fe03441bf81cf152e1c743168e39044a088c6408bf1059230c41df8c6f189a2d2c6148177088e059c461849d11e6014a050ca811c8e391445c88b10d1e11dc39b8c15021a1eec36680de80a705d42d4402b9a8219cc5278a490efe10ac74f8a8b150e004451b80e100a638c46e48011198a1dfc68a800b1a82195c5278a4916be387474f8a8b150e396c06e80eb1b920044662877f1a2a002c6a0865702f230fc0a185570f4a338439d8a7f011a2f0451b867301c238c45af842b1c3a3a7c5458e5b01322a040698c690a8a055417380a10bd600ac3168e39190207ac6378e451c8e22d453f89010cee27143b783df09c614f411280d4814305e45458a7f011a2a1c35a87d315f20a4c148801b014103765468eb101320bcc34383ad150232c43da837706ce24c43d28ce10e7603746e4877f1a2a002c32b83770f6a0d9c49887a519c21cec5458a8d0d0e3ac451b867301c238c474f8a871cb61d7c02884df120a10144da85bf0c0a0efc3d6834508ea159c0ee8c291912064c013876503cd037653f8c3f1782034c63485450c7a07b40aa8cef004e1f1c1468c8102462bb43538e451c8e30a445c88b111da11dc692868f0c0e14ac25c8af501b9014e0898a8d1d620bcc3438053022f080c09e809d0d9e16c40288da4822724043e38a370ce603840f28af90f5612c41a080f18cf2264c0b285c281d716f457c801b17c9037e2c080dd8e9a1cd206ac0d5156900ae3bf8d1502f230fc0698c69150215bc3da8cb1146e19cc0708dc9150e33140e786a7185223b423b8c15167600e44e2876f0056006c14a4053950e18e46e48cc51a2a002c32b8ddf126607dc70e8e5b150232c43da864d040e24c43d2876519c231a402940d38aae33145408cb10f6a365c3b240d1802233146cb87b51a821dfc68a888d19fe2c8205dc67301c21d7c05d8a5f12e502ee6e48cc50efe3454005865719620ddc54087b506ce24c43d28ce10e7638745438e5b0a8a18f41468481024630a406e40b386ee0d9c67f8a9e814327142de8a350ce6240402c87ab01c22e942aa8d8705721e64137859309ba2bda044caed1902009e54782e702fd004e26480f08023004c0138a910ce6057c0138a910022004c54389e9151220ec50788210f8602240508a8111ce19cc5e88a7f146e14ec08740a1950e2a2441d8525007220ca044ca8711ce1e4c548883b0ce6283c5478089085632940ea89410f9a2f5c0a387e481132a3c5488a0f010e2a1c473879300ba2a341d78673029634145f68487085e09ac4c38a8118221b3c2d18b6904e60bbc4c7810f011226742ff409b95f2006a043c30105e62b4200dc0590959004e0138a910ce600445448a0f04ae2a1c0088a8911ce009c548883b151619cc5078a8f029628dc4538d330f8e01340508a81010e009c548867315162a1c5478011151220ec5078a371a66239c3e3804d01422a040a581190036009c548801115122a1c41d88e7009a004a043ca8d010e29fc43c8b450136202a050c027152200445448a0f1076229c547814b0406121c5cc809d0e222b74546409b950e24044dc87ab184612ac231880e809b023428f86ef14fd006e00d87108027009c54880111512283c543883b114e239c3398a8f0296006c30688790a461b3c53f8225080900460098a87004e2a440088a7f108e010c020892b176a0dca009c027152219cc06880a1151a004453f8a8f1516004c5348487009a1c04543404d92161f4c5468121075e108c2158203151a0bcc1728a91108e137c48c8aa9068e147c0738ac112f202b2009c011187a2c1465880bb15d635046e48657150e24c454080a1151a) (ReplayFast.packedGroup 6 0xb626e80b480572a3c0088a8b151200ac023842b017a2a2c544802b008e10ac54380f7150e004401580470856396c662870118520b3c0638a8d1d62039c54387c709222a2c54682f31d621c0461482cf12162a241728cc5005a2a1c54586870c72377c6e48d41198a1c0461482290cae24cc01982cf1c3a3a7c72d87b501be04f46588193025e33840f68cff03e900b65408203027a03241cb877d0e22037c1c588090a6a162c0ce83a70756204c40d87ad049e35141a8802c81ef2a4417d8cad1bc502f653f8c3f1782023410d8cff09a6048472d842b150e18e46a08cc50286155c68b80bd1c3a338452e8ddf1b92337454087b51962365c0fa8b7702322d7c10d8d41150e1f1c74f80f703522b2c3a58dc50bd62404655412195222edc56584a702a6117a08cc21b1c3a2a2474f8a8b151a3ac4343828d022f2b2c253815301e103de72d8e1d198a050c2ab8d1719c2297454386391b92377c54087b51962365c0fa8b771a8e18b464080bd19ba055c17381eb0c760c843958c2915021cdc54384770ade27143e389010f56303c51983171a4a19e415b8d8f102611342b886850c12167c3398cbc81cf2a2c3438a870c72377c6e48d410452195c499803315120b9470e8e9f07f206a408f8e31054a0a9c5fa8a97043a084467f8d1719c229740aa82e712ba039c5768c8119d605dc0b3849d0b523b1453a8c6f1c72351c5bb80f7150232c43da81fe81ef03246b140e785e6236c49182d714b5037e54586871d3e2a1c31c8ddf1b9235041148657126600cc70e8e5b19fe345c6708a5d19ba0a345bb81f5032632c41018c030e21031e5438491181d011e015842b008e2a2c54882fb03522a245db82a5054e2fd438281c9152d0286240843d007102666308d46808f03dc51b8dc91a822a2c215802b001e32c41bb801115021934575865712621ed45278a4916be38745448e9f150e396c66282f30d0e011c5af802b15122a2c172842b002202641798a810ade021406385eb02a6022c53f808d05d602840dd81bf037a2d5455a826301ce0d2a050c0111502022c53f808d0ade0214543874b1712037a023ce311d62011c06385eb02a6054407880a115162a2451b82f3008e031c0a9815101e23ac471883ad0d0e37246a0800f19620ddc0088a810c9a2bac32b89310f6a387474f8a871cb633144da87ad15a6077467f8d1719c21cec644802719022bb42a2820703e9028653f8c3f1782365c67f812f03ea33842a2863d0e7605540f6802719de32041468aed0246028466140f781d62a32023c21b0392071453f804715f5003e101813d148e003c38882fd0b1503c61fc845f023d037e2de8a37120201644e287ab15f217e425681ee811719cc3af836f120a125404540c78d6a031c54b40858ce6089410d8a7f010a0dbc26f8905176a2c5c045402b950e037c3e386391bbe00ac0088cc50efe3454005842b1b92396c48080f11c62037c545802b15220bec54483f90856396c08b85ab0a1e28fc15281af024a3ac42c58ddf150e18e46e48011198a1dfc68a800b152233fc210804b123a24cc545868705f638745448e9f1a8204346708203161a29743158155154e03dc0c3411795161a1c06f89011c622a1c3e3802b0856396c0798eb115221dfc5458a8700223314006810d040604f46f0839f0c5619d45538d9a81e32a347578a3f0b7a29dc3d58a7f187e19e42ab81430e4a1e9448e8933011a350467080f1198a2a0465880d30f6a365c067410d9bbe2a1c31c8dc91a2a002c6a086571266387474f8a8119621ed41bb836712621e946708a5d02aa061c67f803481e72a1c3d586790e4a2a1c53b8a7f011a16f40788e9f1bbe2a1c31c8dc9002233143bf8d15001629dc61f81430aae1e9448e89331c3a35046708a5d02aa0b9c54586871962034c6cb8c6916ee351c0d08e39190230c40b7849d0f9e05dc5a58cff049103c6101813d02e60e7a06fc02b15162a4417d8a8907f210ac06f85ab0a1e28fc15282a7035e2a34092888a81bf37240088cc50efe3454005802b15222a2c6698cb106ee2a043da836712621e9448e8e5b01be00ac718842b0165037e5468eaf02f230fc0698d9712861cec06740d59852120461f40cf9c3a350463485450c7a033c4468cff1641033e74f8e311c3a05541738a8b039e09943168e391d823b0c6408371133233ac33f896118de062a059ca9115122a2c17d80cd0d6a09ec13c837f0e0a100c17284630722102407983f90462212c3e986871b920044662877f1a2a002c6698cb106ee2a043da836712621e9448e8e1d1d3e2a1c72d8d4119c21cec0598c690a8a055406781f905922bb40c38eb10b7a05e405240cf86ee0d9c49887a519c2372431e8e1d0a8a1dfc68a800b123a1cec5438e5b14fe30f40bc84811d6230a43538264819b2a440a9815108be24941d240a5811a2a4466982fb07f20b9435a846304f609e4040839104620dfc153845f152e018c38285090446327c09c8403067a2fe427182e905c606ac0678109050615c464e82f1007e0aac052402b88562a2c543867300560bec4f380e1022e2a2c0088a871492293c0668113151a1a1c7588e310c723724662877f1a2a002c6a086571bbe24cc0fb8e1d1d3e396c5408cb10f6a193410389310f4a1d946708c6914ba2ddc0aa81a105ce32044ae8ceb02ee))))) (q (q (q (ReplayFast.packedGroup 6 0x20e19081150c5a320408b817e80ef386c40580030912206423a864b137212a45c68607071614ac2f58c2900ee12243258a8708ea206425485750aee153c2a6843b045d01de53f8c3f1782086c5058cff0a8a1cac406812312da0b9c58c895d190205fc67581a902ee1d2c0b384ff093a04242d483291d8a0a2453a807701050226718808882272a1c4d78a6482172ddc08e832102ae045407bc661004d037e48087c70f56271440e856f146601646c382b30936067c424401f951a0eb417981a907f210341f88067054e2fd400f814908c60c6c61740d598c224f2068c01110622a1c74f8a8b198a1f1c03e8dc91a82081432b8831150e239c3e383dd0db232c45958e310f6a1de472d80c71c3603546e482050cae2cac718877910622a1c72d88fb078a2a347588c290d0e064c67f812f03ea034206acc3f1b2e33fc09781f519c203545468eb10d0e044206ac901150e1f1c47381450f5627146c38b1a81a3338408840c7952206a417d8bb70e0a0a9c15281c913f502d654388e70f961e245b3401b80362a3a043c19f016901f616780d50aad00b60bc8a7f147e16f426b80e1193e26ea00dc42b150e00ac4738a8b0036080c09e8397005a2d7c5248a4f141e19cc04387c71bc20f7431580c7151a0bcc1c5807d0856006c09e8a8b005600b45af8a49149e031c54682f3141e2a1c10188e70f8e0f743158673073a2c1c04e407d80fa094c53940c7950e283c089808799a6021c523402d803604f4101842b002233143bf8d1500162a1c01588e71d3e2a2c6e48e5b15220bec3e38cd31bbe18e40168a8d1d621a1c4188779009a256c3158d410e3a33fc32b8aa7084224cc04e804b098a33842958cdd18520b3c1e58b771c62031a05eccc5059e155c1b38c29021630fa016c01b15162a4454387c705f604f4101842b0056239c418804d028a18ac04e8aa70e39006e0088cc50efe34540158e9f15162a04658801b1c36037c5af8a49149e35040168a8d1d621a1c05e8a7f187e2f040698c691c622a1c3e388e712b6396c6e4877f1a2a002c1bb87b506ce24c43d2891d1a82338439d87790a8a2034173895d16be292452780bd187e2bb46408ceb004e05dc4f68167086a034424e8c290b521a9c762812312da311a016c0df0ce6006c5408a870056239c51a856f0f8e20744e289010f5601646c382b3005a202a06fc01b1c3637240088cc50efe34540058cb106ee2a043da836712621e9448e802b1d3e2a2c5438e5b10621de408c802b0ef2006c70d8dc9002233143bf8d15001632c41bb8a810f6a0d9c49887a5123a2a1c4738e9f1516396c0bc8a7f187e2f040698d97155e1cec06f8545101a0b9c07b8eaf0d0e1f1c4e2814512021eac6c38d41163600544b389d102422cec14a412198521a9c091896d16323204618816f093a1f3c0bb8b4b18de38c471c4119951a3ac43438d4119c204646348e31022104666628cb106ee2a043da83670eca034c0c98c3f078a30a2088c73b04ed03de6e48cc50efe34540058cb106ee2a043da836712621e9448e8179187e034c557873b0ef2386c5438d9701be15144068e9f1cb61f1c4e2814512021eac6c385c7030e38c457640df95021ed43bf8d15175233fc590401b9b920044662877f1a2a002c658837715021ed41b389310f4a2474215802b1d3e2a2c5438e5b003638c4418877901be2a3475886870c721f1c3d089011a82338439d80f715220bec1fc80cd08c61ad41c889b904f609e41bf83a507da143c38e82b1055a10242018ac3164e16c4142805114fd03de6ef8cdd018e2ddc6348cff153d037e0158831150210ac5438011147e05e453f87c7093216444e285bb028a24043d5886710ca361c535859f188603bc35d85950bd60f7a063c137127a08f200dcdc9002233143bf8d15001632c41bb8a810f6a0d9c49887a5123a2a1c01588e71d3e2a2c72d8b5f1492293c6a08ce10e76006c4f689e7086a38c406e8779017a2f0461f80d318d218f40638a81017a30fc718843501be2a0421a8a870f8e164457c805910c614fa06fca8d1d622a2c3438cb106ee00446628a810f6a0d9c49887a51a8233846e4877f1a2a034c634863d17821de4005891d0e762a1c4738e9f1cb62bcc3e3895b02820b9c4ae80d118521a9c091811d15da3204675817702ce12742d48ec514ea31bc71c811119fe111a063cddf0226077c31c87c712b62ddc5468eb105ce24f4068868712ba2bb46148c810d4e33ac1908177022a037a00dccb106ee00446628a810f6a0d9c49887a51a8233843398a4f14922d7c3bf8d1500563a7c5458dc91cb6006c5468eb10d0e38c43bc8a3701c202f453f8c3f1782034c634863d018e2ddc6ef8cb106ee00446628a810f6a0d9c49887a519c237243bf8d1501a631a431e8a370ce603843bc8e310016247439d8a8711ce396c57987c712b616ec0a08b85004e3204576893d02461a9c614806508ee14ac2558d6b1635037e0b38e39093a31bc0da40d1967611ac6c787890d5103263e3890101a1031e3bf8d1500160ddc1b389310f4a2474670873b026e009c6408aed127a04744b980c70d4d02f626c8a370ce62a1c473848d120a137c01c8b0f017a3172063c065185102f63c48cfc808f1b3c5a2866a80372a1c0158a0f0eba28d433987c7003624043d589c509ba21246c380b50935) (ReplayFast.packedGroup 6 0x1cb45df88cb0bcd04c670e8a870f762f8c4d887b5061a38c46e48cc50016247461f855714fe2f045478a871cb623b46148d070eca2abc0888ba919fe180a092ca89022e30b207dccc5001624745488557160a105c39d8c8905ce33fc0d781b11d622a346a083cb0a8a2bb46308c8119d60e8c0b784430f9e060453a8c6f1c72351c0e78b77111a377c59080fb0de104860d781b1151a2a3c445813b0249034626b81790b7a2a6451f8a7f193e038404684d30cea34b43a5815a80b325cc0158e9d15220044662877f1a2a002c5478a87002626c42d285d31b92396c0bc89050ebe137c5468eb100b2023471880d108ea192c2428d410cae33fc210804b19c21cec0818e1d022604246ef84f914ba1f1c255844b19ba0a2c0ac8783137e15d447584b915da15dc62c818681a3004c0158179120a137c7188eb1150e3a744d885a505722f8c3dd8791010638740684113936216943978ba30bee17ac2844109951e0eb418381b1035e1f4407d85eb0bed040e54388e70f26294c1b688d50ac503460088cc50efe34540058a8f0026372472d8d410cae33fc210804b19c204446348a9f059e00946144083943a20c453c87be80b30164463837280b30044009802b1c62016470e8cc5187a050c2ab87a502f2137c3af89051d3a1dfc68a8a871362174c6e48e5b02062f8c3dd8cc5001624742ab8eb115222a3c6a0800d19c2044403bcc6907961cbc069405989be1d7c4828a871362169450e88e70f2620c40818ae50f7d00ae5488a8f150e004c4d885a50ba60bec04180771d622a342e980131c622a1c72d802b024e15cc3dd811700b22a1c00981171c3a38c41ca8011198a1dfc68a800b0ba6372472d81191bbe18e43628c29059e00cc3d2891d126632240904059987e37240088cc50efe345400581430aae1e9448e8e1d151e2a4417d83950f6a35046708cff0e7632240908a4700b100ae03b8eb1151a174c0098e31151e2a4417d8395002233143bf8d1500162a1c4d885a50f6a372472d8973013a32c410b83771852193401981930f4a1d9448e8aaf0e76044c6e48011198a1dfc68a800b00262a1c5478a9105f6174c04e8217185200cc65883770c9a1e9448e87b503261d94557873b12e601dc7588a8d1c620e544d885a51cb6034408485d301a238745438a8f15220bec04e8217185232c471883950efe350401588c706e500ae662803306ee19343d287b51a2a064c3b28aaf1b9231a431e800b123a1cec4b9854502b230f426f875f120a2a1c4d885d302061eec6e48e5b18d215140158d151b922a1c0e786a718aa314c3e385791721044e53f81130211020e54489e9143a020a090ca870c72377c6e48d4119c233fc52e8a9f15da31a46408b7708b6351c4ae8e3902de31bc2218d670309046654883f9151e0bec1d680cd07060e2c13d8279064608c422f837f16f606ac2df8050822f2874473879317f9044e54389b1185904260468e1d00221ed465883770c9a34543b28a8f15221dfc6e48a871a8231a467f863d0a8a2c840ac888d0246073c0d08e391902116c4ae816f08861f3c0bb8d6718de09243dd83ad019a11d432583830be209ec13c837f0a11040e5438475090a2aac5a7878281a32a1c4d88c2c80ef2a1c00989b1153201dc0bc8a7f147e16f45478a9105f6174c54383f901a2040c05289c509f1040e689801281bf29fc5e08c3f1a82260a052c0cd014903460bc8a7f147e16f407084d70cea08ac64f83c7152d020e4738793106220a44d780b508ea192c04e82ba80ef2a244f488e70f262a84608866908a901966a08ce119fe084a02ccdc9198a1dfc68a800b0842012c48e8557153e2abc39d8c89150e32c410b8d9718522e1c3b18545039e00ae5768e39190231bc22d876d0037359c0d640138ba62a1c015801b020600ac3bc8a8b0ba601dc094812d18c600445a0801b1d3e37245438e5b198a2a3c0418cb106ee35043268b2b040a195c06880591d6201942e9802b003601dc54380d1002220c4473853b0f8e256c28a80df10622a1c47387c707ba283c5278a490ba617ac2eb8aa10e221e243548b1113d6004a032ca7f187e2f040448d9719fe04bc0fa8ce10c7a1cec31c80650246047409a8027190238c457641039502020c54740659a8232c45a08cc50e56019461440df8ebe2e5202cca8711ce15bc3e3890112b6016440e82b3033e13aa068cdc90ba601dc5438011151600ac00d8a8f010635046628cb106ee1934102865716561de4094812d18c62d0474f8e5b152206a40448a7f187a03442e98077002212443af83ee81a3365c5468eb1025e1d146708e1b19fe07d471881108113023410d81a915961d2c2f58b8880ef00ac00d8a87011201dc547408995022a3c041c7a10db101de00887b500561de4418801b150e239c74f8a8b1b92396c6628d4101a229245278a0f0f8e0f74480895b03ee01f436c8aeb165632c432b8207025e338439d80df151a3ac417986870226094c03b802b150e239c418801b01a2283c3e381130f122a2c008895b01be2a343438eb11b92350403e81f715d6195c3da8cc516560f7436c8cb1040e04bc670873b1d3e396c041802b150e239c418801b01a2283c3e3811310c61762041ca7f187e2f0410d8cff03ea18f40818c290e56048c08e815705ce020c54686871d621de472d801f0111)) (q (ReplayFast.packedGroup 6 0x1645068b5f1362169415c87911b961cb43df89e512561ac42378bbb09ba01fa02cc01300e628345278a4916be00ac5478a871362174c02c8a8d05e6027405a80730ba62a1c54780130056016454682f3013a26c42d280ab08ea192c5d185f7041e17ac388808d0a3e29fc482848506f902ae0088a870ba6004c015807300b2030c5af80ab1c3a38c46e48d41198a2a3c54682f3013a085c61487b519620ddc3268033032604bc6708eb11cb60ae43dd80d1019102d654489e9108202d43e188e70f262a84451849b02ba0db405f84b30d1e11d441684a881a328dc66a40c99a8208a432b873b191229fc61f80e517820be467f85450e562bb40e7825481872a3c54682f307f2007c08f84f900ce0a9c3e38901095602545fa867907161eb418e8ad281572a1c4d88c2c80b328345478a87136216942e9892114662a644d28dab08ea192c0898059011a147c0078a7f0bee24146d785eb09b62a5c1128b1680e700ac00985d3150e396c0398127015601cc0158a8f0026174c54381171512031a055ce9d022e2a2470e8e31151e2a440d48745151a12dc75787bb00221ed46e48a87198a35040558313062a162c36c8cb1042e0ddc614864d006608a40c98657025e33840888cff03e902ae6a08a8f152206a43a28a8d096e3abc00887b51b922a1c662870503922a5c09e8cb1042e0ddc6148cff0c9a00cc0c986431a2e07d44838943022101ce0098073005502a623a8c6a80ff13f4570889680e72a440d48a8f0ba62a1c035812b00e6174c5478a9103521d1468940739512287447380c280d70ae45c2847502260234030c51f14fe1d7c053402b805619cc0308a3701c101866e48011198a1dfc68a800b0056350432b8013023619cc5278a4916be2a3c54389b10f6a396c4b98a3700c2034474e806b002600ac54389b100c2192c23a8673149e292454785a50ba601cc4f68a370ce6004c5278a49151e2a1c4d885a50ba605e40648a7f011a044c0848d1280e72a3403980d1150e26c44f687ef0c9611d451b811b141a293c5248b5f151e16942e980f5120a1d7c26f84850a2a226c06e8563050e02341e9811304fa042427c407394fe023408983cd07c6042427c87c7095626fc3c18a2d11ca01cc57a86aa80d701740208eb1125201ac23a811b0ce628342d280f5120a1d7c26f80a1090a303428a84051802029c6e6869b011a2e8c05587c7175d01ae61f855702861e94670873b01f638740358013150e26c453f804106020174546864b08ea2a3c2d285d3075a01fc26e8c5d01521f4c56b8b3f0bed02a654383bf0fae1e0c49b88e515ea26fc16a407f811a192c5438475151e26c42d285d300720acc550807f08d217cc2fe85f7118e1cc409e84d30f060eec231822305ba0e6c1c98171015101ae6ef8a5d07421f1c2528cdd185224dc6838ec30eca01aa090c4b501e903ee54388e714a6235441b803881a3192c5438475146e19cc5068a4f14922d7c54789b10b4a174c699809d0bee176c0688a871362192c2d284750ba62a3c5af8a370ce62834699809d0bee176c2f58ba3041e046c07d85eb0c962a1c23a8a370ba605e40288a8d0c3a037427c810903f103ee53f808d03f218ac07d85bd09ee115207dca8d021213e4021861d07cd0346020810f1292137462e83bf06f21fb2030c02b00262a1c4d88b5f141a046c51b8673149e29242d282b90f220344543801305721e4401589b116be2834008811b146e25cc6e48cc50efe34540058d410cae19cc54785a50f6a174c72d8d33013a32c410b83771852193401981930f4a1d946708c690e7618f40308a8705721e4451b811b136227b44b186b104b209bc237846715b6225a030c05d00823ac4494806116be28dc66a406194fe30fc5e086a7024624f40ab80611c3a073c3168c8108b6091c31d8cff088d034639687bf0d62266c137846f1776137462e88a111fa2bd2030ca8711ce126c0308a1280f72a1c54489e90f86239c3c98bcc80c3239c25f887480b32a1c3e384ab096223043c1402b950e004c4d8812500563a740088cc50efe34540058a8f0f6a004c2e98dc9150e396c02c81270ae6045c3dd8e1d01a23ac403d85d31c622a1c4f98a91151e2a3418384d71d3a01846e48cc50efe34540058d410cae1d7c7588a8d150e045c70e86d109ae2a4472d86750792103c67f85bf0b6e108461d804b19c21cec64482e70242377c52e86390f8e2bb403e8c81079633ac5bb83a30321018628780e100c234b203dca7f187e02342ab81430f4a247403d8dc9002233143bf8d150286155c3d28a870026045c70e87b50ba6396c71880fa80f738c46a0872f19c233fc658821701a61cec6308c2918d23224353818301be151417381cf03e2230c31d8ceb11e60e8c03c405980563a745488011198a1dfc68a800b151e2a1c00989b10b4a174c6e48e5b12e6016453f8c3f011a155c0a187a5123a01ec23a864b1a82044c1e58ce10cea113c31e81310c962a1c23a8a911362169418b81091a2504c65468eb10212377c27c87c7185a12ac252848916ee0a2c4df8e1d09521e0c49e8d4702ae2394475862d15ea061c7618749129a09c4389407b802233143bf8d1500b230fc0a185570f4a00ac74e8013057204c45438013057200ac4d885a507a201ec68941319d6204c454389b10b4a287447388310936) (ReplayFast.packedGroup 6 0x18ac75889010f8e13e404e84ab162a17a474e84cb171e0094015818719d62dc470e8c2914fe30fc1dc89611a8e037c5e08c671c7206ca048c22d0f9d023e48087c71532079451f8091096102265478077001e2a0409e82030ba6101c13d827906fe07cc0fc807f83c6003203bcd130025015654382cf0aae02f46148c3f0bd21b14012403f950e239c3c980fb148a0412015c4df0922396c1738a870f8e18e4547877f1a2a174c0158e1d1a8e18b4640818719d600744b0816f08861f3c0c08a750c760c844468b2103260ffc614402b92022a1c3e388e7022e040c293401b8aae350403b40179a2a331465882170cc9003e5438013136216942e98a8f005604a4096801b007e2d7c5248a4f141a003c00b8a8700aa18e46ef8dc9007e35040088cc516be1f1c03e82050cae24cc595802b001e1f1475880131d3a006c5778a8f0f6a174c72d89ed0112004c01f89e513d62a1c01589f3131e136c03f408994fe30fc5e0808d0db233fc65882171a2e27346148ce103ea1cac66e810a802f2af43f78089008628344f98cbf03120abc4728b69002d022653f8045008101fe099812d02521d7c0cc405580562a1c01f800f0f8a3ac40098e9d1a82006c5778a8f00221ed42e98dc91cb6331403f802b150e00fc0078013141a2d7c00d812d02522a3c4d889f300aa2a1c4f9802b007e003c3e2801300362a3c18089e5131e0b143d680ff1352005202ac75b177a015402087c5151a279c1838927058901fe53f8c3f1782023402285570286318436c8cff078632c410b8d171b2e30a467081f50e561cec31e812301aa055c0138c811c620682030c123039e055c07b400f807e2d7c00d802b00262a1c0078061008224ec00a40639362018c02a40739362263c031caa108de31f202ac055056501865468a8f0ba627b44f881a9008a10340c48a7f13e6010c2488bb505660af44f484db0a5e317c033822513f5003e5068b5f0c8e04b40948a871362169449085b314662a644e485d500c6191c2d2812d025227242d985d50dce283454389b11242258c0e08a990ade293c5248b5f151e174c4f8804514fe241453b8daf176a003c26d8c0d0ad6030434d82751746018454e40638faa09fc65f8693154211bc14d40618fc226f201fc01b002600ac5778a8f150e174c72d8a91007e3a740228c3d00c2006c548803f150e30e454485d30352004c0158a8f0e8a02c2030ca8f152206a4546874515121de470d8eb10022331411081430aae1ed46e48d41001a195c36c8cb11b2e04bc6708e31022233fc0fa404583fa022201fc01b152206a4009802b150e26c42e9803f151a075c54489e911ce1e4c3e38c11002a24ec3c68592807f04b40948a87136200fc5478a9105f606a459680b0807f2a244f488e70f260a8460889d4803700ac5478a87002626c42e986cf0b62006c5068673168a28dc58380510d86089453f84dd09a60234335855f0bd6054c63e846f131e164c536810e803700440158647002635547588015198a104468a800b15de2a3c54389b10f6a174c6e48e5b15223504006865700b232c410b83771852193401981930f4a1d944a18c69008a00442e98a8f00562a4432380131aaa003402c8cb106ee19343da8cc5150e085c61480330f4a34540c98765128637246a0841118d218f400586570e762a341838eb11cb6013c0308a8f0ba600440158647002635545468a91060e013c53f8cff178230fc6e48cc5082234540058d410cae0034758801515de2a1c4d887b51cb6253c4a88e3100362a441fc8a8f05ca0c1c2d2811900da0eb40668a7f042e1c5c1c5827b04f20e441bf83ed022614240318409080600fc0778bc317f2308200dcddf0c721d0c4998c29059e00cc3d28ce119ba341c3b28c690c062ddc446893d03420c840ac8c81022a116c71c895d006e006a030ce9d151e29fc67f8bc1187e350457784111b922a1c0088cc51962085c2f78c29111a037c0c1811d022a090a022ca891c3627a450e88e70f2620c43bc808f1822139c02285b10d9e221444186c10d86089434a8060808b011449d8e9d1c620442030c13f15d10166101813d0e5e18ac553404f8b6201443af84df0d46143a015ca8f00221ed400985d31b922a1c72d8cc5005601cc6a08059024e045c3dd8e1d009e3ac403080ab011a086c36c807f19fe32c410b842106ee30a43268d1719c202d45438a0d0b4a048205ace31019102ae0398a8700261694506806100b2048453f4061950e004c547802b00e6016402781171c3a049c3dd8b5f0ae6350400887b50ba6372472d8cc50156023410d86d900fe33fc65882170842082c1bb8c290cae19340c98d1703ea33842278545101a01843958c3f13e612d44c7804081572a3c5438013005601cc02c804f16be28344108a7f120a27cc26a84b5131e01045478a8d05e6174c4f889e707f2226c60e81d10d72019c1538b03044a2fd404940619d6237240e7862d1902116c1238c6f1c6238e2027ca0d0ba624845198a991b56018453f808d04361b6403f874b009e2e8c2378cbe80ff16942e989f103521d2c5ea4061896a36ba02cc07300562a3c00985d3150e018402c406b875a1f42030c64b08ea04ac5068a3700d62b8c6d5892900fe1b64269806080ff26c42d28ba30bee083c2f58aa10e221374046851f01d90166543801300e6))) (q (q (ReplayFast.packedGroup 6 0x2a3c01980251a2500ce00e817914fe02345458a91084a00bc01d813d0e5e03f40d781b10026344a017cd410022331400e8179187e050c2ab87a519c237245488d150efe29fc0468425003618f400586570e762f0454584b71d3a001c5438e5b150232c410b87b5187230a43538e1d024604740e781570c5a0b9c6408c3102de0cbc3e780df005d0076546801d004a2a3a00eca8f00662a1c00e86391bbe37246a08011198a1dfc68a800b0cae24cc00380411c3a1f1c0068eb11d3a2a2c5488e5b084a1cbc0328cdd14ba012430c8c29059e0f2c5bb81571a8e0b9c3168c811c6238e401f4049803a2a1c00380411c3a0044662800d152210940328a5d1bbe372466e86391a821dfc68a800b0cae24cc7588e9d1516396c61f801b16ee055c6a382e70c5a32047188e39007d010648087c711ce20c44704033950e007431c8ddf1b9235040088cc50efe3454005865712663ac45468e9d15162a440038e5b150232c410b87b5151e0ddc6148367084a0c1c01981930f4a1d946708cff18d233742168b77111a03540ab832105ce04543168c8119d60e8c024804f0081012631c8e5b14fe30fc5e088c9006e01e4718837a803b2a3400e8025151d00765478011001a3ac45468d411522001c6e48a87084a0c1c024804f19fe010400e872e809338c45468a91084a1dfc68a8011001a3ac46a080071b922a1c72d8cc514fe30fc2ab814300361e94670863d009200ec36b8279080d01266a08011198a1dfc68a800b0cae30fc0a185570f4a338439d8a7f19fe2f0474e8a8b150232c410b87b51852005c06f8183023a04540ab8e390c5a0b9c640803e808333143bf8d150016195c210804b19c21cec7188a8b1cb62a04658821700822a2c54089b10b4a241426f8a1d0f26045c41884d90106144c15c8b8500b6078464540418f6a0ddc6148e1d06ce064c21681f50c7a223474e8123023a055c1738a8b0132099471c862d1d8232040db403f830e06dc760402b936227cc2ed846f14fe17cc4fb402595220c1c1b0400f94ea059c76285a9065d001e5478007001e2a042e986d9011a147c1b9401380d62a3a003c00f1502004c2e98a87151e04f40038a89143a045c418802b15122a1c50e8831022e2a3c09e85d3004a2a3c09e85d300aa19cc4f38046804b0094040803f151e04f42e98463060e2a340bc8a7f007603f201fc4f900ae344a015ca91008219cc51b83011256011c03d85590bd213e2013ca8f05f60272012ca8715121e4c4738a1d0f8e2d9a00ec76b080d001e0078a81151e04f40088cc50efe345400582031966004c2e98dc9150e396c0038a9100ba2d7c5068673151a3ac46a08657003a377c31c87c701c6081c4998b2b0f4a338466e8a3701c201040218901008e13e42558301013a025458a85e91d3a0e2c2658077171e00941cd8b71011a085426982231c3a1d9452e8c6916ee0a341dc835b05c6027a00ecdc9002233143bf8d150016001c5488d410cae004c02e8eb1151a19cc5068b5f001e2a04547813d040632cc2e98a871cb601b41d68e9d146e0384020804712e60c04494892b12ca156438b87d300fa2cac3d28ce10e7600ac046821509a6088c67f8a9f18d218f400e8007152235040088cc5150e2d7c2e9800f15022a3c09e801300ba2a341d6804106021c5c3e9807d16561e946708dc90efe34545248a4f141a19cc51b8047125224ac2ac802b19fe2a7c634863d0406023431584d30446085400586570e7625941cd806d1d3a3ac46598e5b014202e42028357185200fc3668161032638741638cd701d22c84026401d987e365c00e85d30c5628dc5068a4f14922a1c473879301f600fc24d8b8f1386356415c80db077e09b45df88270d3a209412586a1153a19640bd401d9c3a03a4718815900920b9c5768c81004e091c00e8c6f1642068a026c88d00c100ae51b8a7f0ebe137c4828bb514b1001e0078a81151e04f40088cc50efe345400582031966004c2e98dc9150e396c106802b1492293c506867313ce350432b8db9009a377c31c87c701c6081c4998b2b0f4a338466e8047011e038404e804312023ac425584f91d3a19e404a8b15137e17a43d6879d071600945c78655072630a470e876514ba31a45bb8d4702ae18b41738c8119d625847188e3900ee2f040fc84d319fe0f641118b21067e001c44685bf0642014461f81b280ef29fc444848d1769011e2d88a5f008e1d7c664404d8ba6003c5408a8f027a00ac4f389ed0ce6004c5278a4916be080c54380e100ee101c3e9827b04f20dfc04981f303f2089428f804d14fe029c46084df0c0901de339801101c22a3c09e8db90ab2169c1018a8d0b7a05e437e8a7f011a07e401d84d30c5619ac0f981af0362327c36683bf04f21f441af8331053e058c4ed86fb112222143ff402b801e2a042e9802b00ab2a3c02c808d00fd00ae0088a870026022403b85d3001e32cc1bb8a8f150204f41838055011e3ac431c8ddf1b9233143bf8d1500162cac3d2891d1266080c72d8d4119c23374718800d0e3a063467f8b77127a055c0d08c8108b600ac09381170f7638746a38e3918de359c4b0816f0122110a015ca870c72377c6e48011198a174c009800f19660ddc5478a81027a015459587a51a82338466e893d03421dfc68a800b123a24cc0ab8e5b1902116c101808f001a) (ReplayFast.packedGroup 6 0x16944c78ba308ea007c3e38637092232fc0318bd50995003e00f87c701ae039a004cc350a2a2a044f9890505de211c5458a0d0b4a26c44c7859b17762784289867d0bae06246bc80af004a28bc15c80090f8e177c24888e50fd225c42598ba280131354517867d0bae1c642d28a8d060e28041a187ad133e227432d87310c921d3c4fa40019b9235040088cc519622a043da80031d622a340068007150e29fc61f8bc119fe00040048687001e2a340018a7f0002001c011400f9d3e0ddc1b382050cae2cac6cb812f19c21cec0fa863d1cb60a5c0628e1d18521514395806080132a340018a7f000237246a08011198a32c41bb8a810f6a0d9c1028657165630fc6cb812f19c21cec67f81f50c7a086c0468bc1001a2a1c5458a0d042e16944d88c290e56002433a867d0d021fc40e38bba80133724091811d150e2a2c4d885a5001a283474e82ef1d62211c0038e5b012e214451787c7052e177c70e88e500c231647608ec30e62269c49b84a51a45000610d808d001a2a1c54082ef108e001c21281a900de011425389f715961d2c2f5815317ea03c422f800115161f9c2d289b1005608242f98025197e2f2c5ea82a9057224ac3c88bb90f7e1edc4d0849e80072a340068847000e2a1c3398a37138e03840048003001e30d424689050062147c005825b04822e0a007ca87001a211c546800900060e5c0038673138e1f1c1018a37139e038453f808d0016008c48080c50196041a005c42500b20272001ca8d00121a1c0068673002228dc0708847000e271c3bf8d151d6235045438cc5150232c43da837706ce002c61a8239091a241401880510ebe2c944f98515185200e406585bf1af2016c0c98e9f0eca31a400980bb09be24145468847075a2e0c2ec86050f5a1ea4001834507ae0b34144400b9a8200446628cb106ee2a043da836716561e946708dc90efe345461f80d318d218f453f8bc10016195c39d8a8d00121a1c003800d1d622a1c72d800f1d3e0a5c0628e1d185215143538123039e055c31682e719022574675817702ce0cbc2d48ec514ea18ec67f844680271d7c24881d30cc5003e540800d0ce628dc0708847000e2a1c506811b13620c144948949127600543e38901095612943eb82b908de1e740dc82b2801337246a08011198a1dfc68a800b0cae00343398a3701c22a344238007138e3ac45438e5b15163a745068023060a3534494892b006229fc61f8bc1011a155c0a1801b0f4a338439d863d0012080c09e872f00b21f1c67f81af036225cc0108013185231e46ef84f90c06240414b85df16ee272c44680191c3a23ac60f81c306420ee4462863b02ae18b471880a305ce1db400740098022001c54580231a2a2a1c0068847141a0c144958929006229fc046877f146e19cc6a68c3f003637246a08cc50286155c3d28ce10c7a002c32b873b1d3a2a3472d8a81002e048c08e815705ce0024550801d136216940468a0d0ce628dc07085eb166a2a8402384dd032e1d6463d85ed0a12148c0848c9f0c3a13e200ec7c711ad002654089b10b4a19cc51b80e11d6200945f1895d1c62396c4238a0d060a007409181a1190233ac54089b10b4a0bbc3398a3701c200945f1817702ce0a5c1978e1d0b52073c7628e3914ea31bc004802e804b02a4540401d950224a43398a3701c22f9c5e98973154a0c44039400f834222b4640811519d638e40bb8037001d0036548801d001a2a3c21280c6801b003400e8a91150e05e453f808d151e10940128055005a009a012ca87001a00745478a91084a38c40bc8a7f147e16f40038e5b150200cc05287c71202010401280f2806700440068179187e2a3c68a877f1b92350454087b519fe33146588d970286155c3d28ce10016195c39d8a9f150e001c72d8eaf1a260104067402584be023a006ca8d001a00945474031920a03e2006ca8f150e001c01880411c3a1dfc68a801d151a38c434380111d62350472d8cc519fe10840258ce114ba00cc6e48d41002233143bf8d150016195c0188ddf150e18e4499801d151a38c400380411c3a00345488cff0842012c6708a5d02aa10943e386871d62396c101813d0e5e01643158675004e049c53787bb053205f403e80b71a8d00ce0868dc9198a002c32b8ddf150e18e44998e1d02aa2a046588217006a0ddc6148c810c9a10b40c9845b153e2ea44ae8b7702de01c46b38234806300c4547401795021ed453f8c3f1782005a018c01d151a38c454882f5001a0fe40038a87084a0eb40668031006637246a08011198a1dfc68a800b0cae003400e8a91151a0bd467f84210096338439d8425019a0eb471886871d62001c5438e5b150232c410b87b506ee30a41b38193085a07d4446863d024604740ab86b502320e2c13d827901be0e441bf81150e0a1c740be8409059100ce74f86b507161f4c13d827901020e441d2837f10962d44382871d0166102416488e70d5e35040088cc5003a2a4467f8421009633846e4877f1a2a32c41bb8a810f6a0d9c54f8c690c7a002c32b873b084a38c40038e5b187e365c590888d024604740ab8aed05ce32040808115039e037c70e8c2910622cec5ee82ec80631094018876b0e5d00be54087bb029e267400a401d95162a3c00e80251a25007600e8a87006629dc53f808d15222a2c5478425005e016404740339516)) (q (ReplayFast.packedGroup 4 0x17a001c00d000228cc0038a8702f219cc53f8d6d01c2023454582fb00162a042b780030002003407584250002003400386731ada2a2c543817914fe023451980e105f6002c54082ef108e0a5c04d825d00a5000e519867301c2079401487c712021054159808709610006547800d0ce62a1c003800d00122a340008003186a147c36c800f05e61f1c1018c45108e2aa411c85150a3201d45868013001a00040018a87000e002461a851f0db23114546800f05e61f1c10188470472241463c80190159004e51b835d139e25ec4e08250801f00340038a87188a30d428a8519151601d40218cbe8013000409e820300062a340068847000e2a1c53f808d043607f436c81fb0cea271c3e38901018a006463c80ac80033ac45468d41001a001c6e48a871cb600446628a8119621ed41bb83671656081432b8001047227cc6148193025e338439d8009001e2a2c74f86870c720a5c70e8013150e001c0068011150200042488c350a2a24144238b830c16200430f80308027377c52e8cdd051a2ddc67f81f4801f30d428a8075197e08fc2334009801a001c5438001047230a40088cc519620ddc54087b506ce000c7588a8d1cb610942068009001e10940068a87000e30d428f8a8103522a34206800907f2047c03382a717ea142428a89f3120a) (q (ReplayFast.packedGroup 2 0x2c00680011466211c0038a87150215bc007800d0ce60022007c1e500521f1c20a8ab10931002e36c81fd0a3e30d453f4009950200040068003108e001c6b68a8b0dba06a454582fb002215bc2128847010a2a5c2f5815302a2022c22f8a7f07e601a4297808d0f722fd420581cd143e093c1268ab501b2) (ReplayFast.packedGroup 1 0x150a2a0c00280011512001c0208a86800300040018007007a2a1a001ca8f001a001c54384250006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008808000048080000000000000000000044010000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008808000048080000000000000000000044010000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008808000048080000000000000000000044010000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 76, 86, 90, 175, 183, 186, 207, 215, 219, 234] 0x40008808000048080000000000000000000044010000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
