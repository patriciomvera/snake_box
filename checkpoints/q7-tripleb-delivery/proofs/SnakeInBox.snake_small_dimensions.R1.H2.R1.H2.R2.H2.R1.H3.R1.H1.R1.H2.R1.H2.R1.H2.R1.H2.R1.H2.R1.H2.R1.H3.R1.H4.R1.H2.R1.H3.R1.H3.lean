import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc658523e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe0dba372)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc35863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0xd55a3246)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d439865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb5d64234)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0d416825)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13224444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xcdd94242)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x202384688a1)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe65c5388)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1942682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc568ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdc5b124a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ea1d432855) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11d88a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf45e1258)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce19c31847) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4e891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021fc3785f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc9d8c240)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021c437831) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622bc48831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10e1f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe3dc024e)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca13422843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1101a7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141852))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd8daa248)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ea1d439865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x5702e)) (.fork (leaf 0x17a2844e895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf05d9256)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21c434865) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xde1ac1782b)) (.fork (leaf 0x16629c51883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15623c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd1d9c244)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1298a2)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14224446889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdedb624c)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc2d7e23c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f81f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf8dea25a)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3646a855)) (.fork (leaf 0xde19c31827) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xba1540e815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239c64869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc7d8830e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x10a16f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe2dbe24e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0xf61ac3182b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2bc53827) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e27c4888f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x124818)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb7d68236)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xee5d53a8)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be35c69897)) (.fork (leaf 0xd219c32829) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844e821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19226444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122814)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc728e3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644b889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe75c738c)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3582f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1762b45588b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x12223c46889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xdd5b324a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc33837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc0d7a2f2)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x11620c05803)) (.fork (leaf 0x17e2844f88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d82a)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844f891) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d638c5586b)) (.fork (leaf 0x18622c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x128820)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xda1ac2682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622a453889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12589a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbcd722e2)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x6a054)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xd219431825) (leaf 0xf25dd256)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d21a432849) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x10e1a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1161ed)) (.fork (leaf 0x15a2744888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x123816)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xce19431843) (leaf 0xeadce252)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x143856))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdfdb836e)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e434839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xfb5ef25c)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ce1a433847) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc758723e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2744c895) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12789e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61bc3584b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda19426845)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x10f18d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd5da4346)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21d439835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb6d66234)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x5)) (.fork (leaf 0x17627c4d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeddd4254)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 10 6 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be3646b897)) (.fork (leaf 0xf21a433865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e891) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19224444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xced96242)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc39863) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x111197) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe6dc638a)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b42682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11318f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdcdb224a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbfd782ee)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4b88f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf55e3258)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1bc33847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de3ac658ab)) (.fork (leaf 0x12622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xee1d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689510))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe45c124e)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2a853)) (.fork (leaf 0x1161a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e27c4780f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd9dac248)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf21d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbbd702de)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148860))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf15db256)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21a432829) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x10e1ed)) (.fork (leaf 0x13a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd259d338)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe9dcc252)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110619430))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a228448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdf5b736c)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43b869) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f2fc)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x15222414809)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12e8ac)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xee19c31847) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1541a815)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1021fc3d86f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x120810)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021c437869) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe35bf24e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c64859)) (.fork (leaf 0x1d61ac3182b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba16c2684b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de39c678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xd7da8248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3a472865)) (.fork (leaf 0xea1cc32855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x4e01c)) (.fork (leaf 0x1422744d895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12b826)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be35c63897)) (.fork (leaf 0xe21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x14e29451883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x11e23445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd0d9a244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1378be))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x112a23)) (.fork (leaf 0x1b22644b889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc838e)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62b45588b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16224447889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12681c)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11e80c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4781f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf7de825a)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x18624c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x121892)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x116a2b)) (.fork (leaf 0xea1cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1a233c668cb)) (.fork (leaf 0x1762d459893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe5dc4250)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c6585b)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd219c32863)) (.fork (leaf 0x1d22a453889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xdbdb024a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da39452865)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbdd742e6)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2102202402803004)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x12c8a8)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61bc3686b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1722d41c835)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd45a1246)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb4d62234)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62744d893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12a824)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd216424809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe05b9370)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11f80e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xfbdf025c)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3646a855)) (.fork (leaf 0xd219c23827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23a473869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc6d8623e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13583a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de39c578a7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12781e)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba15426845)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac738af)) (.fork (leaf 0x10e18d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x109159) (leaf 0xd5da4246)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d439855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb6565234)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762744d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xed5d3254)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a433865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xda19416825)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xce595242)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc31853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1458da))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe6dc6250)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1da1b43284d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239434865)) (.fork (leaf 0x1d62bc568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11218f) (leaf 0x142854))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xdc5b1360)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de39c63867)) (.fork (leaf 0x1ea1d432835) (leaf 0x126645274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4d897) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf4de2258)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ce19c31827) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822844f89d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3ac658ab)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822c4568a9) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe3dc037e)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43584d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1111a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023c4768e9)) (.fork (leaf 0x15e27c4780f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xd95ab248)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239462865)) (.fork (leaf 0xea1cc2a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x5b036)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xf0dda256)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21a432849) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x19623c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd1d9c336)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb255d2b8)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe95cb252)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762bc5588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdf5b724c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43b875) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc357f23c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf95eb25a)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b23544a855)) (.fork (leaf 0x1ce1bc33863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13a2540e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3d877) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc8589310)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021c43786d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x146685508))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe2dbe37a)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x124898)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb8569236)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x87)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xeedd63aa)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee35c69897)) (.fork (leaf 0x1d21a433865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844e821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1922a444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122894)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39853) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1de3ac738e3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644b889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe7dc8250)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdd5b3364)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc157b2f4)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12620c09803)) (.fork (leaf 0x1be2844f88f) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf75e725a)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1dc33847) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844f891) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d632c5586b)) (.fork (leaf 0x14624c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x121812)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1141df)) (.fork (leaf 0x1e61d439863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1288a0)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe21b43284d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca15426845) (leaf 0x20238440861)) (.fork (leaf 0x1722a453889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdb5af24a)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbd5732e4)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x12c828)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d21a432829) (leaf 0x106605262))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1111a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19a2744888d) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x123896)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb4561234)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762744d893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xeb5cf252)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62bc5582b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe05b924c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc4d82302)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xba1340e80d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xfb5ef3dc)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235462855)) (.fork (leaf 0x1ce1a433827) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23a473869)) (.fork (leaf 0x1021f42e83d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758730c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x15e29c4782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe25bd24e)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e2444788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd65a5348)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1d439865) (leaf 0x139842))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11b806)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x85)) (.fork (leaf 0x1b627c4d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xee5d5254)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3646b897)) (.fork (leaf 0xd219c32849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xea1941a825)) (.fork (leaf 0x14227448821) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15226444809) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcf597242)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1d239c728e3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x114197) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe75c7250)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11518f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xdcdb2362)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21dc39837) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc05792f0)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4b81f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xf5de4258)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ce1dc37867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcb58f240)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61d439863) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1be35c678c7)) (.fork (leaf 0x16e2d459893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe45c1380)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3746d85b)) (.fork (leaf 0xda1ac3282d) (leaf 0x133836))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x15229c52889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12581a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21d42a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x6704e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf1ddc256)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d21e434865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x720dc1a833)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1121ed)) (.fork (leaf 0x19a2744688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd2d9e33a)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb355f2bc)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x110a1f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xea5cd252)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762bc5582b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdfdb824c)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x19222424809)) (.fork (leaf 0x13e25c4781f) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xfadee25c)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba35462855)) (.fork (leaf 0xce18c23827) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10e1e9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x120890)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021c437851) (leaf 0x114621440))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622bc54831) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1ae2644b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe35bf37c)) (leaf 0x394368670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x10d1a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e27c4788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd85a9248)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xea1cc32835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb956b236)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x4f01e)) (.fork (leaf 0x17a2744d895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12b8a6)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13623445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd159b244)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb155b2b4)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1422644a889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x129822)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1bc35867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a224447889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12689c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11e88c)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf85e925a)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce19c23827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18628c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xcd593242)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8d9)) (.fork (leaf 0xf61dc39863) (leaf 0x11762726c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1b235c6a8d3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe65c5250)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b43282d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xea1cc32863)) (.fork (leaf 0x1d22e454889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e638c59873)) (.fork (leaf 0x10d18f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xdbdb035e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea39462865)) (.fork (leaf 0xea1942a835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11d80a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x610a212422843084)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf3de0258)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61bc35863) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19a2744680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd4da2246)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb5563234)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762744d88b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12a8a4)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe0dba24c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xda1341680d)) (.fork (leaf 0x17e27c4781f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xfbdf03de)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbbc7dd50579d1a3a72805d00b19a541568058cd0a0a7402c6675051a0163332827d00b19953f7e7ef8be6a09b3f7c5f2504b9fbe2f8a824cfdf17c1411e7ef8bde9fd73fac5ec50459fd62f5a821cfeb17a941067f58bd2a07f3fac5e84fdd9fba2eea81ecfdd177140ee7ee8bb6a0733f745da50379fba2eca81ad001175540ce7f48b52a0633fa45a8502f9fd22d3a816cfe9169940ae7fa8b309fdf3fbc59050299fde2c7a7f8cff116253f967f88b109ff72c0c7fd8fe515e9409e7fd8af0a04b271c3a25023938e18da810c9cb0b45407e4e5855ca03b272c2ad501b938e150280cc99d202f1d64474501587060dc2809c6190c36279a776ceed1f6d40467e085830fca15e2807c0e3139d4036673875b19d1402e6638fc5199140260c389d0a00f250c4a089d1009a275a802c07b00e1400e46088c31f713d6615a8ec505793f865948b2b1fb7163404489d89fbb2ebc7e18bb09fd72f345e78fe78c92274409a864b13a53f8e5de8a25177d3f7e5ed8fcb17b93fb62e189d49fff2e6c5cc8b6d143a2dba7fccb8301a22e12800d001172a2e0c5c28ff320023fdc7f48b951ff22d0c5a98b6520023fa47fa8b951ff22e5c5bd8b7d16da2dbc5b08b511ffe2d027f9cb5714362d627fccb8517062ce45088b3aa00340047fc8fe916aa3fdc5a38ff3166e3fbc5938fed1fbe3f8c7f38feb1fba3f6c74d8e99156d3f6e7ed8ac49fbb3f745694feb9fd62b727f3cfe715d53f8e7f18afa9fbf3f7c5854fed9fda2c627fccfe91fee3fd47f78ff116d22dac5ab8b5916a62d0c5a28b3916762ccc5908b131ff23f947f08af315ea2bbc5718f5915c13fe65818afd15fe034c7fc50019fd23fdc7fa8b7f17022db45b78ffd16ca2d4c5a28fff96622ca45058b2a9ffb2dbc5b68b57142e2d627fdcffb15be3efc5704ffb9fc22b8a7fcc5f3139d3fa65a48fc916953fde7fa8ff316693fd67fa8ff71fd23f947f08b05160e2bfc5798af515de2b8c7ab8ae09fef3fc458a4ff59fde2c8a7f9cff31fe23fb458b4ff39fde2c927f8cb0d1f8e2c3a7f7cb1b1f822c727f6cfdf1fd22c227efcfe31fbe2be27f1cfe71fc62ba27f3cfeb1fce2b6a7f5cfeb1fda3a6474b8ab49fdb3f6c5614feb9fba2b427f4cfdf1fca2bda7efcfe31fbe2b9a7f1cfe71fc62b627f3cfe71fd23a5c74a8ab29fd33f6c5604fe79fba2b3a7f2cfdf1fc22b927efcfe31fbe2b5a7f1cfe31fca3a547498ab09fcb3f6c55f4fe39fba2b327f0cfdf15aa3f847f18e911d1e2ab27f1cfdb15753f867ee8ac89fbf3f7c7f08e931d222aba7f0cfdb15793f7e5658fdd93922b1a7edc9c515713f660048a6b00153f5e0048a6900153f560048a6700153f4e0048a6500153f460048a5b00153f3e0048a4100153f3600289f7000d3f2e00289f5000d3f2600289f3000d3f1e00289f1000d3f1600089ef00053f0e00089ed00053f0600089eb00053efe00089e900053ef64e589c713c53eee4e489c513c13ee64e389cb13bd3ede4e289c913b93ed64e0800a9f6726fc0054fb1937a002a7d7c9b900153eb64d8800a9f5726bc0054fa992aa002a7d3c95300153e96450800a9f47227c0054fa18ed2001a7cfc767000d3e763b280069f371d8c0034f998ec2001a7cbc75f000d3e563ae80069f271cbc0014f918e5a000a7c7c72b00053e3639480029f171c9c0014f898e46002a7c3c65f000d3e1632e80069f07196c0034f818cb2001a7bfc657000d3df631880029ef718bc0014f798c5a000a7bbc5b1000d3dd62d780069ee716b40034f718b56001a7b7c5a9000d3db62bb80029ed715d40034f698ae6001a7b3c571000d3d962b780069ec715b40034f618ad6001a7afc569000d3d7629980029eb714c40014f598a5e000a7abc52d00053d56003852b00093d4e003852900093d46003852700093d3e003852500093d36003852300093d2e003852100093d26001851f00013d1e001851d00013d16001851b00013d0e001851900013d06001851700013cfe001851500013cf628880089e77143c0044f398a1a002279bc50b00113cd628380089e6713e40044f3189ee0022797c4f500113cb627980089e5712440044f29891e0022793c48d00113c9624580089e470ec40044f21875e002278fc27d00093c7613d80049e3709e40024f1984ee001278bc27500093c5613980049e2709c40024f1184de0012787c26d00093c3613580049e1709140004f0984860002783c24100013c1611f80089e0708f40044f018292001277fc14700093bf60a280049df7050c0024ef98282001277bc13f00093bd609e80049de704ec0024ef182720012777c13700093bb608480009dd7029c0024ee9814a0012773c0a300093b9605080049dc7027c0024ee1813a001276fc09b00093b7604c80049db7025c0024ed9812a001276bc06f00013b5603680009da701ac0004ed180d20002767c06700013b3603280009d97018c0004ec980be0012763c05d00093b1602d80049d8701640024ec180ae001275fc05500093af601580009d7700a40004eb9804e000275bc02500013ad60028023000d3ace0028021000d3ac6002801f000d3abe002801d000d3ab6002801b000d3aae0028019000d3aa6000801700053a9e000801500053a96000801300053a8e000801100053a86000800f00053a7e000800d0005) (ReplayFast.packedGroup 6 0x2e6c5cc8b391676033c2f189ce9ff32d4c5a08b5116ce2dec7fc8b90a06340c45b090351ffe2dda819d0351ffe40cc5bd8b9320022eb27f1d1e317e547c66028c0323e23f8c5fa51f1a07a2f1c822904d1fe3478c5f8503da07a3fc47f78b9323e240cc5be4ff197523fbc5c68b83170a2e9c5cd8a1f17313fbe8f88b7916ee3ff48fad02f16b947c6817903116c540be81791f123ea3fbc7f891f31ff547d67f08b2ea3e3476c59f51f3a3e647c44e78afd0aaa2bfa8f9c9d723e647c44e78aff0aa62bf28f9c9d115fe014c57e51f195fa457457f51ef99723f3c65d51ed99ea3f3467b51eb9a060a3c68251e9a3d2273c6e383a71b9147a66e388951b91479e71884631c65436686c8e5d09a2396a86cd0d913b540ae73e8fd71cfd47967428fd91d0d40ce8188b672066476c7fb8b42a06340c48f28fe1205547968ed8b409fc32ca47f089cd010e2caa8f1cbe90d0227528f0c1ef13a5477e4e881990082422a8eecc6d044231ba8edcb3921422cea8eccb991736189c3108fbca3af34d46a48d4b1a7634f46978a531a49475603e80709de327440c38ef10315474e7de91d19f923eea8e7c3bf04a60fd28e4cfc5051247228e6c2530649472e7cf8fbca393094412351c78b0a1ae289dc9cd071a0e0c89d9080a38b38542188e16a3870e2c8de51c18fd216042bc51bf9fce428436481eea37b1e0c3c48370a37720544ec51b986120bfc7dd51b780720c2415b51b593b625845508968a36707e44e951b19f8246bc03a8070a35f3b6476e81d4a35b3bac77281d4a35712e44ed51a993ae41647dd80432151469e4ed899d116a25828d2c8af11623ee28bcc9cf0c0a45e48d1c6111f79462e0fd81fd04023eec17d918b13c946860d581ad1f6d467615e8f5907e60fac78e919ca33f25e4453896aa33b3bec7dd519b9e1e3eea8ccc9e5045e07ec0fa51978eb220ea8cac38b071a464e2ee89cca32328340ec518f83fa045c0ed518d826207ba8c5c45305fa0af28c4c1ad00e1461e3c087871f71461605789cea2bb457402789d0a307115c1df83eaa303109c2148fbaa2ff0f441e78fb6a2fb22544e7517b93b2206c54a881ca2f3273c3028f6f0c0145de82c82b6a2eb205c4ec50b5907642d4418517383fa07da8b8c1ef03ea3bcc8b7c1ff1f7545b604280c6a2d7188c31289e6a2d323f447c88f711f63ef430e861f13cd459e70a88ff1c2d45964ec8fbd0afa41d440e5163823242ea8b0c42902320fc28afc87d1112279a8aec0510aae275a8adcc6d042231ba8acc6290c56279a8abc5810bad45564e889d721f211e486e82db030e3c3c8a9cef11f7542ae3fd90aaa2a31dd47dc514f8b72218286cce5b1cba43644bf89d8a29b1b9437189e6a297275438886a70ded4526429884d1f79451e33089d4a28b137c1925143945206328a0c901120a279a89fd0c512c144f645c88b71f7144ee2c389d8a2730b7c4eb5137984230da89acc6d040631ba899ca710c1544c64ce87f3225f1d5c896c83b14f220d2895c0e7139d44a640f89d8a24f0ef485750f3876e43ca892c7571f71448e26a81d8a243184c3498724a23f27448618a2b211544764768a9911e1446e32188e8a23339147e98e46a16b3dcc85a5117877a12f288ace151c2e24244858fbca1cf1d644ce90e6a227273c11980e8a22303a44e7510f910e4242886c9cf141e038a885c37314aa0dba850d0a10b3e273a884cd5f1ae9441e6ea8fd11bad43de73390f6a20b133c25b510394ae12ea880c6d513a543fe1de84b4a1fb1d547c788eea1f727542e086f6a1f3275c23c82dea1ab435473850f7a1aa39ba86fd0df13b143d647c88f713cd43ce26684bca1e312f451c84b2a1df267c32088e8a1db173c2e88606a1d7266438c89c2a1af267486b50e98b6a15e2873d0c51061439626981af0971438e26984b8a1c3276c27790aea1bf0ca4523832aa1bb274423c908aa1b738542158e16a1b3396c2708e5ca1af1d6441850d59cd63f5473650d394b20dda867d0cf139d434635886af1f7143163fa90c4a19f180453e8602a19b1ab43558fb8a17f42fc4e650cb916a267447450c9916a2472863c8b5203142e643490b8a18b1fcc7dc50c383222742860c7c70f92279a85fc5d714fa175285ec7530f7142ee1f78a4707e142be4ed81af215d42e6438887913b20c341b850b790722a9441950b59f423ef2859cc6d040e31ba858c9d70f762a743dc4f999f322762857c4cf097542b68449018a1571fe47dc50a993ae429c52482dea14f0b8c4eb50a58d4e276a851cfd509f5428604985a113a5427e25b89daa13b273443485c10bad426e14382811f6d42661f583f31df6109c7dd509793a204cc2399008a12b274c09381f8a1271d5c418509190722a6c41b508f933a1f6c418508d90862654419508b83162742844c8bd117e3ee2843c7cb0f8a3ef2842c9d70f1225043dc5083933a276a840c5db139941fe27784b2a0fb21ec44289e6a0f713c44d589d2a0eb210483a507987160dc483bc31706323eda7cccf99103641d64228fbca0e7177c4e6507193a613bc837c09103dd41b607680ef1f7541ae51e86b8a0d31f643ee8fb8a0cf274c0fc8a2d03e941961c589cca0c702444d089d2a0c31efc4eb4f9993b2205c7cc881aa0bf0c3c1858fb6a0bb0a2c80a505b862a0c4c7db505985d2)) (q (ReplayFast.packedGroup 6 0x40e2820cce32081410e6709042a01b337c82151ed99b6412a8f5d04f23d647b466c900d19d547b68f68cf8a3d747ac683500b9952402a82acca720a9414e6529052a443328c82951ef993e4142827d2f3209e47bc64e9221195d47be8f78cbca5e7321c978cc7125df316c976cc4525d730d4974cc1f206f302c81fd1e317ed411e5cf91daa3c7479c8f19047207e2f045ce9036a3c7478c5f551e7970e40ae5ad8b70a05b2bbc81651e595da40b282bd05723ca40ac74151e5a3ca3a2a82bd05723ce40ac74051e7a3ca3a2288cd1191c86479c71c5119a23239328f9d1f31c82479c71b51f3a232392a813d0271c7e479c71a5027a23239227f2cfe523d2374a7f2d1071bc140a681491e91ba140a68838dde9fc33f848f48dcc9fc3441c6ed5039a0723f848068cf29fc347b46805039a3d6343a820d041207240346785039a3da33fa820d1eb1a19410e8219041201a33ba820d1ed19f9410e8f58d0aa097412c821900d19d9410e8f68cfaa09747ac684500ba016412c9108cb6a09747bc6625055a0aa412c9108cb4a09747bc6615053a0a6412c9108cb2a09747bc6605051a0a2412c9108cb0a09747bc65f5049a092412c81d8bc5208541268f18beea3b7476c824904120722f0a8edd1e317d940b681691db1fc240a47f2902723e54b9e6dc838d1b6d4b9644a89cf075622444eb519b9f8a0af47ac919b048d47ee26784e309be47ea8cbc4f1232d45c68b889d2a3133f040489188a5c73f0c0ac812d021545f67e2877f0eaa1cc2908c97b130225f490883f2a5c34b841d3917ca5c3215c1ba52df9f860eec089810aa31f3f04055809100e147067e091c0a32307f408b9191231d445e4ed84cd222d45a67e09188a2c710a48b1519fa33e276a8b9c9d3024e45ca8b5c8f711f245ac8b4518591062244447918506ed3f667ec89c2a2af27342dd9156a5bb3f0487450eda1da273a875cfd921d54b6e7fe871ea023172c34e9010a5b327342ec8a7520e54b5e7e584290252065408c814aa5ab05ac510816ca5a7276c25d8a59096d4436886912aa5a33f2405452cf8976276a966c4b313b54b2e25e89daa5931b4c4e952c78d9e274a962c6d113a54b0e36689d2a5833f3c39252bf864a276295ecfc50e613f4e7e98956a5773f544d952b99f9a1daa95bc7b913ad3f5e7eb8508a56b032c4e652b38bae2732958c5d513994abe2ec89cca55b1bdc4ea52ab9f9216ca954c81d13b14a9e40c89d8a043428481052a59fce272c32652a39f8a091a950cfd111454a7e3e089d6a53b1eec4eb529b8f7a275a94ccfc302154a5e19389d8a52b0ca44ec5293865a2762948cfd107654a3e19589d8a51b3f04038528b818e2732944c0c913994a1e06689cca50b3efc0165283831a2742940cfcd04fd49fe7e5814aa4fb3f4c249527b8312274293ccfc700c149de0f989d2a4eb07d44e9527383e2274a938c1f713a549be16e89d6a4db3f5c4dd526b85ca275a934c2db13ad499e4b289daa4cb25a44ed52639fb2270a930c96113b5497e4b589daa4bb259c4ed525b92c6276a92cc0e1139d495e06f89cea4ab12d44ed52538c0e273a927cfc10af1494630589ce9fe718044e751f58c12273a7f7c605139d48d67ec85129eff047c7bf8f79204540ee81d923517462e945cd8b991ffe3fbc91a8ba31ffe2e645cd8ba50c2e2e145c48b7323ea2d5c7f68b589fdf273407a8b8317122dcc8fa8b57016e2d6291ad2351fde2e145c18ff31fde2e0c9289235249e47d45ba8b5b205a476c7f090291fca47cc8138aed13fa2bba928cfef170648d44e68b6f16e6493c8fa4ff396da2dcc7f991f4a49f2d5c0588b58a49b36348a48d8ea497275454586f6a493276c4cf86a72369491e05d80b91f6d49164e686fb0b164202847c759211d490e4e88159025a4022920c9d1024e0654861523f939e08cc02380dea47b306c3468c1ca4770f047db523981ca273a8f9d1f316013fbe7f78b8ca1b343647305237a1b2397a91acfef171d3f867f08b2ca3b7476c59e518b83fe07f47dd825723160af2919c9d7127a24747d49060a46338ec4a28e3ca45f34ec1788d3ca3ab3f0418791d4a45b31b43708c6ea45736344238d8ea453221c4e74f15856a3c5415b5227870e0dda912c69103523ef4911cfcd1f7548866568ffd1955487e63d8c7d18da31bc6308a3f18b1487669d87cd1a79486e36589d2a4330dbc50a8378a42f11ec4a789d6a42b0af44fd82b8a42741dc25f521184b62762907d15d0aaa273a906c18f13a1482e7fe870f0e2227444e7847f009a4022904c131025e274c38789d0a40f25dc4b889e6a40b0dd4526836ea353275c14183a12351480e12d84df07d54806421883f13cd41fe83f89daa3ff095c21383eea3fb096c26683eaa3f7259c3ed89d8a3f3274c0fd81f6a3ef0df41cd83789ff711e40a88450a06b199c3368fb89ff326d42a14ffd93aa3ff411d871713a13ff638d89ce9fd30e841d189cf1fef167430050f1a1e2276a7fac339108e2762800c2e113ad40c633e867f1f7140ce1de845507d53f7633c86711f713fae4e986410db61b3a7efc7e50fc23ee27f1cd3b05f234f28f8d1f11fc63f7c7f5903d17963f74819903120023fd47fb8fe917562e645d68b571ffa3fe45ac8b5717362e645948b2b017a17344e64ff996622d147fc8b5916ae) (q (ReplayFast.packedGroup 6 0x476aa22cd452887346469754419836067460e543f9f764dfc01b93c6a7ff4ffc4eb543da0ea44b484887510b263ef2a1dc5991f7150e65df8121177950de6fc8e08a86b1d447de5433a09a40eaa18cc43189550be26784bea85b2304a13542b98da1ba46375429823a0fc27ecc9471fb1509e39c92bca84b0a5c1498fb6a537275c94d8a9720c1508e6b28d6ca843335412f8cd6a7f710949fd541f90763dcc418541d98da1bac63754158db250529e7c9d30db64f3aa0dcb9b173204140838fbaa833068493e54179f7a41d43a6883ca82b1b7c4f354139b0a366aa08c0732519503e1d089cea81b012c9cc540b84d24a8a7cec9d70e9a20ec7ce929ea813275c8438fbd0e9a4a7aa03c38706e15016491892d13cd500e6fe94019c1a38729ffc75912824a7a7facff51f754ff69a1930721aa4c2c82690f720754fee21189e4a7f31d4c39d88af25794fde36e8fbca7eb0dd45278370a7e7312c63053f18b06493a9f7c6dd0b2a4b129f6c57f249d4fae4e7860f0b26494a9f4c4d324a94f9e22b8ffaa7cb27643a1898d22e94f8e2cc924ea7c32734438853d139a162c38392b2a7bf09447db53dd9fce23a289dc7d30fa2279a832d0650716183c89d53db816602d47db53d990c621ac87a53d7927a247c48e517d8e7e45f29eac45900760ad29e9d277145249d29e8c0b3016a4e1a9e7c64125914f364a39262a79724f49e4c92112393eae7d589e6a78f05ac51181709e2b3c549bf816aa78b06d40d99370a78708a495653c18ce619bc7dc53bf82aa3eda9dec6690cca3ee29ddc3bb07723eda9dccfb723424ed29dbc111025e4a629dac111029a4a629d9c2b7148a0aea9d8c9cd0b0e183c84053af9f7a421c3a7929ea75b22a44558fb8a7571cec95e53a9a2022a14962539f91524e7a9d3cfb723424b8a9d2c8fb11fa3ef27edcfdb13994e8e7fe92aca743066401c92d4a28727448a1908aa73f1cf48be523b877e48ea8b6c9cd044a45b29cec22d046a27929aac11d08c2096c9018a5d07d140964ec825d126640949aa8938a737093c9515399806202d40a79284a1e743cc4ed5397823205ba9cac9d909a601f495f50e5a1ca276a9c9c1b9036e3eda9c8c9db099e06cc92a538f806a4dea9c6c25325454e2e1288fb702260f140db9389825a4a629c3c3cd07963eda9c2c461023a4e0e0b38a2f02d14e060b8937f832a06647dd537d810a4afa9bdc25b08c20ad29bcc22922954dde01c819902d94dd6019815b25094dce2e2924ea6e30a6414d8fb6a6df22cc8f7c75325793e4e7c88f9311d1414e825931b18f24bac8058c8d20a64d7c9908c6523de346c8f6932718f6410c6a39361221232446ad8d6f20aa410468e8d331a9235746b8932f1b0e4cd46cd93371b5e4cec81493431bde43546fe90451c1a415c70e90f7260e4c2a9b6cdf51c154dae6fa8e069fc337a46de8fe0a6d3364c6d35367a5f2360a9b2cd691b054d8e6b48d7ca6c335046ab51eba3d634aa8f6cd151a55410e68a8d30a3df47bc8215051a0a247b29afd1ef23d94bae6398c88a5e731cc647504fa5d23172825cc4718b94bee6238c62a06f40dc61b51e3a3c6304a981cbf918254c168f18c0ca6032fe460651e9a3d24c049828deaa3d347a46fb5301a6023f849818dbea6034bfc9808da8a5ff4bf497f8d94a5fb4be497e8d7ea5f34be497d8d6aa5f34bdc97c8d58a5ef4bd497b8d42a5eb47ac97a8d2ca3d747ac828904b209e33728f5d1eb1a2d4146978905125e63282978d2ef25e2322a977d2ed25de31d2976d2e925da317a974d2e925d63122974d03725d230e28ccca390996274c2629198a6bb3f144eb87550f821e5c3985037a07e40dc611503fa3c640fc60750059f823a9482d9004a3c7411c8f18bfaa6b73a8474f8fbf0092426c01651218e0a3f3c8905359a5ca22629abc3090f9e1f5417f91d2a44b1a3c0d19224a1d31fd42bf8fc10d4216648745355913a1d1a9a9c89d0acd4d464a88564a69f26b4329534d935a18ea9a5c9ad0b494d264db8650a68f26dc2b05345936a264286cc9b5121d40ae4da8638a3cf26d449a502f875a0d0a81ed03d205d476e81e8b8923b6479c5d05047a07a411c8158b8aa233446486c5309a6124362986d11926194d0e984930ca683384c711533f9c22388a99ece131c414cee7088e20a67337c470153379be2380299acdb31fc94cce6c58da0a66336246d0532f9b16367a996cd891b3d4cae6af8d76a65335846ba53279a6e3532992cd391a994c8e69c8d4ea64340e4690500b992a402a98fcc9720154c766358c7ea63731a463f531998d6320298bcc3f18a54c566208c54a3e347c46175313a3e230b2817cb89208d40f681e902f16bd40f65ad8b74a0af39d482b503b9ce6415a822ce751cf141367398e78a6234c4460b4ff1a62230528f8d31123e23062824d04917f94c469888ff1209a411481d903d17914c468248c00a61f41245ff50579cee415a86ace6921a9436672c90d8a61b395c86c52379caa48da985ce53246d44667179118a61338b488c51f39c5647ca983ce2923e5409e7139026a3d34c146f34fe59b8a3f92814cdc32051441e6e0910723d2373a883d1071bb94c1698193051b7647a46e55305a20e3762981cda52603364497fcd7b25fb359c97dcd5525f334fc97bcd2925eb47ac689503999ca) (ReplayFast.packedGroup 6 0x5c44ff816eab230e0c4ec558f81ea18844e6558d8d2e166c9f650179282405aac5c5bd0afe1a5cab95589a0d24fc2ac3cf1b1f7556160e98ee303b1560e4e98c57245a56066308c76a90727345b79482a8075384a01557f9c3a4c1aabed1d7294951d6a3a89d8aaf7456c85989e4a2df07f48b75579861a134c25f557793b613bc0d792d2aaeb1fac3f78fb8aae71fbc2cd924eaae34824905556f8626093c1409466a43f31f490f8c5718c155b645393a511e155ae4ce919eaad3093c15f5567a88e50ac7de54d198da534463755658572290c15b5519a1125462ab1c847214555860d281a713c954e621c8fbb121254e2aafcd9b1c3a36bc70690292abb53846fe555b8dfa24c4936555994864a52aabc5871f79555692b8a1324b1554e4418830aaa31a9caa7c9a112d9485e90b84712a9b2674479554b93b24a4c5049296a77b4ef44ea521b8e22486aaa4c04d21f1551e4798a8311d945564e8915513ae2744022847922723b2486e55458df6162c9594fdb810e3f6aaa1c69f12fa25b2aa0c6a7133e25b2a9fd059057945de1429176aa7b097c819553b822a074aa9ccfc71f7954de3ab92bcaa6b25ec4b6553393a649c45079276aa6327449418a01241954be11281d2a2ab01348aa552d822a0faaa95c25f0e7a4afaa94c7752755549e17b89e4aa4b253480c55238eea4af2a90cf111f75547e3a88834aa3b08cc804551b914e54664ce896caa2f229ca8355138452544aa8ad24b255a3ff4861551382223b0aa88d0fb289e3ff4845550f823210a41fa550da52a4a4c03e824f1f6d542e04192949db7403c76d9256aa13141482e5507933a43144b655059a4a275c6a28d47243a34448f655038b8e4f8aa80c99f24c153fe9458ee1251153f660d8c1d034606a47dd51a38c1e468aa7dc9cf1fde29dc8fa54f984aa0af2a7bc0f101e62792a7acf1f1f7543fe4ed84cd21fd483e029920f13ad53ce21394f184ae0fa2a77cee71dc20742a76c4cf206553ae0e581c707d5520e81e904729062e0a7b9c4cf1ee553a64e88129032a4a0a7f0cfcb1f794cd6437887713cd4a9e12f949d257944a64ec9129254d513e4ea85c1249548c6918944ea09350e460489d117ea51048248c1118494ff691893fca61348c498452e7a5ce4cd2816d02d25ce3f82813d231204d47a6a1c902d25ce4794a1091e91c15441e9739106a61f50e4987535fa8424d7a806d42120194bbea1c91e525de323a820d42120814c86a1093209fe350e47f854e7a87241228f1d1e52872478a988d43926214be68f2942128724be46be52f5a87250848f292f4a0a34794a10943920a147ae8f29439284247aa827d43923ca413a976d43923ca4bb297ed1e5284250e497e52f7a3ca50e4a1092f71aad4c168f2943926094bc6a1c91e525e153968f2943925de322281bd43923ca40da81fd43923ca40fa823d43923ca411a81ed43923ca40f2829d02d284248c49739052a5d350e48f292e918c54c5e9899316a62b4c4c98a5367a87250848f29366a68748c49a15119a4624462986d231261947ce91891f2a60f48c49835339a05a4ce299bd02d266d40a697390289fcb4b9c6da8fe4a9c740b46f654e1a05a37baa6fc5bb0b7e3ee2a6ec87724d94ad64e680af07024ad2a6dc13125313b0e0b48ec302dd53667dd918104ae0fb2a6bd13518f5535648f892513cd534e4e78f4f0a9245e2a68c6ed0dd63ef2a67cfbd274a1d3c47754cda95a4a444f254cb90e649b2a64c755284d531e3f387e91f715316239812f201151664bc9458a98749ec51890c2a98300ec1129384a97f34ec9ab8d3ca8eb219ca3a54bd93ae15444a692b6a97731b410f8c6ea9730a241468fb6a96f276c35389a124c152d62ca8834a9672e6c30b8b98a9632754543914aa95f089494554ad85d60bb44f254ab91062182a54d05904ca49aa943c9cd2512281c94354a7823a529a8b6c9cd00760e5c8b654a7807611840b954a593ae48bc6a454a3a05a4b9c6f98d2713ae346c6978d4b1aba35c46c28d9b1b5e40a46f78dfd293e37e46f691071b56365c6c08d6d1ab652869178d44a93f48c4707944d26824c349839495a1aa4c2c87b9494a93b1db43b98fb8a93711e424287792933249c48e51f189be276c18681af21fd4c4ea1c931323e2510460351f19fe247c2816cde3117637928f2d1e5007a40b2a4bd4651399525673d9056a92711c42285491a47a2fd2a47c03108ae523608e8168a91700fc0179284a72f06549cb5489933e22d44b65487890211cc48e54858e661d2c95e5483973603d45cc545da8ba23c29f7d3ef13a55206024947f80624a12a3ed2531ec23fcaa3dc9db13424972a3cca73255d51de309861513cd51d62c59174a25329d48945473939e3ef42a591789fbb3f744e85471939e183c2c89252a8df11cc22852dd8b2e4b72a36c75911e951ae1299466a8d3275c4a48551256d519e13392a2a8cb0e6443a89d8a8c700d494254619ed63da4958545f939e1674867545d9f2a23a2a2dceff1f7551664539266a8af167436b545585e63eea7b9c4ef097d504604694109fb3266c7ec4f9d90623e7441d8f731f79514e4d094518b3a20c2a27ce0f26824ff4a26ce1d1c3e436c7028e08a8971cd495e544986120acaa23cc6d0dce31ba8edc45d09b23f5a7ffcd6d1b02365a81ed03d1ffe)))) (q (q (ReplayFast.packedGroup 6 0x488463b8c8cad6734ec7f08d3cad6357346fc56a3ad464982b57c2d3059e0ae2b56d04326315aae1c1937aac83044c1f54ee5a57e3b94949505582624b7a883d311220e50e4a1091e525fe36b2910d3112441402e988931d18ce402c63d932119224c9c82a910929c64cb469995dd1a924cec6ae964127f94d7e988935ead534c4482a531fa6224c7ab53d31120154bd698892f4a3d74c448f552f7a6224bda829d31120a55a9626683b707e55a8e547925eab3716e4acd56a18b7221a4430569f85e20af2b4ec8b52d37250448e5699a476115422852319c0a58747069231268237e49fe8df322ce3872b4bc0bb008e4a12b4ad07b202d5a4e26184c92c915a462648fd6a807276c4be87db24cd4ca668c8d352afa4c8c6ae93291ae24cb46c295dd1b364cecb02940327f955f669a957cad1f276c3f69260ad1b046c21483f0a86331ec90f922d28613cb67978f2d07e15a2e26f81d2ad1334ec3ea8d3cad0f44d463b568589963f5ab41c8e9154e23aa9b5ce191c36459c6f9936aa8ab385470b890b2cc13f8e69d8d3d1fc65152b40c9792a3559fe8d189ceaaaf555c4ec567da0ea58ac2ca9090acf740cc22a8efaacf307f40ec567783b207541148fdb25653bee77d83f2a86b16647f95557aaae3e62b16c9d9108258b2ab6d56d274a18fca1a88f29dcf3b9c93a5675840207ec4f2567393a607f40959532ace3275c9358a03200159be4eb847f009a49a2a44c699291159b623f89d6acd7276c3fb9260acd3138c2669264accf18743119114accb274c4cb86df258d4c4664d822919314ce699c93112cc63042988d3111851598e60d8c1d181228d460356619c2a54e470b5619ac3225044eb565f91fa27649d285871f3153b608e94ec9e07074c78181d4acbb09641f4565b8b6e273ab2cc1ab0792536ab2bc67513a95956042822503a6594e51b81d0aca31d4c2a78fb8ac9f1674a3e564d84c64a8a893d12713b5592e4eb804d074249a2b24c19b032e2792b23c8ad21a225b2968c581249d57464188a9f1065571e972888306f157167dd916f01065714ae395d125a15916544891cac870e0c12d8f58ac8335c470e8d851c1a58fe6cd96052ab958f65fa9303184a309ca208c07260158ee1d094252215589e1419626ac731ce47ef92bcac6f1c442db9252ac6b1fcc84956338fee41728aec1d92b0a3bf482c520fa41e45744e756318c8e250c474562fa00e4022b16c741225158ae83a8fbd0ea220ea81acf43206958a61c489e4ac4f0e0c1bc5625a98e56d2b11c9cd0b0e183c8c9545f939e223ca2f56219f96468ab0fcc6d043631ba7d5c9d9251e283494953199a8a48bca8254e192f2538298ed31d263231b46378c6518b228fc62b4f75a55e3dd49594fb19f623eaa806c4e312f255daa70c9db24b62a4c92f52e7a5ce53827f2cfe529c14cde7f29336a44348848064ff19fe230a299cd31118555386a709338ac3b53846ff5039a20e364c6d65041a082508481c8d22ac37410468f54e3a0823472883d10729c540a66d89028ac33250c24289d0a75f4ebc4eb54679d4e519aadbc74b2b6d56d67a395b4ab133d14ac450fd9e9223048c3825f25793e3e7c7875521fa2a14479546b85260c2ca3555ef9e8e57ba9bec9d909be4df2a9ec73d2a79534e7a694d2a94f0894a535481815a5202a64c76d299153160ac94c4a85b1ddca1653f98eee4fe28bec8a922f94dbe3f9936eac2f1a742c19372a76f05349db537585224dd2802ce9f20095856271898ea8ff011ca3f556f879655baa81c7ef2a053f863e791b90faa3f82a9cc43b2a71530ea6189d09fb322347ec51db872a476a9cfc7e1273d4c0e9879302a473273c0479238abc71a5caf156138f1a1e2c7dc5611933a497ab07c45d08b6279292ec97d24b958364d0925cac171a7c92d5609a5463edab03c04b24d151664ed87db133a5162b02cdaf2051580e8c389d6ac0322ec45a9254abff1f742cc9090abfb012c94255fb88ca3f5aa33d38728cd57deafb89daabf34e347db55f78fb625f434c947aabcf1f6caf355f58fb6276aaf9c8b513b557c647d875111d957be7a187d90eae56d2af6d4ad05793f764e889d71fba51a2af5c8b5128240627eec7531fb957a64c5926cabcf400c4be954f8d32553aaf2c3c3078a3edaaf1c5832ae557861d0837a9fdb02dc7f689ccabbf273c91c8a01225557769739336abb7344468c547f815a053ca3f55d9ab6656e44f255d7a07e40dc89b9441180d56feadf922b13b1483e907855313a1575643389d8aba7273c91c8a032221574676c8edd03ad573e6cb95cda9c636ac88353d39d663aac4e9916f011e4f4aae5c0f90c2e273aae4d3d313a5571e7728eeb03ad57167708ee703ad570e4e6908114da464aae0c6a50d463ee2adfcd8d067e363aa0dceb31d622e6c5cc941b01f22734a5989ceab433b84ad055bd8e22273aaddc98724d956e669d83071a7956de9d68737257956d68d2873d257956ce69e83031a7556c669d8a531a794da69b4902cab5f37eca4f55adab4e2752ad5c9e508da066c84555a98f2a3442ad3c78b206145463bd9150ab4b459c7048df31bf1568e4ea92ad24963ff438889d1139e013492c55a19dce0752acfcf1b235a3eeaacec9d50e161be4956559b911656664338860ab2f1dc4231891cab2b275c3ac9084ab27) (q (ReplayFast.packedGroup 6 0x133c92d5781857a3d6478e916eadff088c0cb816eaf075dac08e8441087a5e0cb7f978113ae4fe482a56ffadfe161c7ed976b2f061a9c4e99717023a110421e84452c32524c4eb90552e2e133cba6977912ba257c0ea8f0314c63ccc0ff976708de4604b148f58a927110421e8445088e110cb0c8ffb292611d44e888b5133a4154267974d2ef207540e98f032ada3ccc11396291f8e462ab7fd76b2f065bfcbc089d72ed60474220843d27f24152b7fd76b023a110421e9055088a10f4b7f93d52ed60474220844708865864ba6977912f23c7490b97492eca51947ac82b5006a5dfca8d576592f210f422292b3007a0ad41c191750e7a5df4a8d5217888a10f4b7f84412ef23c74ba68a63115a133c22384432c32275c7fd949308ea485cbb282cb058a0bac17789d129025b143a889d322ca3f9c7c8916f03b24a6411182272426139cb7e5783888210f48d396812e994fe6ba693f92ef95e06220843d088a110c7fd867513a1415645a899d24be467c27183eaaeff133cb8b86a713a645bc0ec8223044e5dfc83b90552f024a62bbfc4bf06f213b4273977eaf033f9c863577f9e422792bbec6b120615d6ebbd975b05795dee438853f25654f9643893e4adff0af4a3293d52dfe0ae2ba4c7832e915de608e84cf07e95dde2c586fb2eaa3d9c95957558df64914baa92d8a3e317a42f792b6aedf273c38891a32b6b44cc929576b93b65dac18d8441087a110cada89d32ede47c44eb577593ae223c2a59408aee744f432288e8a3e3276cb0c811d099e5d3487883f507f2298cbb455b5aed6276c18d84410886133cbb150e193ae223c2a792b6aed75dac87095b523e1438687089d6aed75dac4e957719f8641dabb7c9d32ecb110421e811d099e5d341fa8a632ec95db6a3090751f7a3e5c954576b93b6110421e9619023a133cba683f514c65d944eb976908e619d44e85769934e2294bb3c75911e55d96220843d088a111c22196191ff6524c4e88647114a5b12bb1c9db259628ec92a575193525742870c9db088210f4221961921c2449c08e84cf2e9a26a41fa88a50eb25d42bb0c5b723461782bafc9cf07420dba8f8c44708861104222843d2926276cba688a523e15d761b88a1906f15d6ea3296feacff209c96854818c7e23f4b6255edac5257b28b2d717249547c62228441087a110c7fd89d113b6111cb0c9127023a47c426781af2e9a26a41fa925511fe5b14aa38fe70c8618fc3a8929929be41dc7df8fb922ca08a437f803502d145962c08f9110e21d0c8b2853b22ae1784a40967e9f234f549ad8035139e0ad48d196d8ab6b10f422089db2b6a275c7c895ef2e994fde36d93f6aeb3023c92c57578b161bec2db91a320e64914baac03d29db519415a575382264a627c8c8b71f22111c2218441088a10f4a498ffb13a25d4c2228441087a110c22394932c3253b2ba9c9d32c63269cb18535b806a02ec9ad54ed93b6449c08e84cf29da26a41fa975191fe23caba7c0352d2d56d63c08f4313b6110421e87532b6a5d3608e84cf07d551a64479468ae97491c1b7574990ce1704a554f87939e16dc44793eb28e53e0e7c18f8711dd4f561c593d4a5eb5c6cb9596db25ea4d84b9792f6a92b5cb49869494ae8f5c6cb6d8c4325da4bcc9779745a26a315aba1c1172b263bf40ec574198f2310c825573fa5e64882b9ec8b524915cee52582b2ae7311840b457379e3e3c047dd57359dd23b1cac35733824a043494c573188c20acab45c11d2d155cbe69295b11a4d5cb673189a91cc95cae6a8972b1aa21f7c6a9572b93b20c446a95315ae3630f498a521f98ce487aaa4d54913ad5ca64ed88b524c95c9e8408a6f20e5503e7f685b7281e442ab92c6e1041e274ab91c21f04363eeab90c9d7015e48648e192e5253d5c7e33d815313a15c760899388ae3730c4b8b8c32a9af274c62c8c6529ad5c664ed84cd061a4952b8bc9d50d5206c44e950ff93b6141418690feae2b00e415b56cb93b65b2c966571387e6289c1f7571181fe4962b58cd972d615c3e1c596e8ae1b0b2c15e570b80720bbcab25177807245dab84c25b2bca3ae415a5707aaba3832b82c77f0f0a3ee29dfc157277d5bde8c896f6ae074bac9af570184b613341f956ff807a4acab7ec285295a2794233926aadf7096c15e56f9a6c64da2b7bd16f1f76020c0ed56f598da082c6375581988644d46259580ade7133c0ec56f1877a133ca1456ef86ee29441ba56eda6fe04640b656eb874202bc1b956e9874202bc1bb56e7906a2a8c41956e59f7255d495e5603ac064a6ab71d6db01aa033c5c28b99207d56463fb87ed0fb656441bb56e1822a4b8ab6fd27d13c95b76b6d89cf170652cc81f5483a2de46ca823d6db208e520ab6dcb571fda2d62b43cc4d18c25a1ab6cd46521015b5e2a8888f0f855b567ed9080ada7538c69951bb93b221c42c591baada313341de90ff14764b2aa91c7eb2a4550a622b9428ad9f0e1c0578374ad9b1ddc3be8fb8ad97297c8d556c98d361a747dc56c7a0b20854a565047a08e40f4a598b84ad8b23bc54d88f0ad8705640ad9076ad83055c0aa9076ad7f03f41809290ad7b3b0476382b8ad77095c8ff8a2707e5570e8c990812b8600f41148168ac530dfcb1456b993aa1bec92556b79a7646e469e51d79a92475c69d8d3d2d1234643e794d12d6b) (ReplayFast.packedGroup 6 0x34646cb8d2f1b0260d66a2956d1ad960cea50956cb06300d496a5567ae463f34ab35741989a5d02c17d55f27f960b633a89d4b03f5574728981eae83315cac18c612e8160ae6c095ceb053323491052819f7641649405827a26e3134630582580ea4a32c11c03905de0ae2c10cb6d139a273c5c194b3209d607e706981d9c3a606e9839494b033040c4f25105917622d48824ec583323b1496a5817914a5262af6c2832bd95a161139684b02b0d4415a5813a88a55b2c08c2bd13fe0aeaa17d5e5285d603e267811d08c257941f5580da5e24d7ac05c8bb114a6026230974cb00f4cecaae9401a8024ff2c02c4632e995c861e295e529725d3abc7c43908763eeabd2c8a512825262bfed7f313aa11cc33a89d0a8ff4da46fd57f3afe611e44eb947f2ffe5ff44ea88832fee172c818547faed6273422293d4a6eb011c0569374aff72294bfd57ff916e5322beec7592d2a41ecbee5055836e5c72bfed7f308f2275c3ac97fd20aa5dac4e68441087a111422196192ffe273cba6947f114a5e94bb589cd2ffe273c2209055088a5fcca3f80af08865e3c1c58370af4b274c4d394b52f165e947f390872e4241dc0d993b4b0074d1c2a258018c82242c47557ffafe611e44eb87592ffa1dc44ea90552ed62734220844508865864a10888f21c2274c858920f123219f4a648fb927325e3c2cc90e7106226a487857fd888a5dac9ea89cca11b4234a02548992fa5222bfdc9792a815fe6bf79362aa5b133ca9657f790ca1de443057f5931626144f357f393a219d44ea54359f72585e2cc9616a317462c91793609fbb273c4e889d71fba15444479434afe322d44ce9542afdf47b49b057ed8e7254da887cf4b20ea164c88757eba16a23cabf4c38b056941564ed8441087a047482a5555aaaa273ab05c9db12fa582abf3c43711e55f968c390e0afc7276c18696d0ae4b31b4b928c6eaf9f1d44be753299af248ac99457e1a00646d296ed1872f415be66b196f8a19b433496e57dfa5fa48ac9b457dd9f0a23cabedc08f1f755f6608a9298afaf14e430892d8afab1d2ca2557d3840207ecb149780afa34284ae857cf921223aabe6c75122595f2e4ea96c92d7152d642294b4af771a94bdd57c98a8e3ef2bd4ca852f515eb660397ad13a15f1e7b39080af8b0e741bf8372a88b349c4eb8d11245e5112be1d46510ce0dc2be0c86725655efe01a946302f205b2bded18723dd5eee2cd92d0af730aa496a57ada60a5eb2bafc5b70b825d7abdbc6a30d4a461cae091a52f655ed6a32886706e547be39e88af23dd5ece39e91eea3e747cca4a53e58b164f92994d32d2652577499d4fdd9fba275abd8c5810b324dca7c8d7251f7544ee89d90c1057a3e4415c5433a23248dca1957af83665e32b40c7db2d015eb689b94912bad528669389d71a3634bca5057ab9126498aba4c7d72e915ea67a78f53223951cea389472af4f3d3ca3953299a4a346cabe8d2f2f0654146b89328a2bf457c43057a59e9a3d4488e57a38b024b72bd0c73d0eaa4af2bcfc73d22e9589635786b1230e43443aa96249f2b3e5490b5659822259629b7c73d26dd5e764ce84ef24bd5e6e4e787151f0d5d0e11486ff2e855e667a98f51234649445389470ae4731b4b918c6ea9a7468ca6985492f2f29e49285795811e46cabc9d6132f23221c430578f862e0c6483b8111274d3dae4eb91871ed63d84818875520c144769d288f3223a1d3c3208fbca6533614ab68d9b1ada4ca27eed1871fb95e360889298af17269c80b57898c824472b2fd65f11e54fa64ed830d27d15e1e095927eaf0b0474b6d559b8f06566ab7ed2d9007a53b27eec9d7111e3f72a76d72729da4202b86d70d06f13e4601e9194a2cb1f6c3ab942ca903462c9b0577f9ec24ac2bb2c903120e279abb9d7731f71485e4eb906114e24a7a97fc73d28e950e63e78fbcaed75dac4ea54218eb250828f2c9db0982139496556bd9732506cb5e8fbaa867435487b9432a843223c816c59d134e57429b5ce051c124daa994cd812c0a365caae95cd1c1a37e470e8e09261a386486a91f328665cb698590f6aa0f276c26084e7259d4fe626084c713c95dae21e84412ed60474b6d93f92a0d47ae8c3936eadb7138c4bc83eaa7f31bd49fc976b0d3e25f4a83c9190cfe19f4a8353f9aed61f6c9fc571bae365b6c5b689cd139e2e0ca5991eaae575cacb969328a4635cb491855d7ae365b6caeb55afae5a56ba883d72b2e365b6c8835311ae565b6cb8d9311205a50848f2943925fe369a805d72b2e5a402aa4fd72d293d528eb96972b29454ff6b9693fca3d35cacb8d96db262247a29b0d72b26c14bbeb6d971b25dd4caeb95932aa2135cac88451e3adb6478a97cd72b2db65c6c98892f8a0a35c6cb6d9050a3175b6cb8d91eaa09f5b6cb8d904ea5db5b6cb8d92eca5fb5cacb8d96db26224bf297bd6db2e565c6c97b5305adb64c12978d6db2e364bc2a72d6db2e36539281bd6db2e3640da81fd6db207d40f6b6d903ca0a75cb4b959052a26f5c6c89b52e9ae365b6c9745317ae364c5a989d71b262630fc62a5367ae565c6cb6d931126cd4356b9690d4a1ef5cb487b556dae56356a781d71b1879524eb8d8c3aaf075cac6ae53f9a7f211a433a89d0a7f34fe43779782a7f35dac08e843d088222d49fc83eb12f226744b653f989c6))) (q (ReplayFast.packedGroup 6 0x495c92c83512b966342bcac9d30466608c15c92d505d241640ba916f2f29653ebdd97729e6b349c4eb922f1a222fd4a739339262a3c0c824949318a24c745b6904730da313490f931f26424c9c97d966d19265aa4a718d331a925e0c99589cf139a64f42368483140a2754702922b1c4a5c7c8188fc12f76274c62c8233248244d40d7904b25e64884a22956d1ae64cbc6bc8d851b3658147f28f352c3a57346cb8d811ade625c9af8c8325d53cd670693413036603c230803530464e14c3882b925aa3cd482c986f02ea5e52c0dd167324a3874728981ab26320b4c98594d8cea2752b86c283139a602496a83c5006a5d6c83b82a92e19652e6419828ac4b5894b4059499cf6415aca3cecb03a964fe18c993eb28b478476e9270b28764347db5941806a5792bdcc2a72f71434e1c690d32f6964fe83b95e5315d64f64ea867513a164eebad82b8b2732734167975b2d5d64de63b973eb26b0c34c6b58b7b16e5a1a8eac09123a964ce79384612d0a06bc1418f3b09ce5f4caf682232de564ae6c3992ab26320bc479592fa0ea4e942c38820b0df61bc8b7592d9ca2368cc888d6d3257366cb028fe524625734c94cd97324f35e46c059158506645295cd075274a4ae47de5925a1a25a027eec9d1139e1c547ee57ebafba5faaa69c9cf1e9e534a80ac30d2029610639a92a8a5df4bbc910507d910a21ec38086f921ea41f44839840aa8b55144e659239db64162c90c4cd20b65d8ac8fd3a511e564764e6958d256614dc89e591b8ee24a6ac8cc4cf2bca4952c8bc88327fd5f964eb87592fc960561b59814a8e3273c2ce89a728e2494ca3e93a52d8a23cc32087512345645618683832e19644e6b78d791b0164466bc8d84b21f464426995c4b21b275c82c8fbb04c2429abfbc8872fed642e2c992aaaf2f273c8d1979722f1547e4d393f720ea547aa00d33b28016426b6697ed1f71641eaf29762b20b5794ba65903908a4aa2c80d13725f5611e6c08d9b308d63fe6b98d851b3663fa887cf51221d63feb028d6d1fca36044668d971be6639eae698e6b1fb413c89a92eab1f7276cc0788ff31f35794c3a58f7a5ca4812c7ac30d2c4d63ce4ba925ea29f1de4443914ea8674c1c8139432af27219c2dc9792b1e34c1cc66546993ae1e0ca3452b98ea21d0495c546993ae1d64a3458ef82de27e40b658eda092524ac75d04330e563a66a3956cb1cf37e4b0e949eb117249c33e867f2d9a622ac72c5b70e226212c71c8dd118a2472c70c86d24894c666a29319297e4d7ca0e92eaa7f34fec9fc58df8b96584ac6ecd19311d62dec5b8c76b1b70e2c15f58d993a23024a2092f4b1af0e0c1bb54dd92561c24a6e58d5a0b20afac69d4b928c5634682c9810a7f34fe4c6558cf973603fc5cc58cda232409c86a9237208a43dc82b52f7a5ee4d845cd8b99283634ec69e86211fc1632e1f98a2307d9632638692ac9faf117c263838f04563f5ab8ec14d2e39415614b90552849631e07798c5833249e2c61c5c1310960665cc81013031630633e90312d9a509ac5fd2d11f7162f63a1863311c162ee9a885a6b17351dcb9358b7a45a3162c4ed89d26bd474670a8e17222a10ec21c91d0b16b47648c55055abca41527cac74f1f2a23cac59c0392e613e466368c6f04163e42c58c8fb0e9e23cac57c14d20a95aae01e96aab14f08cc92b515b8c224452859c2832166456cc53984ab15b00d415c54cf9eaa3d3c7a994ceb15710e41f958a9ab9a5874c0ece0d293e4d046fc8df322ce6072c53cc6d18de083c1059058b14b587470658a3807a4aca80fd20f203d628669d87d11a79627eaf29718b13b6114975589bad5a55b2c4cc3ef14be0fa28e4d5e52391625e68889d71a4e48bcbf7589597ea5ab4c4a935f1ea23d4c97591d92bae412ac4acbf52d5a35149af8d3b1a7a4bac7f0904b2836575aa1ccd3b1a7a5a24a1c56ad9a225ab2a7dc54b29f5624e70690292ab95f1ebe392b2b1232744604944125d954164e6858b0c261c0cb7e586d97ea2744604944130d956c6ab695b12a09623e6979872b11b047422f84db07d559b6ba0913518ed5266b0c88ad293219d43b8966cb117469448e573980765ce27cacf9f1f2962267e58fbab00b5264c02891ca3f3274c11691f8b10f3244b5458858d2a1bec9565133a8e6468c899568589fa0e24b425883a70e55dac40c3b723025de2b79c11d2de561fe01d97e8acdb59b44e8587d9d92561ac3dcc25292561c6c3882b4b0f30ba4a7c54e193b622b4a705877876e5d32912d225183961d62309778b0e73514ab6587185820aca809d013274961be17d9674b0db4c0489b586b836606d47db586987266042c33c2292e4d5cae6b1972aaf4b1dc4bd25865af1e385ac31c38308c2618ac23d6051b2e611ac31d5e529725c24bdf582f9a924cb4bc195dd1ae24cec6c2982eb0c3075451081d6b0bf3f9c861585d86fe0e24b1496490446564ac2dd137189961660ba91e0b0af4dfc96a58559266479c3275853a0aa3edac28d37f2185613e07d89e4b09b57940a78461078a5794a5c97bf1d720d3415a584bac52604296ec67d25ba40c2c24c8db11ae45d2c23d5cd2461611689b904ab0873bd493b5841823a133c1f451d38876474ab9ed73d13b55e662c89798b07f409cc1ed23721ed60ee68d8d2eb073412cb815837ab9a) (q (ReplayFast.packedGroup 6 0x4764ba38a5906ee047426788d130ea63ecc2e912922ea127c25395631fb608041109347251942ce4e98c592166412c6bc92f31b0a48846cd94452c0a55b47f28d6d267636046cb95cd2c3a383470e930722324354ca490f72616394437a96809ff36024c998461023a133cc8a84a72692608ca65c3e914b2613421c843b25e346c47dd5349934e5b1447986450eae537a9a3d0a125895f7e4eb9011327a11b424189d52c325f7c91b9932a8ff0a0c1d09914b2671184267811d07d25a14141982308da120c4e981af32665f4cb7995c9044646bcaf6843508663eea91bc461099e04741f49685139a269cbdd97e7823a1184b8f90312dfe1d5cbf395ecafbf48ac69389d7245e34445fa94e726724c54781994d2092524c628931d16da411cc368c4d243e4c7c99093272022310c97d966d19265aa4a718d331a925e0c995993d08da120cbef89d32166316482592f324425114ab68d73265e459c14189cd181251044ea8e052c323894b8f867d0cfe244c91b867f0cfa5c7c4e981af13ae11b42418283140a586442d885d0f16584cc928fc128fe27342c089d7140a540c2cc86ef0de2420485f93b10c2200f49d2901b2d8a15149a39349203a4a948678fcb08c25e52a3fc9cf04664d6cc7d96c51fce430c0cb8461099e5c84b4295ed30ea3cbc96952379b4664446cd96051fca4cec91b91671c0a48ac69389d7245e34445fa94e726724c5478190492926314498e8b6d208e61b4626921f263e4c849938c4325f659b464996a929c634cc6a49783265611b424189d32166316482592f324425114ab68d73265e64446cd8da32c0a3f9499d8c8325d64d7cc4b8d6f28fe274c4eb8a052882310c236848321664124a498b6d208e61b462692fb2cda316482592f324425114ab68da3245648bc6938d1117ea539c99c8f0318a2487c64996a929c634cc6a497831ae664446cd960522ce381498a931d263e4c84993932b265e3f9499d92f1046649044e688fd11f6468c4e981af13ae11b4241828308c25a14bca803d023a4b64b7f82292bda0804b79547f9af236046cb95cd2c3a3834c0d8e1d0eae4c1c4799495133a394291bcb851e6a320c3ab8d7925d64d7cc4b8d6f1b02365cae6961d1c1a38749839119292a43547289949133a43dc479923711fa23ec81391d91c324be4a3f8e08a5e32734a598da318b2459c5b68c091c0a48ac5fa8b8325e2365cae6961d1c1a606c70e8757260e5254728899d2d0225e44798f930dde1bc4a6588fd11ee23e447d97ab254a5e5ca3b864f25b23fe401e8f5f20355f7eb0c89d5327a653460489d7090611b45b6904730da40448249493189a310c97d966d245e349c6888bf529ce4ce47818c51243e324cb5494e31a663524bc19315263a4c7c990932726565f7ac8ac3c50786491c1b7831920ee053cb90574793ae5d1c91094452ada35cc9978461322a358cc9652f1a5e24d7cc4b9912afbf5fec72889cd2f76269c62189d705062db49178d27288234449158bf51c4a5c7cad390311b463f143ab8f8b1f2623cc32088fb11fe4764bef89a7139a5eec818875711e623fc47d86411f8a5c7c4eb82830e22468cbd5925126b65674b8b86ef25b200f423082b925aa0474267987505d20f14b90937f248e41dc8d8559d8b3a1c4447b89a7255a567438098532402578a928c9a70e225eac4e688fb234616744eb828328e24944440846111a2614c96c96fd1ebe29d4c9757df939e2e141d0935b2e8e4bb4641922108c25114b42956d2e1a35ccc8892eb265e366c9af88d130ea5814c4b83c52e423f946b7924720ee64d48698d6322ea4d947ed8d972312573462b961d2fbe56baaf1c8811079614e38086f921e95c366368c6f23ba085caf65865b0ca3852ca8c9031c2d5cae6bc972aa023275c8088da313aa5fc472889cd0b160a0c693922f1a222fd4a739339262a3c0cca690492926314498e8b6d208e61b4626921f263e4c84993993d140a3024a20922b2c323894b8f867d32a23fb42db94df28c6320c4e78fc51f1632441d096a9326a538c6b18d3322123524bc18d71265e434c8ba92a9131a21046f995dd2e1a274c119925701225c84c295951939a275437d867f0cfa5c7c4eb9011327a5864799891313aa19fc33e971f13ae40444e686fb0b160a0cca6993d08da120c502961932a2273437d898d2996269cac68fb90eae3e2c47988f711f21a5437d858b255a567438995e313cd65464e981af32a23e2c08e975b131a04744e981af139a1bec14184612eaa5a14b7f86110c1e57b49d2820109ce5b144708fe70d6a4e8c938575b939e08cc92084612d0a5bfcbca95ed2eb6139c9e99058b2a3274c0d7898d0cfe19f4b8f86fb0b165fc44eb82830f1e40c4b6487911f82585c96893a32692273c850935b31f65b147f392a532a246cab86cb85134e48b47c9864123b24ba463b8c8d24425114ab68d6d1b0e366cb02955d293e37e4ae68d971af23602af4c8732bd13cce1418461304627342c5846d0906602408e84cf2d0a0fa4b7f95ed1e5e3ccc21a8433086e3eecb628fe7224a274c0d795c924e202340bb984d2e1944964d3958d224a23cabacc9cf2b965d62ca8c63520d5578e900886d104140464e689d50df6162cc9e8a05329a217c42d878b21020a0cb8f90312c2e4044af189cf2142274c1d082332482) (ReplayFast.packedGroup 6 0x48acb0c828f0f0e1e04b12994f13a6316489a904b25e6532c910935f1a325ab48f6957d2ada5e0c6b9932b265e64cc79c92dd20622734ba48da3051e1e1cb1287590f02653c4e999331906296427e8b6d1812389497b89132b754b764ea90112c3264f44e6828f0f0e58943ac8781329e274c0d792dd0eb23f0496897b1139e08ccbbb974f31f557be48e95ef08c6247c4928ff928fa3f04bdd8f6d2e3e1bc437789d318b2320c89a904b299632349af92211a365ab48f6957d2ada5e0c6b9932b265e57fca5c812d078a5ebaaffc9cd0b025eec79f8b6d0eb24bdcb7e95ff0c2644ec479547d923a1d647fc97bb25a25ec44e989cf035e08cc4669776ab773db43ac87870f02653cba4971f0de21bbcadd89d3035e0a3c3ac95ff2d8a23cc7f389a913462654a3e82332a66478410080d901aa036c861837706fe5922a3ec88f27d6494c867947d28ee1eb47e98f8125714bde4e9913518b2459ca208e0524562e1497b8d6f1b0e366cb028fe52676606c706961d32525732affc88f11fa23ec8d1860d0a9641d4aff55bb90e656eac99d22b1c4a64ac6b68d6f1ac64d84186838321ca5a24ae397dd20ea465a89dc88f1346265490089e728ee21b489d92a0aeef5b1447989a9237d653e4d3994e9ecf2754808993d2c323d9cbbb99330d3a3fe2c99c9cd3266274c0d787590df6162c48e89d3131a3fe49d18fc127e252e4850812d30b15ddeb0c89d520221d644e692371ece2474af784632eee1bec2c5993d1eb264ec794869d1ff13ca6c9986fb2c3224742318ff927464fc4b8f90a11e5164ae728992ab0b346cc8f0906b20f6232c4795777931a273437d858b071a29341c1954522f645d4bbb907511b223247c188f30d72208cb648f57256d3d9e808878713aa1e04b64828f2c322734c9986fb0eb264f49d1903127e25c7c8508f67302211847ac8f289e77053c0a68fb69e533ca44e99685035e597c0e281c930de564c79d9858a9cb53949af565fa4ea46cc7f396949ecf26344e6858b071a0e0caa2924522f63d9c413965eb267563496e523793aa40443ac993d2c32120c23682d3059e60441c492373266275480882d3059e60441c1838d0eb25864b5790110f0227544e682d3059e604491b993d08da120ca3f89d306fe0e24b3a81af2062160423096f3045264e2b57c91d08c65abc01e891d139a3fe42c09157119a45ec377967f11e564cec998461023a133c4d396af30460fa44798035087610e421b980f1f7657b40da82232b09532e64192eaa8ff5eec96e5237939a0b4c2c586fb08c264e2808d0110076275c1c5846130e15c3e141838b2e1e2964b754ff9abde40c2808d93d13ae28145fa94e726723c0cca690492926314460489d52c3227345b6904730da31341419011123a118cc118ff9246e3fb42e085b7139e51fcbf88e511a4e275c9178d1129ce4ce498a931d243e4c7c99093271fda170414185b7139e0e84c9a8d63221216ec48e94411c4a5c7c818935b19061d5cbea8c912d52538c6998d492f06532c9158fed0b82275c14185b7139e0e84c9a8d631ae24cbc5c28da3134e48b49a488e90c8247649748c77191a4884a22956d1af263faa65c9d30466495c048980ea8ff64ccc04811d099e4d24a3f84a7299548de7fc993d13ae11b424189d52c3248dc4ea9619202219fcb8f867d1ff2275c141891d08c665344e6993d140a162c37d975532760b2cbef8283139a1bec33f971f2c32269cac690310eae5f5447486412e1a219c79957df93a65f7c7a397d51e660a0c4e686fb0b1664ec433979325665c344e7803d1f9608ccc0a5237a46e64cac91cd331a916056c0a9922ae1b273437d858b32760ba49599777007a3ef47e496ed20b13fe680889cd13aa57bc7fc867d29bd3fe669389d7245e34445fa94e726724c54781994d2092524c628931d16da411cc368c4d243e4c7c9909327327a120c2368ff92c322754808891d08c65a14b868c4325f631dc64996a929c634cc6a497832656247caf78283139a28149158e252e3e19fc81885812f76274c62c81af20964bcc91094452ada35cc9978f35139a16044eb96852e1a459c1418e0524565ec43778c8325d64d7cc4b8d6f1b0e35e46cd8d811b2e40a47f2933b30363834b0e95cd2d56219c6d156aba5665aacc244f35939e08cc79a92411b465e54433803d10c24acc377907d32624b42ba7c14f2e9d3fe6b0c89d520222474af7846313ae0a0cca689cd327a28142c586fb2eaa3fe44ea9011139a57bcac690309ff3274cc9d82cb2fbf1becb8f867f20625b24b0b93a324825d6482c593bb2762732808c9d705062734c9e89d52c324044bef8fed0b8216dc4e783a11ff248ac69389d7245e34445fa94e726724c54781994d2092524c628931d16da411cc368c4d243e4c7c99093272022310c97d966d19265aa4a718d331a925e0c99589d52fbe3fb44e685c1050616dc4e783a1326a358c6b8932f1b4664f423684831c0a38948b390b313aa5fec4d3922b1a4e275c9178d1117ea539c99c93151e066534824949318a24c745b6904730da313490f931f26424c9c8088c4325f659b464996a929c634cc6a4978326565f7c7f689cd0b820a0c2db89cf074264d48698b850b7664f42368483140a3024a2096191c4a5c7c81886f50de6518c3ab8f8b1f2623cc32088fb11fe))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec8088fed0eb264f4b0c8f8f1ece27544e685bb20221e048184f8f923a3fe4231971f0de640c4c0493a12faa54dc08e84cf078a5c841f481b5063260947c7823301225e3cb62934911e63f9cb564f8f9f8a274c4d3978b269219047c793ef2a71412603e9188b29b1914bc55237836e06e4a5c594fa5ca4ffa7b3cf67298264f28f8c59b27e1512601c9448b0ab4a947d398549ecf3d9c23084cf023a0fa4c0483c5078647c4b8b994f1be648dc6928d1117ea539c99c93151e066534824949318a24c745b6904730da313490f931f2642275480889cd2e92368c3ac993d1c0a48acb0c971f0de24e846418c912d52538c699932325d60a34a5c90771f8240c4bea953720a6275480883c5051a41dca5c8c8307865c5cc9e869513a64bdc6928d11329a4124a498b6d208e61b44e98c592d0e32349108d191a5e2fd4a739339262a3c0c628931d189a487c98f932119225aa4a718d332646404463091d72f064cac4ea97f11ca227341e2828d20ee1184c9e971f27423c9cb4297491b463024a208e052456586444795950a96474496e8fcb2fba242cb6596c51e723f9cca4956d1a8a4c6469d982130de54ca829cc4325f659b464692211a3255f4697978326563e3c4e98c5920a644d44e78b850466491c04898952362597cab6986522de652421c954d1ca14bae6888bf529ce4ce498a8f03329a4124a498c51263a2db4823986d189a487c98f932123e227546418c912d52538c91b8d251a664c8c7b38461327a5c7c9d086ef30120f1408e8df320222734ba48da31812510470292eb1a222fd4a7393391e066534824949318a22db4823986d189a487c8f889d52c32653c6418c912d52538c7b38461327a5c7c9d086ef0cfe19f4267811d07d26024b8b8df3246e4c5498e931f264240444e697f10b165b2434e86952eaa3944c9d97d513a631647b58f1d22de5a1c8e88c8d24425bf44e983c508c22734ba48da30eb23444702922b2c32389490b97570c1e5f747f095c9011a618cc26972aadfb273c11997210122597a975cc4325d64bec7e097bb0b021ac4b3698632e4261344e98c592dfa39446468d63139e2e0c89a9221221252cc308905123a24ca27c7d78b0c823e3c7c384390876491c97859499c4a35cc99795dd26764d0c86a994921ee4c2c9838e1d1c1a5574b028d9b1af236128f8d1f113aa40444e68f6730120f14af794b9036a3f04146907708c2133c08e83e90786653c6f99237329a2db4823986d0eb264f4b0c971f20624e84a9b8c831e7a04747c7843908763eecac291b1278602e4ade4f3d93a6414c4e78233248e02448c4965f22de070c21c959311e605d4b56c9a923c1414e4e9913518b227547e0961920625f54230993d2e3e4e840da9011149a65348249493189a310c97d84cf023a3494ba48da30eb22fd4a7393391e0631446888e0524564c54712888f242e56542a591d125ba3d447e597dd121623cc4ce8e512d960d9c8d88fe11f7634ec78f90531ac601f419752dd911e41d47de8593212157be8f88f6730120f141e189d5139a64f4af792eb9a222fd4a739339262a3c0cca690492926314498e8b6d208e61b4626921f263e4c8462192fb2cda324cb5494e3246e349469993231ece1184267811d07d23c9cc04994f13aa40444e697491b4664f491596192e3e40c49d097d52a6e320c64692211a3255f4bc1932b25d65e2c3208f8f087210ec7dd92dd078a0f0c267811d2e9e491cb909077036a46c2975c9d318b244d40d7904b25d64d7cb5691ed2ada35cc9978f3d13a606bc79384cf023a11848088759327a5864bee890b11e62674c998f39328d3cf679e87592c32223c95b854b20ea3ef42c990909e7b273c11997210122597cbe985011e7a645297bc9cf0466491c97b52dd939e1c447c351f193aa5864ca7891d1ece48dc808993d0cfa47c44e6828d0cfe5c7c37d84612c32047426793a1301e0fa49568fc1036a0c647fe90312a6e4b7489298e5087210ec4e796251f754b764e992dd139e02e497b51f193aa653c33e89cd0df6162c7b38461246e4044c9e9755327619fcb8f86fb08c21d64b0c9809023a133c9d083c3078a0fa4af78f1d20623dacbea91f1134e4494c0091d2a3e3274c9d181af22de597c95691f1139e0244b9052f7812246240e6965ea5bb27343ac888f242e47c438687192b2a3ea492285f510da21cc3ff89e7132a20f2b12c0b9304b022cc12594f9ece118491b8d251a222fd4a739339262a3c0cca690492926314498e8b6d208e61b4626921f263e4c844ea9011139a5d246d18759327a48acb0c828f0f0e1e04ca789d318b25a1c64996a929c634cc99196252e2e5b248688c4330120474267913520960fa497994cb1e4e48849af8d192d5a47b4abe956d2f0635cc995932f32663ce424f9946ac4b275480889cd0f020a3c7b3993d30120f0c1e295ef2061651ec2697d3328e5722af7cfc12f623edcba789ce9ecf48dc6928d1117ea539c99c93151e066534824949318a24c745b6904730da313490f931f2642275480889cd2e92368c604993d245658647128f6718864becb368c932d52538c69993232bde34445fa94e726724c54781994d2092524c628931d16da411cc368c4d243e4c7c9908f6718864becb368c932d52538c91b8d251a664c8c4ea9011139a5d246d18759327a) (q (ReplayFast.packedGroup 6 0x274c27781af30de572485092d121a24e22c37d675060261bab63d6c7042652b2ad4c08f22e15ef633e97bd206141c64e9823320e13b067b38ec113a613bc52c84fd13aa3ce4a5081af2b525d24790867513a93c864e88a2b08d647e433e867f2e3e47bc79090cf2cea279445695c92a6649c47ea90a1139e3ff444785b71fb2494c309861529aa521c3c0918721a24b428f7c28f051a0a248f790311f824e1c9dc50cf93a613bc51581af23f211ac790967513ca5724a999271098a42844e78ffd030a55dc44790cf28c60fdc9c395631f82594441c4f2186fe0ddc7909810ab533d9c4ea89d708fe19d44e84ec193aa29647b394a11d8219d44e89361051e1e1c3c095a9076e1184c3a811d27120fecbdf81b503665822760cf6713aa275c23f867513a15eee2dd97baa6c319f48f7903129be5eeaad4c9791342591a9c4c3b730ea133c1fc92d2aadb416485454a1876e6022912d225183548861d092f3a0ee4812995cfbd20ea4aaabdfc14f2f7d410679f9030a1a7219c8695799af32273a866cf471e7e4332b1cc7751e9258e2adbcf431e8e56da98fd31f20815a9eb539040a6434c7c9905045ad4e4c8286ad0d52089413686a904caf075e0c99554cbaf0635ca781d7831ae13fc67f88f02a6734ce478156a999265aa2a49cc2729255db6bb689d8a26744cc4e7589fb13e276ac90d92113b53e567ca89d6b187630c4ea575f9fda5d7ac42d88513a95ec6c4289d4afaf5f5c4e6559b8fc6566ac05c69f13a95e8645497a0af671f64bd9540f8b82503abbdd77b13995b46b6889daad2b13bcb4a57398cea2742b1bd637139d40d679f9034ab133cfcac454679d46519a87ecf4721f94a9e7a38f49254d3c9e1da815108ae51baaf4c7092bd16396c7289d4b15f0f14c574fd789fa3f5ab42c4652d094f969f289d8ae4f5c9c4e6546b877251aaa62d4c513a150b63f3942ca0470484811501da41e4072ba0d20f13961562c5bd8b72e815cde7759736a6bf5e3cc4c58fdb1fa4d7ac84d13d32113c967928f2731313d9e08e8f67044a5c7cb9c51658c8a486ac9ec079231d635601d838b31a9467e186838727e93d9e7b389d5139a467c2dd85bf227a19f4c84519f9ece27548cf97ff327a4594c0589d51ece467cbff993d2c321dc448e86ef139a21c481887ab22ad45964ed86b1206164f6c9e88b53016276ac9ed93d2c3227547b3919f0ee224742319165133a25b48d397b12f0945967b39619233e2754c9e89db0ee2247423197a52e9a5ec61e283c30ee22474bff89cd10e240c496897b122ae4e8c85089cf22ca1e7c9239854b27b64f445a980b13b564f64ea8f67233e5e944e686fb023a08a4b0c993d0ee2247423194cb133a47ec8d383e9035e561497954cb939a275437d8f67233e5e944ed84cf04520474b0c993d035e56143b8891d08c60fa4979d6190ee22474231811d04525ffc3ac867520625c7c4e892d102de3b0c0bb978f2eed64f6bff89cd13a65eec8185765aeca385a8ead1d52c7558f602180ff201d486e4e9859d243545964e68fc125a242848b2531593b606bcc9f9918a0ab133c92a5165939e0e841e183c52bca491c02492571ffa4ab28cfc9d71ece27547029619233e28148b2905517ea539c99c93151e062db4823963d2926314498e89d7327a310c625921f263e1de46d1877d0eee0a3c69389cd10e248ac712867530da5c7c81892fb2f7659b44e98c59192644d482596a925e6532c820922126be586c68d94a11a6655f4ab693232f0635cc995932f271235e46c253899b3658147f293890d621bbc7289157245e56a48f693611ade3b04c0d5055b0162fd4a739339262a3c0c5b690472c7a524c628931d13ae41546218c4b243e4c7cc0b867530da4becb368c932d524104604867f2e3e37cc33e94411a4e2734438922b1c4a2474c8498051f825eec2c083c52bca274c62c9425226a412c9c492f329961ac43778c8324424d7c728977b22ae586c68d94a12d2e1e7c699957d2ada273cb8d8d3d26465e0c6b997f726c24cac9978da31ade57746c38ec131cd45964ed91a722ca64728cfc9d50cea2742c8ec6b1206141564e688710df6162caa292452ef614dc82a88bb116e44f4c8e96c91f824fb4b0b89d32142273c9d198af0742509492c925701fe02ec923919f327e582a82ac6fb0cfa19d4bf699092e3e5b247e097bb27da585c4e990a1139e415492f581b9b2e5734b0e8e0d293e4d046fc981b1be53b066bc8d80a713133c08e89cd2f76274c0d785811f824b44bd890a1139e0e8411992572482496405d993f2bca4e24ad08fb7254609847dd937f1d8203fcc3393c6b27b273443886fb0b164914bbd877d0eee5b2437d828f0cea5c7c8188fc12f764fb4b0b89d32142273c92fd3a307425a5c92092592eb264fcaf280ff315e3eec7db960b84c24a8a7b3cf67116a602c4ed5855a5364ffc90792e524ad639e6cd8d972c0a639a8cfc6752e3e40c492097b131e75d647dd4f6793aa58647b389db133a63cc8cf91b5296e1ac4357846130aa3d9c4ed899d13aa467c230960b023a497c27183e91e4e64f4a5b89d3236a1ac4b8b961909060a0cbe997e7044e0762c2ac9d70eb2431c8c388f31f0a247433a98549f1f46bc7dd4f679ece5304c9e5011b27e5d3e146974e9ecf3d9c4ea86f51ece27544e685b7139e) (ReplayFast.packedGroup 6 0x1f5cbc8547f9dea3bbcc4c4efb9df60faab57ceff1dea064a794d1391e1e49a2c2cc26508415bf67fe96fcb25341dcba55063a0c64782c49cd8131264c1a7c0d10926593f4e4e989cf046606bc9e9808f09ce496407b89e4a277106c7024f3185d20bbc79855ff847248d27b6c26505d20b9aa3ed16f05ea59d2a93c15126fe064a8eecc6d18de4774b91821705ea549ab63d3db06e13cc679896c6a453013491458fb8e164802921c2332485533e45494cea28f451c60455bbb0d641528e9c9a7296944963ad87592c955f3683a97cd1f7964567f396c4a9c3273cbac94e0b28f07740f081d8b26726748da56e183565b8279ecfb723425b82b06c9db0d4e5832948c39b252141be119906eabdf011489c530bb12e35ba87bd24706ed49764ed869f24b94bc604891d6a6534f6c1bb556b93b61f6cab5505180964682b95d0db1c31613610294aca86b41a4a1a51d782b6475ac31cef51dfe54c2b7ecfe70d0a4022798c21d04323eea797cf2f1e6249fa7b5c9d304664c629dbc1b3276d5536a20987aa5874b0c9638a9113a546c6b098860b12b3c5c8b7501391ee23e48094ff3a41e01347f9531993a613bc09991e0b29311647fd4ff78e223fdabeed0892a6d5f660ac81b3025e5f6296ec75b10616546ca88e14ae970e84ba551d782b23edab43c8ad2aa1532645e94c8ab7b31dcb5452b5a07a411c5c298e516dd4b164798a8511dd6476230991ca2cb274c4d39164b11b600c80f503b9e9a18d481d547b924e1dc448e591db23a27543ec87dd206163de92386c131ee5742afbc9cd0a76184495751f9939a16fc8fc54e181fe3eeac3bc5b72f614ea69d489d2b23b6474bf997fd30ed64764ed87db13aa276c4e986a7323a5fcca70847d2bee2684a3d94b709c622ec460811d3196623421484272062054cbdd859b139a0894a1f94ef00fe074410a821f27f64b1495a95bca5ef05dc80750538a764aba975c9db0d4e267cb9451bb953e46eab56cd492f055efebdf89cea6932db44e689cf17066084a5997e7ae0648b49c057f3afe63d9ac33d381209e619a9e3d21d1a21619e9169702a44b1eac48e5757aeae27329fcc3b727f150aea1594bb2449497e1c5975ca0af537cbd858ad850e62b2c8ed91d13a9623e4eb8d27245e623a995c5872655612e82f984aa91b0894a4656b9a9be5ae286ad0d520ad647633a89d0b1cf20dc54b8834ae371724bfb58058eb64f72c0dc58b13995826271897d2ec55efe4479470aaf306bcabc5819b0322e6aab1c9d70eb2223ca5e58db8076636aa69cf4d29a54ee66cb9028a88f511c8ec5487815e57828e0d61b1a6553de6cc9028a31f06e48c7510194f6440283dc99d20f6438a9b0d2472bc1640e2c39902acb30554b2c57fdaffa4d82a67c73d2a6d4f5614593d4a0771a549fb86b8aecf2674bb3504da09a40ea910d24726b64882bd4d7a9299d513e4ea869f0df6513aa7fcffd1f0d4a2e01a917e9e47273c4439470b0d3560cc1451f9939a21c429b9544a55716242ca92aaa3df4fa453090e2a7a3105c20592cca5130a0caf05079a73241e2bdbc8af2f654a1e81e9300b0e33524781536f9af24d8a806c30d30970e0cbae50e3861a438ac6ed8dd1ad94d869b0984b2f4a275ac25cf6708fe275433a89d0a6c34d8401d89d50716612c80689d72f7a4dbc4bc8f3f133a591ac25c9d530964d847b38ec130e24a1c9b089d530e2275cbde8f3f30963d9c76097b70b364a22943c9d309de275cbde8f45035e4a1c7f680af016a4f447ee90f1276e41da943c9d3035e5a14277803b13ae5ef47e0838b250e5c7c33a89d108d611f451591ef23f26044c348f2324e227940c28f3928c64e1a944cfc12e3e19d44e8846b08fa28ac94480b527a25ebc9ed907729724a8c20a90f0a5135a141128fc1071600ec944928b29fe3f6c9b989cf29ee5d3c27284c520ee4e1c0d992ceb0e34d841c5803b08c261c2c25c9d526c200ec7b3984b2382275c1c5900cb09727547b3984b26c20e2c01d846130e1612e4eb97bd2f7655dc4e9500d88c261c29b0cf671d8227349b0900d13a94d864e68f6726c227548e089d51ece275c23f867513a14036a4c961910e21d0cc4597bb0b02274c0d783b727d240348ba51c1a6de25e4456955113a613bcb4281af0cfa19fc33a903129be43444e891c108d611f451591f923de4284ae4820130de612a9b7c78126dd4d864ea89cd1ece4d847b3847f305a27429b0c9d726c255dc4e958939b2e624c70e5361af764d8433e91869fb361ccc74968923da5344b814fd5a0523f92a2fc9cf0aa21c74a2f4ec188863b02a99cdfb1c12387c983911921aa415cc1e902721b6386284ecfdb2139433e4d387592d0559b66218c4b25f659b2a16c75328593c866c38d9ab19b3864c665577876e133cabb563f9c1a361cb1f538198864bb4b81974529c93b067b394a11ece275476093810cea53044e8538993a65d3c7db9071837241c29e6c9a527994e063a194992c322734438988b2f7616044e983b7201a45d426995769d833b044e689d50cea53044e854ff939a0e2c7e08225007653fc94592871fb64dcc4e794f72e9e4e1cbd78f3929723edc0df964d270161a6c3798692ce93ce627284c525a53b0676089d51fda3d9c79c94a10cfe19d44e8847f08d6275cbde84fd06ce0d347a397bb3022))) (q (ReplayFast.packedGroup 6 0x4ce4a738bf514663072cfec9d9108e0d02cfdc4631265406e01e901ab2d31beccb45671ace2275abaad7551399538630b94e0acbf419cb2f57938fae5e4ac5bc67513a953b6a7689cc9ee706bc7b959a39d4e668a81bd037316d3e4e8eb8f92ae871becba1572ba06e5caacfcd03113a956eeadd89daa0af415c4ea5919b232276a81dcf5520755f767a397dcad735ae44ea57f78fae5fda820cf4320815f9679f97e49e673ccc4e85965b2ca27429d5c8a927555e5637f9794b2f322a4cbc595b9282656a7fbcff7139d5f661e697d8b2930a14ca451f18fba47c2871d0e313b547be8f789dab207640c4ec5533aa664daacfbc67513a967d633a89d49e733ce44ed57ed8fb25fb2bf8c7db2fe167ceb0c8486a59b0f340db94daa207276c88192cca4b7276c9328aa524b54b264b589daa31f0c548c7598d851e6632880c9d322024b2277bcffd1ded5b861e096e0a81b0a5ca0654c98fce5322c9ec1ad327953764bb94dcaaef55dc4ed57bb8fba5eeab0bc7dd2c2d58e67a19638a5c3525c9704ff59fea3632cf8c383271d5846b0889dab3df1414145900ca27f3d0c7a489db133a44facf6ceb51d6253f2cf5c9d32342520a776c7a11a213af67fe871123c14f2649d93c8a8b70fc4a2d816e9e173c2c75e8eec9da73b347699860b3d30474cf459e38072678ac98c57b326156a6b39970d13a656a48d459e988c2480acf3d0d12a3167968148d971b3248ac6b29362b36766cc4ec5451934e5142cf1c2ef276567867e5924cb3bf260c4c389e6b32361ac8d09990b3bb4164cedc9d7214e281493559d9933a20eacebc9db30d64fa2ceac4df04a6460a8f9ce191c9e47cace9c50527cf0ef49f359d1a4764f9ace7c07d035a074ace6d1a332fd672e1c2837d2c9149ce7718ed924e567267758edf24e5671e1c2837d27f5671612c98ca9eeb1e7c843879b1ee9670e0fe819524fd5976bc7965d1f75670621c83e8a5af07f496b568b823a137cb29968ab34f07fccd34ff59b1e56fc7fa59bf8a060e7c1bc59bd93ae1d34858929d0f9e0af2cb4c6ff2e8665a2cddc69f12f64992a2dcec328b566e6a569138b36f093c92359b593b20954a7c8f1b1f5566ce12792beb363275c14a84792c9566be4e783a1009a3b6acd6cee9252966ae4ec838700f64afacd4c08303a9669e04181d0aa17276426b833b2a155f964eb89412fc9669612983ecb347491cc12571b8fae5c6ac3bd87713a943de1d090f6a91b089408e948d145e059acd0c9d11ffa3f9cc8e999fadfa6676517927ab337269c2ca95d0b3331bec95790810a7616149d259979fda17041bb56e9870e5ba2ccacfe7201165664eb847f009a6564b37587d9dca61f49495483a906274acc9c9db0fda583455494b6a4cf1a7c4bd9266a31f01ec8c75991aa02274acc7c883133a1d643f6941eb31b1d6c3d89268adf71154b7d598ba0b23cc4cc4c08330c14ea64e994150d2a4ea2cc3cd872666577499d934321aa5cb498399859c3a3834aae96053307649c6ce598192821e0cb22597fa5b241cc9578fdb292e4afacbec67713a9446e45c8943223565ee424885113cd62ce17798b2b2f31ceca9b5447b0ce511cb8156d7929a5b5a97cd2f926d24c44cbbd22b1ac965d6124964cb2e73eec12b9098ae5762dcc14536db07a4dac9b6972b204d65c644190d6b2df3664ae6596d84aa0afaa9ac69f2a6959c6b389139008601247dd82611f6d65ae7ed92bea2a7221c849593ba42a64ea764cec922a561be0fe81ff30de0bf41828fbab2a7020cca99860a2ef11647558ead22ed65a69d08fbab2cf3b8cca95527824e549ac97c151325d65960ca81272419628e95f82b51fb6628a8cecee52339658e4bd99618fda546aa57c5c11fda52bc4e658f1844607628c1c11d23054dae7028dfb1c124dac70f98f0a13f427c4ed524393a211e40269242b2bf05f40bd9268b2bb044479881d8b2b7275cb0c900724d26566525926eb1533c0c6c28d9b265a58147f28d6d1b02365cc54555993b2556494b595393b23bacaac9952a863312ca6b8c672861655e4e6858b10ce4202caac9d711061e0c3ac92b6b2a73bac7719296aeb70a3c3bc910aab5f3fb41b7592f88ae4e5aaf1d2e5110e0dd2acec25b065d5e1e8c08fbb22de5e1ac5bd047261e3044c3d8c4d25d262dc89b52519c3a52569839494b2270e1ca43592d8d3a493a9a3c9db099e0edc92a5013939e4e94809854b1fdd44a67e194dea9cb3164a725765aeca3852c2ec88f0b2620f2c53c9cf0122629a97bc17925ed5d1e1d2839d2c913e4e7db93712d2d5fee8509258a16709649bf4f3da4763cf2c98c58f249d525e1c89496a7571d549d5507d823a089c0b34ef7a14217e492b550193b61a9ca804eef9dde3bdca985795845204740b45849ae2e1a7cc3056ab93b61fb48d34f3593ae1dc44a09744a29f21a43f6914ead1f276c4ce968eb02b4b9495b548f844a523a799c199008a450aba8c7592ea15d164eb8759111e4ada977c30d2cd559b614a940eb073310c4e98c59226a60e289bd047261e3044c3d9301226e59b462192ed25de5d14b9f570d9d563ab475791a8afbf4b941d093eaa13f13bc84f58ff939a21c429e92b0a88b046c21483ecacff4544b5056af82365abc1f4552f823a54bac99c9db211264cac9cd4652eb964268349908af23) (q (ReplayFast.packedGroup 6 0xe84d5a50f993ae66c414a83a1009a3c3c87c5ae993a2301c91e994ab5cf50c4c435ae5939a1704be058fb9352128493059798eee65e2bf4c3e507ce5fa27ffd5cd30263ffac2ec84530b9560e11995829e7f3d0c79f90309ee33dc4810510193a6440438998fa9df3045c77c81d8a5d7138c26992eaab8b3aac75995c4af5b5eb48255a45b48a2742d71c6f90e02279ad70c7572dc96786cf08ff4b4ff69fc6c655538eb2554aa9ac8a72a696b7e4ec831527294ede1e693b6a10b17dc2fd9084b5bb0e1cb635325899e0edc9675323a6464c94b978d32b5b75094c895a9f8ee21d64d239a9eb5b35eecc8456d78eb25b5a980d04726016b5e2ce888f0c196aae0999aaaa0771bec2c5898d20756b56b8b92acb5a713f428089e4a17b585c8c390bcb5a33a84754986aa5e75d3c9795acf93ae1dc4a045555809a0e84aaa5acd8b826212a8ec9d102665472c17d4e3264e34cc884982eb59706f40e08168b5931d6c96255998fae5662c44d41b319e62248ec594b982261eaac1d58332956b1e1eb8e14af3b1f6cbce568f914e5a3ad62c71328296b0ea1296e8a9f33acc75a8eaf099a684aab2d56529f200e4c8757c1af82273285ec9d7111e42f4a1a56bbad7645bad60c8ed155623aad5fc9d50e224ab2d24d04334916af63a487372dc93f666328c7aaacf633cab35a49b4923f62d5dcc43226a6032bd3cf4b2f4d6ae609190c2b56f219cd41c58b0bc15e9e7a697a6a26f30244e88bf5226d409e45d9619081623cac1ec8bb1fce104c4764efda66a57da75ec9410f0624728fac779302d3fbe4e78fef23ea428475e5a45824e0654d22547391f623f4a394ef99df23bf40b75a1fb43e276aa52cd272c3634cc99194a522123c0c6c293332bba4cec6cd96052aba383470e930722324134c1e90271c3238246fc95cd1b2e6a0c6c05a718df669c2ca3d78d0222651ad5ac9d704ce59bad55daab13a16ace7b2929eb563562c8185aaf8c8223f445288ecb55b27440979aab88fe4022a2bc71128ad6aa64ed84ef220557ee26e95fab54f04b49da560b8496582aa69d4d30d161a1c9d296c4b46f3ee48a89a36b54b363419a8d8eb547275c44793feabdf275c82c847f2bde52a2d50d05904ca4002d4fc9a7353b5eecbb9590b8b0e642ad4dc4832469634608b98d0b533118c49493a0b2472494380886b12e649b27f1c9d71a4e3f8cc915a9793b61abcb475a9593b61ac4b555a93939e18544409252b523483cb0c868b20116a0e68c9a82b51f413c89a973eb51b47849388edd26fd6a2e0ca987cb5135a4cc3e5a87807a65fad42c25530215eae4d18719127e5eaad1ada3513b558beb0c962eb507623c6b6509583fa4252d40c9d904b6297cb848ed51d9a4afad3fd97b1b1d69f617482ef2b8944dea209136b4f70f0c8d35a7987be0f8c0e95679823659e2d3bc6110a7665faceec9d705066772d3ac11907d169ce45e8755254d69c62c29726ae23273c0209710b4df1154a375a6d8afe4aca9f1c7f527c569ae27184cd24b569a61cb803b26f53bd622a847908a1699e15e946534cd53b6d0294ec9dff3bfc77a9a44b4cf0ae401e9215255d540e2bf9502b4cb1154bb58450b4c70934b05590b8c1e2114c855a618b324b42d2fc9db116a5842a9dc4cf2a756976d0293b2b4b7273c972859d2c6d47f626691fd04b623fc1fa5a598cea65244e854db822a536a85dc4cd2f1e62ac85d81191f7562ae12c98aab4af19ac4ea5a49ae5e61cad0ecd2f30e6687469e52b5a56a61b2b92d7253491695622c819525a94946706933d24a1694ec369838a30709448c15a51822a3aa4c3584cf2b09693e4e7888f1fed606e90a981b327569360ab829128c5692e4d4899d2d9563fe1db93fb07e14f864e693e10e0e162c53e98feb49348b4a6889d31f8e5bd47dd52aba7ee41d49558fbca2ab45544eb5a47916e5fb2d1fc9d713a208e4d1f5a4593a2483450290c2a2a716744d39152b48722dc3c5891cb483273c2ce88870e2217249295a3f93a2120c02683a92272416477f8ef524f568f67dc87532dc968d64569a34b1632504c585a3ba49a3f1c7fa5a3991161dbcb505a37aaea65e2d1ac97b24b5671603b808b2519458e8b199c4ac1b138c266960caddf0e741be96eeb4670f4483b5a319f6e48ecba95a2f89c612649325a2d973653845cc4f33ae3e58645468f32b45735e491598a8a13f276c26683b7213d68a618689d8b44f42842ce9276a95352a47dd542792825d9aa4ed49d284d4ff64ce8830b30b35b46c393332bba4ceccc293fcb44b19fc4ea5a2385065652d10cf431e7e40c2d0ad7173429687e4ce9611151e4982d0ed8731fb21f3c69d5a1b9ada661ad0cd5cd26df4dbc6cc5a17a1423faad0ac4b124c15ede3c097b6b4270edcce2cfbb23026712d08d6672ec9683e4d489a7224e274ad06c1af321d644e18699129e3f3c5c78f83e8a1d7252c8755a0ba41e1544a745a09846601340c95a078afe5c9a875c89721d5681601e9072b3ff0804cff5a0393b61414b685a0185224e3acffc43321453ade96a8eb7228563be08c819531dd3bbe4ed90c5234d4cae0a8946eb353137ccd45445ad1a2914a22524ba4964ab44e88ffd009a054c8045055a0aa276a7a8cf531e963d4499551fb899e47ec4ed5971a14265c2c31d8631dde0fa27f8cff11836) (ReplayFast.packedGroup 6 0x35249668d2f2f063814c39875908c252f4bf2951302d227447fa829d315264146b294b91f860a0c4eb97b71f725eecc5789d2aacb61840ec807d022252e2ae2c46113aa29fcc4f919913a61becca3838313b60c340d7822909a64644ae28941111e1bfcab291b934fa61bc4a087590df606bc11484d3232257144479565237269f494e85510bee2744ba899b532d161be3ac929d0aa217b428084fd13a261bc11999691e2a618493a99b5007a3f6c06a80db21a6464a967d7a533d15cfe28289daa333274c4ea86fb13b608a48cc89d12e7e0ef4267974f259d5cfeca38b6d208e4c3c99c931335d6314498e94d718b2274c4ea86fb2b025aa498f913518861bfc8cc986d20965cfcb0d932313a255b4c4f89410eb238146bc8f0d13b606bc53f822928fa62bc4ed547da8fa38947028d7913a6276c0d78e5124565d2464198391a3655f4bc1932d27d2358c78198a91b0a366cb028fe5099e5bcc08e95850406642ca2a94012aba37ccbd28d1131d551f64ec8d65232251f4186910921ca26a4b4a88f31fce3e14d1d932d13a6276c0d789d909a649548c895c51aca38944e882331ca20474b4583c3339e3f6c7db8c83029e011cc1c90c31a3606649bf957d30ca3f3478191a31b0a366cb028fe5280255746f9939507ba438a9cad7a5114a2504466811d08c2096c48e91fd272a0a3cb8491bca1c75194ae153e9911e276c0d7830d27d2438cba885f72d160f0c19092472eba4754aca51998cea2752a3ec8bb27d155b64ed89d309de06bc9925561b33a4022c4fdaeb328e2db4823930f26723144a6b8c5913a6275437d95812d524c4c98e931f251e3c3453f86ff0452627c4eb922f1a4e276c282850109fa296464198292c3634cc6a497832ac2275c14189db14b213f428083a113a606bc27796732ada51f44e989d705060e8427781af2ce655b452c8497233242a406b804901ba56a48c6906732ea45a47db547da5a651f41e689d313ae0a0c1d084ef035e59ccab6970d009203749c391e133461024a54547da1520bb4174947d24ee103c2049268aac3133c4e989db035e5bcc10081fb08c204747028e251af23944ab089d713a6276c0d782ed05d251f4b79556183a655847579a532d7e275c14183a1035e358c6b283832aca0c7cbfb867506ee274406880d72c9611b4a6656bfacf23fd4c545561840207fc230811d13ae0a0c1d0916f008600e489c938502ce55840d3837f2d7e67cc15f848904b640bccfe5169839645a2c4fd89f13a6276c0d784ef264946664e984ef13ae06bc17682eb05d2466411b95a8b13f274c4ea86fb13b606bc114989f03fa5bcac4fdaeb328e2db4823930f26723144a6b8c5913a6275437d95812d524c4c98e931f251e08a437f8f0d313e358c88489d71fc65b04792935b2e713f8e6bc89d92456358c70289d313b606bc72896f303fe320c7f14f2593b606bc2269054ae73274c4ea89d704521bec37f86f90e02627cb6089d913b629fc14183a12e72276c0d78ea532315ce6b9c83cf248e64a486988870fae3c94430573993b606bc82a56c193b65b0418c935b22fe6962c4fc9d705060e844e989db035e0c341c1837b017602e4c4f517b881645ea947cd2713ae48bc9934fe39c4a60a4b0d9a531fc662a2d30c1af2de604741e299cf248e50947db837700920df433a967513a2066c236814f2285694ec19867534a563aeb5998eab18329fcc6086ef34c13c367868da3251e276443389d313aa1bec38086f914fe1bfc11488870fae5d24bfb886113ae0a3cb9c83a132ba0d2483f89d713a6276c0d784ef2ce642a482c81ff2e2941fe83f87d72fe6275c4e9998d2e2941fe4eb89db035e44e417782e922de5bcacaec9d92e92275c1d09739051e274c4ed81af32ba41fc9e8917ab2bb274c4ed81af1e4a4152cc6c1fd03fe678c12b8fbaa2f710449344f2593b65a144ec974913ae0e84b9c828f13a606bc79289d92e92275cbd597390fae274c4ed81af22f620fc90090f512765b2c45d968513ae0e8414781af135213b424a88f30eb6663485384411ece0a7ccae8f0926c145ee4ec87d710ce274c4ed81af22f63f6cd3c4f25ad965bcc08e846107860f1427684e703f64d84798962922723c9479582af02cd43866c098331ad955b64eb80d9011e55b2786d28f13a6275437d89db1b460d7c1a7836909fa14044ec81af14fe08a4ba489d72fee5ce478696f2a4a355749285739809a5ce2b8ac9d313b606bcb794f0d93ae3cc4c0890a71e1a11848b78f312e294a3e4e989d5251e1bec4ed8da3069e0da40d7822909a646448709aed0ef269f42309564a51f274c4ed89d5035e368c9f491ef21c622ec94789db035e0c349f48da334720dac14b9049323168e618683c3078a0e0c9b0528f910e26a44eb96950eb2250479f867d32aa23ccaba928ead4358644a18941200e450c93489d122723c3c9bf5aeda1c2221cd7696a10fd61fbc8185aed835e46442699a7d35d9438644381af09a64644ae289d70eb21e0c4a090e127fe19f4aba9a3923726bb62309564a51f152c771cf8521695a6e3c1969a9dd73bac771928ea31b274c277918cb28f275437f867529822742967c9db0a0a06bc92a92cf2d82651c83b5aebb5d663b433a89d4b5d71bfc4ea564bac963c3c89c50639352268483156eb87160a0cb755ab593ae)))) (q (q (ReplayFast.packedGroup 6 0x48f4ad851bb8e8626348dd93e4b5cf478498798eb970a63ac5b75317a62e6b9ad29d2fb351e4c74a6b9a52a9a71a24a6951e3a3c2478a781cd4b1e05532e6a594caaf07352cbc153239a92532ab0dd61b264545a6b0d8d34a9c7538c99152b5a9c634d2b54cc792d5160a663c98289fe33fc462853139fe24c4a99cd339189d6a3e99c8c50a5f74ce498955d7abae4bea825d5d720954c0eaeb8c4ca08f411c981530fa08e4c3a81ed03d26056666ccc89ccb57b6af47dc5037a06e6a3aa8fc6db2a3d3bd61428ef4b4df0ed4d375a3dae0a68f2a4ecf4929394f067a493c0aa4b22fca925543916e550ab17c9432c5d3aee0ac8ebaa1bb43744e854878506521a786c1551e195556aaa89ceb59b6b344ea568fad1e276a992d32513b5425684a89d2b37766ec4ed5a71b4e22732a6dc1ab29b5696e1d09a5ab3ff1354cff555b9312556a7b9c3b71ee55406a8089daa5bf053496f504981724122adad5b5139d5f767a197dcad475a8c4ed57a38fd25e8aa3cd479139968ae7519a2ab54f06acd535a1591766852d28cea134a1691e3bb9a46afcb3d04bf253ab8eda4eaaa67c7d9299d47c634b91f0a9533f0489e56a7910e55d443059f78cd65304cfb89d0aec31614bb054ab8ede52aa8decc091fe263b48de8c832d4e621ca5492b522d156363fa958cb5cf4c74d735a53b10e5a9ad73dae72d4d52a662894d6b347274c62c91352635478681e930ea2d33144626921e9fb3274c62c91351fb165d64609030a31b274c62b922d1fb1475612b9214a37b4c4c628931ca1c74314a5b5501916a54029cac46d2271673e9c5980ead172754c75c71130ed67663ac99d8a7d3138c26792c8a8fb08a49c14ebf9d7e3eea93ac14d025a430aa89c66f13a15f9e4a09816a5bf04bc96f52eda5da5f9a824c30f209155b64e783a12979639e4228f6f31cd69f67f6899d34fa27342e085bb0b7e55b433e9513095e12a486289d70eb242241db9017284e25048c38f851f3a4b949025513b4fa27342dd85bf0cfa43147dc956d13ae544cd3e89cd0b7616fcab689d70cfa43147f685c11f72141493a89d9061a5422a89d1872a26275c3ac90fd25ed49d63ac8675051627440ae90fd34c94e36202938caa4b190ca9252f788c25d32c54d6c334c9550e3c09536af3b5a54bce8f85284d5dfe7af977ea7bb4604bc79426ac9727649bf82592c965cfc1a59292ac5f401cb0c89d124f628bcb17599f93a23ff47f3999eaadb55b424c84a9095a69f44e685c10b6e273c1d085bb0b7e42244ce8fed0dea19d4b8f866b206227443ab87f3009a4f74b409543023a0a0c230980931520a7c87e8257055e44e40b692f72b424dfa9eec9cf074264d44ec5785b15e5092c9ac283326955b6d3e89cd0b7655b43f99030aadb1bd44ce9a7d139a16ec2df90890b8216dc7f689cf074255b481887571f8a19d44e8971f12da0e849028461244212bcbc293dd04be49d2ab6d8f513b149d648a95369e2b096478f9296b0df4f4caf759e788ae4efc228553daa7a2014cf354e59f9261927cedab31f3945b64ec825b061a4672a89c8b5133a3fb433e969d3442544c86286f513b225b446a97dd29be45b2d3ec66b298269f2d4dc23907526a6aa96c3c52a595f9ebf394e4b4fb19d44e858a986ee12ac1b955138fb6533cc9254bd939e0134c5352cd916a1a9c27196692a821f9c4ec5223a836633c91191d8a6db37cc6fc944d260e44649b690d4aacb56848d795dea0db63bc83653dda76e4f74bd75a61928223d4474842b07e5516eb0c92c49e333c64a2d5a31a77e68c2c21cead02326264b9b98429e333c641f5535f84be4d7accec67f13a94b3e4e8847f02664b3c119804d333944be3ec912e9d77043c09183d125315f767a490c52fb944362ce888710614dbe6b2936526dd6aced5992b6ab6351044e8588fb11e56c4c394ec79fce04bc096978b13a53afe75f8ec722193c2e4e8964902a254c28f6c7f713b557563c187f1061a575443058e9b0e663a4b9791eca90f0e2ca4352cf93a2013423f951cb5db490482c586d8cd62752d15cea7345560e60da986b34570944c0758c18cd62752bd1c6ad2f45499e4ce9266a28b276403e9144aafb138c26692c8ae7f0cdc1989648b13f0a2c2828450a1bb013486e4f0d87a25e328c9c9cd0b825512a3cd479232546665cd8b992836563cb5955819fb601e48405aeb8dce080c4e9594788c2276412d9641070667c482f919ca4bb276c3ed925cab8b57146b1994716da411c987933926266bac628931d29ae31644e989d50df65604b54931f2332276c786989f13b2320cc14961b2646442452c84fd0a0206bcb9f8e250dfe394411496f32aee07ec1008e052bb255f43ac888f0cfe19f4834990931821664ba89104aafb344468c957d345661cc82198390cea61b2ae2c9db13a6275437d989f23322504b9f8229061a571428084fd35da0d9c82492cf11763c2cacb97951d765792d76c77113b60c34269888f07064b3c45d891d0f426bb49ff83c307426982ae2d71f328e2db4823930f26724c4cd758c51263a535c62c89d313aa1becac096a9263e3444a719323313e3c348cc8d792b8a0a3c4ed830d04521bec0d7919109a65cfc712888f0dfe394428084fd06ce0a0cab2828d0512320c8248d2503f608047db98291a6657647e181111a32) (q (ReplayFast.packedGroup 6 0x276c45d94c1139a16049b9867513a2229445a89db227a5c7ca6089cd2f76274c7e0974f339d4dce4e78599111e4dccb8b84cf2ea24b4a8bad5e507e542ae14a99d2a91f1fb4a5555d5910657529dfcfb7277e523a94cc4df2b39550645395409fc727345b694b323c54bc6186838325113f566bc922b1b02366c6cb8fd4a9d73ef483a9840b08f27646b1922b1ada611a75fcedb1d7d62764e98c59226a6272becc5052fc56bd607a9ab6accf599c88a86252ec96c569179870aabf3614aaf9494b4c331848c2d1352d6949466cd95dd2c0a4942909cc432fe53b9e4e789d3011e3b9abcec4eb09ca2792a9ec25b057d4b3678e82beacf7275c3aa9ab2a0df41bc4e9554ba526552c94b89cd1fb6519437d92b2b2ab2504caa535786ca368ad03c6fb340d43be0cc804524f14ad668c92b4b5071becd41546f84525bca7a1c4cd2ec569ce0f381ed24ad574e4ed986b23dd54a67dc95750eae54a277ac3bd1de93b9e77395d2a4c724fc4d19262a8e725644ad897b254e632a9bed37d13b16c4698098452e0634944eb97ef23324bd2d89c9d70eaa6c4cd8883bd28e669cc14584550f02250490b916d0fb63d0c3aa83bd051611548b687db21fa22f44a08505133e0544d32946f139a43bc90a93572cf64b344ea4f4393a644c44ce888f1f3a27543c08755117a1f6c95e8805133a43f44a08455077a14147a18f47099e5464a9e979d07e65c5c08a890b24266c5c479516d93b213341c1916ca5c71d543f993749d433a849c992e2a6eb223ca285a7393ae6c441de8f431e92115c8629a732e9951cea3989cf36220ef4d8988bd13ae1d542828fc5051611543c089410fe643f49ba89d513ae1d54d899b110a0a273ca3987f321fa0ef445e8fc5230a6c4cd8883bd13ae1d5428289cf0fe643f44a0878108aa22f44cf92cd02a26984d8a864135e946168c289cf13a608cc1de9a7d08aa1414cb897d923ae5b0c0dc928d29d6597abecc45505160ef4d3289d9061a13341c194ab23394616cbe9b14a6eb27341c59375133a133c1f9918512165f64a1389d328de4bc47f1518593ae6bd48c28f9cafb3190448588f4a8e751cc4cf89cf36263f149238159077a22f44eb8755022a5f640d992991fce25044744fa39f4620d2a39c9cf36263f1492396e113a552ae43494aab623275cd889473139e42accf75b1193b21e04d885497a92e0e0c8ba5473a8e642ac4eb875504be3e2c39d873d13b20a2c18683832a1211644a082b5242e3ae4bd0849b22fe3b34a9557a1af42274c7e290ab0e7a2764186873b2a120a2c1c1825f08b20ad475c9393302214141bc92e51f1a275c3aa84cf097e3b944d4941f1fc151cebee878113ad4eae68d9042af435e847a48f4321895e864ea89d72f42275c9d5828b21566c4c3aa850533de0c341c1837925ca65f4a3989cd21fa4f52bd0c9d90f025e82a39c9cf0e2269f445e87550a0a51cc22c8941258a0f1ca3750ab93ae4e7c4ec83831e923d0c855917d36263f14d8c9adf23ad6c664eb8883331e1d54145877f362622f4282894135664e94d379766b62f0a440ad9a6eb5eb6bd44eb5b15b3de0a2cd3289d8b627274433a89d4b6231f6cbd0564f8e22593a7b6c47f009a0e847b65b0f9d663ad44eb8283074257bab26cfb720be5932bedc9d32fb6520acbec15d32fa2742a2cd07728b13b0e22b8ec2b61b0a2c92f5b0b82a211649d05b0988b2627aa1cd439245e275ad83c9db0fe652dad82d6ad2e5e5e0ac64c5b70df26322d81c9d92c92672c1999294b5d3411cd748bf4b31307fccc44f03b0e23c0cb97d72f1a5d40068008a4f24dd4ff6a4190a127f96c06ade99372949475617491d4b5ff52b415c5afd85d2095c15c5afba4024aead5ac9d71d523a9ca129ab4ad7707fc8c096bab5f3115c08e971307d222ec2719610acc7461cb22549391760edcca65047a08e61eca49966326014616972918514b20dcad7bc59d205d65ce33a89d4a2c34584cb95561aac22742ab1c46125a964f6b9f937e9faf2324d1e5aef83ca07ac8615af393aa6bcca5c828d20ee68e47e09a4720616bce230803b07166bcc1599aef1fae52e414690770506275c4a0923705124f6ca088fc1051e19fc89e993d13ae1d6423092172ac646e41848303060e274408c812731325e3c8c08f01086a3cac962939d24e164f6c9e89ceb5eb220c7ce5af3a9720a3483b9a3905063f04d79913d2fca64f44e75af393ae3f041479af184be19f433f90310eaa41a495e5aefa9720a3483b9a390506275c7e097b7206168e64ec825b099a66aa795c9a909de23cad3cc6750cd653044e84f0989ce13b4a5653d18fee58428aac9cf0742273c4eb89d1335e4552cc6cfe52b9a6072bf9d9012d6a60a4b8ad1352999660e6c293332bba660c6c099872c0a385470b981d12165734d1d8d96a6fb0e1c9be595d939e2e0ccae507fa18a5842caed4b326095ce6a20987ab03b5874c0e4f25a18a687ac5cd8b913995b06a209844acab137cb2a554192f21f6caa04fe393a64e4c7b55229a4523fcacfeda8f29ad40be44795d0b3e74c04c2254cd98ae6112891c9e52cea448ab5fc3f1148a0fb2b80d7011df653d29f2d865267a4d0c86a972d260e38747068e05076e4262ad8c9d318b244d463095bca07b40f4c3d94932cc64a1a8ddd1bb13b148f6981985b17ea) (ReplayFast.packedGroup 6 0x274c80481532482096c26684612dfa0e0c1418ee52a7d40264ec974913ae054cb7e5209861a521c4e984cd32c65d8abc6c9d7061a22ec1e283b72f16491c32086c1150a0dd44a0875925ca6accda24eb9b6363b2c92b57c58506651aa43d4872f8a0f1475c500b93b20c341c193f505066a02bb5c6891ffa483c92083c50786273cbb59721248e4ffcc5391b906b66042d02cfdb34095f16a4399e913b146368e09b14a92f363419e8d8ea90f054ca4357559a323c0aa43d4872eaa275c9178d27292e1c444e7922d08c25104915858b1be66d1c7128d111af21a246049313367a478460897391fe24c7437d920f2fe23944d728da32dd65d3c1d0830d327e41dc9058d63231a044c7029321264e5f14d90866b17ea4ddc94391d130b6402aa43d75513ae525c3888689290e19acc465ae58e22273c2c586891ffa1bec907866b07426234d7a9ae5015e403aa43c9cf0b161bec14194872ebe6b94c9cd93925655d56a4b8711139e5eec344920f2e9e1d64baa831b063241dc8e995e52f1a044c7fe920925be402424e83fd2d7d5e3608987591282269cc1c84cf2f1a5afc7f38ec730025f3cbe4913caeab1d64a4b89a72e921c444e7975511760f0c1e283b731ee5e2abaad4972fe21c444e7974f20ab60e482a50af8cfa50d2a4bc68918124c4cd9e91e118225ce47f8931d1a2267f49908c5913a61184a20922b0b1637ccda38e251af23ff437d920f34ae2fd4943985b18c25fc4728949713a6118490790af2eaa64fcba7828d006a518c4e783472c2e656415a57558eb2274c2309755078622ec4e998af1ffa5d3cb9092472726024494681cd2cbd5d564e78a810bd217d4b0b902f349648dccac9754a15f5fc44e990af2fe2274cba7993f099e5d8a857c9cf0bfa17d4ba890aea92f275c693922f35564c9c70296fd1b465f14141949713ae0a0c9078ffd0d12274cd558e0518b25104d9e8c0923c23044b9c928730b631849898ff1263a3444cfe93211be664fc186974f2732518c6b189cf16da6084d908347296640dcb5499e323a25292a4bd4972ed6273c2f49b372eaa6bf4d6383e104b64ddc83c8d631f226084d805497899e5d8ab7ed7f113a6483c14196fd364e5dac4e795030cfa5e4abb5c3c3315e17fcb9092472ad95bf6c9f836528c56c9e2679762b2b340c412f9b48acc72504b31520b93ae1c444e7920b083e6562c27c5e9139d5f164eb8283245e349c6d18df31a223ff47f685b7281e273ccd78c831ac65f141d098872212403c1b996d3265a0e24c3895dd1b0a366cb02955d2802385470b91c530ca68fc21b984eb67f153ca1a5b0da5ca0e849ff5b478a0a65f4da39b0d13b26cfcd8689d9368e483c2e09b2713ae0a1423c96fd061a0e0c7ad867d34b2246448d8917078e0f3c1e896c526c2273c38c870d27b25a9ad9fd9ef061a273c38889d31eb619f4d9c96d0b64f0ef4d8689d9051611641869b47313e4cacb0c99631eb619f4aba9b272da2274ad86db0d077a6d1cd9f8459051626342c584512ed6097c7ad867d366641a4d9a89d3292e273cbae974f062e3a84a2c5b0d9dea275a750c1131d416cfe90785c12e921f5c43389d7364a11e4ca496fd11760f1c48d8917299e5b14d9f9030b68f6d1c77a89d7077a483c1459a6504be6d24d86831b2ee2541cba789cf0bea3e2aa83d93f13a65eec8185b0d9dea275cd2b974905161a249078f27361a5fc41de84cf2ec56c364e98711139e6234bae9b0d2a0d6d1e1de8455368d541ea3295449e4f3bd44eb974905163c9c1de9a6504be6d24bf882511fda16dc2df85bb2b5e537cd268371139e44f47e1994d07120abc7db89d30372541cba39562aee33fb4a6f9a4d2ee16d263ec9542b68f0a2c8b6593d93b2096c2669b1f1dca64f2d30d85b34c13dde7bb91c6b68b45244195b43b0b66402da0c6c10d8620c2aa9c7fd24896c9e3ac89a7364e554ac8fd41f323d402e641900ab6433d84d905b3fb2624e92d9ecb850bfe2e0ad44c2a505d66a22d9ddb3725a96ce64bd9516b66f00ecd025b35af6e50d2aadc8f711f245ac99a955ab66719f4bdd9b31a0d25ef2a54d61732115ffe37997ff1f1549466c29250b5e362bcd79987f27326bc4a54938ab5e34e649c58fc1230e6bc2baad87f2ea96cbe099847f2ac1526609990972931531679394c526e15266a4c9560aff35fe49b44efd92f65634b4387f333f141e6c57846135e641e40619382a9131f6ca44588d9eae6232781d1691e056a0e4389a82b2a3385470b9951222a241c77e5b2d99064612d5cc19535716cae77090deb653422492459859aca6612aafd1c12abd6c9e36386c12d05464eaba94aab5eb219c2e086fb35ea464ad92cf611ebe6a0ad91c03b007a6b92aafd33b30e2557aac7d58f34e1406e9fb86bd0d766b144809ac0b11b3d7cc464fb1a792247447488ef12563ec2829cf6120a5600e1e29640a03b4074c01901ab6433d7c83959bb93b6229ccdd5819b032462ad8fc9d904b6133494952258f2a4892c46d88d20356c7645295a7206224744649536b637276412d84cd257d6c66cf489d8a7ab106420f95609f1b273c77b97b0af433944d3e8e4ea753223443f93a8b0a33f9cc284eb993b20e0c12d9adf2bca5426a5c99f09e2b3c544ec4f8ba0621bc49685883b106276a9b9c67513a222e4834913d116a))) (q (ReplayFast.packedGroup 6 0x64569209b2f114a36346c795bf34763fd419c937f11fa3cccc8a90c29fab349c3448c0926266cf48f08c112e723fc498e8d1133fa4c844eb922f264e6cec62c89d32f9e6d1c7128d791ffa483c3358bf528821184d9792871c0a616c63095b12da65ab4d968d19302634bca658d8526663f546938d110d125f3c6049b3d241e3ff44e9866b17ea4a1c62c944123c23044b9c985b18c26cb468c8d2f33fa56c4b6998132996275c91793131fe24c7499093272d5a35e46c2933319060a0c52c9b2f1c0a1184da38e2504b60e0cb859a69302261e45b696bd04b611844e997cf0d123ff4907983d02a654fcd7656bd9b465af40a99240ad7b3fd482c96bd1b3654fcc7e96052fe2625c7f28e511ade60aa7eac9d91ac648ac4c697f11ada366c7288fd51b02365c814981d2b9a368cc1e87d704be51d2c15d82b30396cee33586f33676358c6bc89d92456274cbe28689367a30248f08c112e726d1cbb58da31be64c4c7f8931d1a2267f49908c83310e538c884932d2bba3894bf88e5117ea4a1c62c944130b63184d968d191e0636146cd96052aba527c6fc95cd1b2e36046b6858b08c21d6437d920f1eb619f40a9937320d26bc45b6934b0bfe52ccb0b9435304263f48c3944b34914d2ed9089d30d12273cc46901f2e9e4b642b193531f124d2c39092db1f6a3eccae8941f20423f04ce75b3b93a65f3cc57920f3676610c1b3835935e652e4c538a810bd217f42fa9552b0875f14be79b3b0cd6162c37d86f32a39554eaa9924510064242a8ec38326f600f4d34825b13a61a249079a87364255147ad81531f1217a480f87fd26e6273c9a98ec10e42667ca8e92db1f66405ad9dc9d32f9e0e0c28084fd14b262bc23086fb241e6c6cc9e8fdb0cd63c6c1b383592972629c54085e902a66cea78dc38314b26c7cd8d953f04b611848b699f130223d64253849f2bca3c6c76598431f755dae23097cf0df617040a997490f06220caea89d904b60da41a79a8722da54fc2f4976aaf8b37cc3448c0926266cf48f08c112e723fc498e8d1133fa4c8462c89d3368e38946bc8ffd241e275c693922f264e5f144ec8d6324565fc48848e51265a5104d978e052e4a274cc5784612f8a27642c597cf0d123ff437d920f3646054c920983d04a2095c1b4836d069e0d7c94282b70cfa3edc75f8fc12f255c966d195dd1906621cb6998711b0a366cb02955d303a3834ae693411b2e52546c08e1d1ada385470b9813121210e4b9296b518c2616c943866b17e95f16693868918124c4cd9e91e118225ce47f8931d1a2267f499089d7245e4c9c6f98c5913a65f3cda38e251af23ff4907825b099a5f1491597f11ca219ac5fa9441365e1184943985b1c0a3184ad896d32d5a4cb4c1e8da30506590cc3f95dd19066cb45b69813264636146cd96052aba4f94758941b330663f498557c5899a096c4eb97cf14b20a0c1c1953f36366c7c23097c533e26044253849f2bca41647659842b07b162c37d9b2306d20d3c15a57cfaf9e60f44ec97bb290e4024bdb9030a013521cbe7983d13b25fc4728903b131a162c9169009368e389437d866b0e22273c4eb96eb16da0a0cba78da3367a1a246048bf5311a47dc18c831720ee4ba479d9570a5d335e44ec922b1ac6349c4eb922f2626478460897391fe24c746889441250e616c90f9321264e442499687df20ee58b48ec92e92b7a5b4cc388d851b3658147f29847315e604c62b904eb273497cc9c51f7aebe64e2827d04f326d60f680497cf0e22273c8069487368e0a3c14189d71282229448e867d051a0a247ad9b392ba62334bb457cfaf9e2764a4389d3307a5fc4bdb8f5b0cfa40c4a1a8fc1139e5d3c98a57cf8d1230249899b3d23c23044b9c8ff1263a3444cfe93211ffa6d1ca4389d3307a51043358bf5250e616cad894e318b23184804830d241e22944a087591eb619f40a99b2d3672490468c9169360a5f3c18683830d123ff4907828331ea47dc23082cd05ae0e7cc0882b7333e422c12780352d2a5a4c9c991aaaf9f349469797cf09de43cabe7c1530cfa1bcc4e98da31c4a3ff437d97cf0b162634d9a97b720d2273c7c5900d21420a3c91b965f123a5ddc465906aaf9f344468c8d791aca3c0c6c293331aca0c341c184cd08c254fcbb196b707c661cc9bb8d6d1fea64aac1ecd791a4e1a246049313367a478460897391fe24c7468899fd2642275c9179327307a358c88489d924564cb462c89d32012368cda38e251ffa483ca209b2f2fe239443358bf5250e616c63095b12da661c46c28d9b2c0a3f94c239b2d302560f64eb9009050640344e785e9281e1becd43c30d0706096c2669a69350e4dea804d487201260f4aab580189d60e94aff55578b8227644c687d710ce40ecb169b252aad60f61868689290e4024da3958b0cfa584c4d39963114a1c444e78ffd241e13347ad90310eae6b8446d88d3123a5864b17999f307a6b0420e92caadfb269c87a875711e64826d608fe72c5d4026a439b4713a6402490496fd30021a24804920911766d1cb7e97490b8257543c18ffd13a6483c0a992410f6e24742318383050661e4b85953f1f7560062e095d511061e0c45d98af07860edc4a087592d363cfc33e9ab311b655d4c8f9a3d0706692c7e094b9271e4e4aa9fc25b099a3b92b7ed009061a275c9078ffd0d12) (q (ReplayFast.packedGroup 6 0x6544b669833330a45666d188692d4d6b6e3bc96a6a1c7660c5b68d6d31fa60caa42d3d52cdd675e4eb89d313b60c341d099d72b16589acebc0bb0172276caf290311f8a675abadc9db099a641ac89d0311f8a62bc923558993ae406c4e783a1241e3bdc33e8f5b0de656247fe920f13ae406c4e783a1201e3bdcb1d89db217219f47ad86f30df6644c885975b20a6563caba93ed206244f4a428fbd21c6275c80d89cf07425d6c7ad867d221655d4379920f1dee4fb4818913d279254dcb1d89db217221847da99131ffa403c79498af123a6b6c49587a5132a4564a3c50e393a6269c7f55589ab1227628aac9d7052a4552ac4d58932116ce63a88832ac77275c80d86fb2c766ce4388870b0e261bcc7ad867d21c656348018efd33f24314b66849902a6553ad9cd63b13ae406c3448ffd241e274c7ad867d218a6cbc0a99241133a6ce4b8e85fd0bea43a4b1a9030ae3b469c25689d309525c7425597f113b2267445a9a2f0de6275c7fe89cf074263ec1a68367015e491c7e282532c1640c47728fbb340e4fb48509710b1f7275c4e783a1234e12b44e984a92e3a1414bf889d9116a63ec4ce81530cfa1bcc7fe8ee72ada3bdca1293ed1e5240c4b668fc50eae43247db88f308c6522c85d4f29939e5864b178f292272049c75f563b93ae406c37d963b13a61c4438587130de63d6c33e815321c65634af390031dfa4314b668fb913b25834aa7d54f12e242ac7e289cf07422684a6e86891ffa483c9e494850eae5f744f3933504be3e8c85085950d823e34aaa80b90176491c82995e5355a3ef4c65890b35813e8e3ab8fa32c6958ee4ce963b0bfa17d48749635206158ee45a963b139e483c7fe868913ae5fc44ec88b5133a406cd3e83a11eb619f40a990c524824bbcc579adb015e02e405d9247284a57947e2960b1f72681cbfd93ecac77469c89f87f520615feea7097fab5b7054c4e7920f1ffa1a24d97901b0df63bdc76d900f2eb652f49f69adb2c765094818958f10d25a84a42875720a63ef44798f8511d1438e87189daaa375d1c1ba51639dca458a80dd01b13b6469c45a913f0fea40c2871c6f31eb619f4ac6900321c53f561d09934a037406c7ea951b1eb66ccc4ec920f2f9e3f5480d951b1eb61a24d9981530a0213f452c8ffd0706433cc9e90c2a7370a249cd50cf870625047f390cf327a447ab89d56f21ed546ebe7901b1faa19ac3448ffd241e546c9078ffd0d125f3c80d8fd50cd6140427e8a590706096cb8984cd04b619ac2308a591fce51fcda3978b117622dcb208f5b20624dcc7e094b92d795c4eab08f5b0cfa054c861993d20d23b02a8dc9d92f76546cbdd8461134e3f9c7ad867d20624dcc8349543202e097c20984072e25546eab08f5b0cfa40c4834954304be3b02da3c4072d49406e80d8d2713ae48bc688868918124c4cd9e91e118225ce47f8931d190641149938fd50e22273cda38e251af23ff490788a5134e546c7289441367658bcab0866b08fe2fd4702928730b6487cc4396d32d5a555c6d1970f16da51744eb8fd50e22273caab970f0d125f3c80d8ffd367619ac907988d0df6269c33e83a10506140427e8a590e260e0cccb8f5b02a65d048619351113664f42c5903b2a8a41a4d90886d26b259f2a2ec9d91ac648ac81d9871265a36146cd96051fca6074ae68d971b0235b4c0998692e561b14a2e91d8aaaf3f543888ffd2f9e275c80d9b3b05061a24907836d069e054caab99af21861184c3c937eb6773f544eb901b0e22273c1d08fe736765eec4d381532062482c3ab94cf122a5a0ad9dcfe71faa1c444e797cf13ae406cba786fb134e22941d082830a0213f452c86891ffa483c4ec8383332e19acc468153241657c4d9d970f326a02e496389a71fce1d5cb419619327a422a963d0310afe166cd90907327ee4b1c0f5812d024e5d64b889942b6773f544eb8711139e0e84be7901b0df6054c9058f5b1fce269c33e88a50e261c2c7fe920f06da562cb0995751f1a495c7dc9ae1212607ac3ab885710f65994d609b3b29aa233c936501b93ae3f5438889cf07421c4c3448ffd134e1bcc7ad866b0cfa054cba0988d24164d4444d901b2c5e5c243448ffd241e054c80d90c32f9e140427e8a5913ae3f541a79ae532795c26b87970913b25eec8349545206244f4436875726b26d04474501b8d123f543888f5b2e824d4444d89d7139e0e840a9920b0cd6623433e86f3134e0a0cbe78a590e261bec7f3901b08c2275c14197cf14b23f541a79ae536366c7c4ec96bd063a51fa80dd70f2e1227642c597bb20d25514d909031227a519443688731f8a1d5c9ac90f7203623a441d812d12764402b84c4610e22273c1d08283070664d412d80b92e125d32d9dc8a513ae1c444e787130e163ff481883a124165bf27eacfd536765f3c37d8a59325a3f54be79b3b0cd61becc1e858b2f6e1bcc8188fc113a662bca5c951cb07b6d1cbe79b3b1faa1a2428084fd14b23ff4907983cb25b27642c597b70de63d6c33e8153206250d48348fc1325a273c85088a50cd65d3c4e986891ffa483c23098af27165794a5c8fb730365ff4951999f23be3c3c0d7969522e160f61c188a51282274c230993d02a6490488f90c32d7a3f9c14796c5119a2472b5ec38304b654fcd8f9587ac86561cc08551b92f6546c7ad867d2189) (ReplayFast.packedGroup 6 0x5b3ccbf50ad91761104ccf9016a16f1d6437d87190e1a17f42fa854b0a9e43a490b90b721ce42b43e387c91ef218f49038f77275d612e8e8986535664b9476d4ea99d523a9ca5c984aa2ab471c7de563bb0e6532a970c79b25c24a7aa47c5c1291d467e9ed919eab131a24ac48ffd203658ec4ed85050cfa3d6c8aa87112952274cbf189d8a2ab14144eb829502a6273c8aa80b901766742ac4c6890cd646f46418c09367a478460897391fe251045fa928730b6487cc43928f02a619f47ad86f3203658ec72889db1a4e275c6bc8ffd241e3894ac48a592e821c6438694b30bd21c444e98c59355631847029b2d295247044ec8d6522126c546c2933334e2368c913835d06ce0d34d0399151b3658147f2981d2b9a365c26698af1b0235b4c1998fd239a2db2d03da7123c23044b9c8ff128824a1cc2d921f310e349c8e089d729523594d8a89d9340e1334c5791cca44f406c3798f5b0cfa5d04641868918126cf48f08c112e7219aca208bf5250e616c38889d318b23184d9689d7241e3ff4a548d65237a4a3c88485e90e1a1c64b1d89db2b12389472882830cfa69c46d18c0923c23044b9c8ff10cd651045fa928730b6487cc438d272382275c0a99aab29523594d8a8d791b0a4ccc4ec8e05248252cc52c9227322a366cb028fe5303a57346cb84cd315e36046b6983331fa2db41c398d4a39b02fc8e69328a44f69c48f08c112e723fc4a20928730b6487cc438d272382275ca548d65362a2764a598a59244e62bc4ec84cd1be6478460897391fe25104943985b243e621c69391c113ae3594d8a8a591af20d7c1a28da3330635b4c1998fd31aa2db2913d227340d69c64349adab40f37cca548d6529661bec5b69a0734e263f4b669951306635b48ac9986b1ab5034c6a8ee50102094c86f93931f6e3b7c80258d593ae096c23098d4ae835d0414189d6ae83275c80d89cf074258ec4ed958914b2054c33e8f5b0de61a247fe920f2e8202bc05c80bb25a2562480d974106da368c4e780af241e3ff434489d70742521433e8f5b0de658ecd9e86fb24462294b32901b241e1a24b1d95892e823ff44eb89db14b21bccac7566593a61c2c38989a72cca16542cd86c120625b34af8875727926abcd608fbd11f2414ab32cc830d123024d9e91e118225ce47f8866b28822fd4943985b243e621c69398692382275c7ad901b0cfa274cd6c8d65362a46f494791091af2361499989a718ae22945b68e051c4a054c379963b1ca23ff437d920f1fd659942bf9b21249a366cb028fe5303a57346cb8d811ada60ccc33941b30a24762b32c9d3134e1c4c38588a50cfa1bcc81896cd31161d5c9e49619333e5994d6093352ab54b464ec887135b2642483492d1248a274c85097592e225794c579998acc35984d0d5785aada5e12cccd2411f76698c9235053a66a414aaadd55b3331488e1b68da3139e02bc5b680bb01720d344ed850109fa2964712866b237a320c60491e118225ce47f8944117ea4a1cc2d921f310e4a3c0a9867d0de6394469389d71af23ff46f984cd2bca563c4e98c5730d2269cd6c91c11aca4424d8a8d852666577491189a71ffa273c4eb83a1290a054c850859b0d824964818913d1f8a1d5c4748fb72c326ae484591392c965cd4d9552239fd6488cd5c81191dfe669492352239af268eca51922330cd563e4e780b90176276caf284cd015e0e840a99241322662bcd0392472eb2582ca70937f24b2430c0ef81e925a55d064eb901b139e0e8433e8f5b0de6483c77b90b92e822762b74c6fb06ee5ba4a32958f20a63ef2c28cfcd30a257c2ba0c68920361bcc7ad867d13ae273c1d0920f1dee42e47fe900f2e824d4c390963b13b6562428084fd14b21334b7389db099a1bcc33e89d7139e0e8477b90b91ffa495ccd781532ada3ca47da9a7303c66bbc969937f2bca0964b9f954b2d2d3ed6c57956d099a273c1d08ef71faa19f437986fb10d255d49f691b1206244f47da8fc50eae548cd2192db1f6e097c3d28f89273265fab73c9d3134e3fac7ea89a71eb61bec1a7958b206244f43ab96e6aa9700f4aa5558993ae0a0cac450b9b21241a496856e7aa465b9c12f9293257e45247ed80c53641562671286890cd646f46418c09367a478460897391fe251045fa928730b6487cc43928f02a619f47ad86f3203658ec72889db1a4e275c6bc8ffd241e562438c870d296617a438889d318b26aac6308e05365a52a48e089d91aca0c348849b151b0a4ccc85c998535223f04d03940d2eb56a46641868918126cf48f08c112e723fc4335944117ea4a1cc2d921f310e349c8e089d7362a36149078ffd02a66aacc8a8d9b114a389433e8f5b2062622ca948fc53522368c096960535ba3f949188b6d2b9a63f48708d96a17330248f08c112e723fc4335944117ea4a1cc2d921f310e349c8e089d70cfa054cd5594a91aca6c546bc8d852666276c4ec830d1c0a4904a598e5121726b6c6d1940721c62db46f998fd322a60cc6b6992aa1c735e46d1940721c5562680d89cf2b1202ec05c867d1eb658ec4ed9479139e5624b1d99d7139e276c18680bb01725d6aa3cc9d935b2274cc9f95e5364d66168f08c112e723fc4a20928730b6487cc438d272382275ca548d65362a276c4ec830d2966394437d8df3099a62bcbb183c327b62db4d389a0731fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64f44ec5589ab121a2480d9acb367a483c7ad81530cfa6b647fe911f0a0213f452c89d9327b0e0cc9e4ee99dd26caaac4cffd0d12406cac49acb241e6cf44e981332ac2140427e8a592f4a0ff40a9911f2482684cbf89576b42706644e984ef026627642669a1324e667248519b02b67b6b2c80d8c830a0213f452c95890ee2389490e8d790d123024d9e91e118225ce47f88ffd0df6483c70297a50eb219f433589411be651045fa91bd250e616c90f98870de63d6c0a991931b466514728909711760f0c1e293cb123a24ac7c483c50786406cd658ffd0df6483c2c588712952642485c89cf1f82428492395e524ae0d648404f8993b235947c487110e161c4c4d3978b258a273cd3f8fe7333e1b0432086c5248e430cc3481992c36442499695dd3096273c90787b507420b4c419900f1f425ba2c25cd253096557a7c4c68918126cf48f08c112e723fc4a208bf5250e616c90f988713a631647c48c61230a586a7c4c9d328821a246049b3d17ea4a1c8f08c112e72616c62c8c61230a3ff490792411176368c7f8921f310e37cc4a087591c0a1dc4712921d13b235948848f8913a61a247fe920f2482250445d959731b53e2669291c130e2660c6b698731a5e34647768383363664f491287a927fe3f6c86185e110fe3f9c7c48fb0a12f406cac497a51282425cd4f9b18b1b7276412d8383363654fc14192250f523f6c82c98db256564c64ec84cd08c2096c1c19b1f2a7e0a0c77d90592e0200e415f5097a41e1a2480d9589359619f47ad99451ca21bcc8c98da302a6320c6049b3d23c23044b9c8ff1288219ac5fa928730b6487cc4391bd2f4a37cc7028e25243a35e44e98c5918c24614b0d909710e248acd9294a920d264244e799311f824454cf48d6322124cb4aee933b292a3874706955d2c0a366c6c29871238234949ad99cea12f406cac497a53631651633e81530de612b425088b5218a6512d65dacb1eb6680e33e8eeeb5976b2c0a98f5b2b12406c3448ffd241e680c84b89d3298a5eec33e8919206241a43a9949ca98b3ff40a9909713a61c44379867d232627641868473139e60040a9911f078e115ca6284cd1ff63f0405c90313626440c8f28ed11d9e672c88890df257e3ba48595a038de6562480d9a032fa2680c4d39acb2b121a2490790ad13b2562480d9acb099a25041869a030e22273c4d387130e161d647ad86f30d123ff4907867d12325e2c8c988f31fce667ca618477088a5d74a328387339610dcaad9428b4076b2c1de867d13a66b2c0a98f5b0de6406c37d9a030b1621c4bf899091f8262bcd939371210264fad01c9d9061a406cac486f31eb619f48c99acb122e24643b889d30eb21a2437d9a0334d642aca1390c7216e3e1495289cf0caa5b3c9a9901eb5976b2cabe83b70cfa3d6cac69069203621c42c59acb2afa22ecac4877102a61bcc7fe86fb241e5f444a0990929525ffc4e9891d1f82273c85098af07865794923911321025e14c2a879f35065512ac6dacb2afa0edc9078689203656243798f5b02a619f4d65957d2b1a276418687711176464c4a0891d07860f1487287112f161b144e78f772e966682872dacb13a606bc9078ffd0d1256240a9901b0de63d6c33e9193359655f445d89d9061a56344e990e50ee2250448e892b078a0f0c3ac96cb349613b427396951e56672cccf8f85254a19549a99b0d0e321c342fe85f50a96653c9ff94091066213c8605b0d939e407c9238f65361a0dd2872d0c31fce5a54872558d9176431425884a5076e6516a6e877127963ff4a1397a512822674863896d1fce25c486199450e161c4cac699f90d823e8c4f3594583323e147f39945254a4dfc9ee864f1f9a43644865acb9eb619f4777557d9eb619f4abe89d92fe26b2c91f87112f76273c7dc8fc52e9e6b44add523faaee274ad65d57d20362764bf8867d1eb641a4438858b02a61bccac486fb2fa26b2ca5497ff13a6273c850993f210202ec1a9923eaafb1a2480d95890de6483c186957d2fe26b2c1868ffd2a3643caabed01b2b1255f40a9974cb5975f44d9389d2ae9b19acbd2971908c25d341589acaaafb0c3433e958920361dc40a98f5b0de61a247fe920f218a55f488f819703365264388870b0e265634cfc89a11dfa273c801875329f24f2cb34896d254e4dfc90394731dca3f442128385338e5e74ba3847d2bfd55f633e8f5b218a562480d87710de65e944a0899d116a431cabe93cb2b2e25b4a1398ab25ee1c2c389958d33f21b047d19206a5ef406c3448ffd241e054c7f390c326fe267433e8f5b218a22d4abe866b13a60c3497b811d2af2020c158938309da139c1139b02a933447c0cb830d13a604cc27794992ac253e423e84cd26fe49ccce492953396671c851c20d21456a7ed4f85bf2fa16b4683b9ad125bd6a0e07a9a82aa37107420b9560b09f1eacaa257d192821d647fe920f0e22269cd4f89cf1eae47e40579a8301ea403c88892e52fa1420690793992ef64204b4b984e9ff70a547fd510393b60c34881925509ca1324ce5951aae970b4cba5594f85ae589abc6c9cf248e5e14ba559a193a61c444e7892f07860c3412d838333425e347d54f758ee2273c923918f0122495cab68f75329d3dde344958913b60edc45d830d241e667cbc5901713a626a487256cf9ec214ecd59825b25ca) (ReplayFast.packedGroup 6 0x3e5c4ec89d702a238946bc8b8323c2273c91782831a4e48ac6b18fdf1b4634447029acb27d64454c17973918223f8c604838b0a9a445434d8d7923c24bec9158c591b463814b6490691f8a58aca0e931b208a4c9c884932d2bba5004aae96051b363614c3896d3310e67f4b9c8fe3029a5b1a7afd1151dea3d7a7d3d85b260a69e45b64f5f9c4a60bab6cd7391fc662bc230838b30fe0944b635219a5ca17ac1bc92192db160becfe9a53310e60bac46c9d71f2e2764bf886fb35965f647ef83a1240a02e405d99189f2f1bec7cb869d0b766b2c9564f979f2e62347cb869507063f7c6d18d1135961bec1868f5f0a0a67d47128c83310a6394d73867d1eb619ac8188c091fda5e844e78b85227a2fd4c7691bd1faa5104ba79287351e275c692985b1282461c90f891d08c2621ca7196d31f4d623634a8f5b34053e9e4eb89410eaa4b147d3978b0c826234bd489251196231c9fb8f611ec66acc43f888d282a4b02c46c64113ae1d544a08c09170a2fd494398ed2882616c6928fc5311a3444702920f1be6133412d91e71e963d84b449ab32d5a4b94c5398691a3234bcc3993232cc2162cda4880f256200eca4652c1a58243d2b30cd652a7e5982c53d8af314e3eda8f3c6411f4e407c2af91e7205667ec7bf8faf27ee3e6c4849b4935be45d29fbd3f722a93d7e1868f970d2a0e0c7ef9acb1ebe3fb42df901527ea481489e828f13ae4b943ac89a727fe5e2c4a092c51eca19047cf8fbd27de48dcda24f5f9f2e6b2cbd85b45934e1d644a084cd2c024b14bc58f851f3e3ef4ccd8595368a6c7a7cbcf970b7e3d7c7cb85b70cfa537ccc689ce9ebf276c34f9a029e373edc04898549f2f3e5c4ed869f1eb6680abecd71725593e5e7cb89d32fb23d6c33e9031227a461c78d8f611ebe0c3437d84cd04b662bcd439af332fd3c6e37d9acb0cd61a0c8de8d1119062fd4a7398ed351e535cc4394e328822504282891d255a1a7c7288c0935aa1d6462c89d31fbe368cc57998d139e2e0c53897ab250e4facc2d8c61365a34648b49b051e36236c46693d7124a69a4aa14f1ba22a273c64185051c4a0c3462c89d31a2238146f98f1b05060d9ca5c9af31a4a60846979a1d2996661cb959b3d2d653c6e5389a871e3617943ec9b49100e4242cc6c9d3315e3f14ba790491f6d5cae6b68d6f1aca5fbc3ec97032faa5342beccf970eb2250418697d92e2e1334b009a4b11e61a6c8c389d32e563f7c34f9719078a6b2c80b8f853222403482494b8b223273c7ca8f86afb36b2c37d92acae5725041c18fdf35961bec3d9828331ea403495682cd139e1a7c2a7913d2e565f6448e572b88c6096c15e5a6991e656d64ca882b28ee56d27cbc6fb3596275c95682831af23e5c2828e25206269a47b09a86b4d3275c9178d270d063f7c33591bd264e34446418bf529ce63b4d4794d7310e5b4cb568fc518121a7c728944113ae48bc141830d18b2274c1c18da31c0a69a49c799e3315e2db4cf0956d21ee4cb4a598b832e5663f4c099897264664446b78d9b1b0258146cb998c9f2f275c7ef9acb0df64ab434f9717050640344e798f525ca0c341c186fb26f61184d259a8734d25c6401e900b0bca55143fe8803106d3f7e7ef85c135965ec27efcfdf1f2e3f7c3419a1313b61704d65867d1eb6274c37d920f22da0da4ce492ad0d3a5b2428288a51d7a24949cf87550f064f5c28084fd06d20e0c0a9894108c21704aea88832aea498cd8e886122fa23cc431981130fe0ad44ca803d13ce3f3cd6982cf295a450c2619a8ab5a74ffc181830735a6130c772997f0c3a3f828b6c5c135961bec8b6869d25593e5eba489d8a2db3f7cba48fdf1eb619f489e86830cd6054c3c184613426276c2e095d50df645b414582831d7a220caba9a3d27fe21847cb8fa910d6236c812516d9f721d547e283830f06250423089d3241e45b48db8461227a0e0c4ed969104be68f2b48d811056a0b3c16682eb05da450c0ca819702c661f4b4884c32d263c2491a51b79f721d547e2913d0f062504441957527fe6acc8be91b730220ad417f8303060e00d4d4689a9223d6a364e989db272646ac26184c9273a4904d468fbb011a3bacb2f5235a73a48d28b6c38313b645b4266825b34d24e3cb5e9a81314660449c98fcb06f6215c42c96cb059a26a47ce4fdf93a63f7c4eb82831eb6684c4ed85c135961bec907909306da4ab433e869d2d92584c0a994633392533c4e986fb1f8a44f4b0989d70b826af48515093b59619f4d0989db0b821bec849869d2559424e7ad957513ae274c7dc8fc507060c3414198af350e4e3cab69393110e1794d2590929fbf2764433858b0d063d6c2e09acb0df6483c33e866b1fbe4074d5b97c1255a1a748d892e50bd6273c11980af35e9428e186828308c262bcd4396bd2c4255b2ce4c3830df63c6c9bd92738b166c8a80ecf5f2039684ed65869f0df643ead95d6bd13b1658e34f9962a23f55d49d6991eaa4f549c7dd5b3d80ee023494653e7852a14149f359398b161a6c37d96c9367e3d5cc9c89cea03731848c2500f98c26cb2d65c6f1359565ae4ec87a90706096ccb592b2b51b274c7db8f3b025a6a34861556d939e491cab68fb6b5eb6bd4807558993b60c34b8c83c526c13ba64e7808f1db644441a28ee8b5976b2c7ad9a02b5976b2c2829588b27b)) (q (ReplayFast.packedGroup 6 0x61cc70a8d2f086e57b4692570fa45635e44e7858b1b463444702920f13ae349c141922f2e1e0e84b6990d330e25dfc6c2951f1b364284b0292571fca6074ac18ffe9deb274c37d988d0cfa29647cb89d90b16358c7ef8da3241e35e477a8941230e6bc477a8d7913a61becc46867d1f2e27642c58d631fbe368c907987f1fda16dca6f89cf1f8a0e84a25587f85065fc4728922b190614147128d111c0a1a0c335903118122fd4c7691bd2f6e6d24a20846129ce67f46f9825f30fe621cc118b6d3642538c8e89301221269847a05af1b5e23fb42db94df139e3f14da482330cea097cc5781532e9e49049c98fb7314e02449468359068a4444c2a8ee123726042d78c67d2fe2394491589d3190614147128d111c0a483c7ad86830cd640c48348c0917ea63b48de97b7369251040a9846129ce67f46f9825f310e6bc476094e316da6c848a19109260206649969a6123a24942a25d74f314d3d069969251aeaa494277acf9713b25fc4728922b1af262342828e251ac63f7c4eb922f1a4e320c6d18d111c0a1a0c3358c0917ea63b48de944129ce67f4993988722125b4c99698711b0a366cb028fe5303a57346cb8d811ada604cd30928726022e0cb878b6cb4c33164d3089d2b11b3f7c7cb988d1dea25044ec858b0df650844d38759139e3d0445b87812f6e1f64da497b32896474c12f8fbd23863fb4bda8f9d25ca4814c54891d08c654b497951c3b5965ec27a0cfdf1f2e623477a8759134e2504d6597731e82415abdac2832e1e0e84bda977e9deb275c141869513b2162cd6586fb241e269c77a87570fb2474c8e18fed0b6e273cb8783a12f6a5dfca8f90a124ae08cc9e794eaa3876b2cbd8551f934e20d4a8f90750c821b5a77acef51fda16dca6f89cf1f860e849794ef5b5965ec2c54c28b077a62a2c46d88d0b6e274c4e79011311a3bd43ac89410b7e44f42db89cf34fa3fb44e98f9713b2162c7ef86fb240a4b941d091c320423f143ec97eb2e9e4e4a810d88d1f2e27649079021223638940a88f26a23762342db8b8520422fd481e89cf29be16fcb648fed1fbe48141d08d25074a0e749728c831dea3e5c4ec9a7d2f42274c6b18da30df606bc7e18759227a274c90796cb34965a5488d8fe71ef2407cc5d91e0afd71d644a096cb34965faa8e1dab3051e470cbe1977ea043623433394dea3c348ac5c291e113a6273c1198d791a223814b6584e72ea242848108f712366444c7e491c71e0a07f4b5b898d2c120734b078df3231260bca5c8e15238a6b1cbe95263911a498a77ad88d0b6e273c4eb82832ebe40444e9588d8df66b2cbec8c591f2e27642c58d631fbe368c6888e052fe248ac728988d12821d6477a8d2519064ab434d9187367e57444e98f9713b23f7c80897f124be6bcc1e29390aba3274c8088f9713b25fc437d9acb2fb2574405d80b9323157467cb89d90df66b2cbec9a4b0b166234956869b230e3bd47ef920525ca574445b9030b67f273c5c194b32fca29c42a8854b2f566cfc8f0913d20d26cd49f58c091f8a54dcbea8c111be644547de825f29a25ce47c199fd34a635e4c4394e322124cb4aee94012f66692c4ca831923ae389448e982f31424484a6054019af247846089739245638145b695d1260a692c18c8f9f18c25ad4baa8d851b365814aae940123ae3892890d12128095ece3ac894111e63e1480b51d78516475cbd94f9fa882616aae8c7592ba2250494f9b2111e6405c7cf8f851f7a3e747b790691eae41cabd9c3bd34c93bd6c468f9713b21ecc77a88a52f6640c277ac283311a1ed43d9875912823e5c4ec97f11ca248ac37d9acb18b2358c7ef8da31a2238146f98ef51af23894c9c89cf17064facbd3854f0aa25eac8f09115227a302497d891d1822118cb9c9a8f33fa4c749908c83255a621c34d96c929c641a47e295372faa442412f94d1265a5774a00955d2c0a366c6c297552d6a3184a969505071648549ed82cd06e5541623194b30b162db4a8294ed2606179430a908d17e964e67cb89d90df66b2c4e997d9050662343da858b1fbe5c3c1199b21255a64e418c8317244164e63ac8941349664e4ae888b70fb25ddc7719016b11b6234cfb988d062e0c647ef89d72442274acfbc31b1f2e276437d9acb13a65fc44eb8d2733ee2634b168d791dea389464192ad2db222945c191e1139e52cc4eb922f1a4e3e5c4ec922b2fe231642c58d631fbe368c68886fb36423f8ca68973933fa694cc4393272da64424c38932d325635b4c0996b518c21acca20990b1f4e534c60459f79706273c6bc8e511f2e2764915858b1ac63f7c6d186fb1be6320c77a8e2533ee478491782831a223814d908fe32e7260bc8e8911505de41943079a5cadb35034c9f4ef582a23bd2910d8af1e764882c46c6fb35966234b6c92ad1f2e27644eb9acb0df63f7c2c58283139e48649f589d705063e5c4ec97f10df66b2c4e997d90b16692cb159b21364a5f0c05980c1016a5794bf49762ac573e5c4ec8f5b274a1a6c4c688a52d9241a43ab94cf0e7a58acc8f863512222382b6cc9d3311a275c1418f9713b25fc472886fb35965f642c58df33496320c95696d936426c94be180b3016a57942679762adb33f7c4e989d70506273c5c196d91af26b2c37d8f9713b2162c90c93eb23c248bc693922b1ac6368c6888e051ebe) (q (ReplayFast.packedGroup 6 0x54a44ec99131fa960764e78b8329664a1cd3091c1362a36146cd96051fca6074ae68d971b0235b4c1998fd099a62bc5b6940d27b63edccd59411216568d67cb91510a0a6234bd289d70df66b2c4ec92ad1fda16dc2e08fd5139d6236c4686f5311a1a7c72886950d3a6b2c8a88505346a498c7cb877112821bec33e8f5b0d0619ac818913d23264f2448e815312564d7428289d3315e2504acb87711f8a46f4b8b8759243a2764266830d241e491c1198ee9248217b490b89d313b20c348c786b72e4d485e90b87cd0f3e1e6ccfa92af0bc23edc1c380311fb64e6495f98c706b209647dd906d2f414d764e78a7127d64d743b8891d2b2e63ba9aed35d2eea56d4bd958ef93b21334186996b31de636abd0c08f01d56236d6591510a0a68d47cb877112821d6490e86fb0cfa4ab4335988d1fda16dc2df85bb2f42537c3418153237a273c89e93c92b2e24744958ee913a64f3c4d393ef210e4a7c7ea89d8a53f4a7c9d487550b765b342df913d0f4e20a495e4ee999062fd4a7398ed351e51046048b85250e616c90f98871f8a273c6d1850512821d644ec84cd1be638941868d791aca381490798af04663ba49209983139e3f544ec59839a4a4c9c8849983139e08cc776974f1e35660eb699871330635b4c398d2f1a326984bc592c5023a3f9cb2e8199218568d6d1a86f50df64544282867d1f2e68d434e869f1ca21a5462c89d32e2e349c4eb8df3190638944ec830d1af235947028f5b0d0619ac8188c0917ea63b48de8fc5288262bc0a994e7351e535cc43928f22124ccc8a89a350d2a054c4e998af0d3a40c43ab8fc51eb644f437d867d1f2e275c4ec84cd061a483c1d09913326a5b344349adb069e0da4b72956d04be4e64b4b92bf007a4272999c9cf170652ccd3892871b4669848e09b151b0a4cccaee9b2117ea51044eb8df31c4a35944ec8fcb283a660c6b698332e066084a0693db1f6e08949be9411287d6c86d9098af13b20c34a069a391f6d6c8635b8b6d364263f492694a2a87f0964a1f5ac3b1d235b28c7d18f358568d64eb86fb359627649568fed0b6e17047ea89ceae733044b9c5151a2a216ec34e9acb0df64ab28a8d151346a276c34f897b133a5ca29e7c9d3134e4f3ad1ac9d9346a3e5c8a897a51dea5c5c34f90fe9deb4544d1a89d91dea3e5c3b88941114a0c34bd29acb0df659b41de84cd2b124b2cbb189a9279e67bcc885a35a2a268d4b8c89d71dea27647cb9acb0df60c341e183c5233e617cb8b86953496274cbc685b73672275c7e59940b0bf27644eb9acb0506617ad1ac9db0d3e25ec4ce9728ae3345444ec9719346a276418689d72d960a0cbaf56cbb5961bec9565719ae2e1a7cb8c5151a2a21bd48a8869f13b61a544e9971713b20c34b6584e709da1a6c7cb90ff2d9a692cb8c83c5078622ec77a9acb0df66b9c3ac8941202e5ecc48e8fe70d0e4a9432a935325c227641869a4b1f2e6b2c37d978d233e6ce2970d911248e08cc9708f75242e5dd47ca879f2ec13dd61e283c3061a483c7ba95e51e763efc86199cb36196b9eb8b89d90d3e276c1869a4b2e320f141e1869513a63e5cd6586fb13ae5e348cf9b3913b25c5c34f89db2e32275c7e59940b2d71eaccb55b3993b20c34c7a8383363e6c6c97297df1fb66c84b9391491f7a1794d9c594193b20c3412d846107060a0ca9f9b1b202a41647669941057d6b1e70a9ac730ca0f547725151a2a23e5c37d9acb13b23bd4d73966d13ae1dc418684cd077a5624bb190ff222e26a49f793cf210e4ffc9729785278a56ba8a8c9db116a44fc81857858df64ab2ac4db13206159b6b3692acb5cf3bd47cb9acb35ce5624bc2915135ce3bd4d6586fb255a16fc89e867d0df66b2c4ec92ad1fda0c34c72901f246e692a80fc6fb35963e5c95694df0b6e25043b8891d125e24ac4e78fed315e1d6447497b311e6407cb3d92e525e5407e7cb86fb35964ab42db8687139e69f42df8fed315e407c2af8563268a40ac9a79023254a1afcd6791c71f5a5852d67c941359e4b9497958e5a02a2762bc2d78513a6269c9e793ef210e1dc49ff92e513b20c34c728fed2409639637d92acaf0b6b2c4ec828330bd56264ed88b5227e40c2d73c9d913ae6b2c141985f8df6503c9565151a2a2276477a98af061a6b2c37d985f05265e342db92acb0bf2764d6586fb281e4ab28a8c9db116a44fc8184ef593b23bd434f89db061a3e5c34d91510d2a274cb8b88690b82692cb8c88bb0cea054cc2f9ae70b82276cac4836b2f0a3d6cd3855898b82276c4ec830d2d96139c27697190786672cac489cf1eb669c2d73c9d71e7e464ac2fd20f228658647ad90312d4e1d5c4e788e90466617aa94c8a52a5167d6048918f0bda5b5494655299eb654a277ac5c135961bec956588d8b8219f47ad91929f2f3e5c4ec988d2fe2276ac46c6fb311a1a74d6585bb255962367cb8d63311a3bd4cfa86fb35961a5433591bd1a22320cd7398e5170a30246089739351e51045fa928730b6487cc4394e32212054c33e9057116e273cc4285bf1fda2764a448e510a0a389428084fd1fbe368c702920f1af2269c91590690eae52d4996970f12825e2cd999b492f664b142308fe71be6097ca1c95dd1d824a0cab0819b032e560c68c97551b0a366cb02981d2aba57347068d9726823604a4a8d6d1c3a) (ReplayFast.packedGroup 6 0x2e0ca48535da65e573caee935ca5eb506c97a51b18d6246c2999d89d312d65765b6995d1399597633a89d4a6ab137c9aa557f9be627646b1918d1ada4cc46c095dd30f6581487397072b9e4cfc6c68d8f2b7e634c42a957f20993c6e91796acafc35e8cbf0544798862db49809845288e2732ae1d5c313a9465679592d2ab8719d44e84ef9b0e2601ab8ad5bd2e2a5aa2acbcd6d2b2d3b0e22a8169006a273401e8ec30516460c8d08ef92b0a07640e98fbb1fb63f3412b91a307d2570c8ca88712f013bb6cd58d6cb30711544e983b52d76419a95ec58127c56bee0fe927ea6bb37e49ae56f59a4a275cbf796f530ba50e2ab3ce1528aa0f647a7c1ff3351511ea238f4f2acd45368a69afaa92352cc97a588d9bf63e7a9f7d8cf24c667829aecf9f2c3a4d72a15d42b27de6234a4895d6a81b34944eb940d25e94ea68ec904aa53f183cb93581db03a67829f7d185285540561459014a28b27641879144a5db4cfca99556798865c0cab392eca3e75774b0291f2a857315c63089d32d6a50acbf95ae9a61e6ba28f9d7072b9e38746fc8e092aba47cab03c3bb08fe4eeca129606b43f276c3f688b5343d4cf69a1933cb1b7275c4e79ab52ad94e66b029707265e573caee8df9267e382470f9398b19b5c1c70e9307265e573caee8df92c3a3824c6656b19e424d94b0296b0a4fb4fec93e55b59c4a4c1ac26c2093099454e3f59152a60b67b4b5b5279860249e2b58d6b126094876991921d2e5d576eb569b05243b4874aed581db03a4d8a873cdf321cd4c166f99304a79b1c4c9e6518f899a56728b0c46122c155ce6b695731c2a385c21d93312bba3604c3d96052e0e4cfcab998d31c2e43544859af93476463aa74c47f29d15dd6119819900825c7c86158efa0be3b92bd0c8bb076e52da98dcd792635565e9978f21266e565a9aed34326b94cf699e90d4a2334cc49b1933729ee406a9bac75926e94c16982944d260e6be488c90d4b2975104ca552af9be63604c3d9605255e5c1c6fc933f2b9e634c6c7904d10a655fed7c94552afd41b6d7c90d4a733634c9cc5573a6623604aee987b303d637ec6f95732c25478ea2091e2b03f4cecb02981ea1cf37e49575807a65a504caee9806a7334e64826543b911e50ec87358c79ada4c6aa0bd069282d4e669839af8a49b493488a94132b2d4abe6f99305289a4c1cd7c904d22334464cfad33f2aba436c702518fab9e4c1c6fc944ca42f37e49824ee99a4a275c99393c729c5514e3a99452a6374cc46c095dd2636565e99d960526865c1c9aed0d51c3a4cf280dd33b2e0e4d0c70e904d267b4c1cb965107a5fa366488350399b2e40e2b0ed61d26793e7eb0e8e0eaabb557499e5305aaba383ac3dcd871b394cc66c29330a63736146ce52fba5f64c6a98ed2fb26394d0e7279342ae5b393cb9658d39ca24d0a986ce5126196be6728972ca49f3f6c92756fd915e5bf28b1d16313b156aead589d0b4e316e4d385ae1b5c23ee282ad05513b55bc6b789af89d3f3a7cc6955d58b825752d94db2913b541fe83f89da9e4b3c944ed53d1a7a2276a943d28713a9668ecd189d4a4eb49d44e8553faa7e2762c00c50130016cbed9789d09edb0a0c7b653c19e8a4f02c76d8ed13a94e6e185939ab19363244ea4ebb83663aea9b5c67513a9575e98195d69e1b06cc78654db8776536a8c6d18d21654c0e8239302ac9b52e4b265751911e5d42d6bc7110b6e6b5aae6c66b29814f3e4e989a7279d4dbe6b292f526de4d8cae6936b26d24be4d1d97b31a4d478e8f1987ab1d7229448f893b123961de884932eaa7b1184a9e58ed97ea63b481e90470e1e61dc5c25287a50e63ac9805877b0ee2dba950c2cd1a4d65eecbd92a0b3471c649565955b2aa275a838c9d3026641c2cddc5053375635e14198d6addb1184d7e96ecb5af152c3089ad6abc70e0c18690152bc6688ad42c38335096c4614982972ad95bd669289d7170a273cb7a9b10accf0a7c173588393b641242699882b53714042769a9ab423684430f96669e87276c1868f42addb5bb47dd5313a626668aaa6d30f182255349828f9f2035464e8cc98fcadeb5fbcd7596f5297d6136c2690589eb70e2427e8378ae5f4c8cb9794caa4c72e6c3138b98b5730534d5c5733879a5cca859cd2513ae47047f550efa0b243bc7dd54118c2e03aacd5cd1b1a5e623ab46c4cf2d1950369e39480b2273444bf7581d9e9a5fbad75cc6f35d631b27aaceb51d665ada7a6cf4b1e9a50e27a9cf531eaa50e2a6bceab1d5a5ada933c9db114e499a7f5d871278e5d529e7d3cf1dee3faac03d6051ca2601aa73d4d512393fe6ad38ff8ac9f593c4e75917b22e275a799c473078e6c22a94cf9f18c145469b49af7b1b24d8abb4c9412ed15946b289af6b6130544d84589f876e5b0c2398455313d503e141940e9f2f5d3c83b540393b62674a015a35b46a3e5c8a885bb348e40c2d1ad1511f2e6b2c37d9a47255a1a74818588db20246128a8d15113b61a7c8d387f50fe640c28a8d1511af235944ec8f971c0a483c18685051c4a320c33e988d2f4a19d44eb8d2728823024d1a97170d2a1a7c34e89d318b23944a9496cd1b46605c33596191e662fd4c7691bd2062054c8a194e7351e535c7e28195310e3fd49479109265a60748a885051f2e623433e9a350d3a1a544e997a513ae)))) (q (q (ReplayFast.packedGroup 6 0x40f4a189887251e44244eb8c4b18ae349cb699b15265e57744e989cf2602511c7aa97f3306635bcb5852f180fa0c8cc825055939a275c4e7912b13b6415497895c32e9e52f44e989d526ae34444eb912b13b641544e792f113b248ac6b195c31df25d3ca5e846119064f9c7129441023a2fd44ea81530cea4ddc60490e6a6af2764bdd9a47206152f64e783a1297a4c52873cb6d261e310c99c8b85207a4c5ca189887251e44244eb8d272da6312c62b9b15265e274c89589cf1c0a37cc9808f55288e5fccc198d6f26ca3c849dc93372e0e439c99f903931a64354d7c93071c3a61948e8941b29763d3497e5055a256276c4e795c31df2320c4eb93e71c4a2fd44ea8b851886273405c80bb262a57944e98c57245e4154cf4935713b235e491597bb2afe691c8184ef98cd62752abfcd631a4e34445b6930f263a4ce481e943126424c9c8848e051be6621cabf96d31c2a3be2abfcd631a4e34445b6930f263a4ce481e943126424c9c8848e051be6621cb699871300e385c48493a92afd64066219900b03f504cc32981e9e03118408e84cf13ae096cb8599e907d24ccc2538f0130c201f40a9980f006a5bb2c80d9012e294ea681e8c4b16da273463096b530526bac9d459d39be661947fa9806a257275c4e783a10506275445a95c32256274c119804d133a674c4ec87db27d25ce408e84611db259e47e38ead1d5e0664177803933ba44e4877875b2c32120c23680fd11e623a47f38f8520ea20d485091b32cea19ac83e567988c204744eb83a10506274c119804d266606540fe812722e659e493f8f2f31e258bc113978f11e61d6c89290a7090652b2999cfbb266653c2b9cd717035e469ace9c99d13ae273c14199d3116a3894ae1912b13a638146f9825b09be0e0cb9c811d28821184cf494d730464decc0883e930f25e041768c832d5e5c5cd0a913f25de46d43fa9ac71aca4ef45fa8d7927dd5abe08e84df07d2273c1d08233009a63c476c96f71f76089c0af84352bda120cb575739939e44ac4e990490706137c12d899d13ae0e8414199d313aa22d47128b6d261e310c99c8fd918b2570c6938df3263a19d4604973918963184ad8931f251e0474a20846133d25d3c3359adb07d257945fa930119066cb4c4e91c11e3660cc68d972f29ca047426f99e9133a273c11989d7009a1fb43bc9a151db25c7c76254e59b465394b8b9a15227e1fd481854e5a882047460484df139e08cc89a89d7009a2e147028d2718863b64a729333347e4c6c8c8842f086a35bc1139818a667275c82c8fbb1e26676a9f7c9d716da4c3c62193391fb24c74c43931f251e349c4e9913518b22e1481e8c4b18c25ad48e08f1b1a223464c09972f2662273c4e68d6d1b0261ec99b933b26864354b9693071c3a5c1c9dc94f727de4d8c81f9332b3a744ac4e995c313ae0544ce996e0b35b5d3cab64edb93b2273c76d808f01060d941a899ad24b13b1626f89cf0466275c0269241116a0474b50891d08c63b1412c83e91e263c74ced4ec593ae273c0268fbb26fe3b1486190a71fce1d6c8655293a5262762b70c8b52b86275c08e89cf0466013423c84572dc20e8414a90f9336244e4d2b8ec52a4e3b6c92383bf33aa3c1c4ec96db255d5d66bac9726a257273c4eb89cd133e275435388b5225617042df85bb1fda69f4d94966b07425b92895c9cd2b862754895915ca4df27647028df31b460e0cd63931aa2bb22d4a809b070fea40c2895c9d7139e0e840a984cf08c2275c353811d139e01348958ffd255a4f0c99e979502ee00d4c1c958522ba65a493782571e266262895c9d734ae4dac89599d3116a267cb2e87db023a11849bb84cf13ae273c02682832e9e60e4a19565d899e118408e89cf009a276412d99e9313212bc258965d1db2695c77f937720b23eecc568f1500fa603a97adadf1f6d50ce76c89d728665bb497a8f6704ae0a8c9bf90a7300a430a895c9d73456133c4e78461050619fc33e9ad913b2096ccf4830d0706600c2549360b3a70a14ce958d78742635a76ec9d933e258f2a77d4ef1dba44aad52cd8d1b1e6a947fa833d1de2120cad552939e3e09649494ed9a35e568492c4edd9dba3b640e856e5b1ae2762a19d61912864bd64eb8ef120b244e2a6bc46104b64124cf89904b16f62dc4e85afb88766bea8f9cd7924565e4c99894131b02368c8f952af8fb65842b1ec9d904b60e0ccf4914524754c7699c931cb4cf0dfcb14967531e155ce7028df3231a55caafbd455222a561411495f6a67b08a437f816eb5b70bbcd6d57ed8a6e1e54bf690d09ddf3bbc35890d12d9a5f72a26d6052b9e5c1c6fc933f289a4cf27aacb851eaa273a7a5c59b249d631e7028df31b1a363cadf922b10a651546b298c6a7330e0c8a254239b02508c7909398a52f097c7ed8813252d559e12d8e151c2e559c21d890912163d2c7de91a31f924164d335239a47258f47dd58b58742491c88554e5a9ca559a90dd717035e486ac7fd8ff07e203f48c04f55a88e3d5291cc9cf01f248e27aacc4316da2734bf78f551ea63f2cb0f98b4aaff604cabf54239c0a3634adf922b28464abaa37c20328dd3d5662197ef1eaa535cb5b972325e965be6f9933126c65774cb7933f1bf24bb4a268e0926d250cc6c68d8f2b7e38644299454a9232db4a4889ccb5b700e4a9e5491939e) (q (ReplayFast.packedGroup 6 0xe0c12d981105d60bb476e8e2526f61184c3c89d3263a4c7c947910935b6137c08e83e933d2276c4ce88b5296638146f98229044e088cd0181652ace3d3cb3c8bf51af23eec5c196dd086a575c80d94ad273a3cdc8b956abadee5c5cd2b96ab25de2fd493790471ada312c8079812b34f570c4eb98572232274c4ec828307066b6c26f8461023a669cae189d72256615c4e689d50b6e44644e989db229e368c4ec828307066b6c23084df023a096c1f4899d190622d4a598b6d0452089c1118d792b7e45bcd0181d5204e3f6c0a881612e4e389433a8bf50c223024cf09480a04f275c4ec828307066b6cae1912b30ae27344ea85b72232274c08e846109be096c1f48227044656fc8b78d790452276c8a78da31aca2db49878c4326723f6498e8c83310e4c7c9479109226a3164cf4899d116a52cc7028d271be63d3cb3c81d51f764dfcbc78b831fb63f2c8f197271896183c30891a318c267843a896b5265a409caa3918d2bba450c926804b2c7a3892cd3d9a729fa276426f811d334e275c141838335b6118412d83e91d6a10b4949933306220e6c1cf83552e72476c89154fd9f76695c0a99396a24763c48915a0393b20e0c4ed899d2e2e680c0dd92ef336556fe4eb82831d6a3acc216843326660e6c1cf89e4a2332754a3789daa037274c89a96b5302635b46c0987b26624cdc621901b22324ee4c4b95bf29f9631e6f993312bba3814c638d6d28263604a26585793ae48bc6938b6d261e310c99c985717ea411c6419317264e50c4c438f5513a644d46258c5918c25ad48e096ad2b864f9c7128283337244ac7028df3139a48acbfb981326464cbc6bc9413266e3d44b7981ff040607f4c85905928aa4cecc6990d535f24c1c70e9707277236046b68d6304b60e0cc0856f39ea237cc4eb922f1a4e2db49878c432672615c5fa904719064c5c9939431310e3d544e991351896316463096b523825ab4cdc922b2fee604c991932f2b8606bc2678d7928264cdc9f38e2505061184a20912b1c0a5bccc3082291fb64bc46bc8c8313a644d46218b6d208e312c62c8c612d6a604c91589cd13aa16dc43387d7221e19d4be3911518124cec98098d3313a4354c4b9af91ade624a978cda32ae6358ccf892f09ea337cc70299b92456275c9178d2716da4c3c621933930ae2fd482394311906621c7aa89d3226a312c62c8c612d6a4704bfb98132646570c0d7811d1af2504c4e6912b13aa3d446d196052e0e4c5c99396ad265e4cdc9f38e25288219d495e8c0922624c04422989d312e35bc6c098cd2b9e51549768f4f2df13d462db88672f221e2c95e57f793aa275cae1912b2f5666e4915922f1a4e2db49878c432672615c5fa904719064c5c9939431310e3d544e991351896316463096b523825ab4c5781af27ce38944e685b73456510408e84cf1c0a37cc43897f71b4635e499695dd1ea266e44e6912b13aa691c95e4f519ea2349c5b6930f18864ce48239431310e274c89a8c4b18b23184b5a91c113ae0a0c91789cd30e24c8c6b19833061a0e0cc4e90f72db93d46a0996052e0e4cfcc6990d535f24c1c70e8f512bee1c049d8548193ae48bc693930f18864ce48239431310e274c89a8c4b18b23184b5a91c128824c04c4e98332646504cb029317264e5ab408e8e051be64744c668d811ada35bc6b194811e9e59e45c14f5593ae570c9f38e2505062db4c2b8bf51906273489589d5337251049d48f552f76269cb588da3297a35e44eb922f1a4e4c3c6219339208e4c5c9939431310e3444b6996ad0506312c23084cf0cea40c4604912f2602211cbf998132ae6358c186838333e24bc4ace54bd8b3a269c78089d50b6e118408e84cf22964de40a99585257a5d0cb1a92e526655ac64ea97bb0b6e219cad397909eab2734cdc89d52f76691c8185b1593aa16dc8a5937902a65614cb44f0193aa16dc230971730726afc0a997af806a5e52c2bc66b13a966e64eb95c3337219ac4ea59b993b2118408e84cf061a0e0ccdc953f2526053c01a9856b03f35e46f98ff5303d43363fa90ccb2530a0cba79928a92360e401a84610b6e60e4a48814f2f29508e6f993312bba3814a115723939a691c95e58f183f663c27e6c03d2ced680eb8b91a11f7e680a8b2d5c122c94af62db867f2062434495e546f8d4e51f633f9a02a9fb53f4c4e5623939a21c4ae18e152bee0f4cb1193b1007a51f27a8c9cd10e204742679a112bee164c7a8946f2761508e6b69422a9235c5c0d79abf13a54c16bf7930529214ea6230811d02a64dda81ecc43170a40f46258c61139e2db49d496b530523f34b9198cf209541564ed80b9017661acc8c512ba256276c4e789d72b864154ba79a2b315e55b282ad12b20aa27544e695c313b6275c4e7850514b20a0c4e9974f2f5e66e478097bb348e40c2780cd112f7648acc1c84612882389464184cf02a619d4335867f0cfa30245fa913d1e02358cd8a8da3069e569cd70825f323a603c15e9863304a4162780d74f3072275c1418a590742096c7809625301d66e64ec993104b60e0c8a295e4af5f276c4e7974f307268ac230811d13ae0a0c52c850109fa0e84267804d01720d34923980f2bca3cec7e197af04ae4b4cc9881231e5a66e4bdd867f321166e6cf18fbb1db208c40c099b8b62b37cc5b6930f18864c748229339170a) (ReplayFast.packedGroup 6 0x22d480b93e91fce0fac12890fd33224ed47db8fc1206142d6282989f1ee546665c289cf30e6623c8cc903f216946264e98fb720ee02448c481c32cbd460e89595c3139a460ca0f89d5285a4af2a0fc77108c204744ec84df04b60e0c9aa99e907d222ec0a9894113aa19ac9bb888f0eb22674a1393dd2f66507c3fb8ee4a8a7223c3f99452a733276412d9398a307570c89589d52306480aa64c9d3026668ac9c45203939a273c90188710ee25d3c23094c90cfa6884b4e815320624344a6387ab1f82455cbca82b1320a469a901c7712e9e118408e89d904b60e0c90191452bca19f4d10969d0f4e3bba8c1d5c3139e5d3c8c188bb2c7a27541de924913a6515491d8fc102a2118408e9377225653244e687db133a64cc9f491b50b7e5fb40ff916f04ae4f74b785183ab8644ac4e7974f2c7a27544e694c9133a40c408e8fc10d625eec8fd89d323064e9aa2ac66b13a954ce35887f524c142d662189d318b244d485a50878706417c1bb5a2db45a412a85ad6c12e0544ced4989a70eb21dc44a0891d2f664b14495914122655e662db9798a83f507c85a90870a961f0aa7dc61129f55e663889798a5c722d4971994d28755d8e28283bd2ec56bee08e819535f563366b68d811be63814b838c4316da2734ae798cd2a664454a2a936924c652ecd7b5933a1a264ca895d5c3139a275c895985913b6133c1db91a913aa55dc4e9811d2d0a5afc211842529221404780866b275245848d695a12b0a088c9fd94ad2c524a42a48c9db099e0edc08e96bf276e68ac23089d729224d1c992831920ee0ffc79d804b1d3e0d5cb0351a9a25661644ed84cf076e51144eb95c3139e04742309a2b276e47fcba783a1248e46a4c1c9564b0b32734ae1912b30b25c34b4687db2fc2274c759973913ae0e7c1cd83a125ca2754b86968d2fc2274c96b81330fb616dc230847f1f1e3ff4116900104ca0b0cd2f822d09aa136c9ce964924f9697ed2f8eab0332506401c90ef0c2e494cb3a866b20f9697e4e992d722de3eec08e81d9235e089cae493fb081a5afa800c9d72e1a5a343ed847f2002138cd2f5001a0022754bf089d325ae118408e847f250245bc7dd81d903aa6c548d7822700ea57249fd84e90cea054cb5f96491d6e4eea7c7c9d713a65a344ea8f8f05aa19d4d974f8f93ae11fc80089d325ae04cc7c784e334bd3e3e230811d25023e3ca414eb3ab8644ac4e6985913ae2754b86968d2fc2274ca6d85b70506118408e847f1d665c5c0d6926b24d2275c1639607133a47ea934d26920a2099c0a993a32f5e4682828c9d50cea6cba935c9d708fe49ac854826720a13aceae189d7050644ac4e6985913aa5c34b4697e113a64b5caf78d2726aa358c6418b6d261e310c99c91472862621c89a8c4b18b23184b5a918d0fb648bc98b93272212510408e90db1be66c545fa8eb31ffa08cc11682352dba6274c198d6d23e6138cd2f51f393a607fc2db89d708fe56148d782272786572435786b109d247cca56913b24d53ace4e695c313ae44acc2c82832e1a5a34bf089d30266615c96b95ef1d661f6c08e9483235e138cd2f5675acea27942749a26a00301141779000a5033acc21382571e3e4a02b03c9d7050611fc934960700964f7c1f55b158cd62752bf0c9d513421a9c33f97e0ad1b275c1418461023a133c1db96852d1a47fcb5f9b1513a646040d798f130ae0e6c1cf93fab62b133c230811d1e026c52b86c9d705062754230811d08fe273c026970d2e9e6ad41d0966f227265d4ac898db029a52dac6dd8db1f6e274c4d097a10d4e47ec8b083eb2d7e53bcab2807505460a7c20182291dae0ddca57924ab0af3aac75695eea2cb274cd23916535b1536e0a694daa303274c099847f099e0edc0d784ef230207fc9bcd1af2b9152de3ed94b713a965d63ed89d5248e0534a5bd4db276e274ca5b97bb32e96166895935513b15066211845b28316a864eb9aa11f7546068c098591f7552c6a58937902a6564a895cc432b8644acc2b89db228e312c64189d513ae0a0c45a8461245e38146938df316da4c3c98e9339139a267488c87db245649248da89d318b23f6435886af226a621c98f928f2f023f1cbc98da330da3894b918d112c86608ccf18c612da6358c12f94652d6a5ab4c38990330264454acb5781ab86275cc2b89db050622d44ea91192492274c08e899d0fb64fa48da971731e21184895978116da4c3c62193392b86275cc2b89db050622d44ea911924923f6498e8c83310e4c7c94789d3023a26743ed93e9236a5c5cc7891350d5e1ac462c92af139a44ac2db8461245e38146938df30452089cadf916f30923f6cbf68d112da65eacb568fcd1ac661c4cd38975139a16dc8e89a112f8e4b6440085352ced669e8f98d6d30265ad46308c4b334e411abc0c1d922de095cadf83e907125c8cbc0514796da4c3c823994b228e2fd2c36d86d3615669ec368bf4acef44c48684fcd823a0e0c4088fcd26f55fb6b8b89cd10e25fb4b3b55bf84ae56fc1f45119b0ae276c4ce8c8313ae0a0c45a8461023a48bc6938b6d261e310c98e933913b23594cf4838335b644644e98c591fb2621c98f928f2212669c6888edd30f25b4c71298712d56275c9178d651a4e320c5b6930f18864ce4ae1912b30ae27344ea85b722323f64c4399a71a225b4cc38828313b2))) (q (ReplayFast.packedGroup 6 0x2734ae1999113b64ffc4e789d522565d3cc8297491b4648ac81985051c4a29645b6930f18864ce45fa90472862320cc439317345651046f9918913a63164c5782332ada40f47db92471a4a3ba4c129049012247046b190952bb63fac99795dd1c0a4c3c6219339208e50c4c438b85139e35e4c0f9573319e66ac81f989ca31325043ac89d52e9e6414d158461023a5eec8c488bb078a57949629247304a5c7c81893a126be6d228c4d7bb3012097cda49030b20b11844ec939904b66412819d99113b6570c4e7999b2b8666449ff89cd2256276c4e789d5206638945b6930f18864ce45fa90472862320cc4393172e9e68ac2678e053232274c62c9011315e4c54119956d2092024481e8d7920aa58049cc9825231234947748d63212a5d249c2918d2212368c01c99d2b3373e5c9a3591993b65d3c33f9919061a0c6483b89d92bca4ed4bdd913d1d8d6466c8c93992e92666a819c9cf2e9e276cb429a2b08c204742679b0b077a40cc0a89b0925a6495412b96ff08d211dc796831920ee2794d188ebb073a06040c18ed91f754b8e2db9abea3975d3cc1c5ab38cd62752902d57713a53e5e9db8f96afab3ee48c397d4b337276c267925507864154bdd89a70eb225044ed92552c02666c90253ff8cd62752ccdc8f329265ecc97283a1230e666c9ff9ab32395664689589cd33224b8c3ed97a313a65ce4ae19a5708c23b740a993a09dbb2734cc892e313aa3b7446092bc9dbb3b7486d8df322562734cc892e32b86695cacd8da316da4c3c621931d2306344464190452672451ca18988729c64d546b19109245635e499695dd2f46274c89a8c4b18b23184b5a975528265814aae8d190fb651045fa89d529664d741198b832dba6274821988f1ada3604ae78df91f3e4544099888f076a42d4b5d908f255e689c271840128514546712867522a24db29aed4132c0a274c96b93551ac6510408e8bf51906275486d8df318864d744e992d708c204741da998323fe26747dd93e9235d4d76712867518124c04c4e9043311e35b46c0935d099e0edc98c91af29b15e8e4ea97a328a640c2b5dc461076a6c2cb5d50d7b2ba5b02971cedd26aa276276ed9912306344489595c316da4c3c621931d2672273476e92e313a631647ec9135264222d4acd8da3023a51044ea8d79111e26743ed97b321ae67649f49739287a42847e397d717ea411c62595b118c2538c7618e25190619d4b5a8c091a324c048b49b05313a410cc47921d360e431c25484a12d7e57240ff93dca18f37cc89589cd33223b74acd8da31af248ac8c18d1116da4c3c621931d26724b8c7ec93212b86274c4ea899d0fb6223c45a97b3287a5f5c5fa9047189656c4a71913518b231847618c832d6a34648b49b05265a577470294410b6e19d46049301313a410cc47921d28265814b83933f1c4a152cd1186111282431c7f397390eb26174d158fef315e37cc6d1922b28265814b839441201a64a46b196f51ada4d94cb74fef97063fbcc6684a533d2358ad83db071ac6631a761d9911dba570c97189d313aa26743ed912b111e22d4bd9943d2fae152c4e6861121ae16649f487590b6e04744a081511d8608a433e92d9230e3da43e157d7939a16dc37f97d6b60f67a440488bb255d5a7e21c9898a5c7664476e942122553b7670289cd332252cc8c18d112256570c6f98b6d261e310c98e933913b2359426f825b1dba389445a894125c6274c62c8fd9226a4c846bc888f0eb2267486397b3284e3f9cb4f9b07128222d481a96450f023deca1d5b0797ea0474a20846113aa6c1cd7d904707d22e0cb6e9a3b297e312c21c89092096575cc80979b1f0e64dca718c091ffa3464baa9109301a4cc4a099043311e4cdc6b68d8127725c1c99f8c8326de368ccc787ed2a72685475593fcad3f67a44ec52e3a25625044ec838304b666448c192e3111e1d642a797e50f0e688c3e184612d3d3b768c1828b1db96646ae189cf13aa047423099911176507c9aa8a5d07722764ba793bb20ce507ccc889d526aa27641db88bb0d4e26848da506793a608cc09991a10122419c83187db27d20fa412b86752eea45baa0fd9911176118408e89d5139e44acae1974f283e1d644ce9b070fb64fa4b9e89d304666854a1390171fce6becce084a534f56706a99815320624ddc87e99c12fb569ee83795e4ae7b570c89589cf13aa6644a0f9b070fb626743ac88bb139a1a9cbdd89412f665d24b9e994d34f612a425783c5230e491cc94920525ca3e72d83c99d2e9e22ec230811d13b24e6426f825b2bca0fa4a139017360e10ec21c8fe713a608cca648153274153264e989d90706096c26f93dd2fb63b943fb9738b60f267cd8395332061507e33589d4b323273489589d533d227646b195c308c204745c289cf230634446f98b6d261e310c98e93390fb648accc890db23fe5d246d18c83208a507c5fa90472862621ca719109299267a44ea89d92e7a570c4ea9991139e507c08e86a7134247ec23083eb04a25d3c9db986b20ee3edc923982527524582a64c9d318b244d4a6d823325ae40f46bc94c91a325d54a0996052332570c4e994db299204cc96b823336165f6cb8b91a6a33338949ae8d811ada466469790431a4a5c0c02683a13459507e33589d4b32367a44ec87db2b86273c89589d52e9e118408e8759133a) (q (ReplayFast.packedGroup 6 0x487ac74d8e929955036c748d6eb0e761cc6b7518ba3165032801d00313a9511ea239348aef75dec4ec57d5a27a5f52909d03113a948e691c89ceac9b0954b26523da47a484ac83c67f13a9515e4d39456aec75d8c4ed57ad8cd62752a99d53313b5683e4ce9a0ea9d353a44e856c1ad825eb29e8c30d27a15e66bcc89ceaccf19f44ea4ea99d463aa2c00c47d30016ae6d5c89d0a47b478c91e4ee9a63e3ba2d7fc3a131e93ce64b7899312d93d2e25584990d4e61bc7a599b2b04b52e48065aa9a0e26aa2959c7a30f3a4acaa87d50f246e6caad99c67f36656c3e12d84613046620297ac25b08c262028d2c67f0cfa27342e09ab5234a3ee4d1e8fc504be4bd2d5acfc10b361fbc3528fb7249e66cabcfc9d9131a5e7a854c9d713a201341d0828321526ad4d87847f276e5d3c92390f71f6e61acc12829f05520a9c1558f392bde4dfcd7f8129046249eaa33c3a1050664a4a33975ca5ff27644c687e125fd519e23f804d28ce099cb33586f8fb622b44bc9550b06f3444c1b58bfa9be62fac27c9cd10e2613ab39d67330dd5a5ed428fbaa20f35e48835b11af6e4af2bbdc07d035a4a52a07d40f13995ae64ed87f311664b227a2d06f1f6d67c614699f0a3c7478cd7453cd911a4f32b2dcffd0466596cbec5ab18b826ac43f594aaa55319044d3946d91fa2504452946ca7e35c0ccf9c9d1181267cac0ecd7930396cbe4e89b2f009651ac9c953a38466596c9d1551792f619f4a8b56f78eb6676a825cb6d139a273c5c194b32095435e60490d713a1484ea209212b3e75104cf95209a4124b1277bc0491ded670e09399c2af0f5e1c0b196f6a2af276c4ce88a712f21f6c96459798fe665e2a7dd4fb139d65deae7997734314a7e94f89cca8af1a5436d864128ad69ded3b89cca53f161494f51f993ae1d644ec91f9139a21c42c586fb128219f4d23929b216241a4c8496c929be455c9f88799104a4aa2bf3c7712fcd53764e686fb348e47e4b649003139e162ca6e8f451f8216ecb5c977b13a2133c0a998af36225a5cc9f9906a9bb691c8185003ac2e40c2bfdc61d2fe94fb633e94deb59b27543879accb5534e1cd54560b8cea5c7c92089cf07420c344e686fb017202ec92395e51f8a582c818857f27da5fecb9356cd8cfe19f486289cd0d3e1bec2db90e920625b344e690e920061334a6e830d3192668cbee95192792097c4b8933513ce51dcc5c997f11024a5c3cc997aaac327344e783a1124e229433f86fb0ef268dcab0857f2eb16256c4a89d4aac319d44e889cf04662474b17971f025a6c4476dc3a12d4168669b29a18b24f649cc3d5895af7640c2ce1c11733854a56c309295312a4afac0ed3b9303a53da8fac04d04660e84452949b23ea3b6cab0971f2d4204b4a1257bf914a2504bdf578991fa5e22981cbf52606310ca159136a7d7273c44393eab3232734ae1999113b61184d1591cb13aa16dc9ff9717035e06d4c1c89d31e7600d4bca9abea7ff570c0a9999113b6570c9ff91ab0a02666c4e98461099e4e84ba892d326f257240ff916f2b8666444ed93ff139a44acccd91ab0a0211849d09751099e4b4c9bc920514b244144ea99052e92368c9158d790a0a38946218b6d17ea411c625930f267250c4ad8931d263e274c641913518b23184b5a961b12823814b429441023a37cc75a82571e3e67fcb4f98992d8a10b47f39a6720de5b74c4e8d1b22d26c1499695dd303e3fac6b1807d25315726c308ecb2b914de623093a113a662bc08e84cf2bca52e401a816d03364de4b428461023a133c12b8f1f33fe6264d3392cca6f345bc9bc937eaea344acae199912396276c9ff91ab14b21404c8289d5093e5d44c04859904be6d2481851ab98862db49ff8bf5208e312c98793392862666cad8931d263e570c4e6912b3322276c8e589d513a6320c89a8c5918c25ad4b0d92051c0a16dcd158461288204742678df31af246ac186831b06325754808993f13b2358c79d8da32dba3efc9159109274262748cb8d1b25a6449c7818e25300e508cb11989aa357274c4ed875912822754d158461023a133c8d5960109da3cacc82969f02a6274c90289db099e46acba88593214225043ac96011e565a547f39afb2e92692cbd9888f0b6e118408e93a124aa3eeca4195851ffa4f0cbd38f7d2f9a19fc8345197911e274c4d484a3232e5d44c0488412142166412b913d22de5ecca7f965ead3f095cb4f5255a142276c267925513a662bcae290553252179cb90928d210a5f0cac0599b939a570c895999127fe666c8e55905ad0a68ac2309399320a64f4c18599b93b6275438885b7111e1674d6b999b2f3258dc33f8613279a46242828ff711760f141db978b22662a14a844ff793b627542db999b111e3fdc26792d333d226a44ec97bb0cfa59428c4c88f279a276c8c4859d111e58dc30987110cfe5e64d6b85b713b6133c92a91ab268e22ec1de83c5135244cca84d5090b3a223ca4997b3282d54264ec93992a1264128c4c31b26e9666e4ed89d534560474267974f333629649d49189076e51149db903329b1666e4ed999b323140ceb128fb6b0633cecc1851cbb322276cae189cf2396570ccc889db27fe273cd158461023a133cb42974f20662964280903d076e4edca7996bf1f6e491cc12916126fe00e4020938504464fecc7f9278a07b) (ReplayFast.packedGroup 6 0x5fc44e694df1f72400c7e09a7513a14bee62c89d3226a4bea801d7cb13993bde1d080bb1ded46ee9388283245e274c4ea89d92fe248ac4e68d631906368c5b6930f139e2e0ca59961723c644f4cfe9a53310e46ec28084fd32e6274460498a52c36400c8348fb932123444baa98772cc6349ca2198351e4258147f2993b19062db49878b83139a273ca5991e333fa621c6b189d5237665cc4e88c09314a2764b0b900332123444baa922b24e248bc4e98283227a140427e90691f72598c6939443306a3c84d29961b30ee368cb028fe51af248bc69389d513b25fc46d189cd306e55dc702593b9be6485cae78d791b0163f662c98fd13a5598e3ab89d113aa585c4e685b70b161bec4a0888f2f6e461cda4966308c2097cb8f8ec132760bac17682f105a21f0c8a19a35032e4fe2801cf49200546ee4e789d923763d2480151bb9af2320c5b6930f170627344e794b323c667f4c439a5313aa2764b0b99091a22538c8dd8df32b0e49c49178c5913a65fc49158d631b463e04aee943713aa27644e79617321234447dc90691be644f44e685b729662e0c14197f12456162c6b18c831b461bec5b68941230e5f54da4891d04be118ca7697570c22183cd7591150cea3024cae95292d6a5d54a0996052aba634c8269af926926374b8354379a4e5b4cc3894132c0a50dcae78d81306a510caa6867513a95536604954cb1fb2fd4a2098fcb14b3164aa689d2b1bb55dc70251bb93aa19f44ec958724e227544e7961719063ee4bdb86751af23024cae922f1ac62db49878b83139a273ca5991e333fa621c8dd8d111a4e5b4cc38916713aa2764bf8922b28826984c6e8b6d261e2e0c4e689cf2966478ccfe988734a63444a71987713a6368ca0996051fca3604ae7961d31a64134d7c9349314a55dc702558793aa19d44e8527193aa19fc4ea89d924e21f743ec9030a4e327644eb927113a6561c93190db1be656cc6048c831b465104ba798af262619f44ea531393aa275c4e685bb227a4c4c5b6930f329667f4c438ee913b25fc49158d6329be598c7e28bf51f6e4c048389a61346a42cc8fc98771e4235e4aee99f4a1b727544e685bb2f79498e4ea95b318124c4c5b6930f329667f464198871dd2561c93889d71282349462c89d313b25fc49158d631b462734931869b0d3a5b2489e918732123f14a6796631a2237cc5fa94412e9e62bc9809a611f6e42cca21907130ee68d4aee90bd170a35e486d526393aa56cc604931316da4c3cca599fd1906621c774958724e2275c4a089d92fe248ac4e68d631b461bec9569a570cfa6b2c5fa90bd28824c045c29a61216661dc9318d6313b248acad98c0926262db4987994b33fa320cc438ee9139a2754d2b8bf52602561ca209a61216661dc4e992711a4a3164bf88da323763444a2191931e4258147f2991313a655dc7025913a792573c6bc8d80a4c737ccaee91f91e42581490b95cf1af2360286dd19321b53d3662c89d316da27347a692632f8e63f44389912a3f32db4ca5930134c227644eb8941217a2e146928c5913a6358c8c994431a221dc48fc50bda17a275aad9c67513a969d6ba79314ab0f275433a89d0a4e3275c4a089d313aa2764bf889cd139e16dca8992712e8a55dcd1a5271939e27644eb96170cfa461a7eed7b70cfa3ee2a89d5131fb95e7e33e979f1f7157e633e94cf1f716aa64e99aa93469639e4d484ef31ce5ecc7de505b9fca4f2284dd5e52136416cafc53c79a4a275cc1d93c6ac870a3c3b896429d47106c751584d93a64164093984d24e16486d40938f32416656af582d905ae6652b21d6432b0e4f74d3a54cba9964cb4a2195b32b7255ecb5a51c9af663e72836d63b2d5a41b4aee8d65267648ac8e453c9a79265ea99fd8a5267e4d0c86a972d26925694ada5759a7566b0acbdcdf3242d60de4ec922b1ac646ecc1b93c8a52f48ac90f519393ae2db4776919330694c3670297072619436ea0999f59b025814ae79217a42e67d4c6990db21a93bb66928eeca86f37cca1b51e9a6c647a2c6fce0531bd50de90b99f531a6413486ddaf9269256d486d8e05286d47a69b4988d26916ba6b6994432c765ab4d7495dd1aca4cec91591e8b5d360d4ae9992735d14f1eb1d93c731d16326c3993c7281941b6b1d98352ba6649c83658819aca60d29bbc11d26ee620279cc8ad1e7263244f35529a3c654a2c6fd3312b6a4c24826983f22ce3862ae9cd792f0547be4e789d5348227542db91ef2ba65c5c7df9abf0ba6174433e98df2d4d58fe9a498352c7d6ba6aee933b35d154668b49871282658147f2983b306a3604ae798a5267e634ca8c904ca0db5774b02906cb2ff5814d0c93c8b1730d7c9149138a66b19fc33e9a70b347274460499a2a793629499f98d321aa5466d7c916726915f764ea97bb0cfa5e4a8e4d41331a658148e490d4b34751049c0506dae0e5574986d30d269241b28f4d41335d3634cb02904d23935c1c9a49af8a8df2754a3789da9d4f19d44ea4ea39d463a9c8e455fb872a089cafd594ba61e652cd745311a62237ec8f455b59c3e56d2986ce1d26194d2670e95b4a66337ec70451699a3645a2c1fce25307d634e71298d2a68738949a153099c4a4c22b56d6ad26615e0ebc19330a2134424998532dad5a4cb2a65d78326594cbeb56932ea43f5e0c997585bb0b6))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c4478fdd34466b5491b85f1350d688e84f9a35344666f279acb85190619acba7846104b613f4280830d0706368cd438f351c0a34945b68c09329651044ea866b17ea4c04d3089d72f4a3444a2188a5261e67f4c4391c118b2609cb8f867f0cfa4bec77489d3046662bc23089cd0df6162c91597b720d240c47608fc132ca57947db8d792336532ca0d98fd278e504cb0292e72792573c6c098c92fde3d347a998e7035e4f4a79adb1b3656073c9cb50e9a1ea274c7d2830d190627344ea86fb16da273c5c194b30cea43a460498a50cfa19acb8f8f351a4a2db464189d50cea302487a89cd296663f4c1d930f23c667f4c4391c1278e694cb0d90e913ae11847d284cd04b6274c18683831b465e947ee8d111aca6c6ca9f8eed2ba6649cb0292e72a1e5fbcb5b81cf272d543ecbf8e05213e0edca874f35a17a3cd4d1a9acb2fb35f6484f50bd93ae223cbf2894108c2096c1868383139a1beccf896a5346a688c85e99bdb50e6cac7e599bd23455a9612d830d213e0edcb529237271a4e4ad98d0593509631617780393189585e33f867d2c2e6cc2af1d74f3106274aa8bc67f2a2d51ee7d2947b1be6320c5b6930f2bc66bfc5c189cd139e52cc8f199fd310e694c4ea830d2c4e0e7c1c193f521ea274cb668f43076e381433a866b18126294b0d940f29ba6412a07cfa504b635e4d7f89cf13aa503c1869627050648bc1c1981125423e946d189cd13aa1bec6889a8735d2183c8ad584f939a1becc27996aad9b1184141830d07062754bf899312d9a6a02a3dcc8316da4c3c7d295e335fe2e0c4e689cf2966478ccfe988734a6368c1c1830d21ea0a0cb1389d5281e35e4a3d928f1a4e667491789d30df658044a18c09314a470412d84cd08c26b6c7a183b71c0a19f4335867f122a63f4c1d963b2f06533c6b2900b2a3269dccf054cfa99e50d2c5ec8a5131a585cc5e9908a7c32db498789cd2966478ccfe9887238261c4b1d8d6530764f84c7e560199062db49878fa52bc66bfc5c189cd139e52cc8f199fd310e694c6d18383061a43d4141962713aa503c6bc947b251e349ccce922f13a665cc3358c09314a63f48e0983b2c765e0c9128d11312e5034c938d811e865814cbb83b725ce38149e45225914a27344ea86fb302e1e4c9129a6d311551ee16688a5128251ec12d9810b33b6674a8b55e3a1ea274c7d2830d13aa275c4a087592bc6403414792372c02274c7d295e3201a48dc146828f13ae1d644a090f5061a27344ea9aa9133a599cd1090c52a696aa6d5492b725ca3a94bad5601899a580448e8463099a096c806828f139a600cc1290711d4a68d4c0a55e3a1ea274c7d289d5139e43a4c57846113ae223cbf2875912820e0c4e68f43076e68d4af192b72b2a42c43c090af324143a64e685b713ae250437d869f21d2599c956918735965d12a8bc69f2a2d3f764eb97e52c2e3f7287ac9d50cea2742979c67513a9544e4e689cf0b6e544a7d2c9d50cfe3e92752cea501724bcac70c9cd22d6638487a4fa593aa3e947f6927123765e7c6f989cd13b25eecb458b85139e1a5491697f12456162c6b18c831b462db4987974f28824f3414183a1009a434c33a867d0cd640c460491bd35b241a45fa98ed1f8a61049438d11351e629cc2d8c57279e621cc1391d929c65ad4c33975527566b0cc3b8f212bba581490b95cf1af236029e6c9d524e246ecbcf89cd13b25eec89e89a70d2a162c37d89d712821d649e6867d0cd640c4d6c9069230e5f54da4891d04be41844368873101a5284d1a97b3246667eca0a89370d724d348115061a94227544eb93cd0eb225044d389cd13b2162c37d9a352f664adc830923310fe5184bb68f992ff64aaa7d2c9cd24e25a2c4e78fa507420a0c9178b6d261e2754bd8870f1812652cd4787130e163ff48dd979f1be62764bdd913d170a269c91697f12456358c6418da308c2510433e866b20625c7cd6c906917ea46f47e287571a224a1ca08985b18ae621cc1394e32d6a5d54c3b95dd248a21b443990d32eca491c08995711c0a482499d969f2282634cc4490d530ce6be49d5963ea48b11844d38695139a27642c586fb248a5514be39841007a6bf496a937f1f92572c7de9a172b453e964e689d91f4a21cc43689d70eb2275493891bb2f626b2c389870b2f3e5eec89e89a708c219f4818918724666d24bfa94152402279c12f811d2576241cc4c4fa5939a27642c589d50df65f1c92289d70eb2250493891bb2f626b2c389870b2f3e5eec89e89a70cfa40c483491872c0648ccda48fa52fea097c7cc94a12f655e7e4e6968b139e2764bdd858b0cfa57e48348fb9051e461cbcf8fc513ae21b443983a1009a434c7f680b9248e5ec479d8ffd0e1e1c2c3899aad2df946eec1689d0a4e3275433f89d50cfa49c48dd83a113a627544ec89cd2006537c7e298bf0b6e3fb477b804d28953bde4ea867513a162fe4ec89d513a649c48dd900329be3f14a0889d50cea2742a08c04d04660e8414189cd315e5d3c9238fb72ada434c04894112489537e52c906907420a0c4e6858b0df65b24a6f94351f7262fcbe592ad1f82428477b89d108c25c7c7fe95e5009a62bc9c59a4524b255b4a769a6329c1400e4e992712376400c7e2966332522742b31c67513a961064ec8841308164a6c579928a00727648dd89d313aa) (q (ReplayFast.packedGroup 6 0x2744bec89cd0df64e8cd2289d92fe20a0c33e867f0ef21e2cad394351f82273cd3a836d35f95e46bc889cf34565042becc9cd0df66554bec9acb0d3e43eab9dc25b08c25ceacb1c9d904b6658cc08527388c2273437d9a2924e60ad297fc9d51f4a273445292ff0cea269cac5867d3482630cb09867f20626b843ab88db11a64824d21969b200e275c9ea83a132b5658ea9f9058a5ff274c97f89d50cea2744119971f1f4a658cbec9a45343e62bc026867d08c227342e086fb2a060a0c1d0974f202255b4ab083c304a268a4d31982331e6655ab9dd73b26f56bf623089cd0b821bec2c5995736460e84d7e9238a5ff273c4e9950388c227547d29963139a19d44e897d9114a4cd4d0f85c10df619f433f82832a061a74b648ff92b4e6af497f9a292c426a1aa81d96313a25f64141971f08c2687c4e686fb2746540cd228ff9345368a4d9557d9b43e27342e086fb13ae6554aea9749359668d4bec89d8b1873ff4c615a41939a562c33e9613139e6904a2b903123461facadb4fa593aa3e944ed869f28f93e967d289cd28f65a2c4e789d52f623fb47ea89d7061a0e0cc5b825b27da580c9aa9a34ac072734a3d8fa52d16273c4ea97b11fda3f544eb98b70b7616fc89e89410eb211841c1830d04b64fb48188f490f022474ba784cd30063f147db9603304a1e84a249355258a67a425399c52f1e04741f453ed88c225044ea89cd0b7e16ec89e867d27da19ac8c397b7123a54fcb8f88cd26ee5da2bd8c9cd28f65ec44ea870f13a26b2cb4589cf1f4a0c341c186fb2f5a19f433f9ad9323627544e6947b2f6219fcbd6867d35b25c7c38789d11ffa5a2c4e78fa5061a0e0cbd2922513ae5864803828335fe0e84778908b22721404d44591b84b613342309b1b30063f6c959991b050664c41e190f6b237275c4a0991aaf5b51ec4ea89cd2f621c3c4e8968b139e5d3c389870b1ffa3e9418683832e3e096c26684612f5a0a0c7ea83a1009a02e4af28eff36565eeca42903130063f1487b57ad88c23e94266825b28f627544e697b10e1e2744bd69acb2d16273c1868383320a275c3ac894108c23e94266825b13aa51ec4e6867f2f621c3c4e8968b139e5d3cd6589a7061a1b14c5798252c862734b4589cf13aa545c87a5643ac865a94bc588bb116e44f477d9a9d1f8252e4d955905b20a275c4a084612e3e27344ea870f13a26b2c34a86fb114a6cccd8d8fdb2b2a27440e79396ab2b6cac147959531c663ac48e887f124a235cd6286b8b20b600cc128501320a133412d84613006275c4a0971f13aa19f44e8974f061a0e0c4e690692f76647401e960330c64decb9894b9237206d4b124eff82323bfc1fa5825a01a6094aca92e51d495216452867f13a22734d9997bb290a57e48188913122a1d5caf498e1258943d636288a513ae620cbc5547b939a2754a3d85bb1f4a16dc4e790f513a662bcba790311f8a41247db547b93aa51ec87a89d31f4a0c341c189cd315e43a41419adb32fe08cc87b8fc50786698cc8397cb0cfa5c7ca6f9a452a7e3eeacbfcfa521ea51ec28089d5061a273ccbf929f320e19f433594a932094a7e4ea8fa5061a51ec874997f253e37cc6418b6d261e2e0c4e689cf2966478ccfe988734a665cc60490f5314a586c141838335b648bc4e998af08c2096c6d186fb1a2267c4d4382bd26f64ad4b528611007a3814cf091d10cd663f41868383059a0b248348eccb1fb63f4c4b93ab281a58ec90f99272bba581499d8df32d4a4c3294fd7f1095264c2cbfcc8316da4c3c5c189cd139e52cc8f199fd310e694c4ea9973181243d4c52961b21d20a0c7d2838335b648bc266825b13a60c346d186fb2a2e65fcbd28927253e641cd3b8d2733c24e948e093e1317a4cbc6b2866b31fa60ecc1a99272c0a4b9cd978e052792573c6bc8d80b2ff27544e686fb2a2e320c5b6930f1706273ca5991e333fa621cd299973181243d4c52961b21d20a0c7d2838335b648bc230825b13a60c346d18d11350e0af49bd92b50c1e1844178803d33c265fc7d2825b21d20a0c1c18461057a67c487a89d3315e275418682cd0592585c766597f9a4e510cb1d921f0cd65c7cc7e9897281a649cb0292e732fe19fc33e93a5114a2634aa292b9299e203c31a891311c165fe6b29b2b32fe6914702965b213d6cbe18689cd0df6427cb2d9b2e9d9b64d484d8ecd363543a62308fa5099a51ec87a89d3061a27344ea86fb13ae2504874974f0cfe578cb2196a5346a4bccc278771123a4a6c89e879d0f4669b2979c9d521ea27347d289d308c2578c874974f28f6590cb529a351c0a37cc6928c8316da4c3c9798c09329667f4c4394410cd62fd49809a61238219fc33e92fb1dd208cc4eb8941315e096c27e8501061a0e0c6d18d11217a510cca3828f06ce48dc1ac94b925363f04ce28091289244f4c32965f2bbe35e4782906d2bb20824b5b5947ae9e118426689d3061a0e0c9bd803d20d2651cd95849f094e5794093906ea0d319fc33e825b20d25514407954320623f04c07564393ae250423084cd04b60c341c189cd13aa1becbf8869f116a12a4a9f9b1f255a590cb809acb123a4a6ccb59448abc73e944e990f521d262bcaf190492971578e4ea8fa521ea275c874947b25e6274cb8f89cd0df6545cbd295e31e6a273437d951713ae2504230825b061a) (ReplayFast.packedGroup 6 0x349c91782831906510cb8195d3306a625cc939a192c0a3f94abb8d790cea302499892f91b1a363c7b983390a0212a4b3958e99f4a274c6218c5916da2fd482393f3226a412cc9b8d11261e4ce47ec95bd23423594baa92b513aa27344e794b317064c7498f94e31b4663a44a08fa513a606bcd8884d333120c346218c5916da2fd482393f3226a412cc9b8d11261e4ce47ec95bd23423594baa92b528d627544e689cf0b6e52cc5c1931d263e538ca2083831b46664445290eb0eb2320c7539703181263649d597593432574cc9396051fca35e49b193dd26d236346c7885310a22124b5992f91a4a0a0c33e867f218a50ec3c0953721fa2474c7584612a560ad4492947735c66812c74cc832e064eacbac95d3324e58147f29577343219d4c6c53dd9f4a274c0d79b1109a66624a359991114a3dcc12d8461023a12a41fa995d27b94cc67d28c4318b22db45fa904727e6274c89a904b326e4c3c99c8fd92b7a5d54b819759324e4ad498e931f29c64eacae996051fca68649b19330a3433e944e98d11226a2db49878c4326723f6462c8bf5208e4fccade904b326e4ad44ea89cd139e52cc5c1931d263e538c6d1922b234235e46419703275663a494b94132c0a3f94abb95cf1b02503433a98d8a3433e944e689cf13aa6c441c1999123425a0495e86ef2262200c40590bf007a5cea783d8792ce7662412d8461023a62cc15e83f531e23eec21a94acb6236c447d2999122ae2762d88db1113b251ac4e98fa5332222944ea97a513ae59cc0268f070ef2605ca4d83a12d0a5c7cd4d828322723b6c17582ed2e363f4a783cd6313b23e94d88999113aa5e949158b6d261e310c99c8fd9263a31644e991351e0e4c7c9478d791f02275c6418da3245e349c33a994b27e65ad48c694132c0a3f94c948d81306a60ecb8199f30cd62fd2b39db1113aa27644e7971b13aa19ac6b19b111f4a66444ea97a513ae48bc69389d318b251ac4ec89cd139e59cca208c83188650bcc4e983b306a44d45b6930f26723f645c194b323c64fccade918d263a4c7c94791c1252e19d46048da317ea462c9b2987b2c0a3f94c94c67f348e48acc929928b6232764d8889d530ee275c9178d631f4a274c89a8b6d261e310c99c8fd918b2652c9f995bd1a22349cb6998711af248aca09931d2642538c8848c832d6a510cc1a8d8127723f94cb0957720724d8cc4b97030cea67cc3358bf49edb274c11989d7035e13bc7b695a8b2c33e94cc8897932c21ac47fc505bac0a416ac3bd74913996576335815327416c467d2999113b26c448ab542f96da2734b6e942f32b96c4668889d53622358c4ec922b19062db49878fa518864ce47ec931d264231644e991351e0e538c6d1866b17ea411c9f996b52eaa61dc6bc94132c0a3f94abb95cf1b023d14bac594b96da411cca5942f97ea198c6044f459906274c89a8c5918862db47a24f2ba2e6670c47f8f2a9e8b5c0c33a99f29e0f320cc43567398862db44e689cf29662e0c8f193f3226a320cb5a53d39b023f94c94d5cf2aed6c464ea89d31f4a06bc68889d928d666443ed899d362208ccbde89d7050601341d09a9b325212a425084fd27a645ccb3999dd309a1d6c89c96190cd65a0cbfe8fe72e9e6a9c7838f44b25327647d2999113aa1f6cbde8d113622275c7d289d328d66a6c1d0804d050606bcb42974f1d4a118408e84cf32524044a1798f104a2139c78493952bd95ef6b4086b12f796c464e68fa53322276491589d31b462db49878c4326723f6498e93211ac651ac89a8c5922ce273c5c194b323c64fccade94e3234248bcd888d272da635e4c38932d282658147f286751812435cc9b9443306a3604ae7961d2882320cb8197ef26c64da4c46934926124354c1f8e19262219ac5fa5b119f4a6644d8889cca3433e94cc889cd3622275aabbd3c92aee3812998cfa53322459cb0e946b288227344e794b31706274c89a8c5918862db49b4988d26924c2486a983f1c324cc49888e0525ae5adac6fcd1131b219ac5fa4f73a2ce5874c468f7331bd51ae4e8867513a966a67d2916f07064cfc70299a928d667c48d059a9823a5ceccd49786a3d3462c8f44fa5b18227547d292ff2fb2273433a89d12b16687c2308153322e56b412d84cd300619f433f9031227a1d5cc619575110e5142c61c9cf318601344e78fc526b6417c1c1924707423edcb1c8eb8ab5b645c4e689d51f4a5f6433a89d102a64bfcad6958b0b82276443387d72b324b94141867f20625e4433e9ad92489645e97f846113aa3e94bec95ad139a19d44e89a1f13ae6554c8b95d52e9268d44ec9ab1076e096c26683832892458aad6c9cd2b1656b2becd2ff1f4a2754d0f89d30cea2744c57867f0cfa5f64141979104b61334186838335b64e8cb8b869d2d9244f47e287572c724afcd8f99ad08c2096c4e686fb0b823f6ca7683832aea687c3089a7133e249cc7db8fcb023251fc765914931325cdc93b89a9225966b6cd689cea74719d44e897d905060e0cd6d825b343e62bc33e867f2aea5c7c4e685c10df64e8cd2292730ef221a4a559a7110c2273c972804d2e9e582cab699af321958e64e686fb0b1658e4d91973aaf2319d44e897d90cfe19f4d0f89cd0b822764bc8869d2d925e4c7e29411139d5e464e689d910ce19d44e897d9343e1704bc8971f0cea))) (q (ReplayFast.packedGroup 6 0x118cd4c89d52f7a6884b2f830d1ed645bc8e4828333694d969b28fa5188631645b68b83139a273ca5991e327e6274c89a8f072362276ca1796c1326e4c3c99c8fd92b7a6644452914f2ad634446b297553576660433589d71a4e321491794432e06625ccf25abb93aa51aca208bf51f4a310c62c8b6d170627344e794b323c64fcc4e991351e0e46c44ed942f2d8264dc8a78d11261e4ce47ec95bd332255ac6b2975526ca2294d4a9a970cea584c6049a213576275c693983b312e48bccf25365b4ae3e944e9913516da4c3c62193391fb231645c189cd139e52cc8f193f32b7a4c7498f8f072362276ca1796c1326e586ca35999117ea51049b289d5229e55ac33a8d111aca302495a975535764eacbac95d3324e3f929b2d46b28822fd47d28c4318b22db45c189cd139e52cc8f193f313a644d478391b113b650bcb609937332222944ea914f2ad66a5433a9a971a223594604961335766884c4b975913ae349c9b2922f3352320c88351b1a36227347838fa53322273c4ea933513a651a4d8892d328d567966bc99e4a5a75a14141838309a606bccc4825b023a6044c7890591e12670c1ed92d2a3633e94d8889d328d6273478389cf13aa4cd4a3485b9110e46c43f68383133a5a14141830d09a606bc12d938f32c64e64c57811d3022049c0fe909b31e23c24d1392dca3631fb47d29991139a5a0443386af23616206a09992724566202cf2d873324e3604cf254699a4a3e944e9913516da4c3c62193391fb231645c189cd139e52cc8f193f32b7a3c1ca3490d7326e470460489d732aa152c3c18941263a3ba4d8884d3035e51accc888a513aa19acc3b97a5123a2fd46b28d1108c65c7ca2099892eaa510c9d09abb19064c14ae999e135864d94c9393b91fca5ad44eb8fa533223c1c4e7888b13aa19acc3b9b11061a274c1c184d328d62504b8f88a50f06247423193a12ef627342dc97e50cfa5a9c4319575035e662449297ab31d65e94d518f390de243449f5901322fa3f84a139811276e52e2b5ad577207235e49b14f079e0e19ac4ea4f079f4a2754cc88f07114a5ad44ed899d32f254cc81856b5a8d63e944e989d533223c1cbd289d705066c441c181af09a65a14cc496b504664124ba7804d07426bfc7ea867530ea51ac7d289d313aa664433f9b110706273418697a513ae0a0c1d0999735363db48248233035e134ccc49685133a65e4c9284a909424344d539173309a491cb38824f3366502cb0c9683311646fc3fa924eb0eb096c230811d315e6b6caf2909b30ea63c492392d31e263c24c869569321e057c77f56b59f4a664478397a513ae0a0cd88838335b63e94cc889d336222db49878c4326723f6498e913518b22fd482393f32b7a4c7ca3589d51e0e5e9494789d7245e349c64196b52382412cb81983b2c764a545c189cd139e52cca2086751812462cc398da3324e58142db81af09a64f4c7e5919103fa045c11481d51fb64accb9386110c1e678495c932f1aca3f94d0c9576a7a7368cb0289d7245e3fd49978d7927a54a567d289d313aa664478389cd139e16dcd88830d09a606bc1c1867f32f2649486892951f4a3c1ccc897a513ae0a0cd88838335b54a5694a8fdb27c640c2783c9d51e0e63a4b8b947cb1d363a483f89d7074251ac02682831f4a274c4ea974f04666c44cc888a5210e41fc4eb922f1f4a274c89a8b6d261e310c99c8fd918b22fd482393f32b7a344469396d328d6664478391571aca61c498e931f29c635e4b569b1131d208cca2083831b46320cb5a9443306a649c6c096051fca66a4ae7997704b662cc7fa9897212a5b8cc4e5087b1ae421c9e8812d09c666248d09b310cea6ae2d98c28336625f6a83fcfa513aa3c1c4ed9991114a2674a999a210f0240c2d10c9db114a2674a9989410cfa2474d109031218a41fc46a9536a3430a0cd8884612e153c1e7d289d331d251acb429b1109a606bcba7904907063c1cc7491a11f4a51acd8887591282134c4e981af2e9e4124cc888a508c20474af291fd23293c1e4eb9a9b05061184af28f06a3433e94d8884d313a606bccc4946b31d208cc8d0946b1f4a274c4ea9135188631645b68bf5208e4fccc748c832d6a6c4426981af33120c34119930f26723f64ade931d263e3444a718da3332222944a091091f4a2754cc887db2f7944266b297551af226743ac91091e565adccdb8fa518862db433a99f2b36f5c0cbac99271b025814cdb8fa533222294a3589d3046625043ac8f2b2e9e6c448248ff534760104a3697b31fce18fc9db938727aa4e6c9c459b7ab9e66dc7f293dd1a4a5fe28d0c9d735fe66dc2509172b36f0c341c198d705066bfc82c84a930226a9ccdb4f2b93a606bc79559a98506274cd88838304b61184c599879335163a6a358fa513a62754c748c4318b22db45fa904727e644d482599371a224c3c99c8fd92b7a46846b29755256a27344e794b317064c7498f94e32882368c33a8c09301a4eacbac95d3324e58147f2933f3432320cc6f533fa8d6274c4ea9b1107064cfc12d84df33e24e642308e0532ba4b5ca6d93bb2c9a63bc7dd58e99f4a274c0d79b1109a66624b42830d188631645b68bf5208e4fcc89a904b326e344498793391fb256f48d08d652eaa4ad44e689cf29662e0c98e931f29c651aca2089d50706368ccc898e913ae) (q (ReplayFast.packedGroup 6 0x5104ba783a1245e5a6ccc889cd1d4a519c70293c92a324c54ae78c571b02511cc1a8b852886344433f9164ac633e94b4d9991114a58c43ad912533b6657c0bf97b92eba0c6cbfe82a305424b52d60d125358145ee4ed968522f642a2a33cf97276e519abeec9cd2d363e94d999990a99b274433a89d4a30b4614a66582993b23e94b4d9991139a275cd9989d4b65b320cd9694cda99a60a29b5c9d50e161be49565687ad362754353947d22925a1c4ec838313aa3e94cc888a52d36267c35392ef2eba4dac4e892eb2d0a140425684a934fa654cbee804d1faa0e84cc595ef07063e94cc888a52fce604412792471d8e4ed2af7d5ef2272676cb0c875b2d063f9c32293b521ee3d2c33f90c49e973f1433f8f4b2ee55f767d2999113ae5f9cb439a2988c268a2b43d69b1f4a66443ed89792d0e27528a4d1490cd627529c0d30f18864ce48f19431310e368cb0e9381307545268a4973913a951ae4eb97e52f6e3ee28a4d14928d63814bee89d92ade3e9426989cd139e64d42dc969b0b3a58dc186838323de4524b1b97dd13b2273cc9a969b0b3a269ca358e051f4a1fb488688e713aa19d4876921b13a20d7caf751efa3de27541af836d0e22614c23f95ef3172654c77282a330d65c7cafe57dd939e64d44e697dd2d3564d68a489cf2d3616744d3946b1c0a3e944e69637326a45244e7969b0b3a269ca358e051f4a664445289cd13aa1c442db97ab2f766a4c7f992e534b63fa4bef964f205a184c9d287510eae238c8d1867d1f723d7448e98eb124a5354cef914c9fe74524b1b8fa518862db44e689cf29662e0c5fa95d72dba4c3c99c91e3286227547f994412e2a4c7498f928f28d63814b4d97bb2ede48ac6bc8d271b4648bc2ce89a73322459caf798572976320c98191c1265a19d460499a3307658746b184d32ade0c341c1808324362394c45825b33e2463c08e981130d6567a7f9c67513a164d64ec84d3061a275438885b730a611fcc9a92e534b63fcc30b98c53542486c04188e72ab20cfc4195935a8d6381423f89d907060c34ab78fa509a658dcb4289cf2d3616744d395ef326a63d490d808332a6659ca858ed30a023f9c323986b36063cec0259282a437020c269921b3312618410f92c2ac3b4634a0996051fca60d46c095cf2c3a634cabb90d518ae47a4d7c576fad363e94cc8986f13a958de4e7969b0b3a269c7d29991114a27344a092a90eb2223c41989d50e2216dcbd59a4f2c6e5dbcd4987b30c26212ca735149939e275c44787592d363e94cc892a90b3a269c4e6942126ea20cc4ec831113aa0e0cd6b9149363d452e33589d4a8d76acca3589d52e73276cb4d86a728f951aea358b6d139a273ca598b831f4a310c5fa95d72dba4c3c99c91e328624c741c1830d2e72275c693922f22962754c2994412e2a4c7c9478c8326066c448e08d79266a5ce44eb922f1f4a310c5b689cd139e52cc5c18bf52bae5b74987933923c650c48a589d530a65104b8a8d2719064c0c8e09b112c7635e4c40931d263e4a3cae9969b24565f746d196051fca4f24ae78d8130e619d4cd19894a66b3594c1a8d812752368c99a9962a75358ecc4095d32c0a3f949e495cf27523fd2c29c67513a1452eb9c89d728d60c347d284d3139e5a6c2ce9991114a27344ea87110b6e5eacaa086a735264dac4e890ed095a452cca9867f0cfa1c04c2990c51e7224ecd6492e52c696b26af79ac933b943b64e78fa5139a5a6c388859d0b6e6a4c35399912f56452c33f867d0e02431479c98eb2c6a4b9442e98f4ac6b5a6c4e787110b3a269c4e6963521da43348185739a8d63e944e689cf2d3616744d3999125521d64447973913aa6b5c186838310664524d8f5739ad3650844e7546b939a273c4ec969b28d635e4a108d272fba2764b9c922f139a273c9158d6316da52cc5c18fa518862fd4aeb930f2672478ca18931d1b4644dc33a89d4a26f44dcc4896a9263e586c8c68f81282658147f293c92b9e3604c1a983b1906668ac4ad897348e6252a35c9d92d363e94cc8986f13a95ce64e7969b2842275ad88c9cd16da2fd4b6e8fa51706273ca599303307619d4cd1569bad36275cd888fa52e72276c26989d3035e51ac9b2823333222294b4283a105063c1c093811722e658bcc788f2b1e125bda783d69b13ae0a0c9b283a128d65d3cd8889d31f4a41241c1804d1e0e2754b9c89db035e134ccc482333322229482c913929366044d42824f26fe3edc33a9274ad373c1c4ea8fa513a65ce44ed81af3622134ccc4946b26ca08cccc888a512821e0c441969b2fce1d6418698771e7e19f4230971f35323cacaba83831f765d3ccda988305060da483d91c8ae73274ca35936504663c1cd888fa5332222943f6899d2e725ef44eb804d13aa6584b089a95352e19d42719613259e66241d09a9b02a66912d4dc9d720b20a0ccee91390eb6586447988c7123965864ea8fa513a63c1c3f697393622134ccc497bd13ae4d94a359991139a0e0c824828332c25a14d4d830d309a139c25284a1354e4d84127867531a2453c8fa584daf7a275c1419365074251ac02689d31f4a3c1c3f6973904666c44cc888a522e6613489c949b23425a5ac68d81131a263c4a5657bd93a63e9478387ed2e722674a35936504666c44cc888a512821e0c441969b2fce054c3ac99710706) (ReplayFast.packedGroup 6 0x4dac7d299913246267c7588eb5114a19d44e898c126fe045cac9974327865444a8a87132c323f9c77988f103aa45ac9ec96d4ae673e94cc888a52d3627342e0867531823ac475a89d126fe045c26989d71d7a575479f939f0cfa1184b8f92d5267a00d4caa8383241e469409197332a2a5da43528fd6a2a75a1c8a589d5318219d408b8eb11d6a27449bf969b139e1c444e685c11e7e5c7cac993c322a65702d91d14b2d363e94cc889cd13b22754bdd8ff8a73f3e94cc889cd273e1184818971f0b024cf4d9192d4a2973e94b43969b332222948a59801061a459cc6b83a1201a02ec05c8f5b0a02045ca59804d2e265e9412d84612bca5de48fe843523c608c4a5690a722721d6ca2d51e3b0020c348a5916731ae478cb4d968729660134d5c9247049e3e94b8989a7022e02e405d9991114a1184af291fd28164822920c23302a64902bd2d14b30023e948b3900d2d0e5a6c18694b32e263ac475a937f022e14041d08f5b07066644452978b2f4a5da47f388ff24fe3cc412d9810a3c719d44ea54b393aa19d44e85167a29660044ea830d19063e94269922f1b465a1cb0f99ed1d6a3ab4cc8916716da4c3c6219339139a273c5c194b30b6e478ca189317310e614ca588d79285e6accda18bf52c365efc69391c1362258ecbc198812c0a3f9433a8c09334668645b689cd2d36452cc0089d5139e6acc64194b317ea3e945c196870b6e1c4433a8c091af24c3c621933923c650c4c4399ed285e6d0cc2997bf1a4e47049179b112c764c5cb0d97832962368cb0f8eb11f9666448b39b0f24263594b0e8d8d1b1e2134bcb920f02a653a2d0cce052792096cd0c89cd35662fd4a5894b32456484cc395a199aca60d4b0e9a1933c2625c8c59a7718ae08a4d0658739a4e48bc7d2961f33da66446218b6d1a22625cc39992720b6573c9b392d318ad484e4e6969b2f76691c90957bfad36273c38889cd0b6e3e94cc89a4f2f7e11fcb8f9a0aa96327342db8eb51d625a6c08b937f2961614ec2989d4b003275433589d5139a2764b4d97bb245660048a59421009a3e94cc895410742358c9178da32d0e67b45b6930f18864ce45fa9047190650c498b98871af23e5c52c85012fba349c9478f8122f619d44ea517b981245ec9808e0536864634a0996051fca4f24ae78d81306a054ca214f979af23e94a10968719062db49878c4326722fd48239431310e4c5cc00974f13b248accc8969b13aa55048a583a11ac648bc6d1961f33da3e5c7528e053666349c94796311f0230249809b432a325c0c98a8c5733e56cce7d289cd2d366ccccc854439f4a310c5b690472d0e67b460493013686587c7589991288660ec6889703311667ccb508c56a843275433a89d0b0032754335969b2d0e452c4ec89cf13aa35e491598011f4a6644aa094211a4e2db49878c4326722734a598b8323c650c46b1922f2c3e67b48b38bf52dba575c641923d2e2a4c5c33a961b18123e049c0580193aa19d44e85421939e5084b4d514bad0e5a6c7d2999113ae570c4ea914b30025d3cbee92f52ed223fc12d939931f14bd67588ead25e960064ea89d92fba275a7cbcf972eba0dfc9db812930025a14ba781171d623ad49bf836f1d4a491c9c390f109ca100420b841b24fe4a8c10982ad053e5b7a8a5d14b2d0e3f2c4e6969b13aa275cbcc94391a4a3e94cc897a51a222db49878c43263a4ce44e794b31706478ca189321264e16dcae18da32c3e67b475a8eb11d5a459c5fa937f022e5b74aeb8c8336865c548e094432c76574ca588d792842517cd6b8d6518126784b0e5687ad0e5a6c7d2999113aa664cc148f9d22924614954804d299a3e94b4d89d525d65a1ccc888a52e9e0e841c1830d28ce416489c949b22924aa48c28fa5299a5a6c4ea92eb1f3a5d3c1c1830d28ce4164d428fbb08c25c2aa33c08332a666ccc3558299f3a4aa48c294cd1f4a5a6c4ea92eb2d0e4524cc889cd2baa5e94230974f07065c2cc3c91a51f7606ccca94f9dad0e27547d29991139a5a6cbdd8ff8a5535a6c4d38fa513aa5a1ccc889d712821e0c79f867d11064aa43ac95751f3946164ea867513a16d0eda19184a99b5a1c4ea89d9139a3e94cc8969b2f763fe2b43d6870cd62752b43d68713b64524a6698290742519cbf39adb139a2754b4d97bb28823444d239030a88335e44e691492d0e276ca6689d52d365eec5b6930f1f4a310c99c8bf5208e50c464198872fce349ca339441201a1404c149713305a30249809b43365a470498b928f1c0a3f5405c80bb245e269c6d1999128864ea46c0811d08c25794c3991fd2fde477433f988b35b258643229ac0a3bb118412d838313b65a14cc88c4316da4b4cc08987918ae47749f85adb861a0e0cd6d953f363e5484cee57e79f4a5a1c4ed89d533225f9cbee9a28ae270c341c193b72e25519e4ea867513a160a67d2968713b62754cc889d72fce5f74d1454cd96da4c3c7d28c4326722fd4823943122925a1c4ed94cd1906621c98b89cd13b25a6c4ea97bb288260a40268d79074248bc9158d631b465f74693928f1f02519c33a89d4a8cf30249809b43365a4634a0996051fca519c52c850122f638149e495cf1b0260d4a218d11348e40c2a33d22b16da4c3c7d28c432672411ca1889db1906621c4ea97dd1a4e4634a099317251e3e046d196051fca)))) (q (q (ReplayFast.packedGroup 6 0x6c2ed85845902a25d8c18b8319077a683cc9f811d33ce699480b902f006a05b412b8fe7214205dca415763ad0e133cbb154fb939e223c4e685b72e9266444d397bb29f6693cbcc854f275a5e2488e87af257143feb43828b13aa27641c1830d21fe4054af0968713b267bcba49991114e134c186838305162734a13866b291e23fcd8584592e9e66d4a33978b1f76670c4e955e193ae578405d80b922fe696280ad749332243fc45389d513b2405418683832d0e0a2c4e689cf2f56275ccdf9687051627641c1830d21fe5eac4e797493322229c4ea9015139a453c38889171e45453e4e6914f13ae2764ba484d3061a0e0cb43828b13a606bcd2b9b0b08b26624bbd99b525163eeacdfc379337e4b94afd8711122e51c2afdc9d713b20c341c196870516274cafd866b13a957ee22c95fb32915eae4ea89cf2f565d24cc888a7133a276480a9687139a5eccc5894272f363e1c7fe870d332a5d24cc888f911ee27343f699230f064f648af599586f266540a89686b32b6654bf29b130cfa50ea87fc9d909a60c341c1968708aa096c1de90ff2a7e6c6cd8f81bf03766acc1fa992f361653d2bc5d74913b2134cb439991114a5e2c7f38f0d234957eeba489d909a606bccc495fb2d0e6c2cbbd917f251600d4cc5996d1f754056b4389cd1fda170480a5749ae922764c0589d534aa544cd3e968724ba3e941e3989f362e43c475195baa4bb5d244ec96870a0a27544ed899d24b93e96ba489d930163e944ea867513a13e96a8989cd13aa16fc2dd9a7d2d0e3e944eb8759346a44f44a09a1f25ca4adc8c384cf329a274c8089762b43f5a1c1de9a1f27165d244ec89cd2a263fb41458fa513ae56bc1b996c3062e0c64d32825f055e6d248948f92a02340449c5c9cd2a26273c2db89d4ae932734a898fed343e5a1c1c1974913b626749c59403139e499c22a83b504b647c428184ff13aa16ec2df869f24ba422479292ef24ca68bc77296ef2422426420383fd27f64f044e880410462067c93d51f1a806273cba491f113a9500e4e695130b6e27529c5d38b2d0e5d244ed899d139a544c7f6828b1f4a275c4ea85bb0b7e1a7c844940320ba68bcb51966b1e4a5644a9292e513a268d48588fa51282275a858d26704b60e0c772968708aa0a2c7d289d70eb242c494e919d2df6112421f986323714176a89974913b61a7cd0f96871fda417418891a6a4cf2754ba489db133a544c7f69a1f2d0e499ccdd9632a7172734a8989cf0b6e2752ba4d5131fda687cb4385052029544ea8989d4a3e3687c1c189db0d3e5a1c145975d0622469aa89d51313b61a7ca3e5513aa2619d44e85513ad0e3ccc7d289d72d0e0a2c28283bd139a544c4ec815134ca097cda491f1343e5d24ba796870516544c4ec83bd0a0a27340a89a651f4a275c4a09a350eb24e2c48d98151d4947c64e991f120615d264e69a35139e3e944eb89412e925d12a89d687343e3e94cf795131f4a275cb439a1f05160c3428283832b8e67bc4e78759139a2504b45974913a64adcb68869f35955d2648d9686b43f3e944eb9a1f13b22734ba489d4b43f687ccaa85052d0d65564e69955359a513c4ed5acdb2aa2734d6689cd32aa513c4ea8fa513ae5a1caea96d0b59b6b344e95955b2aa687ad65c9cd13aa1becd6592acb2ab27444ea8fa52d0e2734caa8f3334693e964ea86752d0e3e9428289d1077a65227d2c9d513b61a7ca3e542993aa573433a89d09e33115c08e8f19285141be837917eb017276c45a980b2805695633a89d0a5175a1c0a8994925166952b43d687051e3e94cc8828313ae6884b4d96870506275c7d2999112820a3c452891d2ed23e94cc896870506570c45289d712820a3c144828d30d62474b8f9a992e720c3426997dd32a629349db92f5297254347dd8f1735bd5da64669768b44368844ea57ddad0e0a0c4eb97dd13a95ce6b43828313ae2754bee89d8ad0f5a1cb9c89d4ad0f5a1c8a59b2313aa19d44e891532e6606bc62b939f009a3af4693815332962db49878fa518864ce464193172862621ccf69991114a5a6c4e685c10cea3024c608bf526026d0cb0d961f308a5c0c8b4922f307658ecae989a72e2e3ac475a89d126fe045c7568fcb2b2653a4114822704464f0c70292e32a2a19f433f8ff91ffa2e147f395751aca6a9477895f1306a5864a4d91d9324e5b1468892fd26ce53dc81c8fe527922344aa8539f939a19d4c608eb11d6a27449bf811709a6275caea939f08c25c7c96a9593006a06ecc35838333655cce4ea867513a2054c7d2969b2d0e6c8c8a589d5139a1704cc888a50cea454cb9989d11d623ad49bf84d30cfa19fc7fc8383061a5d3cd1b8fa52d0e587c8a59b2313aa320c621867518122db4c608bf5260267b48a989d12e6601349208c57308a5c0cca59b431d7a349cc1d922f022e3ac475a937f2b263fe46b29835261e4ce498b9431310e586c8b4963b2ba63cfc70284d326d6649c6bc8d810706088c1138ead1a22625cc0e93631fca4f2481c825b292e6a94c088239295968dea4d9a372a62048cd5a4ff9ad363e94cc889cd2f763fe279fc9d102a653a275ecfa533222294b4d89cd0b8219d44e8804d1d623ad4c60937f022e134c75e95d51e7e4e7c33e84612e3e0e0cba7933d29d24694bb48123119254543529a3ca6d72734b4d85c10d4e) (q (ReplayFast.packedGroup 5 0x2754d3c8f32a77f5a3c03c94c107820efc33593beabeb420cafa95f327d154be03f9652a9833d244e896870cd65302b29c11d044a594ca974f498cea275278cc1511e313d1e7a38f4923d6276a799cf332d0d5c5eb8b831724c15c5eb8b830d2e9254044ea5717ae2e5d24a8089d4ae2f5c5c1b1834706c23b54ba493752e920d8c87f80af139e27644ea93db2e2e3fb4cc4867f1f854dd687f80af13aa4f6c05a9989139e4dd44eb8f3b2852089401d95e508c25d4ca5393b334a247547644fc39f862754ae69a4732125704d5f82290b3a493ca9d59898cea2742b8bc3632e2e0c5c87f81b327b55c5eba4950113a949864ea95012e930c6c8f65429a8525d22af5d5eb13b565e6cbc89daa84f509c4ed577daefa276abb3d76713b56a5e45389daad1f455ccc84f19b322089478c50d1a1a2276ab2ac11d2ca9570ea1489cd2e92664414584591e66276c453899d0fda570c0a889d50b82455ccc9968f352e498496489d913a65c5c271838333126af423c967f08f205443f68459344a523cb8290d122ee61e48be937f1f76604409382d105e26824b6b9142acff59fc23c828b074243e4aa4804d04660bbca93567f939e221cb3f917730f245bc7dd937f1f96049cce188ff0cea48348a18ffd241e48a48bc9a270ea2100448b88f2b57b664479989db114e26743f689d52592138c8ab89d92e925a3cb8b999313a666241c19261352e27342e095c302a2116414589d7344a523cb8290d1357a3f148be8f59056a00d4cda99911e6627548ab89d90706116414589db139a275ca4787ed2d1e6894868917d056a00d4453899d24c26a5cb8287591106664c4e9905f128259648e459b5b36a65c44e689d907060ad401e8f59336a3eeccb48fcb339965c67dd89cf024e08cccb899eaadaf5b5c4e74f338a0a43fa930c9db0ff61ac493055cdab9a5d22cc8d74933215736ae689d4a1ff43fc33a89d4a1ff5a1c87f8f3313a143feae1968713aa5d24cc890ff29f661acbb188a72e9e250480c8fe7329212c4c37906eb2935d24cc889790fb62674b43994936264104b23506f894a41bac35d6870516275c87c83a10cd665240a89549079e0f44ba7986b248e3edc83b92892c4a4dfcbdc5763939a43fc4ea97632f76269cba499910eb22504bdb90412ee55d8ea7d89d32ec65a1cba79a33354e41dabb1d76313a553ee87f89d52e926644b4389cf29f65a0435786b128d60ef4ca454fbad0e53ec4eb83bd329153eeba49991114a27344e790ff2d0e0a2c4ea875929f6274c0d79b0b1282273c44787592e92664445290ff13aa5a1cbeb993f0636683cc8f593f93aa43fca7d976313a5) (ReplayFast.packedGroup 4 0x570ccc989d7128265f44e789d533226a5c841968f13b20e0cbae91ed25925d9c46791a71e8e5df2cc9d5332d0e65f44e7999313a6490cb4789d905163aa2cc9d97d139e0e84b4389d52d1e276414599913326589aa99c67513a965f6b43997d33226a5c84189d52a665f944ea866b2d0e6644d4b908313aa54ccab593992cae2744a3789d31e7a5a1cc5a8443332255ac4ec83830516137c12d84552cae2744a3789d300963adc01a9a4d032a54f41b1987c9e7b3cf47e29030afcb275cbf296b911be3d1c81856b9b3226a5c84196b921a2496ac5ad657332255ac4ec9687316a0a144ea89d107066a5c841953308f205449cc96991f7e6804cbc96671f7162d64ea89d7316a6644d379a97284e23fccc8956b2d0e11644ec83830516595c4e8946f13a6137c08e91cf271e4e6479e58b5b3226a5c841953332f240c2d37d65713a25a1c1459a6f2cae27440a896869d533aa4c5a53bfb4f24efaafada792be9420ed3c9082ad1f69e4b475427b4f2509a7a3da791e8d5ae6d3c96b8a34f69e48d35979b4f265e28abda7922ad54ced3c9532a8fb69e4a3e5993b4f2664a92dda7924b54b26d3c92c8aefb69e4bbe556bb4f255aabb3da792ecd47b6d3c91eca1a369e486850a5b4f24292d4bda79352d51bed3c946eac4f589cb8b910ab4f3))) (q (ReplayFast.packedGroup 2 0x2754a9989d3214a51f2a99d53313a265f44e7974f2d0e570c227844b0886140c27f968f13b20e0c8248233354e65948ef8fb720be093c9cd8fab1e223eeca8583331e1659247f3841f21ba275cd3c95eaab875a1ccbe89cf2a662744b4789d907060a2c22c95c32e9e5d7482f999307924caacc9d6870516) (q (ReplayFast.packedGroup 1 0x3d244e850a593aa19ac85294292a6659544ea95f52b9a4efcb295655a8522764a9996552149573685295332b9a54bc78c50a593a62754852947caa67) (ReplayFast.packedGroup 0 0xa6091572ca953064ea94c1214a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000800000000008000000000000000020084020000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000800000000008000000000000000020084020000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000800000000008000000000000000020084020000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 86, 91, 101, 171, 215, 231, 235, 250] 0x400088000800000000008000000000000000020084020000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
