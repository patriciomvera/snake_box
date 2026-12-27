import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18622c41803) (leaf 0x145683504))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe0dba372)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c22844f821) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13583a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x73066)) (.fork (leaf 0x1422644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12de54278)) (leaf 0x1d239c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023e4748d9)) (.fork (leaf 0x16224447889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee5d5254)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb5d64234)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11f637270)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf61cc1d833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x132834)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xd55a3246)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13a66d4d8)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 39 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14585a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be36c678cb)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x117e2826c)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62744d81b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x102dfe260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023fc78881)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf5de4258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11d88a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x126645274)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xde1ac33863)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10d613424)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xdc5b124a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x142854)) (leaf 0x1ea3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15226444809) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xe3dc037e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x114e22442)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x11620c05803)) (.fork (leaf 0x13e2744d893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc9d8c240)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13e84c)) (leaf 0x1de39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1a625449883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf1ddc256)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb9d6c236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12363f272)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4b88f) (leaf 0x153876))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10a60d418)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd8daa248)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1418d2)) (leaf 0x2023c4768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2744680d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea5cd252)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb1d5c2b6)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11b62f26e)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf616c1d81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105603262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd1d9c244)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x137e6827e)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x87)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12e8ac)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc2d7e23c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x129e4c276)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3345688d)) (.fork (leaf 0x14227c4e899) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd219431825) (leaf 0x110619268)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x102a03) (leaf 0x14267d4f8)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10ea1b) (leaf 0x146685508))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822844e891) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x113e2043e)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2402803004003004)) (.fork (leaf 0x1722844c889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc7d8830e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x12fe5827a)) (leaf 0x1ee3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16228448889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12b8a6)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb7d68236)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12163b272)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xbe15c27847)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x152874))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10960b414)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x124818)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13b66f4dc)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x129822)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0xee15c1b817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x103e00260)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x122814)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x136e6627e)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023c460881)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf85e925a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xc0d7a2f2)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13b8c6)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10e615428)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdd5b324a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x14167b4f4)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(prev h 41 4 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13623445883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da394668c5)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1368bc)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x12222408809)) (.fork (leaf 0x13e2744d81b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1308b0)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x133e6027c)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf3de0258)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xbcd722e2)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643274)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1be2fc5089f) (leaf 0x154878))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10c611266)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12589a)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x13e675282)) (leaf 0x1ee3d4798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 40 5 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19e27c4788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12a8a4)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x11a804)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1388c0)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2744d895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x106e06262)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x123816)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x140850)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xfbdf025c)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc4581300)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12be50278)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c4e821) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x144681286)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x18624c41803) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12789e)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1c22844e899) (leaf 0x2bb))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11361f26a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2102202402803004)) (.fork (leaf 0x1722644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc758723e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13d8ca)) (leaf 0x1de3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16224446889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb6d66234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x139842)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x20230440841)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x108e0a264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xd5da4346)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13ae6e4da)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2744688b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11862926c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1035ff260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023f478881)) (.fork (leaf 0x16a2744a815) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x126e4648a)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023c440871)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10de14426)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xdcdb224a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x140e7a284)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 33 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 3 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1922a444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x128820)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63cc5d8b3)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x115623444)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1005f93f0)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcad8e240)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13365f27c)) (leaf 0x1ee3bc738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16a2644a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12c828)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0xbbd702de)) (leaf 0x10d1ab)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13a8c4)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c2884f)) (.fork (leaf 0x1be2844f897) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10ae0e41a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xd9dac248)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13de74282)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 40 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19e2444788b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xeb5cf252)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb2d5e2ba)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11c63126e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xda19416825)) (.fork (leaf 0x1422744d895) (leaf 0x150870))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x105e04406)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd259d338)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13866927e)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x4f01e)) (.fork (leaf 0x16e27c4b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfb5ef25c)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13c848)) (leaf 0x1e639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822844f89d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x110e1a268)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x142e7e4fa)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15224444809) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe35bf24e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x17a2ec568ab)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x114621440)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22e44c889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f725e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x120810)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x130e5a27a)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x12e25449883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf0dda256)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb8d6a236)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12263d272)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x109e0c416)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd7da8248)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x13be704de)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 39 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe95cb252)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb0d5a2b2)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11a62d26e)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xba16c0e81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x131832)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x17a1041e82d) (leaf 0xd0d9a244)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13766727e)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x85)) (.fork (leaf 0x13e2644b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11e80c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x128e4a276)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x12681c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x141e7c4f6)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 94] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3545a875)) (.fork (leaf 0x15623c45883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1a233c668cb)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11762726c)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15222414809)) (.fork (leaf 0x1b62744d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1025fd260)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x121892)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13466127c)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023fc778df)) (.fork (leaf 0x16a2744c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf4de2258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x125e44274)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xd219c32863)) (.fork (leaf 0x1be27c4d897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ce12422)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xdbdb024a)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13f677282)) (leaf 0x1f63d4798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 7 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x12223c46889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb4d62234)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11e635270)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2844e895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x107607262)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x139e6c280)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x5d03a)) (.fork (leaf 0x16e27c4b817) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfc5f13e0)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11f80e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12ce52278)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x14227c4e89b)) (.fork (leaf 0x14227c48821) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x144e82502)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14624c41803) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12781e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822844e899) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1358ba)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7506a)) (.fork (leaf 0x1422644a889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12f82e)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc6d8623e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13d84a)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14224446889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee5d53a8)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb6565234)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11fe38270)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1328b4)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd5da4246)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13ae6e280)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19a2444688b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xe75c738c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x117e2844e)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xce595242)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023fc60881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x12d82a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbf57723a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x126e46274)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10de14266)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xdc5b1360)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1428d4)) (leaf 0x1ea3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 29 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19226444809) (leaf 0x148689510))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xe45c124e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc5b8b3)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x11562326a)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xffdf83ee)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xca58d240)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x132e5e27c)) (leaf 0x1ce38c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf25dd256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba56d236)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13a844)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2844f897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10ae0e264)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd95ab248)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x13d673282)) (leaf 0x2023c4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 2 7 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 3 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19a2b44680d) (leaf 0x14685c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xeadce252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb255d2b8)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11be3026e)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105e04262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x137e684ce)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x4e01c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xfadee25c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12a64d276)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be33c4f88f)) (.fork (leaf 0x14227c4e891) (leaf 0x15787e))) (.fork (.fork (leaf 0xea19431825) (leaf 0x110619430)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xdf5b724c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x104a07) (leaf 0x142e7e284)) (leaf 0x1f63cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13224444809) (leaf 0x144858))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe2dbe37a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1c22844e891) (leaf 0x63e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x11462126a)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22844c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc8589310)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13065927a)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1a228448889) (leaf 0x148860))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf05d9256)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb8569236)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x121e3c272)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xde19c27847)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x109e0c264)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x124898)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x13be70280)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 36 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19a2744888d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1298a2)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x103e003fe)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x122894)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x136e664ca)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x5)) (.fork (leaf 0x10e195) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf8dea25a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xc157b2f4)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x128649276)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x134838)) (leaf 0x1e636c69853))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xdd5b3364)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x141e7c284)) (leaf 0x1ee3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13623c45883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de39c678c7)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x116e2626c)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1322240c809)) (.fork (leaf 0x1b62744d893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x101dfc260)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x121812)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x133e604be)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf45e1258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbd5732e4)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125643484)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ce12266)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xdb5af24a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13ee76282)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x19e27c4780f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xecdd2254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb4561234)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11de34270)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xde19c17827)) (.fork (leaf 0x17a2744d88d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106e0640a)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x123896)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1408d0)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x5a034)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xfbdf03de)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc4d82302)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12c651278)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4c821) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe05b924c)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x144e82286)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x18628c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe25bd24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1422744c821) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x113e2026a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644a889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc758730c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12f65727a)) (leaf 0x1ee3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1a224446889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12b826)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11b806)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1398c2)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xea1942a845)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10960b264)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd65a5348)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13b66f280)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19a2744688b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe7dc838e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc6d8d3)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x118e2a26c)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1035ff3fc)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xcf597242)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13666527e)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023e478881)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf7de825a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc05792f0)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13b846)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023e440879)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10e615266)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xdcdb2362)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x14167b284)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11e23445883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1288a0)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba354668c5)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13683c)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x130830)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcb58f240)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x13365f4bc)) (leaf 0x1ee39c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x16a2744a893) (leaf 0x149862))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12c8a8)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xbc5712e0)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x124e42274)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2844f88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133836)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x12581a)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x13de744e6)) (leaf 0x1f63dc7a8f3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19e27c4888f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12a824)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb355f2bc)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x138840)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x15a29416825)) (.fork (leaf 0x17a2744d895) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x106605262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1386694d0)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xfb5ef3dc)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xc3d802fe)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13c8c8)) (leaf 0x1d239471865)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c22844f89d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x110e1a432)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdfdb824c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x1438d6)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19224444809) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe3dc024e)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1722dc5a8b3)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xda19422825) (leaf 0x114e2226a)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xff5f73ec)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x120890)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13165b27a)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16625449883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xf15db256)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb956b236)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x122e3e272)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c4d897) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10a60d264)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xd85a9248)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x141852)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe9dcc252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb155b2b4)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11ae2e26e)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1318b2)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd159b244)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1376674cc)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x7)) (.fork (leaf 0x16e27c4c897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12e82c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11e88c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12964b276)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd219431845) (leaf 0x10fe18268)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x14267d284)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19623c45883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xe6dc6250)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c668cb)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762744c)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1025fd3f8)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1346614c0)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744c895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf55e3258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x11d80a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x125e44486)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xda1ac32863)) (.fork (leaf 0x17e27c4d88f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613266)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xdbdb035e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x13f6774ec)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 33 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14224447889) (leaf 0x14785e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb5563234)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11ee36270)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ba2844e895) (leaf 0x151872))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10760740c)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd4da2246)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x13a66d280)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x6a054)) (.fork (leaf 0x13225c4a889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xfcdf225c)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11f88e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12d653278)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822844f821) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x111e1c436)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x145683286)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa2768c813102e099a767c805124e2002766c7710ee63862765c6b50d5e3872764c42d0d6a1a32763c2d1075d3b1626388729d871c0c3828e1c9d83132c4394ebf83fa385a75ec25d04b6385a75dc87f0dea37c437c4eb990e60aec75bc07901613ad611b82391c353ace67d8d0a9ccf399c5a84eb19cce2d3a757ce6716993ab67338b4a9d57399c5a44e539ca62982754ce5314bd3a9e7298a5c9d4b394c52d4ea39ca62962721ce4314a53a867218a509d3f390c5274e9d9c86293274dce431495391e7238a349d33391c5194e979c8e28c274ace47145d3a4e7238a2c9d23397c5124e8f9c92274a746ce4913a13a2e72489ce9d1339244e64e879caa26c2727ce4f13413a16727899e9ca339444c94e459ca2264272dc9831cb639144ba4e839cb625c2740c86d08d139fe43780f49cfb21ac06f4e7b90de021273cc86f00a939de39389210e5539d640984630b4939ce440882d0c9e1e62738c6df0ea21c92737c4ab10a617d2736c6390f521992735ce2108b61b542294e6996ce19445b44e67968a38945a34e65946e14b451c4e638b7e17042e185c51c3a1b1c364888e9cc3048443c4e4190de38fc07a4e3b9c421b4c375887f00f201ca71ec9a91356392e232887a9c8f28a47118a2a9c87291c5248e3f90f203cc29b88809c9b28dc45b8a389ca729547158a569cb3285c50a89ed116627ba72fce5f1406284a72fce5f1cb239244ea8e57138e394c4db8e4f134e393471f8e431c8e392c71e8e3b1a12341c49b4e3b9c76251271ece3d12a5392e725895c9c8f391c4b54e439c8625ea71fce3f1315393672689989cb3392472b8e551c9e39444f489eb13b2274c4e189c5137626cc4d089931cb23914720897312ea25bc4b18d9312c139664c18e5912fd397e7248e571caa27fc50089ed13de39744f289d3138a26c44d488a7135539764f789ed13ae22bc4ec4e5b9cb6257c70f89609cb739044b14e5989b621d2724c9c91c52272a72bce551ca626d272ace551cae39247228e41130a261c4bf897312ea25bc4b18d9112c1395e72889949cab393c4d14e539ca6394472689969ca7393c4d24e51931a389c4c74e4f933638844ce4e4d9c7e39244c44e3f9c8638fc4bc4e439c8e390c4b44e479c96391c4ad4e4b9c9639346838d051269393671d89429c9738f44a84e499c7e39144bb4e3f9c8638fc4b34e439c8e390c4ac4e479c8e39246828d031265392671d89409c8f38f44a74e459c7e39044b24e3f9c8638fc4ab4e439c8639146818d011261391671d893e9c8738f44a64e419c7e25547208e4319fe33f44964e439c7624ea720ce3d129138fe71f8e411a0233fc4974e419c7624f271fc94b1c7b21bc4a34e3b90d624e271cc00911d6002a71bc00911d2002a71ac00911ce002a719c00911ca002a718c00911b6002a717c009118a002a716c005113e001a715c005113a001a714c0051136001a713c0051132001a712c001112e000a711c001112a000a710c0011126000a70fc0011122000a70ec87110da222a70dc86f10d6222270cc86d10e2221a70bc86b10de221270ac00b10d20022709c00b10ce0022708c00b10ca0022707c00b10c60022706c00b10c20022705c85d00153826421800a9c0f21040054e05907e002a701c83d0015380641d800a9bff1f4c0054dfd8fa2002a6fdc763001537e633180069bef19840034df58cbe001a6f9c65d000d37c632d80069bdf19640034ded8cae001a6f5c655000d37a632980069bcf18b40014de58c56000a6f1c6290005378631380029bbf152c0034ddd8a92001a6edc547000d37662a280069baf150c0034dd58a82001a6e9c53f000d374629e80069b9f14ec0034dcd8a72001a6e5c5190005372628b80029b8f14540014dc58a26000a6e1c5110005370628780029b7f12340034dbd8916001a6ddc489000d36e624380069b6f12140034db58906001a6d9c481000d36c623f80069b5f11440014dad889e000a6d5c44d000536a622580069b4f11240034da5888e001a6d1c445000d368622180069b3f11040034d9d887e001a6cdc43d000d366620f80029b2f10740014d958836000a6c9c4190005364620b80029b1f001c20a80049b1b001c20980049b17001c20880049b13001c20780049b0f001c20680049b0b001c20580049b07000c20380009b03000c20280009aff000c20180009afb000c20080009af7000c1ff80009af3000c1fe80009aef0fe40044d7587ee00226b9c2cb001135c60f980049adf07c40024d6d83de00126b5c1ed000935a60f580049acf072c0004d65839200026b1c1c7000135860e280009abf04140024d5d820600126adc1010009356607f80049aaf03f40024d5581f600126a9c0cf0001354606680009a9f032c0004d4d812200126a5c08f0009352604680049a8f022c0024d45811200126a1c0710001350603780009a7f01b40004d3d80d6000269dc069000934e603380049a6f01940024d3580c60012699c061000934c602f80049a5f01740024d2d80b60012695c02d000134a601580009a4f00a40004d25804e0002691c025000134860028023000d347e0028021000d3476002801f000d346e002801d000d3466002801b000d345e0028019000d345600080150005344e00080130005344600080110005343e000800f00053436000800d0005) (ReplayFast.packedGroup 6 0x1e8c3258f5f1f793e4e6da8e271cf63e4a6bac87310ee21e443a8f291f9622043b08f431dca3b9c71f8d7504621cf47d28db51f663db47e08f891e4238743258f8d0a9e386422b887a9fab21f40db8f4302c23c527e9c03110e600cc43b8f2910ea00dc39e8f2c9e8b21f40db8f449fa319a43964fcf98160a546064fcd990a321c3dd87bd1c393ece44087c10f8e1f24441835106f21dd47d94fcb90f203c4092837f11053e5e411882b1e693ce679c88829f2b11f443a4fc797ba2fca7e2cc4b1c6231327dbccd51f6d3cc6440864b1bc63e9a7dfc8831f7e00cc018887310ea3d8c43e861910e621dc7b1887d10ae1254300858b0bdd3e2e6ec8f671f4d39ee7b38fc09f7f387c7138d251a46349c01880371a6e00cc43c887510ee3efc7d78f2f10f23ebc23e88731cf63f0c4414e7b90f23d0c77288bb11023b9c71f8e7b1e2a164443d882f08ae11742da8ecd0b823e2c3cc4fbf9f7e1d5c43a4f8b8c8e38727e1c8791f5e3b941bc83851eee3d0c45d88811dce38fc439873d10ee18047d28db509b2135c790864b0c8e38747e188730e7a3e9426c84950a9e178470c8daf1f153f0e7e18f8c9f7f3efc4414e7b90fa21e40db8f4302ba3c527dfc03110e6387c7138d251a46349c01b8d37006a00cc43c887508fa3d4c68b8d0d1f7e39ec439873d10f221dc0db81bf02ce21f409286011e9a3e941bf838706f20e246da84f509ee22047ad8f311f8a1f043e387c91f52223c1a882dd1f3a1edc3d1864b1ebe3ef273dce7b010e005c07c8fc71f363e5471f812506fe0e1c1c488810a663ee27cac8791a6e349c6918d191f2a0dfc7cb4f9590f2387c6878e411f2a36b27dfc87308fa3d4c39e887910ee3cbc7a18ee51f3638fc45d838506f20e244408fbf02ba3c547d28db51f863f027e4c4970cd21cb4799c9271e7d3ee6439873d1f7221cc6da8497098936b6440882f0b6236b47994fc790e61cf443b8f2d0c0e21ea7e2cf671ede3b2c33486aa9e6321dc7a68fa51b6a21cc3008fc10f821f1c3e48f311f653f0e3e087c70f923cc47d9c8731f4a13dc27a88811eb63eca7e0cf6d1ede3e247c38dd91c393efe785882f1e2a16442d84fbd90fa127c42985ee9f77127c42986690e513ee67658e1d0c8e19a43554f699ed2337a7dbcf6919b93ed61f683ef092e1b7c3954fb39f1e3e727bdcf7b10fd3ec63d387a5111d3ebe30f81bd10f93eb624b84c49f57213442f4fa9904e207c4474fa78f3e22026f9cdf31bee1a1a7d2c8730c0212542624deb9bd237ac3434fa3905e14cc3cc4fa18b8216ea7cfc69b0d2e1a2a7cec88110e6180424a8f5b098a36d427a84f71c3a223c323881f0f6a1e8a7cdc4b7097a13aa7ccce271f32115c43d4f99910220bc7b68ecd0f4637cc70e845d10f53e5e167834e9f2b0e240924f938e7a36d476586690d153d6e42788270c3a217a7c7cf8f1102223c7ad87b70f413e3e4408f870f321edc7c74f919102191c7c387990f6a3e3e413888e9f1b21dc2b08dd50abd3e2e33487309bb3376443b4f879f0e22027c4c8810c8e37cc7c3c79b12561e7a7c2cddb1bae15727c1c4b9097e13aa7b3cf6710ed3dfe7bf88729f0312442294dd99bba37642ae4f5790e63cb430786051c3e343424b8f13099213dc7ab4f7f8e7a3cec7964f7d9eee220a7bdc26b118e09b27bcce1d1d96199c318868c9eef21e41c38ee49ee738cc7b94f75990a0cfc6434f7386b60cdc1ba83949ee333241de8cca9edf1a4c34c868a9edb1a2448e86869ed71c3c4474f6999b238d466d4e018cda1b9c318862e9eaf21d433487571eaa3d5c70088811c7e21e41bf81249e5f3cbc4394f539ea621d27b3cdcd1b9e15727b2c8831ec70fb41f7873d1ec319a479f4f5f8b2a164c70c4f5d9d9a1ff27adc81f0f0e3cd444787c10ad21f527acc5ed122a17ca7abc82f1dc23b342db888f1c0a3b3a7aac6b30f821a2a7a9c4e511fa139a700cf410b6238047a8c82b111d3d3e2c7858d1c313cb679688729e9b21cc300849509853d2e24d84c29e9319a47874f478c9e1aaa7a2c87d02963c52797c73d1e5e180477f4f43825221e27a0c5bb122616ca79fc4971e7b1d5c3944f3b8c0e21ea79cc7c905ae0d4279bcdbb1bae387279ac6b10d66223a799c58d1d9a386432587989e630b741a84f2f90fa21cc0ca88750c223cb626188fd09813cae32888809e53181c43d4f2790262f8a792c8211052223a791c31b118e0c7278ec7c91e3a23841a84f218d4624743504f1f90e6180477f4f1d8f923bf278dc8770aba1a2c6ed8eca9e33065443e4f1791023b347394f15832221f2789c6e90b1e126c2294f11865e23341984f0f8dbe1d443974f0d8c661a3a785c58b105e16c2784c6e71c313c1e71a83d49e0b066443e4f0385ba39ca780c6670c661a2277fc8730e7a127c2614efd859e0d5277dce1d1d9619143544ef980fa119c43f4d5d862e0c7c6ae833b1c353bde43c80f106fe398275fc2011d7d3bd641885b09de7204c3ff4ef18a6a3862777c0db1dd53bb60cc88c103293b6676c86249dd70a4c1478e1a9dd30a441e182849dcf1f3c772c12310f13b8e423880d0f8e216a770ce39109a1f34413885e9dbf202c40f8ece9dbb175c2b686249db721ec35886b30b36168c406880b111e3b662eb8ed78baa3b2a76ac6030c12223a769c6a51236)) (q (ReplayFast.packedGroup 6 0x379c7e58ee71fbe3d047d78dab1e013b9e43a8de71f963d9c7738dd91b563f7273fcecb0d153c7654e8ab29f3334946918fbf1fa621d401988771a6e00dc0188e271a4e387c7cc87c91e3a220c1a8835311020b743e78e7f105e3cbc29987990f42192c6ef8fc09e5f349c01988771f323c744408e1f1c4e21d4417887911061f241a983870f9e0d4416e8f2f1f3622046d88dab1fc6387476588f30c8e3dbc3534f9b9102349443a803110e600cc43b80371c4e3e6c3ab8fb89e5f349c01988771f323c744408e1f1c4e00c401b8875105e21e444187c906a60e1c3e7835105ba21cc39e8f2f1fae3f8a797ce1f1a4a348c6938e27006200dc69b80331f7e3f4c43a8f991cfe21e443b8f2f1f5e21cc39e8f4d10fa3cb430881930b223d5a73fc87910ee220c3e48353070e3c7444087cf10e61cf473f8f8f09ae136479086510c9e21e47d78f4310e61cf443b8f291e5a3f0c78a887b02be118c141828111ae21fa7c7c8730e7a21e473f84f10f821f1c78e88830f920d4416e888106a61f3c1c284f509ee3e147c7888110f2191c7c887a31c7e1ed47a1888f036e1d7c7ad887c9f1f387479483791f1e06dc3ab887d10e61cf479688830f920d4c1c28f1d11021f3c1a882dd1f66374c3d1864b1ebe3ef27c7cf431c7e3e3c3af8faa9cff21cc794849709893e1627a84f71f513e6669b80331a4a348c0188873006e3efc70f8d271c4e00d47e98f991f9621d443b8f851e8236ac47d8e7f1fbe3c04303887a9f0b00dc01888730e7a00cc43a88771e5a181c43d4f019c96362c43c873d1f1a3c047c2873d10ee244c7de81b51fc239ec71b84970cd2211c42d87d91ea53c067c4858b0b1a15e47a78f011d0211ac20485550aa53d4e3ab87309cff2204299882f1cfe3f727a0c87910ee3e6c7b38f851dce3d047d78fde9f371804308887d032a188c7cd4ee7910220bc2998f851bb216d42c78fdc9cf7208c4158f350cd21a2a7ebc87309aa13742644fcb90ea21cc43b8f291f9622046ec8f8d1ece1cf479688791eda3f5c3ab84970cd21a2c7aa8e7b098a1ac46d584f509a63b3470c8ee10a9e220c43e81b71dca3b9c1bc8f8f10f638dc7714e7b90e61cf443c88771e523cb473d887f0eae3f247e58f531b163e7a7a9c8811ea6092c7d78f431efa3b9c79086510c9e0a040af8f151f86220a73dc46310f53e7e7cf8e7a9f3300c401b8035006621dc7cc88749fd711bc2db4fe9910214d47ee4f9b897a12dc7cd8fe791e613ba7abcd2310ea00c443980350e7a00cc43b8d37006e3d5c4414f9990e63ca46f34fd990f6118c43f4de790e61cf46f34df391060b8c1be8f8a9bd71bec43f4d759aea220a7ebc8811e621f3c7c14d7585c63e4e1bf8f8a9bcf21cc33484970d1613142788eca9bc337846f386889cff21dc6ec8ddf0c0218442dc887d0b22064a7a8c8231ea136b64398dbb1b6e13027ddc73d1f753e960c9887c9fa73f4c01988771a4e387c43c8fa50f923c74441835106a622041c482dd105e36b429987a10f32377c3258fc110e936b643c803310ee3e946938f1d1e723f4c69b8d191a4634946878d0d10ea36b47d786191e863c5471f8e7f0b2203e40aa801702ad36b60198877006221cc6d6860710f536b6693803110e6389c7e9803310ee3e9478e88830f920d4c43c838910ea1d8439e8881006e36b42378f931ae936b67138031006e00cc43b8d2710e61cf444187c906a621e41c483871e3a3cb470f8dad0af221ea6d6c8811b5a14d441785b71b6e387476586470d56199c70c845710f53f067a78fe511f616d27f1c88108de11d470e8ecb0c8e1aac7b7c7990cce3bc27d2cfd31a6e00cc6928d23006200dc43c8d271c3e3e9443a8f6f1fc63ebc47d8f431e2a3f7c71f887b0b2222042e0882f0b693f8e43988771fc6181c43d4fe390e61cf47968f671f0a3d046d58dd91ece3f7443c8fe31f053dbe692803110e600d46918e27006e34dc0198fa510f221f443a87610e7a21dc7b78faf1e863b940ca8e3f117621ec30888811e5a3b9c22e8fc11ae93dbe019803110e600dc70f803510ea349c43b8f6f0c0e21ea7b7cf6f1fae21e27b7c881105e21cc713873d1e5a3db47b78db11b5638747668deb1be618c47ec4f6f8ec21cf47a98f6f1f3e3e627f2c881105e14cc2d885b908ea377c7ee4f939f2621ca7f1c37f11053f8627a85670c493f7e43c8f4311763b927eec881105e3b347edc79d12361e827eccef10f393f5e7c1837f11053e167c288769f4b21e47e9803110e600dc0198877006a349c70f86010b1621d430c8fa51f12220c417888106fe3e0a7d2c8791f4a220c1c48f829f4b21cc43b8f1f0c321d8424a88791c4e3e9439e8e1d1bd6220c7c1837f1f313e2643b8f671f0a16e27cec5230a353e0e7c188829f27134426d84c49f070d3c46f83529f170d3c4414fa59b6236d42754d77996a38cc65b4fc98e7a3f226bace1d1d96191c33486ac9fab22fc0c94f1d9e3a220a7e9c033006a00c469b80371a4e348c6928e1f1fa621e47ea887310ee21e443a8f291f9622043b08e27092a35d445c81b7038204947ac87cf0462153c6bb8db11b563b3470c86670c961a8435584d11d963e9433e8f8a9aef21dc439849511061d846bb88811eb6389c2758f8309ca13d427b8f930f821f1c3e4888f1f520d443ba8f9d0f6e) (ReplayFast.packedGroup 6 0x2202891c59f10f544862ce887aa23f168c43d511d9c5e189288dc26710fd4466712862e9c6738cc3ea51178f36220288ac7a31101444e3ce88809c6b38d442251118f322202887c7a11101443671b83f4a21702d44395109898621ca883c4c110e544162628872a20717bc43e51018bd621f287fce29091d43f637b887e9dc31d5477050fb9c4a073287cc6f910fd43de7188764a1eb388c06850f384ca21fa878c26910fd43be135887ea1db09bc43f50eb9c620b32874c26d10fd439e715854ca1cb388403950e3815e21ca870c0b910e5437e0588872a1bb02cc43950db816e21ca86cce1f005d435e0928878a1ab38b40fa50d386562202868c3331101433e1988880a19b0cbc44050cb9c660e52864c11910ed431e0898876a18b045443b50c3822e21da860c357110542fe1a88882a17b0d5444150bb86a6220a85cce230a3542de71781c2a16b158c43b50b38aba21da858c56510ed42be2af8876a15b38dc42d50ab9c72217a854c5f110f9429e2cd887aa14b065c43e50a39dda21f2850c4eb10e9427e7108452a13b13bc43a509b89ca21d284cc4ed10e9425e2f9887ca12b13a443a50938bd221f281cce3907f5393e023843310ed3a5e74b8e4f143e288472c8875140628244f990392123275c25789d89c9f280c727508f822221da846c739093e39da845c2050412385a7f6c82f0b163fb2844c88107a222040788f7ca10f21cc2fd84631d8942162b78ec2a10721e40758e60a1031c9448f872aa0b7220c1ab835510b2234c82d507f90f2039c0958f42a0fb0b6c70b507b9c720f8c1fd507991060d5c4698354a06b40d44c04e4f9c9e28327b8cf71199d41de7b88ccc9c7b38f44d6501fa03e26f283ac87b0b86167a839cbb904762eea838caeb0b8e2bb2837c87b0b82149c2d1506d98161c1c606506b8e7a3d94393866f1c3141a633a82070e4d419e7168e1aa0cb2cac81d8b28a0c72be457588c315d941865dc86b71775417e7ca80830b61417625585e8a0b719d439250598f9e0e04440505781e20cc282acd4f1cc1414e0eb887ea0a310ec43a504f86fe4102826c87f04960abc137504b85620afc7848e76a0133b2c8048e1ca093049c43c504781da21e2822c80d1016223a821c813102e21fc0eb8316a0830d5c467834e9deb11ec77a503f870e0d6281ec4290d1140ee31188749cb721f40d08fa49d23054c0a88e169cbb0b5c1b183169c930cb44404f7d871a3df272bce1f08413956441835706a634a46a94e5f90f6168c484859e9d1b14942cd4d539aa6359c70b4e8f8a6617042da4e478daa1b4470c4e4385220a344464e53977209045dd4e4d8e52248c3925037a06e39347298e431d3229147238e8f1d1a397c72a8e571c9228945138e5d1d2227644eb8a17142a26a44d580a3096a21ca748c9b1138a3a444ec8a171376133c43a4e9193a627044e889e713f6280c5074e8d9d1a27847488e5913ed3a3e7488e591d1e27ec5088e5f144d39365318a6ca06f2a0453f903714de393453850379d3229047508ea91ca3298c5354e999d3239447278a11206e3a3c4fe4e519446393c5018a0c9c9f40dc4fc89f71cba40e674589dca06f3a2c74689e29d173a2c81b90391c9e394481a8e5aa07338f44d75037a03e26fa81ac87512fa10ec4bf5033966e38bc59c503196ea38b45bb502f970619d45c2502d90ea30fc3b08c40a05732847eb8ca29d0f33ac71b8ceca05333cc71c8cf49d1f3a344f38e8f203e395c4e14e8d9d1a40a471e8e86a053407c4e04e3d935221ec4d58e3d1df221ca734cb691cd222040f48b66a04f3c2470c86710e49409643d8811204714ac2cd502181d204ac093501f93723e544dd501d942a285c28685071c39406e5d98bc717922ee45dd8bad11aa2e9280cc873086221ac02450178cde1cf421386889e9f201440386e71e9d405643c81211aae048a809ce1d202338a470d500f8e7a10bc3368688a01b20442bc8804a017078c10281cca01318dc3484de98d161a442168de91c39401e2e185c11d95401635586a51bda10dc70e4ffb8d723fea801c87b0a5621ec408860b0b4140062d0887a9fff14ac2d04ffd8f761e8a7fdc6bf1c393fe624884931c3136ee43a846f09ce36ec2db4ff790f637446e6859c9feb3fc42eb8f349fe7166443d4ff18bb217747654fef8102386a7f6c7fd124a20127bec1e706513e7e2b088769d0321d42748f911cf713cc70e4fe1899221ca7d5c36505b20c5a7afc33b067a386a7d9c093012e385a7c8c87509d236cc2724fc38dea21fa794c3b705ae0eba7c7cc850f5a321a7abc72d120a1cba7ebc36711053ee606d8f229edf082c1aa4fe391060d5c46883509b6322040f0833b1f370ccc45d832c9f831d2c3aa888e9e5f0b741a84fdd90a61ba425887249e030b747c54dab8ada15c44474f098dd23c227d7c87d0a9e164c2f54f418cda38627b2c6e71ec937866f08f658cda1c9a692c88310ea34940198877006221cc7b1887d0c023d92773c49b0dd21c9a7b8ccc919963dc47e5c81510fd379e2e685c9111d3dfe66883d319a53cee43e86190b1617ba7dac73d1f693e6645c81249ecb125442b86190b163d942f74fd38ba2223a7dfc7af0f6a223a692ce1f1a4a348c6938e27006200dc69b803500663efc7e988771f323ce44398f3b10ea3dfc43a887310f2))) (q (q (ReplayFast.packedGroup 6 0x14a489051f98ed21dac70c51f78c6a44628fac87f08c2448c6df90f8a3e70d8c85f51f188de170c8f7c5bb121616da8f6c3bd076e200a8f5c09b237d47a669b8d3921b5479e09a813b1dd547960a3913aa3c71ea43d58e1ca3c318d489c51df873647628eece4b10e5476e81d81b722053e6643c8f991dc947661de87fea37707fc04c91baa0fb0b6483e51d7905e22028eac87f2392470c03d8f7aa3a700e404c90d8a3a3036c86151cf829e053470b51cd83a243ea8e5c6150bee440a8e4c12b025e3baa8e3c1a10362440a8e2c0eb21e9470e095812f1c3547061db83aea37f06dc0d0819a9f373e6c44051bd86c63cba8ddc03b21b146e6251909ea36f0afc3a2887ea36b08341078e16a3671db43b78e18a36315e443d51af9e6a172476551ad8eda192488c51ab9832306c7e78bff17c22faa8d4c87f0e6e3f0a771c88106720f048684e378e7638dc3048ee2a34f21cc87088a521b940ce1b181f921793abe753917315ee453c7338b0b1d5e40c48bc8ae320662e6c8a6918115f23a7c5e291431f8e2c3c5ec8bed1d623a745ce8bb1178e2f6c5f79189180a463c60c919118564654742916118be3da46358ea118fa3acc6468fb7205a458a8d2cc6518f5468e6328c769c7b316c61b8e3ca3433044611519f97ce30028cecbe717f5450e5df8bd4a28f40bc5d4514d972a2ea274fcb95175d40ce8198e9ea06340cc818514f95e22c1a756caf116193aae8a28ada9d4f2b1c56d514b958e2b82749ce9315653a8e7518a8ea2b329d4547515b9d462a228afca75151145768ae915f184945768ab915d1825455e8ab915b17f9455e8ab915917d1455e8aa915717ad45568a991551781454e8179153175540be817914b1d4e3aac5ad502fa05e2e5a8a5d14b1d5a453c58f514ba2964534584514ba292452c5795149a28a452456e5145a28a451c56451459d26451455a4e939d363a4c54f4e9b9d463a6c5454ea39d46450c53b4f719c42024c03c814900e53b763018e2f1db9404e12486bd0d8209148094f818dca115c710858508ee3e027f4cd7f1af63fa2743c39300b140ae1f980569d170fc40704e999d323a2a80fce991412407c8158a1c9d473a647518e87141535de6bb8f70a2cb35dc8b25161a2c245928cdcc83192546666408c92a32f320c6485195990232428c9cc6118e146466308c6ea31f30bc722518d9812307a8c5cc07183d46266048c1ca30f301c60e518597ba2fd28c1cbdf17e946065da8bcaa2ff2edc5e5517d976a2f328bdcbb7179945e674a8ba0a2a345445d14e679626399a8bbcb151ccd45d65748afca2e72b9c57e517195d22bfa8b7cabd15a545b655f8ad4a06f40dc555516ba06e2aa2745ca091d453a6674c8e8b13bd3a664ed89f49d67338c7594e9799c23aca750cce319cd3aa66708ce6a2d345a45494e51a2d22a4281bd169206e2a52752cea514f145a68b48e511d523a8474b8e99148545a67528a7ca2cf3a9453d4eb399ca3aca7b4ccd71ed13dc66638f70a2cb33147b85077998641da8b1ccc120ed35de64f8d76a2c332746bb5035993640d2816cc9920693a0e64b8e829c8b30f47224e8598763a127e2cc391f8a40b46224fc59f8a31428afcc0f22bb2fe48adcbe522b32f4c8abcbbd22ab2e9c8a9d02f17253a565b18e94a2a32d9474a4e9d96c23a7274fcb5f1d3d39a65ae8e9ea0632d64753502f9d5640bc8188b571cd22daa818d03116f140be8178b869ccf2c9c7334eb1964a3ac2757cb231d5d41965908eaea0672c747564eaba29e3aac8198b1b20ca2cb2819d0331675453e582914d95de452e56c9149958a451e558914595363a4e5438e9ba28629ca751ca1b203d450e81591431d463a6c51d8a191d25450e5318a64a057281c743c9db13e13a264b78e88a05325b47444eb39d6640a47438cf0a05340a467c4eb39d6640ac7438ceea05740a467b4d779aee32cc8158ca89aef35dc65e5035a06a32c48158ca6a06b35dc65d4e839d0632bc8158ca49d0735dc65c4e459c8a40b46244e459f8a3152742ce85205a311a742cfc518a538f671e902d188538f67e28c4e9d2b3a5471e8e6916e538f68188b809d2b40bc5c74e9d9d3a3a547348b709d2b40c45bf4e9da05e2e3274fce9f1d3a39a45b74e9da0622df274fd02f17153a9e7538e9f1cd22db274fd03116f53a9e8178b889ccf399c753906516693a9e8198b429d633ac4753906516653a9e8198b409d5f3abc753906516613a9e8198b3e9d5b3ab47539065165d3a9e8198b3c9d4b3a947538e97147e3a7a752ca6314d1407e80f8ea51d3a3a5451e501f94c6299a744ce89203e38f47428e451d0640d28a0ccab20b232b289fc76110e944f66b2887f1ac2359c1378eef062d3b667178ed8a277388c07580d09ffb22043238ffca2733894338864b0c5d414e40888171026414c18f500b9c4a402a89bce2305aa035c068505d90fa214c82e50439022410a7cece231f3944d6710808300e53ee619e8fb8a267388403c825100e544c671180ed01a138067128e009eb738847c04f03859e3c0a789ce211e2538e671c8f5aa25f07fc1018e709cdb38b4736512d90221db43ff5041a082220a895c287119a0a22735c4b10afe39aa894c873098a23dc76051278e4e240c3974d6f90f6168c47c85a09ad335a46b7831a9eb33d6443e51258652) (ReplayFast.packedGroup 6 0xe1c7c54ef99df221ea9b8c58b10621ff29b7c87f05623dea9b6ca1709f22852962c87f17c63f3c962536ba3c61d9c7ed536990fa162c43e8f3b0c3224342f4536787da0fbc395536590fa4d8e0db90a4a6c3181c857535f9d124ae45428e92a6bb42fc47090baa6b721f40d08f04a6b319cc9abc7510e614d5633793538e6e1c9a9a8c88306d642f29a7c879036e4d360789048a69706dc7825073a0e62eb45c88b98a6932a5c957856d10ed4d1e8a08c7f25b6466c8b2902d268b3da48b18fb726754d0e2d9890f0b61396630c85891cb14d06333866b1c314cfe2bd887aa06f170c23785b4a67312bc24b91a6a52717e443d516ba57245ac9498a8320524ce481b52939ca240da814d2af14dd39964418c5705ba316295cca3714724ae4732887aa573037443b5141a282220a744ce89257221cc2189028a5234a44949887ea36f30d461991b7267b1d24439533b99d23aca99ccea522d14cde2528475213d351e6a38d4522154cd644081e706fa4492999c7f70fde4442692c04f1a4a43627becf7d11014cc615b82bd1119474609591d0a65f0b04155532d8e7e0ac4893532ba562485470d5329a27e1d4c14553278c62190c88c53258eae21d2991c2b105554c8643a931f894a12a470c5283a50621fa98ec03921b14c6e39f82b10e5936466c98d9121354c668508d9d21354c5e41883d305154c5643984f3085648ec989c8f5220949262379248a62313d427b888ea47748ec439530f90fe18fc2318fc29c97392c2318f7aa3f74c1447a91fa9d0321d470e84371d014c3643a84f108de4282985cd25009a4362942c2c5227e3b2c94291fea6130dfc1ac4f5b88ea3d6a983c8730c0e10bc79651fb90f617048fd530590f617042949000a6071a2c6f78688a60321e40298879071a03c473052ff8c1a3c626ebd0a71bae448a923c87b0c0e491a91fc87b1fee48fa97ecf5f1e21499603f9264a5f30efc97c52fb8b8e407a97cc3b1075d4bde43e81a11e314bd644192f386ca42fa978c43710e94976765925d1c394bbe89290cf03c2357c70d52819d964a0292dcbd917e2300c92d52ed9d96387431c8690a5d71d9c4004f7f99a63dfc4178880a5d320bc90c527fa4fe1a4294ac6b525294b9e11e8e1aa5cb0f241d752e386b62232970c87d036e3c5296fc27504e63e6a96ecc7f2336495c96dcc8d191e3dd46398c78a5b331e464452d7952e04fc54c52d5910203a419e8f10a5a72bac2e78aeca5a32a148af52cf823e4322966c3b91e0d4b2e43d85c308c2407a964c87b0c0616fc6b752c787764432962cbeb25872ffc60a501f90f6448448391229fd73b2c8038fea9cb311d42d84e999d32396480f52c18612433a95fc07b23854af6727842f21bd4aee5428e5110f22a9455392af151a29bc75252b9a052393c74452b797322eb295aca970ad62a6273ac5270c0e39d2959d10b1a6a437a958c87f00f60a4c7bd52af952e04cc54c52ad90ee386c8e1803f219139264408e491196433a955cc6718f14aa67548e96a54f2b0c56552a58ca20a2a951caeb0ba62bb2950c5b71ba216c294fc87b0a4e180c800529d83ca449294dc63322314a660a381491c2d4a5e21b86a4a52b10b43e4924c9f0f21f40d08f189bbf37446ef8f86a4f321ec2e09278a5272d4c0ec8b54a36f30cc8db8c34a5232d4c31f8b54a4ab0ce492a528f8c7a1dfa946cd6322494a2e0d3819f11194a2628e90b8a50f20c423d8ef51ba216da942d13f1da610dc43a525ba31a46ac8c78c2b23223a1492d52698b7e49a2939d27311014a0e31b86911bea37aa940ce1d201218dc93fc8f10d1d48662e09218a4fb068443b81a91ffe21ea93dcef908c6437a93cc87b03520684800852710ed49de50b8a15017e031470d5275a1723862939c1e51f3549c60dd838b207149be70e8ec324db1914380526b9c32387c74852698b8a223a933cc031831499603a90e4a4c7306461552619106081c917525f9d96387432286aaa4bb18e43464da3a15e368c858525ba32a317c92b8c6b24b331f46465257a2c240b47b491631d523edc74b5255866e2232929c5c31c3943fe2e190fea4a306ec446524f95962b7a926c68b122e1a32925c88306fe3e2a924c5c30b6d491e29390a6a48b170c23985b6a45721cc215868b245636a447a8fe0a487115c84f5241a1aa386a91fc5c10b7148f643b85270b8235ba6d2c6891b4a1a4291dc42b09e63f8291cc88306ca3f8a81fc365207d48be9178882a46f10bc3e28688a46b11dc84f523390e61d0c217887308c6181c884523190fa067c0da90a2a45f0e1c7c5522d903a0ef443f51a990fe11848d4522b9b5236948824db7a14e36dc800522990e613c422e8ec4a40b3b4c902522782b605847305225812a026470b52238bf2488690685f4a43f416485d521da0b20e1c350521b829e05348da52198a6616e290bc14b23d547661db91d8a19321dc86388b52191485643f81d5051e43b28d7cecb0b9a46ba909c0c9018e2232908d093121a440a907c4271cad3f6e7ed8880a41b15442a78e18a41710a472b520985aa0b4c70b520781da43d2902c88101e20f4484486a90d4a07a41c79124a40721fc22d881b2351480625588730bf613c422e873d1d893e762a78f9ca35321fc31e91a89f4314cc7d051ff9c3a3b2c32386aaa3fb1ccc39d8fb0a3f7)) (q (ReplayFast.packedGroup 6 0x21e29ffc87d096242049ff8f95213e3be49df8e76a7ff44fc3a88286a77f1cfc39b90eea7e321f425993f0a7ab1fe43fb87e310fa4f542558874a7ab21f473b873f0e6e43bc77c93f590f6035c06c88770bf2429a9f7c0d710f64fc443b53f79f2a427a887c3e710fa443c2558874a21f443c4398e2307ca4fdc78483e710fa21641d283a927de4fd49ea887aa7eb035c43b53ef9c4621f49f790f51c7e1f6c8238fdaa7df4fbc2ca906aa7df43d440491d710f14fae14388c90509443e9fb93e107ce21f442c8399074e443c9f5887b10fa160471180d710ee17e429693ef214e21fc77c904b21dd4fae88793f71c463c241f3887d10b20e941d4887d27d64fb44404d3790fe43b445290f0a7df21f42c092110a5a17e47118f0927de16ac800510f87ca4fdc9f083e710fa21641cc83a5073e0ea41d387e7221e204c43d52a583aa386a887ce231e1221fc840913f221e420489f866d1eca1cfc876938d223221e49528881208e0dfc9f58305219d443e70c904b21de3be484f8f9508f20a1a952c64d2549356643b836501ae3c8c87a8d591c3600fc86291c310f14fde9f08e2307ca0f9c43e885907320e941d483a71af24fdc3f387e50fb6443c9fb881310f5443e43f866f20d61c9c439873f21da21ec40893f110ee035c0ea836521ea3c8c71f93f91ab2443c70d9059007e34dc9fa93bea7fb21fc0eb93fca7ef4f841f3887d10b20e941cf83a9074e21ec2c093f110ee035c9fb887ca7fb21fc15d90eca7e335f46bc93f110f94fde87a8e3f27ee1b7c3f793f91102444c328828510ea3e5443c913b27f718642d853f981da21e29fbd0f51012475c43c53c98e7e1c9a9f0d3e107ca4f2443f86d307ce21f442c87371ced355e43e8d5701ae21ec22d93f110ed4fd62ff887aa3bb17ec23191089df33be48ee53f390fe1cdc43b86d31c46204c9aa8e192406116c7e183650c7e0c5a9f4c87706d64fa29f8c5f9241a44029f7c581102620229f6c58b105e20229f5d04721e94fa6022908ea7c30f9c43e84ab10e9355e06c80d710ee21ec2fc858127cf204c85353cd9c4e38729e4c3e7279221f42558874a7934f249e683e507ce21f442c83d707be0e941d4887b27ce21e41bc8e431aae4da443a4d5790ee355c0d68f3b10e94f9e71190f527ce4f84840875710e94f9e06b8876a7cb193488c53e386f2390a9f0c87d0bf24f5a9e8ce710ea219cc81353c9a79a0f941f3887d10b20f5c1ef83a507524f2443e84ab10e94f2685e93c910ee388c43e93df27ae19d443e939910e94f7e2fc887aa7b31db49ed53c990f64f2443e85810bf63ef430c8874a7934f24439887d007e4f649dd93df10e94f269e48eeb27a243d29efc87d09563cea9eec49f0e7a1c9a9edc66d23ed4f660a181451c85355e6a78d372186355c77553cd87ce21f442c887b06ca21dc43e85f927994f5e43e87fb1e12154488053d590fa17e42c088731e3e127c39e845722023d9490653d38e7e1cdc88d53d181c621e28ebc0ed23ad4f3e81d85b8a7734ee443d53cda79a3cec43a53cd90fa12ac43a53cb895621d278fc873085e3c7a9e4c0d31dd54f1e4168808a78b440c81d8f42a787190470053c190e617e42ff8877007e43729dfc877220621e481d812f218a353c82453bd90ee037486253bb8bf217fc86353b98b0240929dbc6ef1df243ba9dac4b31e114ece2578874a76341845e14da58d2236946fa8e1ca46b129491a53af905e1ff26a4d0df1a9243729d6c87d07da026c97b53ab8496026c16293229cf713c473d53a983ae3b429d3d08f1ab6431a7a7c82f1e9d425643a909511f642629d2c6690e7a1ca26b8cd711c354e8e0419132a7430fbc1f387fe9ebb20bc7ae539f85620afc3348f56a73b280c74c539b894e154421c920aa1e721fc87988d722354e663ab84ab0e494e5e60c9395a32230ac8ca8e8522c24e3c7b48c6b267631f47db8c8d205a458a92dc87901d204ac86b5097a152241484b4e6590fe204c98752dda71a4d0488c5141a2824b728dbd141236e39945e48bdb1786496a752d2b9150a21e443b8a71255e3a945468aa0a5774ae495d5257a282495a8c7d1b7231d38f673291b71c793a0e8a08e829f8b46dc7e25167a572459a818d291206140be95c92911d1240bc5d74e69a52239a274ed2911d3945e694891789ca34ae47285393a5723a92751ce8925723a8a8b4d2b922d1454e95c92911d12454a8a3ce8925724a448a34eaba5723a247555149a5723a248a451579d124a4495c9156a2ab3a2495c929122aa2f528adce892572456a749d2b91d123a4a74dd2b91d123a6a74cd2b91d123a62757ce65252245048db8eaea28b4ae4744914515c145be8b5916ea2db45ac8b65161a28245826bbd1411aed45968a09164a06b450481a502da28240b28c9ce652325464673291909d0b46dc7424e45a36e30c472253919cca31729c7ce6518bd4e3631f81d910fd4e2e25286e90e4934de8478d3721854e2643e90a511623c129c3c2cf11014e1643f8e1926f218cc7e153838bbe176c70e538190f615cc2e18e5e9f4f220470e91e30c8e3e9a9bfc8770342423a9bec7cf1f153cae0f48f2aa6f7436c450910aa1f3192c94d50fda1fa245c87c53798db21b6c70c537786fe03b473052eb901e4baa9bac87f04963bac7bd50139772404c5dd53739106) (ReplayFast.packedGroup 6 0xb748d9836521820fbc1f39079217a19d49d9941f030205e481088831d9a220443c837f10fa0b741b29079217a19d486083ef284221d2810d02126f61d5c43a537b8e5e1cfc9bd8d4d283621ea6a6c87310f2386c8e1803f1a9a3f7a9bdc73f0e6e4dea6a6cd2f21b94dee43f88731a9201ec01c937b1a9a351c7bd5021a04221e2a0dc8810676506ca114d479aca350c70b541f9d9a22048d9888305ba21e443e93b32832372c711837f06ca43041f79079217a19d4a0f888310fa220443c837f06ca43041f79079217a19d46a381a110e6508443a4d4790f6220c43e888110f20dfc1b290c107c60fbc1ee83e720f242f433a8c21192a3c1443a8a03207606dc0da912728421cfc4398d4713de21cc4eb8ac110f6036c5578879255e0d9468b803f025e3dfc86e4d479a8e5092a0fd41f1d9a220444182dd10fa4ecc1bf836521820fbc1f39079217a19d40d08fcb10ea500c89394210e7e4b546a38e1aa83f21cca108874a767220c1bf836521820fbc83c90bd0cea4ecc3928f0f8eae21d2738ce7111fe3c3a6a3cd471a9200e439b887f256244cc6b28e16a833220c43e8ecd110221e41bf82dd23660d9486083e307de0f741f39079217a19d461092af192a38647848e252832507c4eb8875224e1cfca10887313de50748d9888305ba3b34440887906fe0d9483c90bd0cea43041f7942110e6449c39f941f07c60f740c0817921be3f2c3ab9426a83b0684556935b207606dc0da8a03283a043c08380db10f62b046a490dd0af23dfaa0ec883110221e41bf836520f242f433a90c107de508443981a1224e507c1f183dd1f9650747af8f230e6e21fa7bfc87d1efe2c640d48b169eff2c0c95d8a85273a459c5468aa115762adc5688ad715c641c457c8b0f1d623a745658adf15ea2c2c8328e69173e45b48b88e6722a23dfc5e88cbf10f222041bf8f7518c631d4a128d1b1a7634bc061927717723dcc86b888d22b645fc71f8ee31e3a3bd40f38ea717ee2e948a78bb120622f1c5cd8bdb175a460c5e18bd917e2300c8c691ab231e4e527e5c03f025e046aa01c8831d9a220416e91b31a3e0ceca0d94031e463f2c401542790e6068433a872f0e7e50747af90df1e461cdc43f50df81ae043c08390df1fbe34fc6948e16a83f220c1bf836521820fbc83c90bd0cea507c439942110e95066441887d110221e41bf836521820f8c1f783dd20f242f433a94190eae21d2a0cc36510f22204397872511fe21cc9d981a123a25074956941b28321cdc43f542591023d7c96a8e1b283615e4a11c803102648b443f81d5063d508639e9126a83f3ecc0c480d7240d507643981a10e7e352439b803910fe21cc03d937b017a02ec6a692551ef63c8c06b82511c2d506e44083d31b61506695681d506760c7c43d857923d9505e43d860720dd505643d85c1203d504e36e86e11c3150463708479213d503e686820100763562a06c4ab27f14b8e1b092e2a0c72bec8318ad715bd502e39b86d326aa4fce7b28e18a7ff093c1e58f28a7bf42944558f14a7f31b7c3a990809c17078c12691cca80321cc30393f6a6a71b4c9a94d599c2e3ecc86c52a3884a395a969d2d3254638729fbc8730e7a10bc88253ef8e721c9a9ebcb03031e2c026abcaeb27062bb2887c8770342431a9e3cecd278d4ca606e852d10ed4f3619f83471102386c3dd93cca80f204c9fe4d6d983232346158c7d1d0a4f869c78c6aa7ab4f549f083e507ce21f442c8399074a0e7c1d483a71ada501c994910f1aae21f46b68e2327ae4fbc9fb8e18a21f4ca4a0383a7073e0e941cc83e507ce21f442c93e127aa35b488783a91ab2501c88793e107ca0f9c43e8859074a0e7c1d483a7280221ec43e8d6d21ea382c87a93f9110221f43888875239647f43e68e389c17388c78493f9110238fc33786df0fca21f4394913f051619449998e0b10ea1d348e590ad1f6135669eb8d5910fa4f7c43e910127fe48326acc87706ca0c741a38d5927e621ea6abc3151aae34daa04c3871cc14f5e711887d0da621fc8258d5927be4f5a856c5fd0f8642b2a00c3e728020e941d49409102221eaa04c87d10b25024440920710f14fde840913f1cee1d449df82871df24fdaa04d3ed10f95006a0383e507ce21f442c87f721022484a0383e507ce21f442c87f70fc60e9c1cc93e11ada1c9c39b93bf1df24fd443f83a7074a0e649f093d5221e0ea43bb904b28014ca6a0383a7073e0e941cc83e507ce21f442c93e127aa35b41d486e70cda3d948408737277e21fc69b8ef9271a4ca43f1876d20964fd4a005329a23221d47959328a80350046ac540787ce21f425588749adb160443d53d587ce21f442c887d10e6127c9ea8f3b10e9411e1c39032a7ab17ec43d53dd91020dfc89250cf91020dfc867510f87ca0f9c43e8859221e4f741d383a9074a0e641f383e510fa21649f0910f27aa500443b836521ea21dc43c904701c622043b3831d062e35b470d91c3007e43129eec87d10e6127c3fb93dd12424202a02c4b309623862825c87f03aa34daa01cecd236622047af831ca8031fe43fb93e107ca0f9c1cc83a5073e0ea41d3887b10fa2164a00887d10b24fc4a018ef927e221f471184b108b621fc82590eea8073b34440920710f15006a0084b1213e42047ca913f08f20a1aa00c87d10b24fc47668881240e)))) (q (q (q (ReplayFast.packedGroup 6 0x353604f8d4ca89f126443a544d895e21d2a25d44b10f618340d88872a89721dc305887aa89312b443a52efa5de2202a01d1b52805382e8458e1720fa382a9b5d36b110147d68fa887aa46b1b2c22d9234a08f411c44153fda45a4ff284bd09710f94f062fd93c0a80f48b4a0351d1a3a221da87cc66721f147ee8fd887aa5ff17ec97f54478bf6183478c521787d2485aa22cf931105472e8e5887ca35b1b8c8d651b98afe116c8dc51e18ed24782819d0331105510e2c0887aa8830b4c0f291cca3e7220c0ff91f2a0af22041e49056a7b31b9c9ec53cd86924f32805c2d9049a074480553dfa7be21f2903c2e7240d43f687e887ea87f025c98e543d8292027c12c9134a8770e140dd907aa423484443e54398afa14842a790b8a86f15fc2368455237150d699f85e51e294d269a48a98a2b3459c8ac5433a07618648514f1388b211e478953a1a742220aa18c803285f0fbc44154118aee5042a16c82d100d50ae91c8876a853204c40153959062200a8c1c2e505ce385a69dc5810ffd509e215868ea83b148485354038cea1cdc39654258e5a3d5c78c84a1013a21ca7bfc8831d7e508e1b190be9a8f30ac742541b80a643626a6c0a11c2d4b960a592e4a1b7436c45590e2a6f70b7c1708e169fe721ec7f990a6a823116ca0854218c7a48da8c7d18f2321507e7c788809ae73054946d391184e3f126a2c73720d13c8e54b8dab153140864398ec511da3f8299dc6190be93abe1bf8880a10b2a5c54c92b5210945466ee8e1c9a3f347c68e927710e64db443a5397a72e39dc39b91509c77186443a52639806498c742505f9eea3f344404fdf977223545dd51a1a34238f29cbc6d7049e21fa8a8c24f10fd3d063378f40a813502443c50df87d6216443e508990ea1d5c84d512b8eae1ce4398522da45a21ea743c49b08ae15dca084ff3921e3fca9d9d255017a030c7af516d8fe21fdc8934dc395ae41c456f8af4a6c321dc21793609b9722041bf90cd119a433aa0cc09f23694aee441887910fa2c0c766888106fe4aec54291b31eea0b746318c75192a0d949579079217a430461083e707de32fca0c8e231b96370c6e38aaf157245b49d987e10dbe1b4c3f58bf710fe2f8c66992d504a63f3c5e78e87225642245d288751406424474c9167151a2a8455b8ad121be2b045658ae520c645c458791771d623a748a8939703fa3ecc7b18872a1bf21f489586d310fe1b7c1298bcf1f9e334c5f18bf725762abc55c916d07ce32fc1f78c21160621e47ba8c6321be19d475f887d0da621fc12983e307de0f7443c8fdf10fa40ec82f8e3b1ec621ca7efcf051fbe06748e48eaf26753f7e43d887d1e0a4d6c0d28873214e3cfc39f8e4aa1bf3d8c439935b036e437a99dcf731c85422643e912b1f9e334c95d8aaf157245b4441888110f20dfc1b290c107ce32fc1f79079184242f49578b03150a3dd463a8c952066088c8448b9117722b5c43d8ac120e22b3c8b98ae31cce2be48bc8b0f1d623a745ce917f1f8e461c8c79191232a45847b4933b1f6e458c8168c8d18fa31ac9c78e85185630646018bef17b6406c5cc8e6920ca2c2c57a8adf15962adc5508a8d22ce21d4848939ca2572c640d28b169ca72ee45dd8e53043e08f470d8eeb00fe44aa743c883110221e41bf836520f2430485e8c9510f221f41f783e70da621fc0bc8181031222041f183dd0cea3a1c09788751fbe34b469791a70e7a3cfa743c8791606308465f92bb155e2ae48b686df0da621fc1298b171d0e2f3c7e7888106fe4b545f18bf70cea21f47ba8c6318ea386c77590211a5241441168ba51e462e947148bcf1f9e2fdc77c8d3f1a8a448475f887b2256170486f913f1d964812791cf7b1e46220494c80f107a24a32791c21921bd408636f86d310fe3bac58b8253179e3f3c5f18bf725762abc55c916d197e30845818f7518c63bdc810887906fe3b940968e611dee1b7c369887f1dd6094c33a8c2106ca318c39f8f23064a0c8492a8d7305153c8e791941f1e7e21d2810cf7b1a7e3afc8458ba521bf2e4456b887b158241c4567917515c6399c57c9179161e4e5c7588e9c9d5f21e48e48eeb1a663f7a743cbcf10fe3f3c5f18bf711023dd46318c75067636c40f0828f03aa0f4486a887b15822b5c567907115c645d457c8e67161e3ac474e91511d0e2e949cb82111d7e34fc7bd539797222e748308bb123022f1c7e38bdb230e2fbc8c78c03272d3a1e845821f1a8244aaa0fcb17160621ec83892bb155e2ae45608acf15ae2b8c57c8b0f1d6245b48ba8e671d3a45444eb887f04a62f3c7e78be317ee32fc33a8879255e2a147ba8873273a459c5468aa1156e2b2c56f8af5161641947348b9f283e2b5c5608aaf10f24abc54289d7273a459c5468aa1156e2b2c56f887b20e24aec55c8acf162e21fc1298bcf1f9e2f8c8b68cbf16063dd439f8f7b1a7e3afc845815517222e940ab90611d0e3abc78e915f14e2041c86f8fdf1a22414473c541fa83e3dec15d8b9117322ecc8bd8fc7230e463c8c8919522c23da499d8fb722c640b46468c7d18d64e3c7428c2b1832300c5f7901b17b5507e5608aaf22ce2a345508ab715962b7c43d90711df234fc85391211d7e422c2e085c317222e9476590611d5e3c748af8a710ab6156434553b3a832372c711887d11063b34440887906fe) (ReplayFast.packedGroup 6 0x31e48d15163a2c63edaa8bc7390d96424624b91418ea61cb2a8ed51d228151b6a3690912a2e38f29a3d51d268d46dea36951d236d4d7ea8b909126bd495ea8e9256a28751b48a1546faa2e4244a37902ea30b51b48c24fc7a8da3f1a751d0911d45451e8489517228d3aae84895171d55452684895172291455ea369517212251bc8ab515ba122456a749d0912a2e3a4a74dd0911d353a668488e989e3b545c78e5145aa2e42448a2516faa2e45ba8b5d51722d62af456a4f69aa3a3da27dbd51d1f6d5516a368bd8aa87545c55c5541aa2e2adaa9fd46d17b554f632391ff11e61a9aa9dc535222154e63ad948d88721a8272fce5f29193b5e32791149feb3fd476b8f34aa6f125473d84cc9e6f3aec79b52538b82494aa9ac0d721e952368918d6f245a52328aac0e521e9454ea8b946d2122454c8a1951f22a94d16a8e9165268947ae94c91eaaa5f093ca3c548387a2520aa99c093012e482443a809b031e5124441953310a6026c04980971c4654baa99cfb310a63894a97953310ee0d94860837f10f154ce43d85931afe214c30c9222aa630f346d84ead9d5a4192a2ac7571ead54be441920910ea063c3ab952f06ca19a443b939b28a954be44190c106fe21e2a96c669273134ee4088d3aaa570dc484750e9a9821b4c8745529900624a4a3c552783ca0a12a92c2c92071548e1868311223537ae31e8deaa8531b4ca145521a3a24ab2a8fcfdf17495476a8e888119a220e4669551d99a20f4c669551b95ca418a744c87b0d5e1ad4765845d1e6e54628f3d1e71d12390a8ecc3b7245a47644958802aa333b144778ec09e6f429c79b9122a38b035c8e25517955a4cfc557551591060dac85f55139a72386aa88d3e118f9543e33886731c3143c677590f0aa1b4c44818c60527ed542615d95089cbb075c72e514fa29e40c2a85c1d72a153dc604182511ee1542e1db831eaa13010410e5507a0fa42faa82c28911520a2aa81c0db2189540650b8a150a0213fc44754ff91060b5c1f291f2a9fb3864a099118a9f7424443a8a0326da3a6a9ced39d2123424443a54f9a7222ec2a7bc57d0afe38626f5c87f0e6e37aaa7ac47b0e0153ce1b590baa9e321dc01c908ea9df393c022868e9abb386c0ea8d5ca54b4a947758e1b1ebe4352a76cbc720362ee45dd90b117321af46ab94eba0ca2bd458554e9849a385aa73d28d18cd539614088d705055366a6c87fca9c74b14946545ba0ea516aa70c0d7062d352e88d8d4b21d9537643f846329b94196a3790649c7b51bc71e5031a8de40c2758d46f1d6145dea3791769ccf51bc7335153a8de454a8a3d46f228d4556a379154a9bf20c42bc87fca9bb21fc4098fc2a9b7092c1408285058e390aa6cc911100d44ae24b912aa9af21fc70d8eeb03a643a2a6ac4970e7a1cc2a69cef9213e161443d54d18b82170c70e54cf83b643eaa66c287050a44fc79586aaa64b414402993250d4945066398881252231f48a0919b18ce495c6318f8f1919518643d846328c1532e43e81b71e294afe87690ef03a64afaa64c3b3076a518aa63c3b52219531643e83e7292d530e439803f234d530612986d710fd52fe44182cf297b0d9485e54bb82d605a473054b981e20cd2a5bc3c707a62012a5ac2af04960aaaa59cfd706ca4c0ca58c42f10ed52be7848e231c154bc676992f123fd52b639494ab924e1cb27e4c7571f9152a640986cf1001529e10394a5870e3e0aa51c52127793bce3698ef2a943214c36f87fca93f12542fd85f4a54f2be48319071254d527643d90071add4f3e78c8fd5279d526e7659009085a4932a4cc2dd11054e0e9c1887aa92f21f49b288ab25c1525654b856f153142c65dc86c1177545466d1915121613d5e39b86691ead524e3a9948ea34732246458f8f18c6468aa48d31f27f1523e98f8e190cde1cb2a46c31726534ca443d548b8e6e52029e8c8531af635e425993d0a91338b470e548786fa0cd2a42d44b214d4fb642993eca907220407893dca81b214ca0654818ea23f42a3fc5830b0a3862a3ec535217151ee2549170a8f345743fe5477a45a0edc402547590f206dc77b54738a0614247e65471904a17142da546f9632512c58b5169a2d22a14546546d97a22f3c12986d710fd51ae43d8811214d49d68d992749b4f369c70e546989f613f470e53c985624f2298cc47b2631519e39b873f277e35ac88d4eb790e6385c9128eb6a8cb128c2538e18a8c704c4096888ca1a721ec4098579203d3df64408f7d071a079c46e90d2a8c321ec40986070b0650729bdce9126f643d2a2fc87d013606847eac87d1faa3c629f7ce4727dd517641a90aaa8b7375c70e54598c66391c88c5457905e15e490c92530b715156a268f090e49514e81d81b70b6d3a5624a85f4a0db305460b906d17ee46727b5c70b1ed5457612986d310fd4ae631a92369d1304dc09e8eeaa2e31b7c3a98724a4c3220c1f69260a2eb45d48b88aeb15da2b8c4618ad6a327094c12590809cd31cdc3698730a71f21ec4088db69b6b44146da9108a6974d2c43e53e3870a4f8a91ed23d10f53916722938ea32339148c85065a0ca39a2728ce51154945a68b48aa6a71f4e3c8c95291a71e31b27e2cfc5182230a271ece3d25223a2495c915c9d3b3a749488e951745514674e8b9ea7233a745ce4fc59f8a4e42742cc2d1d09)) (q (ReplayFast.packedGroup 6 0x118c40d960f110621e41bf888123c219a439b9059230a21dcb098e8d2b8217ec2b991dd2702375c7f9842b1c3a3a04ab055c1a3c221f4ae0815102a646d497a561590fa35347a2560190e63e9443a944b1cf65462740c7791d01570643984630e6e21d4acd92f5041a0aa4ae096011f49584e0ff9514ac2341b4742560f8e6e19a4439956710e95836a288bb0ac1721f40d08fd528be3c3ab04c1af298d5176428875928b94f6e8fc93db1c31581e4078e9cab8321f470f95531d225702787d44d1e1d3a36231881b0e6e18f424e849b1c3214942ba8e8d224212ec803868eaacf125cab35605a89a3c3e787872cac07452c8fa4e978ae6494c2d24ed7910220b476b4ea99d523a5a7d3d3bd214d3a064408e811f4d580670c944b0aea3a32affcdc320c951a650b9469142957f674c915eabf72ec4adccbc72a8557e66348c79191e40b46bb8ea92bf23a5a9b1d36310f9484e50b92131429495e92b8c152b723232ac3c87b158241c4ac355f9ab163a0c7ba8c88abef57cc60155f5849e390c143518591061cdc1f3887d07ca437c73b84ab10e93a763b393eca81f301460c537b9d3e4184ad3557ba52231f47ba8c8d233655ea95fc87f05764afa68acd151a264dea84ed09d10e951663368d8328b134466888d0f281d45de8bb8e9c9ccf399c74e5179a2ee45e2750ce6722f13da67b48ea09d533da4754553faa7e4612af9d53f17e1550ea9f8bee9ca33944aa15169a2d2550a758cb111d6155065519540abe30f4c41c88809fef3fdc43a4e899d1221ca986d30d10e9541ea838882a99b4faca664fe79fce21f2aa9d55310e5520ea418880a1c321cc01f80c521c152ce1b194b2a94f529c44155efa9320fbc86052dd9b02360c96e5309859e0d9498451dfa932477aaebd5d710f9566e36a959a9feb0b847fa5519aa3221ca788cf1111014e6e335939aa6ef4ddc43c4f9d8b0e1dac29a8f9ca8830934a204e79a0a239e273ed3291cf941b683692c4abdb1b143619268a7f714d49fd4fb7808a0acc7db55c3942e2854ae19276aaab555464353fb88f64fea92ccc731102478c92c4e8d9d1a21eaacbc8772026036cacb5579aaf23212af5c7b3190d57a62b985f4abcf2bd475651dda3ba21caaf2c5350aea16d2af1c49b093a3862761c5331d8557866cb8e189e3b3c748a555dfa8fe52a2ac8cd472b214aa68168e83255141de8169076abbb193ca9c52c3a5863a12aedd0c311424312aecd44b21913a967529540aaa35544aa75545978a5512aebc4950c323f9a8fad07115e9556e159821c9d7721ec75d955b1bae47d2aeac8770342574e6d892ac9f6f3ad410e55a3942e2854ad19276a0ef35dc7418f6920ee3a847db8eb2aba30c7c45a8318ab9f3cacaa751b988ea46e292ccfcd18c64962967c039259d573691683b71e6d572e8f892191c39572647d8e8ea5ff40ec97f52cf82ea4b3aae3d2530b7157169889518a02332146438fcd06920d1c80855c39c5a51a26f7c87d27be428c04b8e909cd7138c7354df79102191c6fb91149beb191caa78df51bde1bf2ae0d44b1f4956fe44087a90c8e4452833d3bb214d3e9e6c78d891b1a3e9a6abcaeb15da355c0b9817120cd55d60969574ab7b4a4463e55bb886e4252adccc7d1d0a4f826d0cda122114f363de93ccab4329c443b8879150a4abcad055b790fa3ecc72d53b1a7625512adac87d0136396aad9cbad2b4d4f16a2593c4ab63285c0648a14ab5f518c8644ded9816303414b82991119560e5d290612b0554ae43b80452a5537de6fb8decab5b03049d955ab961e3ac27f3c5730bf6440a986d30d1cf63f9aad4caa12a81566e22d959aab4f2f0caa255a5808a443aad1ce2b28d1501639b94051ced56868af8f1cab3f1cdc893559d9c9e0114344559b8aee4cdaaccc23721a955863a19560aaf355e464350e78b82439aacbc8771772404c109821502564312acad18f1a8e4962ac9cf1d15995646722928d2a39563e78e8ea6ab1b3bac7f7509d88de4272ac5d0771f6d56265cd8bacab0f3a9c8a75585978655145f55583975a46daac0ce2d20393fbe145828703ba3fba832cb0b20c955fe78e8acd15bd55f64f6887310ea280c9b68eaaaaf740b49a25259a32a4f8492c9256aaf30d1c1a48e1aaac33b2cab0557788561a2a817d1a5191141b65f68bff20da40bc60a55758356431aa32d4651c3210e472b4ff5829a47127f8cff11fe935be2938d6eaae745348a153e58c664f9287ec70521f955c631d877ea04721ec40d9022a3eb47d470e50a190ea1d6c23d90a0aadf40ec9ef556d8a563fcaab5d187231d55a624b88749d03242c74055678eae1cb26d0cda11d893a3640d8e8ca55335dc83b92a8a1571d748554e819b123634ab1530da61a3a027adc4591eb55596a2590a49bdb37b4aa7509d9b1a362c73d909d11e64c32ab1c88123c644547ed86470a663872ab0d24d08564022aafce291c395576409887a9ff31d0c9c24ff78a6a3fdc7fc8e191cf610e484a553daa7a3872aadc5830b0a4e12aa6d54d10f9556643e819d03664292aabc0d726fd55563d987b9111d554e24e842722114bc676592f0aaa348647f5554f8d4e23cc355554d833a06d4852554b90fa0674aa4c1b51e31551e36587510e5940be7e78be09c7b170c2e092690d763872954cf691f6e4aa28d1c88118e6) (ReplayFast.packedGroup 6 0x1b4cb03562b9f8e461a855c833215558a60738e1aa047116c8115627a56a525470e5251836a4942b12ca1709fe28526d3d3031b4d50863a19420ac4716044298ef2ac431604b0fc81321613a563008e94a72b162c9ca50cf910203c4867561d87da0d62aaec1391c3540f6337903c9d874f548454d1581aa038c68a4ebd8eae543c726549d8ea612ac84052d9910231d47ba92d8abef38d44474ffb90e6118c78f541d8afa50727e0ce3f1cc136161a090caa5a34b4481495a8a36f3254816514781d2433a91bcf41246d450e2fc94f7220141b639b8f410e594b468ac92d12a81392644080e9067a3922944c531251157aeaf58c84a5a716042fc90a8ac072b04565960310f543e63b890f8a163200c49587fea153440448090a8a2fb2e948c0917d17722eec8588bb10d7a4e44969959195ea3ac26e1cdc311054fee41b93faabf74e44afd54eda0a23c8280dcd870a523a5a978c873085613cc882558788f616da9c0c6690ae64e026e1cdc30da646126e1c88310f641646e1858b10f20dfc440882f25d7214ca145059a0b2220a6e1c8791b860dfc441551d9a32504668b8d1b2559370e6e188830da64612990cbc72a7d370e43c8883070e1b4c440882f10ee21f443d857910262004a18949925ea19d46e1864f0ee61dc49908875282254726e1c87d10ee220441786d310f615e440994311002526497a867528520e1c64a8cbf1b8621f4440882f10f615e4369881328624bac6318c952b0d370e6e187230e3a0aa497893ad1e3221cca25846320ea375c7449519203647fa6e1cb0310f641c456b8a71272645a45608acf15c62be4ad58877255e4e748ac95a91596370c832945122d645cc8bb8387174a2ec48bd8adf172253b4a9f8b992b215476a9c8ecca5e315e481d92e925e155f6abe9582a13b513c84e5583a29e41c443d559790f63aac838914ea0373674352558786fe2a141c3939d2b422c0c5609587160621dc9578a7127262a34ad48ad722d22b4457192a72b562b2c6e1906528a245ac8ba9177174a2ec48bd8b9b203654fc5d68365110220bc40988011e5e07fc6108675285221344239071197e31cc5fb959720762e945d68c2118e622045818a7110ee418439b95832b4e321464395f30f7a1eec601918d2356463c6a3951d251a41b48a191471e1e4bda8a3c87313da559c80e9146ab2f2fdc33a882f197e4ba4acb91b7190a321c3dc87b30f061eec3c094570b7236142df92691f823fec3555147940a451a978d2f123e221d2ac8cc21273a5644ad09586ab232fdc5c8959126f657dc8c5559197224dec6fa95f320da300c8d595909b5336a484a55a5ab4a21daa42d0c9277a5212b0dc63d0d11558616b9238ac031dec344508785ae3dfa6facba520c255ca71ec6b91c79397e5658dc2a80715e4a54537fab3a4dfab07c20d05b242faac3cad72b0d53763a194dc9d6711bc2dd4f699ed23aca8c2d18510ee583c1b282d710f242fc33a940310e61d0c72f8ff51bea0b5c1b2887b1026421c43a4df590fa3d14a0c96049cbf21dc16b8365280621cc3a19185217e19d472f956710e9397e43c838710ee0b5c1b2940310f6397c43e887308c61d0c8c2837f217e19d44409059041a083c748881310ea37d415484972c0214ccab04e5f90ee500c43c82d706ca461485f9059070e0dfc440867510e61d0c43b82d706ca21ec23185fb0ae6397c2e085c3200e21d44398f2d085654f2a01d18510ee0d9416b8879217e500cb0d918505ae21dc1b290bf0e6e52727c3d0512439500e43c838706fe2204a01864f230a21dc1b282d7217e19d443d9059106e3e1c43c838710ee0b5c1b2887b06fe2204a0188370c9e461485f867520b23af443a4f879f0e21d481d875b08f6553c9a187010d6a3b0a75ec57308f61864aa790070b6d500e8c2887706ca0b5c43c837f217e500c75e82572ab93af643b836510fa3e1c0d0811f221e430c01c8ebca807461443b836505ae21e485f94032c36461416b887706ca42fc39b949c9d7b035c75e561b90fa06dc7c3549d8cea21d46eac8531ea5500e43b82d706ca21e41c3918506fe42fc33a888110f64164a01887906fe55748c2887906fe21dc1b282d7217e1cdc43d85730cea22041c39059054221d43ab861928ba3d4c8f8884b2b8248647d08839104a3e541408f2b2a9e487479a84d10bee3b646ea949ca8073e1c43a903b0eae15e48eed2e923b9557639b888110a639dc25884b32aba4fb676693ec9f0f21f49ef8f8710ea054c0a8944d0eae500ab0cc14f029a3dfab0bc7392acd55866c78d8710fa21ec106820f05523a4478a903b28ad495e8c88bff232a495aae6c675217d421e43d887308c61d0c2b985fb092a429c98a90872652573418b4e81a89e512ca8c4ff3a3a24ab2adac039221d556e1b5955a9d5b41c4756560b9d6245daaadc0452ab54786765953ca1fb118487e560f91060b5cb07888310f246148f0837f110221dc39b86692c0e582a8f0d60f110621e48c291e110ee0dfc44096072b694e063ab861923bb47c4ae04f5389563d4aae0cecb23fe3f9621b8ed2ab6b21f4ada815102a646d497a51e19106416443c838706fe21ecb078881230a581c44091e10cd21cdc43b887d034221d43ab959b0e5a5094a4784a9207615d48f88fe525e13a3660a8e84ac1f220c16b887310f6))) (q (q (ReplayFast.packedGroup 6 0x21cc919846328c2127424d93849be7422c6f954939afa35e46bd9492a66f163c99b4e3b90e61cf498a50fba67e052c7674d6b9e56193c1424ec38af220bc76756358a9e58d2a33cef7209234c4977567990ea59e41f3887d07ca437c3349398ac772204b1d8e1aa7ab451483256679e56473283bcef900f63c7a8a3c8811c363d7c8a352fb9df24bec43d5067aa1e4e629f6cef92526429a9f3d3e710f5425e9598eeaa04b409443d4e0391023f6c8888e030f96223ab3cc3e710fa59e443b86e70dd248343f287fb0fee437c43d93f10bf23c2484b85212872169c800565f8da621fc0ea9644acf321ec1b283e710fa59e42558874acf321d4b3c83e710fa0e9c1cc83e511c6437c3ab887906fe597c369887f1f9219a4439872927da512c2fc9067007200fc83b82932ccd41de1f28fc910e61b4c43f887920ee0e9c1cc93d51c2e01e4a3391d11c35419e43e85f928961cfc36993bb274e04bc99553ed87ce437c79d567987ca437cb3c887f0da64fb439b8e76acbf1d5c82d53edacf221fc40986d311020f9c43e84b309624fb2b3cd67907ce21f41d383e521be21e443a84ab0eae597c43a83e51f91597e43986692cda1ca439f81d52562597ab40c61d1dc144e67668e191e1244e29dec6d3211944f643c913d2cf20f9c43e83a707320f9447190df277a5a04369887f10ea12ac83386750e521cfc7618d6b0526597a761d0ef00f201ec7615067870e0d9485e5681a77a238cb3d83e710fa0f9486f86750e4a12ac43a52bfa3924afa9dec75710e93e460958f90a27b0f9c86f88732bae21d2b3ec5251e11528e1c381f926a13e460739048a1270d94a7050258b0217e4812567987ce21f41f290df2cf21b4c39b8e77095621d2b3cc3e721be59e4aeb8874acf3437c1f283e707320e9c43c9679069a21fc43e858120ee21cc69b91c905264f5484987e51f22446c77c80791c2e387c6938f092776528c85350938cea4e6443a4f918cea21f439f887509563cf2b3cd67910ea437c1f283e710fa0e6425587571f2221fcb2290809f23575c439567987ca59e44398fc910e959e643f887907ce21f483b83a707320f941eb83df11c6437c69b91e7052619a49ea887509561d5c9cc87290e7e446c03c8e171c3e00e47849679015243242a792d2acf300e443a8757095619a498e930b2836414470d96791c5621d47698ecb0c323e42b3cc88106fe4b5283bd0df07ca0f9c1ef83d707320e9c83b887b2cf221f4849834d2cfa1d5c43a567d90f219d42c0887f1f7621cc69b828f0526479cb3e87e5227a12ac43a513d8e521cfc88d8ef9227a4ef4450803f1c365a0485385f923a144f67d5913d265200fc833567da73221d2849c3e710fa424c2558874a127437c1f3887d10f6160484990df11c60f941f383a72cf221e4712967d0dd243ec33481e51e5652f482c93331b8a38646cb88750eae4872849d09307ce38ec43e5681a65214ac86153bd8b024eec8539025277959fe71f9332acfb21f4334939910e959ee1c394bcacf341dc0e8887eacef21f42fb8613220559d630d8ee0ace718649a1567190f20e1cb1f566f9c7e16d283bc3e50da60f9c43e945510e9468e6398c6918f2468c6479076acdb19a473452c7857a4b1aaabc87706ca555a731c669293546e68dc86c31cc557b643d91232bda516a871c87300f60adc05e90e2acd7512c0d09108acd321cc15d8d48a14721f47d990a29ddb21f40d08eecaccf01ec9df52d1a2ce21e45428a8d25a159965658ae5254d428e43e81a1214555b643d86072ad9598e43984630e723b12b30c13910f1597eaeb887310fa18642bc84ab1e764844a258877255a47d61b291d0a28b4e748b38a8d2b522b348a291f510f555d6aba8876acbb22040f282e52905596e6469345a05a4d12b2cc88306ca583ab2bc8530da61ffab2ac88306f2594e1af90ba9d630de485d544591060b94a2254278d6a509a831c87710f229c49c99169255e2a1454695a915a22b045658ae520c63ac4b0195a114063a62756d1491d595556aaa8c84aca31d6c2388700abb7576c43b564fa9320b5c400564d83aa470aa02c8532809592e2e591aeac93220c167837f2181591e5c88df4aabb1f743eb9114a68b45949a2916310b23aa2901c87f0daa480a99ec2b5267947de32591f6a7bb0b8c9ee52d7952e2a6443c92d72ab94ebe2c593aeaa2743249d39512a94320b4a505645a2ba0a3c69b56439dd634dab20c287227e1a82b1fc12f00a23e62b1ec87d1a9a4a64a65550390ee3bac8e49502a58f0dbc963547984aa51e2b16c3651105502e43d88112241421e8438882abef4114afb54aba9564e92abdcc752af62202b18d631040e214c33a87370da61c9c2558874a37349a43628e62ac6f12acaf4561b8f8a586ab18d63110f658dca4c9622ac6f21d443d96370bf2214c36995e92372502c2fc962ca817153ca05563b9ebe077c868563990e61d0c2179106ac6f12ac43a50a9901e42a2735d495202142a68d987feac6358c42b9887aa5cf09049734f8d9f1a3872b19c63324fd58c6b188874a8fb3b34a3e563190a658c4b1983e710f617e49f890a90a9e391c73556358ee642e2b19c3871f0558c61f294a69cd71cdc2559127242242047358f409f8340ec7e055e98c3257a2b17c76711013a5630c858b1d2958b69308f3aac0f) (ReplayFast.packedGroup 6 0x36fc74885b50f1e1ff2780c6af0d6a20b470e91af0a6616d423d8874a43b21e435a969110fa0fb439e887301361cdc43f87190e2e1cfc339864f0ea220b436f91b110ea10e490e8f010ffa51e47a282ab10f611ec84a82c50e023a3c6de8efaa7a31d44327887d26b20fb433993ab0d5210e443a4e7987561ff29acc673040e1aa421c8874ad2321d4b488883293219cc42984b30dbe4d6473c93d10c9e1d446be8d791af64e6ca32843910ee19fc76986ad2c5a081c82c90bcad2319cc42984b30dbe4d6473c93d10c9e1d444168d7d1af235ec43d85810ffa21d49cd9465087221dc33f8ed30d5a220cb488207227a41647c54e7990a61b7c25986730c9e1d444168d7d1af248346cb887910ee220c90e8e7929320b5c81587fc9cf30d9482d502b8b0221ea83fc55124153f7676686691fb9406671f80f10b61510e05380ab2235431675f968c9aa751ccaaa4e6990ee48348575373910608249b951f591060dfc17190c09a5b58c443b4f0baa0a0a247ca86191e1538e63e68e38a3d31d5cb364f3783fe53ca92dd05124b540e61f090389c731d7c71c534d90f20dfc9a652a1a5421a427d7cf2b0c9e541281cc2c720714c76029931ca20321dc06d812b2bb5504622a846d213d483e335920e9a5f36346c5946910e934d624a845f0e8613c469cc42f0c021332b25cecb1da54ee687b92689e5359e47945145a89617ec7d24e519ca22a5c8b4939314e229bc45e8a98ac5358a443c4ead9d5a21ea749ce93228951f66bd947cac8b1b4cb2253d59d264f5280dcd8f20354a4e94993b89c1f383cb254fa39f462202b1ac5932c6958feb1f8878a7bb4f74440567bacf6220a7c8cf9110f147de3b491f6a7830dfca5f54bda97a220a969d2d310f934566878d14a9e753cc4415609857a5822aadc1ff2ab543f687e887ea9bb537443f560fac1e220a787c09b1e1d584eb098882a7cb1b349f24deb9bd621fa963c1af258d4cde3749336a947528c44150f98db243e2a2ccd7d28b1345e68d8d1725ad477e6908d1d25ad43968728882a4871ba492151259ac6359c89250e590f20a9c154820d041e5a84872816123bd5a8643e929925c1477e872887b267e214c43c829d0552477c43a84ab2d42476c9e08d391a6a34bc9dd834b1f315a86103820f041a439494c887923be214c33a82a910ea12ac14e933f10f65a8443c88530956472c3ab880b101a5044b49905906fe2204b408f351da6553c82884390c963d0c69c812f278221dc88191011f5e48342708f371e12534c8f456a1a4365a4c1a5837f110242c437496a110ee04bc7a18d2d27763ceaa08cd192076476c908944b0bf6504443951df90ea43940b28675054a0a74872820f041a21ec94c91df23ea214c25587571cd221dc1b28d53245a4cacaeb88729aa74394429867509561d5c734829d26ea34fc8da8e23041e354c43f8eeb267e486c43c82a1054a43140408e1b288642c436f8f092a0a10e4795921d20f1431642982870dbe20c440151f5840e07fc10790e523be4cfc429887910ee04ac1b280db23ea576c862944b20324f2c025907f205639e28efc20f041a439443d929924364cfc429820710f20a7415286751c6e4fc42fc88750eae12ac8e58e6924223ebc30e8f091e6e3d4c439873323be38ac8a390b11016411479a87cb0d5657043259436a28f22041679146a86f50dc70c51df90fe4ac49958e1b23b2477ca2156a190a61b9c38f920d2d41510e44083d11b61451e6908d1d11020f448a350e5840e21e414e82a5055219d48728e2301d6510c16d913b238a4ca406a8877293e3cdc43a549f90f2214c43d85810bf24f2c71b887f10e6527caa9905906fe0de41c2888110ea380c713887529a21d5c6c78d8d23fd380e3ab84ab2d02400488f922d10163be487792b323d20a44146928b1e86472c7024f3790a61d5c9cd8f369c0b414479a8ed2a93f4dd4995922d27d9554e43c969327974f2c8ed544390a61b4c39b8f5310e943961038879054e0a941548675236a020c8728ef910ea38844298757095639a443f93a3288621cc78f887b0e7a535443b92010bf61b9ca8c95531c320d9430c887b0bf613d427b88530eae5354a4f8dc11b8a3724b24911f214e22043ec8e05101a3b847ed93111c063cd43c287b120095aa677595049db721ec290947f1db55a9e82288029e6f3c24a6a4da19b423cdab52c36321793e4e44190b10ffe2204a4c8f92ad4748b488d56a190fa17e42b99100ad3f17e443d569d92521ff2a2fc87d07da517aaf0cdc52bc156b62c08811100947ee43d881123f541d683a887a9ae301447724d4b860a036c1808d371a9635c29d9d3b32b5a02ec7af569ba832027c0508d4d20fa4732b4cc8770a424d82b4bd38d24fd5a5643f82b100f2446a950c8ef0d1941d622e90749b7721d43ad903b036e36ec9508efaa20b21cc217860f220958a67cc904900a258a2b49d0491a623982726c4ab0eae3932b48c2d71105569643b836b2b49450e43e88530b024fc48a1568f90222002b2bc80f2cad5a36441836305ae42fab45c87b0b0221ec29585f9271d4ef642993bca7733be49dc545d8c321f34a2e5689922616b4800568790b221f2b42c6752acd5a0e934857323dd4cf67e78c18a047408c43d4ec19fae42fa894d1291d82441477c933d22354e1643d887f1026)) (q (ReplayFast.packedGroup 6 0x423c06b8fb31ac63584a1584392a423b4c68d828f0d6e352c86a542b90ee58b4a6092b10dd221fc766942b10f259147f9922d1e9d3b46a6090f50e7e1c4439e887310ea4d4c958818f10fe1b9c37488532bd23e7c7b08675289205f47bd828f2a42409c7668e231f6635848798ed128ee4a5c7eb962d10ee17e49068521287236dc9448da30f2a47fa94bc8750dce1ba47c69297285617e490685211b6e353a6add39910e953466fb94d09a9f4a248ff542ba856440443c542ba55a21e2a90d39b10ee58b4a908878a1eb51244298f3d10e934ae22e95189f1b4164860536190ee48343e2852b26c14d4e4298f610cea51249a955e990a63d8433a818f289257a47c688752bd23e7c7b08d2b0cea063c0c5818528924d4c87a873d1dce3d94a1550f590e6024c2f285e30cea220c7f1923911a2422c43b855110f252bc8ec93c921ea353c6ad82fd061e4154b4990f304420894775807b248143d687a913b1c7e475c72c920d1d9a21ec99390f5227638fc07191d728ae1ff4713922a9f1b21fc39b87270da21b54a15522b849e5b2aa15d20d285557a643a887b289257a40c79238abd321dc2fc95e89bc341448414f9f90ea2204a9988731f920aa47b055cfa0a24dda798c3b71d8d560668f92b52b024b5a7bcd1e72c5135561db824f1aa936fe1b1838706b135561e583ae9ab7356c6aa8dbea09b075c8264f4d90fe092c90a4f6190f6063c97a88771ec221d4a11939b013621cc21786011f064164760944910f2492cb4c8f4d1ec2026c39e88729e9b3d347b68f7908ae37647b38f311c315a6643b854f2d315156766942c9ef34e6c439842f0c0248a47a692f108ae3de470c4f6190a63d844398875031e4bd443b887b0bf23e0c82c8ec128aa21fca248f3d123e21e4917952d27363c248ae8e230a9e14847d990af239a19fcae74f618e7a21d44298f60a7ef1cf443b842f0bf24fdc78f8db508ae3e7c3368de1260648ac2f38f8c9f3f1cf443b842f0bf239a490685270a423e7c7a08da69e7b19a479e5455831e515497a88771ff621eab66c12b2191374621790aea83b507443d54cf839e533aa11d4231105515604d88750da651528aac0d522a9408e43d85f9204555ee6a3928d1c8a55ea6e6cdcd1ba15b2e43f96c9876e4caa887ce1b238600fc8874ff390fe0edc90a92b11fe55b1e48c868a9ba3374480052bfa57e431a94ed29d11015b162958e68a2871b9c374887d241a450ab61d67923e95b0643f922d03ae43cab5fd4a111015af61678880ad7707e4a5256b99582452cb5bd39d2b415ad633a81ff27315ace1679078acb731f48cb965a9dfb0d8c77e56b1950a39449688ad12a362b349b495a0ad5f2434859546790f22204078837f0102519ab56d31f1e821ca2b55c3db258d53be43b94ef0d223f5c8474ec7878e3b1a802c0ed1e2158e643992330c0e118c47e96389c0710a4b0d4d3b8ece34eaaa9cd791e8241faab7d6732ade4d0aa4fc883211648ba873c52721cd50de05280a32235451e23987050e0140ae8f892191fd654f289ed3810c324862a32c881106e193c88b5479812e00eca0d4dbf90f241244518f42aabf4ad4aaf92d6a677162c99d4dbb9d220eba780c6df285948760a58e5f90f62b0472f510d834e44326c8ce190c9253f2a6ac7570cd253529bac87f05624dd2905cfd720b243026f3c1512a69483e8d98d3a9a4f349c8d34d67849e1ffa6b2c20f041a35948da5395a45a0edc9ca4d6581da5a427e5cfcb1c35382625588749f8347b40f09316a12b07fcb0e53598cea35d2a9cc9190d1d59461b29648a0db0de41c2888ca8f71ad47695111a3ea430482c9110a12f425c87756919c2e41f4a9a4eef8256036c08d4fab90fe09340e88fab1dde34da7d5c1d11f5542a636990a8a53748b41cc8804a52f1ad494b52fd91020b3c97e5341a6824a6a84dc875207611ec84d4e79a67e39e2a16c82d285a24443fe54099c7e50227b5c4731ed61c029d1d3a31c154f469e8969110fa19cc3278751105a1b7c70f8d7d1af235ec43a947b263e3f24a478439109a211c42a906d10e61cfc39988832ca254e482c87cb10f24d6484a8875045a081472b847b0e02426c81d86171f824f7c447933f1c1216d284ac6a90d6e3b2c7159095292e06dc72b8d631aca359c6b090c110fe11ec0b0870125625a4c14a8e1b26560be486a5539910621d421c864f105a387ca9c86ad0d663b2c9078f8310f221d410285331cae379aa1ad28d1f9e305284ac8750a66379a9acd0591f05379e6f3847b213616d481d933f27bd395e43e9299292d4266a4c9238aca3594443a53d1ad2219cc3a8888327a221d421c864f0d42081c43e83ed241e3e0ab28d65108e236f484c520f8d420e1c43c53d1ad2221f444183ed20b24f441548f82a7a321d4b4886df11064f44391920f10fa21e4423884d07da20b472b8d9710fa0fb432787511c3e08349ac96a1212a11ec380909b1b7a40ec76591af286a14cc2da4e57a0b23e0a907c6730ea2483c21c8874a41f483c72b920b10e621dc9d6903b10ea11ec6c853d18dbe1d449e886731afa35ec398931f10e94f46441873710fe1cf4439969127a25a443398e1f243a081c10688791e0210e443a4f0190fa1cf4439809b07da5a848d886b50e761c5c3278751105a1b7c35087cd1e0211cc6dd870127be) (q (ReplayFast.packedGroup 6 0x1dfa9abc66926ad5bf6b7e96f110a64e7443a84ab2d615bc644196f103fe0fb48de96fd29fe47cc167888120c65bc496896fca0c7214c9d752d190a62a14728916b15822b3c8ba85810e3e1b9c37488751406186474c922325a2418cb3291769ccf3b0c44056fdadfa4b445018e98ade35bc4733888305ae19a49ce88531cce220cad08e672932588c4418a851ca24e749688ad12de621e40fc887f05b62b04b3291772c1656ac72f922b16015686ad08e672932588c43f82bb0b024e74429807904a24ea440287ff2c065adcb1785af1fc15686ad0887509561d5cb588f3d1a221a048288ed3270d5686441907d1ccd580e5428e5125a22b44b798f712dee397cb05522b9ee251e470556c590ee17e4b6256b1950a394496896f316025ac4b7d53d78ece3b0a733ca851ca24e7496896f315a2399c9eb905910f2220c1c3837f110248ac43a4e679606399cad58ac12cc948ae4298a851ca24e749688ad12de619a425591af0eae3cf4341922b158210e4b3291392c16580ca3e95a0a7af4f5c9688a031d314f5e9eb8b01150a3944b798ad11cce56ac5609664ac5f2c045428e5115ae58bc9ce8e6725a24a9a9ebc88306c62a1472890bd208240cc9ce92d12de64f5c5428e51273a4b445688ac12cc94f5e8bb960b2b562c0c9eb8e5f02fe061c1f7821b0cea21e443a84ab1ec65b643ab8f3d10fe1a0475c92051bc23afab78cb03150a3944b788e67158256ac5679665273a4b42ab3d6951c2d5ade5428e511d4a5bcc5808e672b565adcab356fd96062a1472896f315a2399cad58ac12cc95beead58e66a54f4a9cad556f99d32459aab3cad1159a546a723d59b0e72391ca8795669efb03c47be56f795ae41c46d1547d8ae635fc2a7852128f95bd68b496f3a2d62b448ba4eef86e23bba953cad115c64a9ab78d16b22ea2b04567562f95ae45ac8b9917520e22b0c56756afad5e21dab40d68107a258baaedd4632bb55bbe08e90c8addb5724815513781da44daac1c743084e59aa9f3c87b08c64f9a971c88325f24b8a8a4d1492b055bae5d28bad27615ba650b8501142943de358850521ed5b9e82c837f1e2d5b961678f031ba63b5ab71c7cb0f663b5ab70cf35111e1f2c3554f6da0b25b5281fd03f1a5955de1b28f8cac9b12ac43a54e190ee035ca70964d2bb5412e825887eaa733b2ca9c9576a9633f5c1b294b11ed9412e147904aa5c741b497190c0a9df49fca7751118c964442b6fd67910b25882b6ec73b108e1ca2b6dc4ab10a647a2b6cc4ab23d1590e43f824f2c855b5e5fb92c49d8f095c76356d586ca41e2b69cfd706c61a426dac873085e36d2b68c5730c3247c2b67d2af10f13feeb3c93fe9b4f57c41e38800ad670dfcb59514dacf20b8c1d75545ab4e5514a8f914c9eb7163c7ad54f5906e53d285ac07926dd5abeb5790b49fa31d5c7e8522b8cee1a043524f8790f23d0c7c390489c4f07e46df5457870e220a993d07d24714baeb11892b25d5528e91683b71d9a3b0aa20c20d28813f8643e914328724ed28c1c88123064cd29d5c3ed27554c4e9898fe09cd321dc6be8d790f8a10a473451859d520fbc7b453839b1e4e0a7ffc87b0c0e3ffa855c7cd0c3a2144855565ba7c2596ab29c3772ca53f0e43f8fc3230945fe7d9941b9c2e422c01c941aab0f20c4ac34fc3a71a3f0a797c3651e5d5306a6086d322fe5412799cf332acd42361f686d3211953ce44194f311c6528a832d051046a3c82b42c1ff2d0946be3ab938a9dcf1cf477354118dd250428bfc28f10fd54cea998876a9fb1934a7e54c783460f641b994c6a2f745ec8bf951f17613f4e3ab864b2a1e1a828afd39d22bd512607894489c1f1acc3588e0f1fa646baa09c88306d642f29d2c49f0ea24e92abbcecb2aee4bb29fdd3fb28255b1eaeb887a9a43348468d964310fd509ea1386b508565b1a90ec87d160648748324e59951a56a2920c2ef1909415643f8e431a6d377640883d111021d9cb405529abe245741d09528a5df5a4c9779048ab33348468d9598a6c7052c9b14dcf9b9e37747ed52e585a24b926a7c57910f53eb64398e7b1f59544e0d981b9111935267e489ee9bab19a46ea54c39c863bac0d580c12985437686e8d492a25551e39c95469b472b8c57c55b3974a4184ad9530f90e621fc987923323094a5e161828d2a093a569068e949fe71cfc3958f650dd25ab2aafd4952abd54869069274ad53092cb5454d188c6133276dc457266d53cea798882a1eb39ec87a54f3870e07e4a79541da93241641939114ab333bac0e99598ad0357c41e58804a9ef180443d94f70a56115c853542b858243aa768c43728f545c64299170aa67010c09790c6a1eb17ec6955449a89221e2a40c73d290137466e88876a8930e347304f9f90ee10bc85955e990f616048005353826615ac43b56bda0a2416473054a1a9325284b5e4f619c7e50e28e8c87706e2474443b4d5b9ab6220c16c82db1a9a3ecc43a8fc910e547468e891c91dd6010c8644d5b9ab60aa47b052dd8ee2192c96e4d5b9ec219d44298d5b26a615cc43d535390f64d4c43f94c110a657a47cf8f610cea51240be90f50e7e1cf4399871110e654cc95888751da23be4053942b2d021b9c37485f924464e6c30a90271d9a50746bd8edaa83b50742908ed30fb2411488f84370f965342a15c8772c5a) (ReplayFast.packedGroup 6 0x59e40a593df10e63d14a2696632cf221e4833887d1b0635f478493411e8a06dc0a593df10e621ec9b2944b289a1f7c3fa8eb910fe1ce42318da0acc719c46be8d8327de3ae443f4da19b42598a833cd811b06214c6be8f0920ce21d29a0cd7d1b02360c784934110a6419c43a53419afa36046c18f090ee2192c9a0887523ee0b5cb3c887927b621f443f83b7105e35f46c08d8322724e343b8864b1c4a3f2412788731a6e0a4c148828d1fa641649be8f8d06ca0d6c1b0925127be4cfc0a88e9110f634a473090151c7e3904889903701ee4f347458e7d06313f4e3ab882f0ce235f46c08d8322723c243b8864b1f463f4caa795c10cf211bc7e8912709be1fd4423884d1c1e16da8fbcd831afa3c248fb53dba7b643e41db887ea7b735f46c08d8322723c243b8864b27b621e41bf82e32cf241029edcb9121f24f0c9ed8da310a6419c43a4da397c641845d28a8522d62b5c43d907122e62b047288da322f246047e38f7518c621fc9c68c212cf22c0cad594f92b72093c7e78f312312463c43a8fc90eae21cc4f78d371a42459c149829525ae568c54694f52b522fdc90e8c03173230645d68d472b4e4f84b6b9197251a319c63f92db1406456cac7914f1bea46748d091a5191240d46bb8ea92b16325474153a385765b026ddc3b71b7553a612894e89dd31cfc157872c9d5f52643b390411d5e220a686c88307da0b5c9534d8582823612a5cc37f297146b631a91ac9f2357f4ac75703ab72550ca8fd51f175945c62559170ae0f3df4b8383ef07ce5c0c43f86d32c4221eab81c8752e060e1c43c5703ae0e0634b818d5b07de3e440c38d0d1dd212ac3ab90809dd3457477482db20fa4e8cb1491349dd3457477484ab1c463c249fb8de12aa53ba670593a3226a58a677c80771e3e21dc43c91c32c514fde43b91c510f1343643c97032e0e0fbc68697031ab65c1c1f183dd031a3e4443d81dd281a05fc8ae929727ee0b6c83e93a3010644d44398ee91df217ec78f8eff10ee10c4ad753f7ae060774b8383e7298244fc8ae8d5b07de06347c8887b27ee3df42c092eb051e07542558f6f295a1ca4439873f2746412c87491e5245a4fd2686c4ab0eae42029facef927e94fdeb8197071f2212ac0c683ef1ab60d8c1b288df1fae4fdc9d1887923ca0c2cb2f952c9f2321ecb8184ab2e0e0fbc7c8875721013e467be97072016061c7c88e1f0dd23b347848d0f1a1a356c43c838700a6506c7308f6110ed3e467b18872ae0f5c1c0a48147211621e41c38f82ae0f21e4b83887f1f2252643698d5b070e21d4b18903f095621dc6a283652bdd3e46b83887f10f6588c43c96312ac221dab83d707095621d2b83c8751ab65c1c1288f71226a3be403b88732e06214c39e8f1f10ee59c443c8387036e52947c8867520d2386ca5681dd227e5302b83d707211621e41c38f82ae0f3df4b81887b0b023ae497588531c46343c16d91552e0e21e41c381b723ca03ac841969320a23bac3349553295e4fcc8ec93c91f0608941108fe305fa0c3c86a90f320ee386ab83cd0f264e21da9f9c873093e214c78f873d08ae4fcab82c87b10fe118c409842b084e3aea966c16f06864b32b81d54110f15c0610383872c395bfea2585f91f4940fe81f92e09efb22041e88f7d10f152b624b873d2959424639e90909d73052c7fd56a5859e0df40fc96a49a634d3c69894749cbb4ca429583b71cb9374643b87c51ba15b6644191b51ae94a9e44191b525e94e1ea4c967aaa83220c1f694a6a73b4e74aa08a8522bd344643d907129d5521643b8371290955c670e91e32ae13de67bc88789fc321d4501936d22b55aa6ad4902920c5346e1628d1b03ba5aa27bcc293051e3de2ae2d5c510e558be3a687330e613ea68228fa910095adeac790291d4d580e43f824b26554a3e3e2928ea91b35e4a87948caaa323ecaa853a990ee1f149d44e359c6a1c3c3868e1ca75310a4b624e3d9c7a494a915d1f520823f5c8038e5f8c7a1cdc348560b8ea21b8438056f38e665b82ab6c87b08c6206cab655a1885e1cf434552d190fa12ac79d4f7d9efa22027fccff910fd418e74c9541150a57f2b67d1592b265b3c53756fba29638348ba96f72df5530ea6188729d475be475155439792550aaf9cbc92be554fe5e4953ea2f72f1caf95451a8a245eab58d45117654e469c8917a9d5b4e445d94e519ca22b3a70ace5115a145ae728916aa2d345a45674e0da2d22b428a5d16922d54d7e9af914a9d4f4d7c7535159a6be2b329ced39d22b1459e9ce91669d333a648ac56f18f8a5bc27f9c2b11fe54fde9fb88729c2338447068e151e6a19a493f56e5a9325b92993d32711053f4e6c18fd2a9ef35e4a7b4dbf83f236fa862d0c511053646a878d90a683360c9a04df39be6220a749ce931d5958166a69604a1ef1d0487b56e3adc62202a58c36329615b56b6a8882a757081c9d55653aca6220a846c8592119530636f94c0ad675acc4415561aac2220aa52d4a5110550462529410a6c74d8c43e56c3ad86220ab60c8132d813cc61278f30ad775aec44150ad903242b26f3c2e11bcd3cde79b8882a8f307eca3c55539af6554a86dd0db10e5419682c90649eb71b6c7ad5313a62621caa63c2b9298d56660ee95989cf3526473c51f78cce47da9e0d3c111054e0e6c39382ade314ac8f1863d1036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ae499f8853220547be9298e1d23de11746d98d38ab2b55145f5518d951a5aa27facff5236a4bca90cc837243143d66c690f4a67b2f8c43f947b18064cf48c69594aba3414471f8f42a46f41641c386aaad331cf443b93612d3218d491b53dba2b240a4ac9521785ae508a85dc85907da440aa0ed41d217544a6894914e9b9b37346db8e1c9fa73f4c43f4d999b321ca2972d2e51fa73dec7e990eca5cb21dc146829123a247240d1819d20da3e62b0acf0910223a72950d3d9105e57842dc5695a0e2564271ad5a72be5381e7038e34a227127c8e7c8531b413926724963aa0e758348394e6b9a2e39aaa3dcb992d615606ac9958122b1419eac98f1c9b37367c6cd90b2ae07390c9b756b1ad625c0a6aac88307ca0b5c6aa92f2a4bb4c2cb015621a6f2588280dc52b10221f1480d925d1b1a3a5a6aac8d324363552b4fc6db2c413fb67668feca2532b04ac7555195822b2a9e1cf091d39598e30c8874a7ff0fb48f94dd19ba221da827c88305c6413a6e8c52b1ba14bce44182d725e553466ce8d9b29a135b68ca95b91ad936666cc869b1cee1a64a9dc6e9110220bc7848ecd2a754cce3e295a0a223214c73b91110d324ccab0cc2d72c324ffa888c8530e521c9c34e9332aa2b3afca8a55ad8ece56b29e6c87f03ae0edc8764fd39df248b48ec8fd3214d553ead688030dd246ca7e9cdc11e114c9e39f82b10e5d343ea7f86690e49550e39e8f091ba946b633391ac9b431b7c6d05473a8e6417c2859554a0e756e483995429adb300c6b69344acb7300c8c48c19231e351cb2d56bfa9320b3cb5f56b9960221e443b92af1d4a564cb5c8d109a27344c68793269c4b21dc1b291009d8f22041bf92fc9b0722041688db0a0af347c96b513f8cea44fc1508724abd313e40628872a23319d439f829d0e4d35f6b7b8ac32cc93ab65cc8eaca9a317eca684dbf85ae36fa794c24f1e515b2643b887f06ca4404b644fd99fb24f6444082e3078e21e46be8f2b1f360be4b614d7d9fb20edca7f8d7d10f24f64440837f05c65b5443b887310fe18cc369887b073a48b4333967922321fb43fc95e901364b2cb24934105f2415c6e58e3f10ea3d142dc85c10e6e526aaf4c881076e21fc916887d2bd20dfc17196d510ee4b2c765873724fd3f669ec88791fb2220443c8d832cf222047638e25041e3a4443d887d0bf221f442992d110e93fe642992d09fb359e4440887706ca47d26c1d6791ae936068da9308abd32204171837f2daa21dc43d85270bf21704af44d7d9afa36046c1922d076e3f647fc53419fae59229ecd3d921f221fc75c967926820b5c33388750c963f4caa7920b29fe4f348889679268243e443f825505ae0edc71293d90cce21d43258fd32a9e598c1d795f10ee2026c8d887571e8a21ec354921923e210dc9e18e1ca223568443953d9a682199c43a864b1fa6553ca7f87cb27b24f3487c887f076e095416b87712cf2389443e964d2222343c9059551271a18c4894864b10ea199c87c887f279a4d047e9954f2aa218c49c6887d0f9a1f2c1db825505625a7c88d887b1df2160483387df1092448c9299269086e1d3ca3d512990e610bc300868b22521d1c2798e7b1f0a473c7b38dd91e62444aaa8c77122321fcc833511190fa43e443f83b704aa0b5cb3c8d7d1b02360c88895512d2a4e3489c5551a9fe199c16b967910e6554490592a0aaa321cc300842f2c9a1f343e590f910fe0edc12a866705ae59e49c68631225213dc27a8e7b2aa212fc43d8581208a491aaa8d20b0d1544468da937c9fa74f349a0887510f63f4c87c887f1d721acc35886af0d6a43e443f83b704aa35f46c08d83105e15e480395cb0c4223ec30b8e8f208a3b2c80f8ef908ba21cc158911b271a44e27e9c87d1afa36046c18f09227219e46ea50f5a1ea21ca9ecc87b2cf24d0487c887f04aa4f6416b83b71c4a21d4333864b1eda553c35a86af10f23f4c8e783af2be20d949e691112aa259e416b83651eda389435a86af1fa6473c87c887f04aa0edc1d791110ee2192c7fa961525ca485c6a6964d0bf24f6cae855518af2401cae595510b6a3d1471f8e40a22357c487c887f0ee2192c43e9649222244546e98ecb1aaa5b428e7ce91239e21ec43e96d11d1638729e6d34121f221fc12a866710ea4f6416b88790c9659e471288771eda553c7e993cd10ee0d9487c887f076e095416b8e251a7a22b491292b129c134f643b8d3d1fa60b5c7b683650c9659e485f88771c4a5064439944f0fe6356c8fb8f3aa83321f4a0c809f1d22379c6b2967ea79b4f3443b90f910fe0edc12a82d71c4a1b9c96e90932acd4f3643995d10fe64f3474896c6a79b1fec3f782d71eda553c35a96791aaa3d14815887aaba321cc35786b521f221fc1db86670ee2192c712911925ba19e433d95d110f64f34796845d1c3a1ef474583af2be20c8c88a4e8ba67e3a448e7887d0c324ba29e6c5fb228a3a4443e4e419bce353269ecfd306ca43e443f83b704aa0b5cb3c8e2525ba424c70b8d3d22360a6c85f4fd385ae0d94b3c820f217d4f6e3f287ef0ff64ccc88a8dd31d1139fe6da8e7ea3ef17ec43d4da18e7a4d5a74fcb9b1d3d51ee333947aacc759e41d58e91041e4df27a2d03b0c323c52833c87d2c9a4da2ab1d0752ac55596ab29074a7b3192c9ec534190f24d04833887d036e) (ReplayFast.packedGroup 6 0x21dc2fc93cb0a562044828888310ea12ac21c88f31dee553c44096570fd63b7c41386e70dd23c249069223217218543cb90ad1e7a19a4b79565790a64e6433a8f929bbb39bca688853280a22042c08ddd10e64144b2b887f11060dfc43a8619095623cc92d91c728ea484479e91930e7e574a737d4d110e621d47378f571022483c6cb5523aa465922907c87711060dfc21c852b0bf220442c090510956214caa7963725a2208c415854f01363c247c982cf241e19d488c90791c424cdc7a98fd7236a3be4399873b01da573c86b81771b564af4b574d9791021d9c7614f5790ea10dc73796151ead39be43a861929a220442c088531cde21dc2fc96371b2e153c7848f930cea4e62ae9c881059e4ac4ae94e6fa9a2214ca0288812ca2220ab0ac88306fe0b3cb6a5405905e56b2b2bc8530b021b4cb2b912d0ede5012a68c88305ae534443a9615086e10e44798e6f20455456a8a8882a047408c0a5887f110621cc8fc814f0296220c1b28ff51f1a12ac7268883029e3fd497986752046052c43984ab06ca21fc1db8881267e0eb440888531c721d9c8d791cb1e7a4204813873f23fa1fbcb2f96c90a4a3f6cadf91d5007e4eec6e651f990ee47e490d82b104aa42fc9499522a3f312ac726c85322864202811d33f1102408c43b814f11064bcc7fa867510a63932811c81b0bf214ac8118db723f139be441837f2c2a53448289226ac2b21d4b0a84371ead5226a4492d6ac2b5854a68887510ee14ac2fc888306fe39bc6ba867511060dfc171933f103648ac8004e6f8bf223cc30c905110fe093c255933f10e60e7442992931cde48442a7818302f6062c7f99015212d585643a84371eae220c1b291f49f3b3e74b0a50ad8e7642b2759c5c31d6554ae189952aade3477cae1541da83a42faa68d4d111054f6e9ed8adea3f347e4b7855db8626576aa68d4d11102581ca2d8ffb10fd516ea68945b1cd241649f684351b3e36746ca88811022214cb268e9d2cea54ec784869d1fd247f46cc53eda9a23d5c43a4e69a9a2220473482d727d939a643b85f90a563e7473493c29eaf20444408e9d08725b4478491e31fd14fb61b290c0a78720449e1545b90fe3feca2d838720b2534444088750ae620bc89e545b90e6516c43b887f04aa0b5c295857310fe0ac483c881127da548aa2dc2d72da94fee85584ab27f6186423d883726ae44f439d87330f965a0a75bc10d1d6d5346a68945b0e6e18f43348d9b0da63d5c34a904f0d215346798887e9b2b17dc30985bf2239365e6cb8d950be9366e7eb91f4a43340ec90c545ba8b621dc29585f91cd21f146cd888329a258c4798881b05c60dfc2b983c704ae453490191b31fb20c0c98292cb1c3255c4a1c8e3f1e21516e441837f05c65b52a68cf3110fd48869108e770bf6220c3a194d10b0247d49ac874308c6204ca59945a9f2321dc53792b51f21488643f9221110639dcb3185731aea083410782e3049e0f1c2fd8dbb1f79488673b96630bf6220c2c08d7523ea19d424f8365244221da73bc49f1ced391e41694a89cef39dc44096630bf615cc72388591fce17d46cb969f07ce220a723c8811c8e15cc9758e76ad3f5a7c7f64e479c8e21d473b874311e622046e096d12cc615cc44194d108c617eca7f94a705ae363c2b9874329a2118c2fd8d391f4234d26c7c87725e63db433a91ff2056363c3ed945a9c8f19a46e08875087239dc723874311e62204b6896630ae6220ca6884630bf60b5cb118e9711e615cc69c8fa123dd3a5e43b83651f1a47fc8158d8f0a3e1f6c74b4fa189a23e82b11c8832c4634b26e0ce772cc617ec4418dc1211a42ec7ac4dc19cee118c44096630bf637044418e770e8653449de8dd710e937062c0881310ea10e442985f52c4237048534dd78e86118c2fd82d729fe204c2b98dd71a6a21dcb6a8d550da63f0a69ac743085e34d4a9b92810c6e52c4ae653bda77a39da7acc8590bf63d648818d970afa15fc7a093eea177160485d5623aac248e4a4c96229cef127c73b95e1222a21d477385fb2cc6220c2c090bb20a2529c9c08581110617ec85d96591f7a4394a1f91eaabc321d42fd966311063b9c2c08e772176529caf0938191025b442c092e91d9610dc70e882f1c7223cc21c85fb0e7a214caa18e6f270237246e28fe90f963d3cb3985b91bf2203426893b8abc3598c43f85fb11063b9c2c08e772176529c5d2911513da459c9578875150a2a34ad48e0d2bc229c48af95932a3645ac8ba843708724db464a9061197e3f3c5f1888120a23ef44299543239e39bc9008bf715823c74b4a917723023f1c8c38a031d265834adc8c0318325b5c43f824b03ae0abc97256d797222e645d695a72dae3a1472292591fd1578643a84390bf6598c2c095e0aa431dfc31c86351b9a548288ac87508721604b3185fb10ee5786aa1854f1cdd39de2c096630bf63eec39e88530d3e1a7473b85f51b2e54ea888c82f205536ce27b84f51f513b9e24f96630bf615cc7738db310b20fa48814db39dce36cc2b988812cc621d421b96d111060b5c974882f1c3a529c2b9873d0cd244428f7c57323de3634a598f8d23fd3b9eb3185730bf63b9a888d13d1ecb52cc7c64ee79f761a7c334873d10a63b9c7b291112bc217d2910c73d10a63b9c7b292209c833c746884db3910621fcb3185fb1ff6)) (q (ReplayFast.packedGroup 6 0xd9425588532cf20b5c12783b72c1219a482594132d924754a2588a103563554860939927c61f949db8fa6a8271cfc1588f3ca04b12ac42991e8ac334fc444196792c314fc69f885f91ff221d2abdc5f91ff157ee5c88ba520c257ea8e8cac115954fc643b93f1110659448e853f1a7e229c49c9888310ee4abc8e8837f20e22b5c58088592cf232fc43a8ea51c1a5becb7b95ab2af64094610941310fe3254b3b888310ee55ec8e8837f03f252fab3bd67715be2a146ae54138da65ad41679412a04b220cabd902523a155ee5808a712726216443a8ea52df63834b7b95ab17224e444419679197e4fc48388ad717ee5b6c43f8be31f9e3f1c8c38c952af64744b0a8876aaf73084b3b95ff173251ec6018c192af64b149bd914f10ee4abc5388a8522be2b04ac7567795822b2a9f8d3f1110621dcb3b836b2c9247429f8d67711062164b3c93f11106474443b96df10fe3f3c5fb8be3160229c49c996771e764a3456091692dee56acb7e8a0520c65544aff94511f8e461c1678c632cf232fc42c92af06fe41c456b90e32c2a563c610914f231e2e6cb588c031832351c9f08c9520664d1cb7594e6a51b2164b3c9404acef220c43b91d12ca2216475288832cf250146318cbf10ee0d94b3b8b91255e29c48e88c952d6621fc7e78bf717c62c048388ad72726452c8b98ea11c1a5bdcad593911f8e461c610918f150a457cac995ff173251ec6018c191a8e4f849a38c67251a4b149bd914f1582563ab3bc88310ee4744b2896df8da65b7a8e8c87523a217e47fc51d1a3a259dc687887f049e220443a905d23a253ccb26888310ee3cec1b58853238e4e9c95f838507364102b3bc8751102214c9f84d0fa3a2220443a84ab10a64fc436987571a1d47468e8888310ee1604440887520ba20bc79d84ab10a64b449949677238e17f442984ab10fe220c43b85811e760d94880951d21823e0c775949905ae19d4a979477265634dc39f82b1271a0bd4394951f29de423c3ac8fa91bfa56728e8d6db10e94176440888310b259e443a905d27e3220c1b18619105e160479d942927e24b4443f8877289647448ae952f2d6a52649949350a3a320bca14887f23a221dc02293e906c654cc15d93fd1e9a352c40290b11c5a56643b98f092b9619cc3ab8ed0a0bb216443a88810b02220cb3c882f095650a443f905d0eae464a82ec8830b022204417887526522164b3c942910fe4b4430c905d121a3cec712944b2a3a12aca5e949925364cac39f82b11e7952f62c08881105e21644419679285221fc7e78bf717c62c048388ad710ea459c8a5917317223a84968861920ba24347528e0d2dee56ac9c88fc7230e21dc9579405192a29c42fe84ab2cee318c65f8c73297a5b5433a8c212a3e463c542915f2b2657fca3d8c031832351c9f08c7d23364d14646945d2aa94ca682c83872279410e43f91ed265a4caa9f8d47d0bf220bc2c0942927e221fc78482bb03ae4ebc85891ed1eba43cca4c904309623be4a6993292d324842731c7371cc5477e3e08e329a2f21fc12783b72096345c8ef93bf057a5b2a9dfc66910fe093c54b8d1723be557c96b91e72c861abc03d93bf2d2d535e5cc95b2a1c7281454295fca993414477b56c9aa3a5b22a79d4f310ed42b642590aca18f0da4b0453a78eae3cec43f82bb110621dc1b5824f008a12ac2b995d7238e54cc9f492bf274e431c994922d2992438ca6b8e1b1df238b4334912124a6401c7f251c78ae618648e352b9885e17ec31a92b92a463b2477c901aa04b0d8cb59502fa34240ba95cc749055e199c95c50b58d023b4a8f0c8592ca13cee4298873093e17ec79d8874ad3316a488f5129a252591a78fc8731e3e1f1422b9698a9134ad4a4a9488aa3f1d343998728a1eb21cc24a8d8b21e946ae5fb91ab22f6300a8c5cbf72316461c6018fcf17c251ea8bdd17b2a3e57cab2dd4511f263f1cb2d538395d62bb49c185df23c1495e5fb8beb2356495a7c9cba52c1a474a6aeca7117c6457c7e78ba517ee53aca28960d23a63f1c6019187183255ec96293b1229e2b04ac750dd81020a4c9f5529d80f64ac49d18d66ac8335acb2052c185ee4b02904d2092539401644082d52009571eaea95f125aa21dc0d0951d11023d7c9568f111c5a38fcae34d67a2ba359ab34c87310ee0684a8e888105760114b3483711dde432486e8d5d2baa07841dc83bb079a4a94737c24328c5530e56f91592de2564a9d8cb9b175a4ec26eec1a1008a3bba68dcd1b1c353ede0fb887f04960acc43b8371256244040eb8fb6a57f21fc43b8045257d3d3643b91d52191539e96294e6a7072bb49c18aea9f8321fc125828f1f823d32a68c87329a23774a6188770a5617e473788751022160421b84391f2642d444087670f8a4094b458daf23c6548285ac6d310fe4a4c158915d2a453ade4409649059e0bfc8674f9390a643947c95445a5624bf28e9d0612b71530e7378ddd10ea10e4a68885321ca12ac7c98f091c46530c4398ddd29a2214c7c986d310fe0ac482891d31cde1604441837f1dee3e6481d91c7288a3adc9ae54c390a65014440522590fe21ccb2c92c7244a385ca6190b49f2720442c08f929bbb53442c08e6f10a641446ee88770bf214ac9e596572892220469d94570dce1ba4730920d1c7e4ea493a5657a9a2160473788531bba) (ReplayFast.packedGroup 6 0x3ea27ddc8771106598cb41836510e621d43ab8fbb21ca42fab68d1e1036e220ca648e76ad0721cc8f088831ec621d2886c36107760af48865637a0e25642a51d0e51f05598eb3184ab10e9598e4299663110622041bf94a30bf221d4b1b854f0aa23c24b4196d12946214c2fc88752c6e153c2a88f0915ae41c42c08a852cc6220c440837f25aa31d49f88c6323c20d8c1b28a6f27262a3450196a91c1a5bdca96916b22e62e448bc9393151a5aa47848c9510a63dd41bf887f1f9e2f8c5fb83ed04960ac49d5944123a23e2c9588adf227e083caa1959122fa3f044f795fb1f8e4b5c93b8c03230e3aacaf38b992b663cec92b56838eae416ab68d4a310a617e443a96370a9e154478494d510e5598eb2696632946214ca3e85f910ea58dc2a88f092a5941ee1e6907aacc74784441966327e221fc9d596750cd2214ca51947d105e17e42c08e3710ea18649cd96d12c6e1d5c89e92e91e123b2c3e5962f1da649a4b41847525423d72b31c853294621ccb3194d510e9598e24f85810dd21b9cb319222a54715449514d6d98c64184abc8d6ca947220c43b94a31e7e59444404f3f905e220c43b94a306ca160443a93292181528ea5188811eea220c63a9679197e47840c68f3f1c4a4fc443f887703425474ae98c2115ae41c45389393229645cc9578fcf17c616046ad8c6317ee21d430c91371f9259a49ce8b911c1a2b04b7b8acb22f22b7c64a95912cb6579cac78a8522bd44de440913706fe402ca0d8251226649947ca963b25fa57c480c54a39106478479f88770342547471295d310a638249f8887f0b0221d430c96d125d2528c4418581105e574c43a93291e7e21dc1b293f11ede59ec44191e110a650248ae9398a813061c712887f10ee0684a8e8eeb0456089c11694091e15528e3348757235e504c765919326563b4c21c94a29e7f21ccae988530cd21cf479f8874aba7220c9f891e12ba621fc7128877034254749ba80790562580c1dc8eeb04964ac495683ed258e0d94b6a8385254e555c06b80ad218635a4a159462aba721dcae9887711060d948f097011eda20bc43985fb07da38242c095cd10ea186487a902b25d24bc4ae055d3ac2a220279dccbf23b73a4479852f18e264bc29f8c6d310a619a439b8f5310e942561b19094aaf70d8c7eb8e62a647092c8729322a3c34784abd8874a07306fc81c51e190a647849f8888323b6160479d88750eae12ac1bf82cf25aa0f4407896db10fe504c8c995d32562512c9e592eea3c321d48f085f91ff147868ed888310ee4784b1f887f110621dc9f891db06fe160479d88752ce212acb0491cb297e19d486e948723aa3b7c3ab91af1ebd4756a5c9671095621fc43b837f290e38e4a09875723aa5b747028f989ebf1dcc3c88793291a3b3286ec67522ba4e62a43c8771c4a52e416780f107a2079ca4390dd1ebe4ab48e18051278959c6b0a8876a9730b3c1e881e1067652e2b1fc88310ee476cb2888830b0259e497551db90a6476ab10ce7729a1476e8ed962110fe58fc43a967111023cecb0c92d30aa2153c2c084ab2286472c90890b1101a202c9d18757095638e43348f351baa3b4c34184e129a644e28edd63f0bf216049f888831e7621d4b1084ab23b659c40fc838725a615444408f831c9a21fc0eb83870576092c1f083db1ef23f4a726c7571c995886b1f887525a615442a796711102220cb1093792cf25ad4b46563f90a658fc7db967110ea220425587570cd23a942c088750956472cb1f86690eae3edc85688811c7240943b388112ce23cec44196791a763b7caba8f352a3e3cf47698fb10d061a1421c967d0efd3a9675290252ab53a9679e8fc90d025344769563f9f6e16044418f3b204a21fc40888810ece359c9f896812c7d409681288749f6f21d42558b0114e24e4cb388f3b158245a42c088751f6e214c75296652b56472c610888310ee389463196fd18e622049f88bf7204a582443f8be3197e3f3c64a96b910fe075c15d804506d607e49c3821d253a3ad2b5cce390eae3cf433496dd0e665554542965b22be5ae27dbcfb72ab6409443a555b91063cec2c096712aea21dc43f81d72ab61adc12581ff1c4a21d444087570cd23b4cb098f372caa414473b82db070a46ec912557590ee21fc0eb955b04960acc1b580452aea0f841ed950326de34dc9fe8ef90772521473791d4aa07540c1238e429f6f59c479d8875204a3eda736c6470d5e39b2b38c8750956214cb38936910e959c6b3885811102214c4418f3b10ea40949f89609280958fe43b83651c4a21fc1c390dd2c7e386cac6904b05920b0c1dc83bb2bb559c65808b9114e24e4c8a5858110ea214c7528e0d22ea3a8425591cb10ee4abc639888127e23cec4418bf718c6409443f8be31f9e582465f8e3920c21d5c3349413232659c45d291811f8e461c9a28f3b10ea409443f88530cd212aca0987572326471a9a2cc212dba547c8c78c952aaa2a148ca915f268a564c646951b18fa56ac9f095fb24c5471e9f890e511063cec2c088752ce21d5c43f88771c4a12ac4298881105e471ca8e8eeb2656410ca3b86e929321dcc7978ecd1eda0a8c7d7948cace34ac443f88771c4a214c1c39671273258fc9958e1b07720eec0ee94c1252e0b2411994631f3159c643f88771c4a0ac412592b12ce2346ab04c87f10ee))) (q (q (ReplayFast.packedGroup 6 0x3a8cad450cf9f8e4622a6bcb9129ad3c863ad8f209dcb3b4cb5e86aaa1af435c7728e3f20764d0aa39c73324fd354e6a9850528e55a0e4419683059e5a0c44188810b02433c43f82d725d5433e44090cf28fa5a0c44182d70bf2526442993af0dd21b9c9da920d267621d2867c88110a6433c44191e12d0616049758e77280a21d47b888770342382446f8e252a3a41f4a78875728260bcc8c9932aa80b478443b8e77034222042c090cf25d62f8c4298cbf14e24e4c8a58883255e31ccb41949917ee2b5c8388ec3280a20bc8b9922d18c654bc8258d5b11be3894a8e92ad257e3bac9958b911a6e0ac492082f5184253c483e9265273a06347068ac12dee2b2c8bc8adf150a56448af93912b1e3f1caf38c95267939de8f0888310a61604b419499219e22049d788730bf621d430c882f1d86203473b8edf24025a047b18872ad035a04b8396750eae19a476986b31e6a3b2c6d98dcf1db15a0690088730b0239dc440888326524ba47c186752d02529c38d964aad033f2443950cfad060b5c44152239fae4302b41d68310fe5b6c43a5683ad06220c91185811022433c42996811d6e5a0c8f0888324463ae469d95ad0dd21b9c910920d23c2220c91197072d0614ac86786690ece20442c090ad0f8a4ea490696830a5617e48f088832446209c86788110b025c1c1b28e092ca23e3480096211fe241fc9cc86a6a7534ea49b096c524ea53443ca87970f121a9c33d877ea443478444192231d72160486786692d0656b4413881f10221d9c6b396812e0e488443b8e2506ca38240d08f8d2a3a42b4b288eeb2c4259047ca887521121d5c30a91bea19f5a0c8f08883244620442c092211ee206dc6ad83ef02fe06341f183dd2d02433c44191e124463ae41f79683105e56b2867c8812cba433c1bf93b31ba23c7c8d38e171a463bda9ccc79724e9488e911888110a64e6491096831d3a21dc949887509561d5ca0996db2326548a74ed2231102220c9cc9650a447488cb4187671022220c7618e9d27b21ba47ce88832732488c1b28f8d0ae620bc89e8874a4475a0c4088e9d0dd21b9c7ce968310221d9c76193992ac13e7643b93a91f3959b61ad837921814e668f088831c125a0c1f383ef280a22041bf92d510220fb40bf8573244219a443a8619235e4e64b3686e72446575495695c72be252dc0ea96450d6a553c3bd877d2a56108c3464f1fa3c2220c1f68f1e9ba3220480283092261488691088731e3f3f2443a52219c12220c8f083ed24422204925888323c24884440837f212a0fb443996830cea3c7c44192211102478433a837f212a5a0c40883ed10e617ec1258dd123c2220c1f696511101374643b8dd128421f1495c94f724193c7e43f94212ca221da910d2212d06220c8f083ed25ea21dc8f98f1ea4435a0c44182070cea15cc8f083ed10e617ec4088767105e3a74767871b24423b4c8fd8e88acc7051c8e251bf9e6a4812b41d683095621d2b41c85310ea5a0cb3691bf110622041bf966301e20f448f081b725dd59b63ab966d10fe504c8c992b0a37f21d48f088832cc65c1c71c86690eae214c0db85812cda21fc75c91bf1c6e4e6ca8f91e11106598cb8391bf192a21d4542939b1c6e17e43ab88532cda21fc8c9968328263ae47b88e391aae19a42c08d5b18c64c8c87291f326fa42fc97a8ec1249629bc6398e990dd21b9c7849223241a3b3471185212512185476f90af250a3cd47278db7240a48b4828910f1ab13a663ab966d10fe3f3c5fb8be320c22e948b581b7158239448ba8b9114063a64b54966522f246047e39187159657f41ad90e526fa4c8c1638e372826464c9588eb9197e44347b886691da2535485891d92c5e27bc40592151e463c74b1b95fb1806443c92b930b2532385c0cd913b033e0c3c82a52579c3640447159257250a56cc6979382aa3f4e648d7951f1fba1b9cb1a8f08a7073a4c5cc510f90fe07448e6827321d946feb41885323c2220cb31970710ea1d5cb36887f2826464c9588eb9197e3dc47e78be31aae19a47688ba51ab62fdc43b8a711c4a0d948df81a1221e4e4c7c681472a3a2b04a5c9215229645a49c18c73077245d4a518877237e0d94886932321ca0b1c16094cf28c656d494c54a398424e74a518c952cca5644ab59515172155ae6319179272253e47e3956b1ad9355e6ab888311020dfcb3180f107a247841f6968310ea1d5c42981b72cda420479e915d0e7e4ac49774d579aae21d48f088832cc65c1c71c83ed2cf21d5c42981b70b0238dc33490812736547c8d786e71e123b34b1ad2230a4258d476f86152dc23cd47d4891b0f1648143e08e330ae257426abd16722965a0c8f09663110659e42c092eb10fe3dc47e78be310ea5c1c1f68c21197e0f741f1818d02fe1d5c4298ba518c62fdc43b8a712a3a38941b291c5273a19a4830941323263b4470692b12656355c5609175255a231c1dc9665297231cca51959122ee32548c08fc7230e463c6b694f9172256940228ebf28c6090c10e54a3a73a2b0456592af1e3a2a148af56839106598c43a885310e65a0c334912b10fe528cb3191e111065c1c43a88732da219a47dd92a30eae3b4c75c9542a94722041bf94a31106594444054a390ee528c9cc91af0dce3a52895c6d32255550e71c887310a6160471b94010d621accaa184f50ee6) (ReplayFast.packedGroup 6 0x27bc9ee93d9150a53c490e94d717d6503c6a38e370746418456b907122962e447508ba523023f1c8c48e6d18c6463c12783b720960b5c33a87571da24cfc1f38c9503760e14a1d90c114060d94537915f20ae453cb23919f1ae6319c86b92db25ba319c86b8a85074620bc43f824f076e412c560933f0cea3f3c5f19061174a41c456b8e2908de34bc2e1903728224b5c8ab95e51c7e387c25491a120925a4c74894132af25b2c6b196ff27c2357c19a91a2a5bb3f3496e93e117ee40ba68bcd17033e06d49188def289a0744a098d37286e43cc8f390b725f61f7c3f287249a2f2f8c6df939520b621f40a8888302a646d443a93dd298a21fc9ec8a8529e24874a6b8beb1c6e20bc73682d707ce59b488683b718c6308433a87571da22b0499f824f1a2e41549c68d611d223ecc70f9411214640ec0ba91111dc21f2c71e93cf28a614d423a9138a14736fc830939520b6220ca628ad720e2452c5818b911d422e948c08be31f8e21fc7e791692dee56acafd9189231e4f7443a8ed11f9a503c6a393e1150a38dc43e83e7192a428c96e8a6f17ee457c5ff958f1ae6453c633964721ae4b6c817d19d205e4aa296eced10dbe193c96e8efb24be53d470e96bd0f961c343848e3f22e23bd2a08c82f08de50442e195e51c3139b633a93dd10ea4e5443e888302a21d5c768887f267e531429587c527b20e7440887671cda4e340e8877f1f6647d48f14e6d905e14ac43f824f1a6e0a5473692532b96400ca0588fb26863be48799413a636249ca094dbfa72a220c43e83e71b7e4e5443e888307ce5a349ca887d11064f7443a83e7210e4f7c81d94c50af247c497487570cea233c16b8f8d2b813ac6441835d1d61421e9ca887d11060f9c0a98151210d4c663a99318a5bb11ec41b8f52aa4b0e44a9256ff90fe0edc2bc824f0fbe1fccb7f901f1df23dec879827525ba074493591c0a47b117427884ccadff170c22a901ea3eb170c8f8927d286537ce9af94eaa7bb4f7440986d31be622049ca887d11060f9c1bf82e3208247d49258fd70cea15e439b8f0f1cb65bfc91e8e63a596398a6b8d1e71ae23baaa92c1bb2a494f7643f8df311020f1c7948882a2db390c161823f21d537ce44083c710ea4e5443e933f118205440a98883209e47d4b6c86691fae1d5c6f987370da6204c8b68f0f0e5a1cbc96587e91cc6170493c93cf1c7e14bc9ee931f1e5651626f9d39510fa2304440904f02a6054444196d910ea37cc7e489ef1606052c560905b22d25bdcad58b91174a53e48388ad722de45dc9c8906126423084171837f192a0f1c63a887f17c63f3cafd91891b064e5443e88c1073a0eb40a892729b07318cb288f751b064b548c78a6f232a49dc9ce921d29ae2faca078d472a22323495492d918ce35cc8cf9647229e280c753527390fe220443e888323ea0b8c1e3966d06c20c4417f8d3724e63e6c96f82791f6609ec93892312be938f671e947324d15aae0dd9054a0b7280cb7c54f1a9e24e727a9c5331d1e4cfcab7517f91060f9c0a88153293e0bb48bf5343a89a4c7ca198535268545c630b8621111d415eac790572d6d42ae37894151b49531643e814b2989527624b9480a1b7393c86d509b8eb612a421c909a9adf17046b756bfa29e5b6e4f78ea6a72b4e54b6d8874a72b5a0c9ca88830b025afa9cad395293a21dc43f96830ea2193c44183650cd221d425590ab10a61b7c2c093d122e23d4c82d96ab26520de41c292370e661acc7179609110538be8589455208a11dca698e2f04965c0a994d3952d0620dc2b988751106527443b93292da94e564409395059e220a9cad68310ea1d4c2558881293a21dc36f888306fe0d9482d549dad061604a4e96bf1105527643a96830dbe214ca4e8883272a21d42fc885324c24b429cad683272a20b443a87530956160436f885310fe4e7c32793d127f64d5c8e58eb928aa11dcb05919328094d5eb41939510ea12ac36f885326ae1ccc71b866927a2193c3a9887f273e38e441685812dc2384c405962f278e593423b94052c1558be36f8e372c5e3c94b535395ad0621d43a9887f0dbe4e7c44084ab0b02214c2fc92d110624e5430c847b26764dc444190190a9e15441bf905b2a5a0fb47c582a522360bec6e5511b8dbe21fc69b911b29a638643249397852a1c029b8d49905a24dc2b26c2552c9a4e5aa76c79129da3bda8cbd161232d4cae17d8d36a9e340a472c4e09a0c640a47515405a9a60a547bd4e77a3324baaa3ed3e118e651f28f0d1631d5135de6bb920da3324f847ba8c72a2e7319c8b953b5974a41848c051979ed232348cb53afa32a51f6a8892eba2c232347549197a05a458a7e2cc151f894a469489196a1af4a4463f53e1a7c2465a8b9d3e118fd452e8a59172a2df45bc8b95175a29645d28b5d16b22e9458665f9160a2cb32fc8b25163997e458a84fcef9213d4c9690f932521b1425e84b887eac834facb2054fda9fa38627cccf9921ad5c164779704a8cf22a4a335039879e40e283dc37b20f54136826887eab03418cac056bf85ae5afa921c49b248552366bd948c9c23384c708510d87ba4432863c3d7218d34961048d249b0b0db46c2535da6ba220ab52d6a511054d7e8ac935ea8231614a085073a0e63e4a8acd39d22b14256167837f212956a696592809c9322041c68e489d47)) (q (ReplayFast.packedGroup 6 0x21d2ab1c8810ece20442bc882f2ac5529e439887b294e21e48899682a6cb453cb239434a94f21f41f4887b10e621e4a53888326ca4b84a25944f1d723aea6c3c8771b16361c9b587c51ecd3aee439887f08c61d0c36997052211560ea25887f08c61d0c36988132b063aea73dc8730d5e3b2c73d8d2aa94f21e443e83e910f621d4a5395c9298a2202ae4c579105e572497454a78cd2220c43d94a710fa0fa443988751aea0b5c44085790e7a125ca6a87571b521f9484e95c11eca3872740ce8110e535d643c887d07d221d443d94c5ac2a3cc443b963910fd3a06278887308ba47c481d8f451d02429284ed0752896451484e9388a8272b7c5658e0910f13e965608f1ca5872fdc7e792c29e7b5a0c43c54a790e6529c39e95691e7a21d28bfd0c91a8d529e44183e5294e21e2a59c8730c0e4c54a598db51c393d2e43984571e9550d68cf9434a1933f3ca0756cb9f9e46226f3d17126195b364f68a031fc25ada81cc38520714ffe9ff8882a1ef59444414db9892e3682810c6752495415e82b914ea13b40ec84e55bb89e656ea818c75710e61cf48188d531f9a40846dc90f69b771ba4a6a4e1b8e7a3eb2ab0cb9929ae4f72b43d42f1a265552823c883059e411aa86c873092e54344475105a85e5aeaa06c497281a4fe443e942f212140c64398497190a321c81887bb0f7a39ec882542fa85e5a1a848c8832a820e1c7c189270cea4242aaac883070e4baa818c8731aa640c4aaa4e2787ce389ab3cc8832cf25582713c2d71c4d41ae8b491749af335ec6bc849d20d535fe6bf858d1eb94bae8458f82ac2f1274b0b4f8f8e4612747c7561789363b329eecbf717d646ac9ee4fe193da3f8443953b1a7622faa9eecbff27b93d6e3698f5b2c2d3e3e24d8f5c9eb73d6ca8755f998d2435cafc8f8f25224baa8cbd291232d57e64408c752bf158063be9600aa3313c4a8c541f9eea507a6bbcc6318ce435c96d902d22c635dc8c252a5a54a386a896c6e72259537e36f94de9a2b1b7c4189430a59f20c496754a9906252a2a93ce1729d2549a904c8812412385a967c6cf10053dde9288f76a6130fb49844def98ea22046318f75275d358603c96c0a2db4cc48b65363a2c64612952c1e1254955260cf95489cb72ffca0793dd9d1a46449d751b9a372434aa19d43305ae220aa19d39510fa50cc1f38882a86719a4a19939527ba21dc369887d0e6e3c3c72d888310ee21f40d0936325e60d948608dc31ac237bc9678e909b5310dc6d48ed2a86719a4a1982d7110550ce9ca887d28660f9c4415433a72a21f49ee94331a2a025c43f824f10ee06841db8dbb03a25b3268ad3dd272a21f4a1983a3072e4f7c43f824f10ee0684a8e96cd03a23ecc68a8de72d96047405590c8ad9b547443f824f2d9a21daa19d39510fa50cc9ee8877034245fc7d25433a72a4f7443e887f10ea50cc3ab944d2826531443a939510fa1d5c76893dd10ee06849b195f1074615e49ef903b1aea40aaa09d413012e21fc127887703420edc8258dbb1e9a0744a2156cda8865b34b215433a72a4f7443b887d03424d8ca6288751f4a50cc3ab933f1da244446bacf8d06ca220aa62d39510fa53141f38882a98b2204a6286751ae9531643f888111060f1c794939510fa21fc9ee88771106068412788750eae5314a2694132d9153161ce93dd10ee21fc9ca887d1102531444190c7049e06849188eed03763eac9ca887d27ba2204441839d1b3638927d5d51d2d923eac15b91db24aa00e4b778dca9c4b21fc1278877034254741b296c91c4a590c39f938d062a4dfaa62c3ab05d60ba4adb55f9a33257e29eed39510ea21f49ee888307ce53146df92c9070e345c39b82d71f064dcc7f18669040a3f5c74893df207615e497491f12935345e334888305ae220c9ca887d07ce4b247f18fd71a2e4f7c6df81b5037648bc764938d1add48be964939510fa220c1f3922f044608ac9ee88751a2e4f7c81d94c50af220bc0da81bb10fe093cae58e2d2cda0edc88692f920b64cc472190eb256243bc0618e1b00f23454a4f4d6f90fe093c44183e72cda0edc88690549a2f4e5444192c910fa0f9c1c3815302a2422c7c152c98cd24e5443e888307ce4b249ef903b27ba36fc68b94c510ea15e497491f10eae1cdc7689280a593220c9ee8dbf1a2e0b5c9ca887d07ce531443a933f02a2054c3ab882f10264b2c964881325961d5c1f38675236a3b4439b92811ade4ba2964d37d0cd25bb676896ed2b8135be6b786092896149c96485330e6e40ec31088fb284a3d4ca3887db1e6a5054376927e9a2f4e5444194c510fa0f9c9ee88751a2e19a43ab8ed128224f7c81d8579222241647c1541190fe093c9ca887d1106345c33493dd10ea1d5c76883e7298a4cfc41793d907564df4b7695c12822387ca468e911e56473268bd3951106531443e83e727ba21d433a8d1727be40ec417857925d247c47f587572b823b4c3e58439272a21f444183e727be40ec9ee8ee11c6e53142bc882f036a06ec43f824f10ea0b5c1db910d25f259b49718e43266241547188f7b271a49a477c85b9266e14d489c505b91060b5c9714d178cea21fc1279395110621f41f38875267e05440a98757236a0edc8868d17272a21f40a8888302a646d4610887f1f9e36fc5f18b03298a416c56091692dee56acafd88751f92) (q (ReplayFast.packedGroup 6 0x21f439e93d718c646445608acb2bfe2e64a6b8beb27ba4b0c5ff8c85190e35dc3dd87bd068e3f147d6901d233a2814b23915b20ad3d2eb0b8ec2a32f0fbc8cb4f7790f20a3414891e71eed3cf679e887cabb357644398fc910e935461048d51211542ce5fb8fcf24cd576643995d9222621f4aa08878abb321ecaec968310f1576643e954110f135466a89182aab355643fe569d8dbe20c4a17969d1a293ed67e78e8c9cef2fb45fb947b24ce39da72dd1871cb539deb08919d233e391473b54a790f221cca53887b22265a0a86fcf811d9a391aa53d4a710f539de7e28e76aab324a44015197859e48e273bd5bd1cee50bc8cb54a790e61cf4a538877085e181caac90df0dbe3ed4aec90b3105a4f447a59455285e4b848848db5280219a476693e510fe21347aa8e3710f221d427a84f729964c42970c873289e4b8443c50b390e61cf4a5386691f6a556443e8881216621cc24b8874a1673684a17888310e621dc3038879036e42caa53d5590ea23ed436f88730e7a21f444194a729024d9c43c92e1055258129f2c82d27ca577aaecd55910e621f443c95d910e935e66bc94549f6b437caac88310af21b7c439873d10fa21d424b875308f6220c7da913b10e621d444184970dbe21f41b290911d02520444096b310f144ee43b8607085e3d9c7d686691cf649b46f8927eabb35504a0650918ea6220c7da92392932537c8488878a16721cc43b842f10f24d349a08e7f0a4e4d4c8594d5390e6354c989842b2bb1556643a95590cd244ec439873d092e3f248728ec5285e249c423884d23d22204b0288770c0e10bc9839639280236d47aa887f09ea13dca868f8510f2532e7e4824b21ca1d5c33494cb1f060a7c82c8e4b2b820a543db85d92bed581644188730cd21cf443e92f505b60b64b0294cb10f147a644190e5059e492c43c4ec59d8a437c43984972ab247a443f8fcf17c644ec7e490e50eae38ec9b6866920c22e9439e8b0310fa2e444f6916714065c0476295592c5a21cc24b91e910fe5354373915d22763f2487287570cd221f443c81b72712512c0d1819d2a32220c7b1930920723c5490f80a1013e0a7cae0907d2c3a47141bc8d4d2d36390c0e88f2b1c9643b4a468ddf245a51fc891570190ee29bcb808607085e38dca008db511064e74a7d9159192a31cc7aa8f8520be3d8c43c8a851c1a546c8ba91792b563e0c8c094f92bf641647e396cb256a57047518d871732535c8784ec5a27621f4440970190e63f2487288831ec60b3c9258878a87b22044398fc921ca21f443c93091105556643995590e7a21dc89d887511064c1c77c8fc910f258e443e943d07da532c0509700abb321cc989843120be404422e812f2bb23b12aacc8732ab23f2443a5559a2764394162887d11060d941f695591a26583c7c196531a9a0e0c7ea8f15220e068c1258e4305560ab4a8983c3259a0a1c7f780831a4943c663193dc9a4b3494705513ba27641845818b9115ae27b48b3907122963a8443c8a8529e23834b7b95ab27222e94a7c932117ee437c43e90f110ee29bc8af88831f12455443f8fcf230e2f8c64a93d718c621cc30388751406125c71d8f632a3252ccac0905f18e655827c4c87910fa43c4441888110ea52ce1bf82cf10ee38dc439842f0c0e19a42bc873d092e3f247b1940121823e2c9a084f529660aa4ad08f971e8a3e22878d13b21be220c87888751d0320bc1b286690af221f443984971c763f247b195c90eae3a048ff8ecb1c3a3db43e6891b243e1f2c769949905b6380415491b508723b0c76f8f45228a388470c880d2b8a14d42cb85b8a1e3220c43c888106fe0b3c43988752daa3f228aac8731f4a48ca89dc87310f221f443a95411f9159ae3698813100250c484c55dd90fa220c1f6887929325b54b0a8f2f2576416444086752bb95c168ac8adea20f21f4439887f0e86118c43a86d31faa451488397052cd55c0643f824b20fa21e40db8873070e1cf47059701260e03ac89d91551df25a4c185830f21e14ad643986072a324ad4a4a8e7b2a79509e2bc94271022512c83a91fb2a724bb421387792366115ca35530387a2082484580ef2305529e24b88749f4b125c43a5561abfe55829ebc81127ad56eeadd88749d473a8cac98b031a224f5453792af1f495466a8c8872a1ff117427890fea1bf437c42994a6aacb52649be50dfa94e437c43d87df0fe65594441930310e61cf443e956905ae0d948608eb9261d4c0e43b887310fa55a49198eb910fd559643d95650b82529c3f487f50fe61f7c86f8873260621d4ae494dca60721dc303852720013d9e2e095c908f622042da887926823d9aa6ed4dd11015596a53887310ea55943908fc8aacb21ccab28877085e21ec30388752606362470d5303a94e437c43a887b2aca21dcb1c887f1e62220c16b88730fd21fc443e93030e7a21ca981cfc910e610bc983845d1c3a4c0cb3c954110f159e69058df6aacb529c86f95650cea4bcaab2c87310ea3f24439873d10e621ec43a9565092e4c52ab2c87310f6529c86f87df0fea1fa443a88832aca1fc43f98e1d05ae0d94a6e967920f241646fb54dd90e6559443e8f3110fe537423187430c6e441c91d95831c3a429481d923ea20f21cc43f874308c6513c47e91452e0a441aab2d24920765592a8cc45d2a31529e43994a71f92) (ReplayFast.packedGroup 6 0x31d45fb887f17c62fac9618e452a224f8464692a925b2319ca718c21236a492c43c54d5910622049ee94a710fa2304b288878a48f220c92395d90cd221cc39e93dd27b2529c43e814b105e0eac0a88153118221ec99f88751f925724a6a84970eae36ec8da87e5262a4df48ff8d8d08ba3fdc81b5247910621d444094a727ba0eac43e815102a623044398fc9236a492c43c4da1abc6368272ac73d1e914f76441887d10e64f747b18874a7bb21ec9ee881310e6118c3a194a7267e395443b842f2466181ca309247203e36b476586692c66578a72ad3dd1caa1b3c43d94a7267e21cca54948b10ea21ec43995d91f025772a45d48b1e26127495d4e5590f64f7472a887911064d34b288c7318c6325477b92af10fa57648308ba516062e448b38a8529e238348ba8ea12302529ca0b8ac12cca56aca7c9321159605240a388bf17ee21ec43993dd08c61d0c43a8fe12c723f2472091b529f64a9cb2c8b9929ae462cb23907d1a9a46acb089447261646449d78f2d0856404272ac8772c7221d29a6cef727ae21ea77bc87910fa529ca0b8149117e21cc44088831dee59749a6837f1caa21d494c810b1f9202847ea5417910621ec9ee881310e6505c9c7902106ca21e49578c63282e20bc43e95d920c22e945818b9122ce2a14a788e0d22ea3a848c08d7d2b5653e4990887b20e22b5c5fb93dd102621cc3a194a7267e1b4c7a58ec328523254b289233109a211caf78c7314e2354c6e1915f1cca564c7e795ff1732535c8bd8e5b22522fb29c7c8771e9648ca810d41727ae21eaa0bc87910f64f74409887308c61d0ca53933f1102505c43c96511101505e43b82cf2682505c965902129354f7643993dd1f9221d27ffc8770c0e10bc334873d10221f142958fff271e3c6a9b6c81123663b3a9eec88310f621cc9ee88751f0221f4aec94a726da051c0a491b51e4221f4a53936d028e05248da88bf27ba21d43ad83651f064bd4b07935d20b2526483e8d4d110239cc78c864f1c7e41947a1810921b13c8643b842f0c0e3c84167924b10f13c86440882d0c9e21e47c190591e4210e476696e71dae374c7d6d5d910e61cf43348df71f594db6439887527ba21ec41894a7267e4db443b842f0c0e3d9c23d88310eb621ec439873d0dbe19a424b8fad1cf649b46f8868ea6db21fc7e78c952bb22f8c58189ed22ce280c439887526da4f7443c8e091c1a35f4ad595fb10f62a147f096cf2bfe535c5f590c920c22e945c88ad720e2452c75091811f8e5b2ca138c632c2a46444408c732bb221d43ad887326da2c0c43d873d0cd236e424b8ed1109a211c56096cd229e591c8cf8e8d275e40c46a9542790e621d49ee887b294e4cfc40888311f021cf43348ecf2576509c797909b05523c62a7dc87710f24abc542887310ea4db45018a71160627b45609148a7bb21fc7e78bf72bb22f8c58189ed22ce4f74538939d1c1a21cc43a936d140653ecb67951b2b5657ec9339061174a2e448ba8ea123023f1c8c3887710f24abc54293d529ae2fac9618e4517fe2b048a49647233a3f14abe8c6318ce435c96d920d22ca3aa48b18c95205955f65fb8be32bb227b4439887526da4f745388a0310ee21e49578b03150a4f54a6b887f1f9e21f4a53957d15824524b238149028e459c9ce8e0d29f65b3ca8d95ab20c22e945c891751d4246047e3918711063254a0f8d8118e639daabec87f1f9e2fdcaec8be3160627b48b393dd14e24e74706887310ea4db450194fb2d9e546cad595fb24ce41845d28b9122ea3a848c08fc7230e21dc43c92af150a4f54a6b8beb258639145ff887d15ae55f4b23919d1f8a35dc5fb8be32bb227b4439887526da4f745388a0310ee21e49578b03150a4f54a6b8beb17fe21fc7e78ad72afa591c8ce8fc510f641c48b3939d1c1a53ecb67951b2b5657ec9339061174a2e448ba8ea123023f1c8c392c31c8a3254afc8ac128d935de4418c951aed4f76439887526da280c43f8fcf17ee2f8caec9061174a2c0c5c889ed22ce21f4a5393dd158241ac75091811f8e461c8b48149028e21ec43c8a851c125994ad595fb24ce36d4537935f1a22535c5f592c317fe39147cf8883192a46d46bb8def1f063f1482c919d0cd2125cb2392b522913e7ea53887310f636d4303933f0a561f144088f9f271e3ffc6ed8ecb0cd24cca6dac87f1f9e2fdcaec8be3160627b48b38ac122d2280c439887526da21e470496652b5657ec9338acb150a456c8308ba5172241ac75091811f8e461c43d8607255e3904a6b8beb2586391464a8db51106529c43e93dd028e05248da8f2f287936d6631961518e61cf424b93af1b6a4c5482f543d90fa529c439933f10f620447ff88751c6e19a499990fb1fe2209ca1e53dd992a4f7453789ed150a457c43c887f1f9e2fdcaec8be31606459c9ce8e0d1afa56acafd926720c22e945c88ad710f641c48a58ea123023f1c8c388730c0e10bc43a8a032b0257fca6b8beb2586391473f887510f62044439842f294e4cfc39e8e370cd24ccc24b960128023b3c27a8f969cff318c6f795c90e7a19a424b8db5262a39fc82f934128f943fe23790fea7bb220c43c961518e6220464a887f1f9e2fdcaec8be3160627b48b38a8529e238346be95ab2bf6499c5c88ba529f2418456b887b20e2452c75091811f8e461c4398607085e))))) (q (q (q (ReplayFast.packedGroup 6 0x351c72295851d5135fe5d2960d1afd34468c78d10a32b46548b0568390f65a0c43a887910e64e14aa08fc8a3c345cc8f0538590f64e14b41c87d2d0621e29c2c87510e64e147e44d11a32a42cc8b0d1611a8e34448c25385a70a4f7443d94a124de075c44183630eae21cc24b95d710ee21e42bc882f0c0e07fc1f6824b055e425490f91bd085e56ec76196a326263be4278906f1e5a387438a8df69d532ffc6b98ea9285e56f28b2d0612b094a469489187a30e45949b151e19d5247847ba8c729e7b479475f4f2d90e610bc7968874a70b575c43f887310ee1ce49c255d790f6575c43c88831e7a21cc43a8f6327ba220c0fc94a4abaf21f4b4188789e7b21ec79e888324de575ca17887b0af23d6c43f93dd06d6528443988751f9207fc157921f1e3a1c8c3ab95bb03ae21e4b4186691d864a64b0796c12a0e444404f8d3f1e89575e43a926f10f615e4a50882f1eb621fc44193dd06d621cc7e495d703fe0fb490f8f1d0eae2014916904d052a43fc33496ed10f25a0cb0755bdab7a46648b091631ed1583e9ee81d711060dac157960f2c7a4a669ee888303fe19a41b5803d01424c9610e86b7264958f6b50963d01d64a628f0d29123c15a469ee888303fe0dac3698f1d10013d6e43a887b24de204ca5088731eb649bc43d94a12d2250bc9ee888310260dac0ff8f1d1d853d6e7ad87731d853aa6ade919922c23aa48b1d163230e46dca0f92aaad2321ec93788132d2134466889162ad2352846a786d321614a66050809f25325a428f0d161230e4782937c88310f621e4b41887d07ce4f74937815302a24312937d3dd10f2220c43d968310fa389c43a875710e6125c1f382d729420d8c7c6926f0c0e55b47998e5d049e3ae479891c12a1615e4af895c91db656ec9f392291c3a191c7fe948d1d993cce43d88792d0621f49ee888307ce0b5c334887310ea21fc39c91f31e6555b643a875710e6125c441887b0c0e0f9cab6887f1e6256ecab1526f90f221ecb41926f28464f7443b887d298e220c1f382d70cd223641e2887310ea4bcc0ff820103fa3a44aa68f330e721cfc9e6966d1c854bce441887707ce4bcaa11d3dd110621cc43f87390cd221d4a1181ff1e65508e9ee8879110621ecb41887d07ce0b5ca11526f90f621e443b888327ba0dacb41887d07ce21cc16b926f040207f47488f2910fe1ce423188131f8549be441887b10f25a0c43e83e725e621da688d511230d3f0e43f90c10da63f0aa0fd41f18c545ae728916a9c2b463470a5067a0ce34428a3c6cf228e49ba989d31310e535fe8309320a453093c439849727ba43fc91482950e7e4f32a37d4eb1f254c4e39e9312ab2b3a7caca53b1974a4ec28c4cfcf23114f6e70493da9e471c247915149a166351a749ce9322922e6ca374d7b9af635fa8c6c8792df246328dbcc8f236d45966469164a30f32348db5161992a4582990d321230d54fea9f9186a31354fc8c45159a2b2546aaa2d5452be5569ead38becad47204cb514f1da93242fa88fd239223d35c66b88878a9db1e4ca7652eba5d6220a78bcf1711013e3e38f8f8ea6074c0c4405319a63221d2b36d66d11055adeb5b8878a4871614921529ba85e4a6ab67ce09150a456cb678f1d10f145de8bb93b49e3b3c74814935ea943220c43c888106fe4f74a5082e3208221ec43994a111060f9c43e8879274a5a0aa50c87b294250bc68c94a711024f7443c888306fe0b3c1b1888327ba21cc24f912f2179528644188731a321604a53888127ba214c24f94a1225e220c43c837f1f1539d62bc85c11ce934669ee88791a3250bcaec8880ad1f15e4b4756279e461c2cb1352cf902615e49674d19a94e21cc68c8e54a69705249a54d1990fa22049ee8879212a220a704ce0910f1347668e8d19110203a476354a790f2529cb41887aabb3220c1bf82cf2081529e440887910fa529c4398fc910e9529e441909527b95b9690f96e5217d4e9642c83e527494f7643993dd2226529a9eec87b294e5a0c43c54a790f6529c43e93dd2bb21704923815102a6230499f887310f2400443d94a710fa4f740a588791106576492388c1267e4d6429988371d1e11e416b83652ca23e3478b535990fa220c43c94a727ba2304b288880a00321dc21786070a4e40049ac864f0a6620dc7388877110646d4b6c8f391bb2445cab28fda9ce319a4738535991024d64b6c8e718fbe39c278bd3d11e2d5766aec8d0d1d964f7444182d7248e529c43e88c110e619a43a8911f10ee56847eb88792d86482c7a38880a23f1d443348ecb11060d9486090590d5621e432796511101343643d8d0d10ee529c9ee933f10e611742e18607223e148480f9247110657643ef8e551fb23682686c873294e4cfc43d93dd10fa23040a5924702a2054c686888305ae4bd433a87510e7a20c47a494ab248a1f7ca2792ff20e9491e441924729aa487443d94a710fa4f740a5887310ee181c21787f10fd20eac0a88153118221d47e495c910f246d4b6c937d1f5948769ee94a710fa05440a988731a1a3f2443a54d591062e44aec8ba5160621eca53887d27ba052c8b38ac122d25bdcad594f929aa29bc9ce921d1732535c8d5906120d63a848c0932123164cfc4398877085e0eac0a8815311823ffc63192a90e86118c91990d328c2401c3348f0d2bc54aa64408f75192a) (ReplayFast.packedGroup 6 0x57248f8804503423bbc80991812b864abc61095d918e63f3c5fb907115ae280c9ca8b031f922a144f78e1522b64f6cb7b959129d635fc7e28ba52c1a456c5f18e6b1d522b045388e92a3e32b5c50196f920e2452c9ca8b0314de418c7068d7d2b5650cc9eb948f2d7645dc43b8c212bb231cc7e78bf710ea57248308fc9150a27bcafe94c329d635fc7358fc58da643e2735cc6317c62b04735548f9f9e2fdca1993d718c62b5c50196f920e2452c2bc887511064e545818b911d42523caa08ba50eae41843348a8523023b4470a918d2dee56aca7c93211582493ca7592b71c6a42cc8c88fc5275a43dc81d8c7323e244447e68f6d2a2252649618ec31e4e56127e2cad714065be4838914b272a2c0c5c88ea128664f5ca479541174a41848c08bf71f9e21d45428e152dee56aca7c932118c6463433487571da22b0492794eb256e38d4859919104960ac443b8a6f1fbe57f45f192b11f9e2fdca1993d718c615e483888752b922b5c9ca8b03249e53ac95b958525862ffc8f08fc5233a55cc8a796f12b1e27bca44873d085e3e3c303923c9fbf19a443a85792b92204c96587372501523ea1993d7291e43dc63992af18422b5c50196f920e2452c9ca8b0317223a847e78bf718c615e443a88830eae41843348fc913de3f7c441943306ca0684886882f0af24e541c3966b201648e484c94a51a263b0c104822b044e088caaa8fb329d256dc91692f72a96412c6a081bb051247241498e43219636141788fca9fbf2e947689181150a38548c696f72b5653e4990918f1fbe30849eb8c6315ae5be4838914b17223a848308ba523022fdc7e78a851c2a5bdcad594f92642463c8c68fc913de220c4938847109a43e45f195fb1d5242cc95b8d4729d65444abf8c85190e57ac8ad87b92a013f7eb0f8be32bf63aa485992b71a8e53aca88957f1f9a34bc8ad50f98eae20bc2bc90f8a91f3084a1993d718c63f3c5c88ad714065be4838914b272a2c0c7508a6f20c638346be95ab27222fdc2bc948f2c3e2f8cb15918f10ea57247e489ef150a457ca6194eb1d5a474c8598d472b7a35cc5ff9595229e2b04b78548f97222b5c50196f920e2452c9ca8b031d4229bc8318e0d1afa56ac9c88c211f9e2fdca1993d718c620bc2bc88752b92249ca478883070e29bc6108b9110ea3f7c7e489ef150a457c9488fdf22e65922948cc7315ae280cb7c907122964e545818ea114de418c7068d7d2b564e447e78bf710ea50ccae48883158245cc92796f12bde53ac8a78ec31d5a3a7c4099290a91f2e943ab90611f9253e4542932113de57f48c794c329d64adc71a90b31a8e47846b98bff2b0a2f8c87cc8130e6e43e4acd8ecf0ee6523aa61ca0320c6530c43a5291a6422f8c754517395ae280cb7c907122964e545818ea114de418c7068d7d2b564e4443b8fcf17ee50cc9eb8c630af221d4ae488831582493ca758ead2642463cb78914f1d3e38d48598d4723c235cc5ff958517c6204c965957aade3280c43a958f2de25adaaf6c6b528963b0c93c95ed1d9a115476551b98576220c83e8d612c9d4416441838720664414a4c94dea49b1cdc71b8429207a493437991b8ab7b220cade917318e63dd49484e59a0c22e445d293931cb2493ca7592b72b0a30848af8d472b1e4d948f0516b974a45ac7288c211f9e2fdc4418b9120c2459c75091811cb258acb32918f2b564522b0fc6d32c3d4526a8895fb2291404644193d7202235e2735d18f174a58344418ea91f265624859914f1a8e563c7359510a48715e44098e629af3318ca88561795824652b47c8312d1d499eb1592669c8f43248678e46a32b2e448388c2115ae3f3c5fb88832726452c75091692dee56ac9c88ff12c5634427f8d47b1fe253aa933d18f24ce4652757c57910621b7cb4e8eaf2d1d3fc69ce924e9d7b4c7c75e4e63a4f2398a93ed27d1fe2397a9eec669224e21d2a50d4a111064f741f383ef2d0621ec1f68f0110e6585c36f8d7921021bfc92153dda7ba3a1cb5d8878a2ff46248bf4e879d0e21ec2bc968d27ba075c441836329425a0c327882d242e21cc43a847b0eb63e0443c86df27a2125caec94f51eba3b3414a884d108e3b0c76f922d2b7619d410096851dd21cd4876825120fa3e348298fa31bee5b8c6f355bb90e65a0c43a875b092e56eca50864f0dbe53d423d93dd11060d8c41690bf283a487cb728f031bf24c3429a8e1d0c2e543c7b58dff0d5545fe8c7958522fe5442713cba52762562486491891c8d3a1e44193dd1d0e389c43c4e8791060b5cb4193dd06c621ec4398e8710f23e348279683110652849ec93d11de23c5a90bc87b2d06220ca508873242e0f9c1f683ef0da650b441688130e72585c3b994310e4e16147a0521790e621ecb4194a1242e353c43b94612466585caf1864d28b148ce43d92171a9e48cc43b4d4f90265a0ca5088731a9e46f433a8f4b2a8d485e441968327ba21cc90b867503fe3e94aa352179106485c9ee4e47a31e46528ded683110652849ee91bd0af2391a6a7d4a12d0620b46a79690ad1b21ec43a968d2d0621fca50882d11064f74a8b81ff07da46f4a015517ad065284439951727a219c4a3f90dead1b21ccb41888307ce4f7443f86cb10ea1ce4b42968ca2c3453c8b053e1a93242f2a88d51127c2461a8b0d5891d533f3c5fb8e352166)) (q (ReplayFast.packedGroup 6 0x318c417857920e206dc5018b0318423f244f794691b1638ac7e691e124ee0a3cb2f8d6b1f0e51da8f0cfcf17225be48358ea1174a41848c08bf72c56463c8b488831c125994ad595fb2166351c8f095111ae631cc5ff90f72b0a29bc6f992b6a64f50cca478883272a525c33488750eae05944178579264e50cca4793d11ee2220c9ca9497028e555433488750eae05640b28163221a15e4423884d1cf20ac404d90e52072092c7ea8f83265e067c82c837f06f2536c721906d1e5653341dc8f07068a5234aae95ec9cf321d4a1993d7291e4f447b89395292e051caaa87570cd23b44560816118c620bc2bc81b714062c0c6108fc921f227bc5f194691b163f3473c887528664f5ca4793d11ee24e54a4b81472aaa1d5c3348ed1140606dc0b08ac118423f244f790f917c651a46c58fcd1c562134423816502c6318c581880b21ce55540db88831dca2a1479a934922d631cc1bf94751a620b3c9258d29286939e676790e71f0d4c9eb0f94d91af647b49938e790ee24c7cb3690812326026c87290392646443c7ea932f25165a8414892cd24b93e1e7688d8b1f9a06dc4418f87150a53b49a98c732921439e2998fcf17225be48358ea1174a41848c08bf72c56463c8b48883150a4634b3295ab2bf642cc6a3951118e60dfc9a790f70f1a4d4c8738876a86b3baca935491953245aaa34d43327ae318c7e78b91272a2c0cb7c906b1d422e94830918117ee58ac8c786690eae45a48388a85231a5994ad595fb2166351c8f08d7317fe561495b94eb2d9e34bca348ecb0c8e3b929e8c8750ea650cc36f948f036e220c9e8943311064e541c3954129220fbca1a53d18c9e4f4433494f5052a3c041f7866910ea1d4c3278883272a525c0b08ee5200e1acc3588f8728661b7ca7a847b105e15e4423884d208a213442388750ea61b7c9ca8f6b1b7a185c8508edd289a4bdc43b50459d9614cc9a985bd0c2e45c48228edf0f6e593ca7690e728ca55dc43b4f018ea611ec36f85791e024b3c6bd949128aa4c9c3b8931f0496427c7bd4f7fa92e051c7bf5435a92e3e0c0a381492115523ea19857910ea523c36f847b286a0aec9e890b128664f5ca1a888307de5764639884d108e15e4417948f0dbe21d488287530c9e53d414a949d1106092c9ff94072c9d52766108ad714065be4838914b272a2c0c5428e152dee56ac8bb8ba5231a318cae48669293a524c76889ef17c657ac560924f29d63e4cb06915f1c4d42c685894552d821294a69543590ea523c3a9847b28661b7c41785792b9250d432793d10cd253d47688295228e43bc5608875286615e4417948f0ea650d433486df0c9e53d4423884d28a63b44af5888307de4e545818a03150a3854b7b95ab2df24634b7d8b91272211ec7e795c9228e2f8cafd90cf174a53e483093d718c641c456b924f29d64adcac290c92322525487b93ad18e630848bf5495a86621344238be30dbe20bc14a866927a24f5c631857920e22b5c9ca8b0310ee29bca4a8e590562092c391871726de427c7668ec3245a43b49c6927f29fa401caf250efa3da5244a2a932704961294a6990eea8a73b44327847b2076514cae585bf0b8a1c24b7055ebabd63f3492286171ed550d6560943310ea523caa0949111060fbca49939508f61b7c886882f0af250d491c9099294a344c0d0968705b2593c7d995b71c42350c9168f192a9640ec0dd8ef50a6a220c1c393d1045a36447cc938d02624152a1ad43327ae55046108b91272a2c0c5018875291e2a1470a96f72b5641c456b918d249e53ac75695c9281a27bc53795fd2de2453c74f954529262f8caca90c91a8e318cb7c96fb272246248c788771c6e220c1c387530dbe0fbc4268f8323c250d45378877172221d4542847b105e41c4ae48ad71406193c11694f51f3252548a98d2f28d2570cb1296e91d963efc3869661111e1f2c8ef54918dbe3c046bd87712921524e36f882f0af2500c39b923529263b32a4ad4951e4617144058e069e473c8cb13548f9106523c1f68c2128664f5c6318fcf0af20fbcb0f8be317ee2b5c50196f920e2452c9ca8b0323a62b048b496f72b5640cc8bb962b231e2e9443a95c91f922a144f7918d249e53ac83990b31a8e56f46b98bff2762457e8a796f122be456c5378ddd2b8540cea19888306c60aec1c381f9206651e49f0907d1ac23b0a8e9d1d328664f5c44194c306ca21d4ae482cf1f72570c56096baa3a731cc5608ad714065be4838914b272a2c0c5c88ea1286615e4441948f07de587c5f183ed18423f3c5fb93d718c621d48b496bb2dee285c50a95ab09fa57a49c8962b150a463c8c69011249e351ca7590b31d5a474ab5dc883291e0fb4610943327ae318c7e7857907de587c5f18bf717222b5c50196f920e2452c9ca8b031d4221d47e489ef1c1238346be95ab272258ac8c795c9249e53ac75691d32166351cade8d7317fe56548a796f1150a456aa61cad710ea50ccae48883291e0fb47e489ef140629bc54295fd272a2c0c83894c329d62e442bc83ef2c3e2f8c5fb8fcf18424f5c63196f922963a848318e0d1afa56ac9c8962b231e3ab48e990b31a8e56f46b98bff2b2a453c56096f0a91f220ca19910d272a523c0eb96bb0136092c9ff81ff293252d47588ec3058e48b4409954920a95aeea19948f2dfa4f5cb5d8ba510ea) (ReplayFast.packedGroup 6 0x4f7e441932711020b3c0f394330af20dfc9ef8e451de6318c4088ecf2be2354486882ff21793bce99393df1c8a3bcc4418881059e50cc2bc837f1062500ca6f8ecf07de48b492590c125d63544802827d26553bce5019395160650cc6108ef3110622041678f752d4a15e463a83ef124e465c9258a6f1aa2369c560881317c64652779c5791de62f8c5fb90712df22b5c8a588812d4a2e4475088831eea3f3c63a8ac122d25bdcad593912c56463ca888d47216651eca75924f150a4632722d07114065be456b914b272a2c0c99388812d4a2e447508f7511060b3c0f38fcf286615e4610837f18ea2b048b496f72b564e4472293df1a82350c993888311020b3c1bf910d03ce50cc2bc904b18c6204476795f1106243449f594e5066e08a41648f76a09719d499388812d4a2e448388a032df22b5c8a5939516063a8456091692dee56ac9c888831eea3f3ca198579184231d48258bf7296e412c9ef8ac11a82350c03c8093264e220c440837f03ce0b3c77192d51eea5a94a19857918ea21d49ca8b0307de249c8cb966d14de46545f188131b4e54949f5875704c63bac14694ad25164acaa5bcef317c658ac8c795111a8e42cca3d94eb249e2a148c64e459f0642f49e083ef14de537c779906317ee2f8c927962b29d651ec8598d471c8a5444631881105fe52dc868504ba64e2204b528b9120e2280cb7c8ad722964e545818ea127be2b048b496f72b564e446a18883059e0dfc96a8f751f9e50cc2bc8c2118ea21d4418940d2806537c76789ef17c6465c9168a6f2096418c93b924f1d4e53ac723d14f28f6565472353df9106402c9938881059e44340f394330af20dfc9ca93df07de0f8c779956f18c6204480694b71ace4cd486891d7066e0c1c1818fb320aa067c0da8f04aadf50cc2bc888327be0fbc7798be32ade2fdc8388a032df22b5c8a5939516064c9c44096a517223a847ba8fcf184231d4a9a9251110650cc2bc93df07de3bcc5f183e32ade4c9c440837f03ce0b3c7718f752d4a443463a93951606024c12892651a9252dc8688e4927660cdc8b6935b2c2d494684593c114de418c7068d7d2b564e44b15918f2a22351c859947b29d62b04927553597c64c9c4418881059e3dd4b52943318ea4e5458180ed2a6a2b045379194ac2f29bcb0b516d836a45b49284d4997c62fdc8388a032df22b5c8a5939516064c9c44096a517223a8444182cf06fe4b547ba8fcf184231d443a9433245a412c93b8ac122d25bdcad593912c56463ca888d47216651eca75924f1a9238229efd327110622041bf81e7059e3b8c8869433272a4f7c860966d036a06ec92893311c860b0c903857900f2094498b8f7b10263b3a903d2eb200a0bf4903556f91064c9c44082cf221a079ca19857906fe21d49ca883108f6500ca6f8ecf07de48b49ef90c12cda55bc0da81bb1c7e390c99a90cd265709fc995542587de249ca12566385b6598aacfc6d32b3d4c9e43a932720661d5c44194330cd246e47bf83ed235e536437393d11c463c24b56843921694f46a19887523724f4499390330eae220c7bf83ed29b23d8c4f78c2114065be42bc961f158245a45f18363291e3dc44179071036e4e545818ebf22ba351c8598d2f1c565b3c8868a17142a56c493b80c72cbe0ee494d906d27c15b3e70496652b563e4cb6794ea9a5f280cb7c91690cd221d43ab9071272a2c0c6978e092d9e5994ac8946ea2bb220ca4793d11ee24c9c75f8fcf20662e94a1996fd20c246045fb85792372587c5f1962b27ae318c7bf83ed1842463c43a87570cd23b448ae82cf05b241f46398fb3261640428aec883291e4f447b893271d7e50cc43a91b920661d5c7bf83ed29b245747e78ba52dfa41848c08bf70af2587c5f1962b27ae318c610918f0cd23b441b181d7217a0dfc63990110082542435b8d33246e599c6ac4f7fa64e523c7b88883286644344178579272a525c7bf814729320b6475f8ec32a5e3ecc7c18eb1280e3f541c2819f1c8546e6993866911060d8c0eb82bb291e3dc44178579272a0fbc49394971efe051c16c91b91d7e3ecc01d9324a64f2b04a19887511064c9c1f683ef2aaa1d5c7b189ef0cd23b442bc961f17c630849e893d718c641c4a478a03272a2c0cae08d8b1c563f347e78bf720c22e945c896f920d63a848c0962b231e45a44418a85231a5994ad595fb2166351cade95111ae631cc5ff94b92b0a49dc76592b6ab83220c99383ed184250cc9eb8c6327a23f3c2bc83ef2c3e2f8c5fb955520c22e945c893951606280cb7c906b1d424604b15918f22d221d47b189ef0cd21d5c838948f036e34bc70496cf2cca5644a7595fb256e42ccac295c09d975b3ca7555c19a8e2ffc6b995bc9a5f34bcae195c11d96039cb5e8ed2a9b320bca6c8d7b21021dc498f555591064c9c1f193d1221a523c0db83872aaa457470580eb1cc23de4a824e0ba2ba220c1c3948f27a23dc488681b71c16014c7308f79297605b49f55555910650cc99383ef07da20bc43a94d91af61dc498f875721015416119822f2a094c9ea4793d11106443443a9395292e058c0b28669264e4574aaa809b21ca40e47ea8f83033e41641bf837929b6390cb208f2b087254eaaaad433264e1b4c5f1892722ba21d49eb948f27a23dc49ca9497028e55543ab86691da22b040b2816102c6))) (q (q (ReplayFast.packedGroup 6 0x19a47e7857918424c9c440837f18ea4104b24966d05fe372c71f970506220c343e286690eae50cc2bc88830dbe20c423d968f235a40dc2da876f0efa170498f8ec91df655ec98d843921e6534c9b6570597ee54c4990970529d64adc7548be30da61cdcacd959f0c7a380cb0d8e5f1fa23844426936d2366393c80386af0d6249f44118f51251e4ce48b88ed509fe3acc8a88557223954c696a9531110156e69ca8b0314065be453790631c1a35f4ad5900b174a53e48388ad7229645dc43a94331f9227bc83086690eae3f3c6108883264e22041bf8c7518c644347ba92d52b722f8c369959f07de59b47718883264e22041bf9041174a41844f78a6f20e2280cb7c8ad722964e5458190631c1a35f4ad5917718c64b54adc8be31eea53e443b8fcf286631d443a883108f62a146d888832cda4c9c440837f20822e944f78a6f20e2280cb7c8ad722964e5458190631c1a35f4ad5917718c63dd488694f91f9e31d4a1983cd0782484cb8294eb256e38d48c4918f2a22351ca0795a72c8e453c5608ea69b6336c493b970529d64adc71a9189231e54446a3940f2b4e591cacb908524da557a771cbf72642463ca888d47216638d495b94eb2e0a54c693b953103c23b8aadcd32711023dd49ca8b0314065be48318e0d1afa56aca7c8fcf286615e48388ad718ea21d444195b9219e45fc8c792b72a2253ac6a397052166285c50a8d1f2b8620c423d95e91d8e1704b374f918af21b7cb47969d2932492aafeca0314de57f47c896f0a0174c9c44081e7286615e4441837f10ea0b3c80593df1c424cb43b790d111062204167837f25aa443433a908b200a03b417f830706060c2499a96492bde44c41e695292b3e06046b88d36a1a33e0c85e83ef05fe40148688e172be2387c7849558a65b50cc9ca8b0310ea280c993888118ea3f3c4418c6306fe4cb47c193c114de443416792d503ce3b8c85e835b2a625034b7c90631c1a35f4ad583ef20e22b5c61096a50cd2567ab52d6a517225be48a58ea127224f0453790631eea3f3c5f1947b29d62b04927540dad4a2e4483896f915ae452c75090631c1a35f4ad5939111060fbc7ba8c21281a4b3c4f78be32e0a3a6c56094eb2d6e391a996cc631c4241c450196f915ae452c9ca8b03264e2204b528b911d42220c1678f751f9e308463a8875286619d484580ed15824cd48b496f72b564e44996932711025a945c8907114065be456b914b272a2c0c75088831c42422c56091692dee56ac9c8910d06fe401416780ed266a0f349d98e230cea4f7c7ba8fcf184231d443a9433109a57bc8cb8fd710ee29bc831924f29d63ab413f947b17c61cdcacd8261249a097c70c8de3201e436c3444eada64e2204b528b91272a2c0c50196f9110638848458ac122d25bdcad5907115ae50cc8cb8a6f20c6493ca758ead10ee0dfc80293df2bde3f5c426914b1d424e4488682cf25aa079c77183372a62388c33a8f751f9e308463a8875232a220c993888106fe3884845900527be57bc17d82f9059e03b499a86750af2308443a940d04fa27bc69b92352b2946565fb91952b36493470c8de3201e27bc753914f1d3e5514a9f8d10a32b4c9c63a9395160650cc5f19194a65b567c5f1932d150a4632996d24f29d651ec13f8883221a4c9c440837f200a0b3c0769335079a4ecc19b81e71dc621d436f932d288a01448b69376a8f72fdc441962b28f63442710d3df11064c9c44082cf2d4a0dfc710807904a2394c85e93c11fae21dc8608c6323661df4186831127a5430699388812d4a2e448388a032df22b5c8a5939516063a8472993c114de418c7068d7d2b564e44441837f1f060fbc7ba9433184231d443a90c10cd247b2860d0c10cd2567a860cbf711063f3c5818be32c56463ca888d47216651eca758ac1249d394e12880791c424f7c993888311020dfc0f382cf1dc64b54b52910d10ea19d472991b30ef61df4860877d0ef657bc8cb943aa183567c86083e32a3a405c128807901264434214903d0d1a1cfc7bd92b11dd60a348f392e725663dcc945551d90ee0684a8e8eeb1ef61cfc15b959d2b5d430686092392875394e33a825100f2024c8388a032df22b5c8a5939516064c9c44096a517223a8444182cf06fe4b547ba8fcf184231d443a943318c647b45fb8e5321c22fdcb7c8ad722962c0c44096a517223a84441837f03ce0b3c77192d51eea44347e78c2118ea0fbc8cb966d14de54c4560906322d235f492795ab29d64e447569321231e54446a390b31c6a425c74f50e1ab3e2f8c5609169232a5bdc53795ab03424e44b15918f2a22351c859947b29d6493c7e4822313de382450b8d1f21c24a92a1dc30d062221dc9e9d3d32079425e8a78fc92db547b61288079012638849ef932711062204167837f25aa44340f38579184221d436f8831281a27bcaca959f265a47b47bd909704ee09f4146819f287649548685595a64e2204b528b9120e2280cb7c8ad722964e545818ea1158245a4b7b95ab272221d423d8753286620c436f888306fe079c1678ee325aa3dd48868fcf0af231d41f7884d2bde465c3ee966d1fae21dc5379063249e53ac75695311d4e453c74f95452312463ca888d47281e56545f18737259649347228dc71c3237946f190ab0e01391643b887508f616d42e0957aaa63220493b95312425) (ReplayFast.packedGroup 6 0x83c802907b1c2e06d40dd80791c8609c2b7cca032df229bc83196f5272a2c0c5c88ea11c1a537c44183ed264e22041bf8c7510ea50cc631910d2a820b3c7ba966d1f062e94334820d041e418472b918115ae35f483895ab29f246c47e791b129be55045d28b91272a2c0c50196f914de418c706888307da4c9c440837f1f0608341078e571afa56aca7c907115ae5bd4750906123023dd4631943318ea21d46dc92cf150a27bc5f18ac12bfa57ec92795e7229e4adc8b29647231243248cf91911f6a54427e7cbf71f9e54c49908ac1249e53ac95b8e3521664644a8892c32b0a569c5f1964722565afa82ac88329be0fb4993888106fe3e0c15282a1059e59b49a096b3221a0be417d905520f61cdc0da96aaa363537caa08ba517224e545818a032df229bc8318e0d11060fb4993888106fe3e0c106820f1cae35f4ad594f920e22b5cb7a8ea120c2460416786692cda5acc7ba910d18c621dca1991b118ea1c5cad4969310ed56a65fb8fcf2a624c84560924f29d64adc71a90b32322544496195852b4e2f8cb238813252a56a48a78e752db5415644194df07da4c9c440837f1f060a9415082cf0cd259b49a096b3221a46c415882f905f641ec0da81bb1c86415481b8813252a3be4a0a95a8a06f0be417d8270a0f7220c1f6939501363c6483d819f24864152b49c88329be0fb4993888106fe3e0c1069395041e395c43a847b10621c5c4938757054a19a49a091b12d2638fc07690370b6a46d42e0900700f2526c6f4939726dd5a4e44194df07da4c9c440837f1f0608349ca820f1cae20c443a809b23621c5c39182a5059e19a4b3693412d6644341588dcb05f20becb49903b036a06ec94393192492402482a5693910622049a0837f272a3c64b4992432889537e9ca932729be3cf4a5c94c903424d2c44083d1258153269ca888329be3cf40d0934b297241c4993888101e230841bf8c7514065be443a943316062e44a648a7120c63834b7a8ea12d3a2fdc7e7965d26062e943348fc920c227bc8c0918307de567c5f1962b15825994ad594f91d524adca75935f142e285468f95e925f9460e0db92f7012e395a981c88107a203c49819183012e4c7279ed4c910ed4b0644080f111060dfc16792c11e7a3bf2a64d4b929be06dc441932711020dfc43a94c9264e220407881b711063dc41e89301230553263ab94c92d3a3dc4b2e949707c60f749a791e711062204a3a83d101e206dc1bf82cf2582372ca3391e505fe549c69490bca92f19a429588110af24e54a4b8e57012e3f54a2590032d12401c87d949924095a76a198579264e2204078888306fe4e54b4e8f91292e051c0a48165224a385c6949226a973537c993888110ea220c9ca94b903424f0487b934b1f92598c1f181a111020b3c88680f106fe59741e88dcb24123ecc9d98d26a9734c9c4408883059e537c07881b706fe21d4a5c90472bb23bf41f7867504021d5ca648f7107a248249028e23271552e650196f914de418cb7a8e0d10ee4c9c4408f7511060b3c63194df036e308463a887528664e545818b911d4252e450196f914de418cb7a939516062e447508e0d10ee4c9c4408f7511060b3c63194330af241c4a6f80f1036e30841bf8c7510ea1d4c788833d067649dc8ac93271efa537a8accba50cd23f2483089ef23024564ad594f915824d7ca7592b71c6a45fc5f188130e6e567c68a94252682398aa5ccbf71f9e52e47be8d1d29062e9493b8f2b0eae19a47e494c920c21aa44f791810d5e3a6c8ac955f2b5653e4990918f2a22351c8598e35256e2b04833534b81264d2a9c5d38b0d025ab43739126ab37566c369881107de4e84896876f1d79537ea6f95b9255e21d4a19900b1f9227bc8308669174a3f3c2bc907115ae3084441932711020dfc63a8a032df24e5458182cf25aa4f0487b83ef2d3a567c5fb8be322962e44b7e821723024a94560962b1c1245a49278d7d29d62a14ad5915b2c1a563c8b0514ba86621d4805866911064c9c44095b921ee0fbcacf8be30af2537cb4e8bf720c22e947e7907114065be456b914b184231d49ca8b031d424604b158a8520e22b5c9ca8b03286638548c696f72b5653e475492b729d62b0492754dfab7221d4a19900b1f9227bc3348fcf20e2280cb7c8ad722963084441932711020dfc63a93951606318c1678f7525aa4f0487b83ef2b3e2f8ca6f8bf722ee5be45609168a2ef5bdcad591772c56463ca888d47216657ec7c9821729d62b049529412a9bf1d5c334938b29be4fe425492baab73220c993888106fe56e45c88efd264e220444182cf2b722e4410b8a6f201621d47e489ef20c219a46108883264e22041bf904107de567c8674efd9dfa220a867cbe320e2280cb7c8ad722964e5458190631c1a35f4ad59177174a3f3c441932711020dfc63a887528663dd496a8ac1249e53acb068f93219e4a94753914f1c4e56246318eaf1d514a9650b8a151a3e57a495255b9a64e220444182cf2b724e545818a032df229bc8318e0d1afa56ac8058ba529f241c456b914b22ee21d4a1990610cd23f3c2bc8c2111064c9c63a970507de5a74acf8bf717c64c8475492b729d62b0492757059106443443b95b90a561f14a198811272a2c0c50196f914de418c7068d7d2b56402c5d294f920e22b5c8a591771c6e21d47e489ef20c2)) (q (ReplayFast.packedGroup 4 0x4b2e43b943329be21fc40985792596550433487370136220c1f693952c3e537c43f88130af24b2c71b86690e6e1b4c04d888307da4e54b24924b26820d8494a957b21ca0a74941924324a639d494f941524f63c6477c8e4f1fbe06ec885868b27663e5c71f8dcaac3f2204b0f882f0e3a21d476896ed250249e47ea56ed8cd21cdcb768ed12b92482c8045499a9320b3c7334e3f9c7e4f3a787d4df10fe220c78783ef27b93c3e78788812866537c43f86d321f221d29eec7370da64f72787d4df10fe1cdc36986691e1e43dc5378883059e19a4b24887706c259b47ba964f17ee318c5c8939516062b049c9906b1d4245a44418fd7184241c4a6f8be110fe50cc9219295273a3f5478c96651fbe2b5c0da81bb2b5631d47f88ded2722499ab27d4df10fe1cdc36985791026220c418964f0cd25134a4994df10fe204c36990fd272a068487b92f7223e3f5490c8880a92750cca6f887f0da61cdc334944d292621dc9a094df10fe4e54ac38877268219a4a4d54939102524c43a544da89a450443a5587a4863f52a4dd4df10fe204c36990fd0e6e15e49ca924329363c642e088752076561aa6fd4df264e2204b0a8883264e2204a6f909510ee5be4a6f888304961f141f682b1264e22041bf910d059e5accb368f832882415418683110542) (q (ReplayFast.packedGroup 3 0x220c78792032a824f5c84a8880aa835504901d43311063c3c90193d71102537c43f95d910ea15e4acd52039e1e50cca6f887f0da6204c90191a91bd61cdc31e86d30af2204c441949907de4e84854877b0cde4d546c98688a933220c40994990e6e18f49eb888106fe15e4b24866921ee488c6d296d310ee40f42e08529253e37ec71b91b326da4a3c3df8f509e1f50cca6f887f1026220c78790f907da52648f950f99106537c43f90f907de4f7287ccf0f2866537c43f95d9110221d436990f89e1f3c3caa0d541110650cc2bc94df10fe204ca4c92cb0cd2220c9ca945f2c2a4eb4b6a8875110240ec82c875723b9) (ReplayFast.packedGroup 0 0x43d9433294221f443991132d0550cea19887d272a21e2a19c8792866)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000008040000000000000000020008000000010040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000008040000000000000000020008000000010040040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000008040000000000000000020008000000010040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 52, 87, 101, 174, 183, 205, 207, 219, 234, 243] 0x804000800a000008040000000000000000020008000000010040040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
