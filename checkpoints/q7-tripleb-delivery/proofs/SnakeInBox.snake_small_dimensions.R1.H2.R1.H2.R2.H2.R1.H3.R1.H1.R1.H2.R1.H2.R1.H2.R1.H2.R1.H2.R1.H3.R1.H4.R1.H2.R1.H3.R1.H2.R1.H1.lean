import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc758723e)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x610a212422843084)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x160eba572))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12f82e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3946686d)) (.fork (leaf 0xf21d42a835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe2dbe37a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2844e895) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x113e2043e)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1da1b435865) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd5da4346)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x10960b414)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xeedd63aa)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb6d66234)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x121e3c272)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 6 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 28 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61bc3686b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xced96242)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xde13c1780f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x102dfe3fa)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e42c839) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c6a8d3)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1378be)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1de1bc35867) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdcdb224a)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762744d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10e615266)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2744688b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12d8aa)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xbfd782ee)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12964b276)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a433829) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x18620c21803)) (.fork (leaf 0x1a224446889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xffdf83ee)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xee1cc33857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1288a0)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1368bc)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da39471865)) (.fork (leaf 0x1da1b42682d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd9dac248)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x20230440841)) (.fork (leaf 0x1b22644a889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1338b6)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x11e23445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12c828)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xbbd702de)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x125643484)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61ac2582b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd259d338)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x105e04262)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043e841) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xeb5cf252)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb2d5e2ba)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11de34270)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d239464869)) (.fork (leaf 0x1e61dc39863) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdf5b736c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x110e1a432)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x5b036)) (.fork (leaf 0x19a2744680d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfadee25c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc357f2fc)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12d653278)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235464859)) (.fork (leaf 0xd219c32849) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x120810)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x12223c46889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfedf63ea)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e23bc678af)) (.fork (leaf 0xea1942a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe3dc037e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1622bc568ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2b3))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x114e22442)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d2394718c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd7da8248)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x117197) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10a60d418)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19224444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf0dda256)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb8d6a236)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13a844)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf61bc35863) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd0d9a244)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x103e003fe)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe95cb252)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb0d5a2b2)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11be3026e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021c434851) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12681c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20238440861)) (.fork (leaf 0x17627c4d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10fe18268)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x87)) (.fork (leaf 0x19a2744888d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf8dea25a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11e80c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x13c8c8)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d21a433849) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x19222424809)) (.fork (leaf 0x340580a012223846010) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x101dfc260)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xee19c2b837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe6dc6250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da394668c5)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x117e2826c)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdbdb024a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xde19c27847)) (.fork (leaf 0x17627c4e89b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10d613266)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x110a1f)) (.fork (leaf 0x19623c45883) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf4de2258)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xbdd742e6)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13b846)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21b43582d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd45a1246)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xea1941a825)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x107607262)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x12622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xed5d3254)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb4d62234)) (leaf 0x1141a1)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11fe38270)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ea1d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe0dba24c)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3345688d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x111e1c436)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x72064)) (.fork (leaf 0x19e27c4788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfbdf03de)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11f80e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f65727a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 27 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a433865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc7d8830e)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x640a813024043084)) (.fork (leaf 0x11018f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfe5f525e)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe35bf37c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x114621440)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x141852))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x124818)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x109e0c416)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13224444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12b8a6)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xb7d68236)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x122e3e272)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 28 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61b43584b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x122814)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2744a893) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x129822)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11ae2e26e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde19c2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdd5b324a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb215c2a853)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x134838)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x85)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a864))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf7de825a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xc0d7a2f2)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12a64d276)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a433849) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1322240c809)) (.fork (leaf 0x1a228448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x130830)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1458da))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe65c5250)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11762726c)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21bc3384f) (leaf 0x142854))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12589a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xda19426845)) (.fork (leaf 0x1b22844c889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10ce12266)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15623445883) (leaf 0x149862))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf3de0258)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbcd722e2)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x126645274)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b435865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x123816)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xda19416825)) (.fork (leaf 0x16e2644b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x106605262)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x20220438841) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12a8a4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x11a804)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x10218428821) (leaf 0x11ee36270)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x145683504))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe05b924c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1422744d895) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11161b434)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x6704e)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc4581300)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13d84a)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 27 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d21a433865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc9d8c240)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12620c09803)) (.fork (leaf 0x16224447889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xff5f73ec)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x114a27)) (.fork (leaf 0x1ea1d432835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe45c1380)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b7))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x115623444)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239471865)) (.fork (leaf 0xda1942682d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd8daa248)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1722d41c835)) (.fork (leaf 0x1422644a889) (leaf 0x151872))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10ae0e41a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf1ddc256)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb9d6c236)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x124e42274)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61bc3582b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd1d9c244)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1318b2)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea5cd252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb1d5c2b6)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x138840)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x144681286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdedb624c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xde1ac33863)) (.fork (leaf 0x17627c4d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x110619430)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x5602c)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12e82c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc2d7e23c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12c651278)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23746689d)) (.fork (leaf 0xf21a432849) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xcdd94242)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a625c49883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1025fd3f8)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe75c7250)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c678c7)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x118e2a26c)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xde1ac3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdc5b124a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xa213c2684b)) (.fork (leaf 0x1762744d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10de14266)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1962ac45883) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf5de4258)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11d88a)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x128649276)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xda1ac3284d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd55a3246)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xde19c17827)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x108e0a264)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x18622c41803) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee5d5254)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb5d64234)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1398c2)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x146685508))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe25bd24e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ba2744d895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11361f26a)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x79072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xfcdf225c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xc658523e)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13065927a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 10 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc758730c)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2402803004003004)) (.fork (leaf 0x10d18f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12f8ae)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1d432855) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe35bf24e)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2844e88d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11462126a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd65a5348)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x109e0c264)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12b826)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11b806)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12263d272)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61b435863) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xcf597242)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xea1541a815)) (.fork (leaf 0x13a2644a893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1035ff260)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe7dc838e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc6a8d3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11a62d26e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xde1ac2782f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdcdb2362)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b62744d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10e615428)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x5)) (.fork (leaf 0x19a2744688b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf75e725a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc05792f0)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x129e4c276)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d21c434867) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xcb58f240)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12222408809)) (.fork (leaf 0x16228448889) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1005f93f0)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xee1cc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe5dc4250)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x116e2626c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0xe21bc35867) (leaf 0x13f677282))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12581a)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0xba15426845)) (.fork (leaf 0x1722844c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10c611266)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1181f7)) (.fork (leaf 0x13623445883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12c8a8)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbc5712e0)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125e44274)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd2d9e33a)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744a815) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x105e04406)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x20220438861) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12a824)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb355f2bc)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11e635270)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239454869)) (.fork (leaf 0x1e61dc39853) (leaf 0x145683286))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdfdb824c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023f44087d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11161b268)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x6604c)) (.fork (leaf 0x19e27c4888f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc3d802fe)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12de54278)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b23544c859)) (.fork (leaf 0xd219c32829) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x120890)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11620c05803)) (.fork (leaf 0x14224447889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb615429813) (leaf 0xff5f725e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe45c124e)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11562326a)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d2394718a5)) (.fork (leaf 0xe21b42682d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xd85a9248)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x720dc1a833)) (.fork (leaf 0x1722644b889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10ae0e264)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15226444809) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb956b236)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13a8c4)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 22 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61bc3584b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd159b244)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2744c895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x131832)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe9dcc252)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb155b2b4)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11c63126e)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23a472869)) (.fork (leaf 0x1021c428831) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12689c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd219c32863)) (.fork (leaf 0x1b627c4d893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x110619268)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x4e01c)) (.fork (leaf 0x19a2b44888d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf95eb25a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x11e88c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x12be50278)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1d21a433829) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xcd593242)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xda1341680d)) (.fork (leaf 0x12e25449883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1025fd260)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe6dc638a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3946a8c5)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11862926c)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1bc35867) (leaf 0x14167b284))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdbdb035e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xee19c2b847)) (.fork (leaf 0x1b627c4e89b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10d613424)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19626c45883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf55e3258)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11d80a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b8c6)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1b435865) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1328b4)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14622c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xeddd4254)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb5563234)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x139842)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x146685286))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12789e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2744d895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13583a)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfc5f13e0)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11f88e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12fe5827a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a433865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xc8589310)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x11318f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfedf625e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3345686d)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe3dc024e)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2744a88d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x114e2226a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3a4728e3)) (.fork (leaf 0xda1ac2682d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x124898)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1622b41882d)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10a60d264)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15224444809) (leaf 0x148860))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb8569236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12363f272)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61b43582b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x122894)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1aa2744a893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x103e00260)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1298a2)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc728e3)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11b62f26e)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021c436851) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdd5b3364)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762744d81b) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1348b8)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x7)) (.fork (leaf 0x15a2744888d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf85e925a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xc157b2f4)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13c848)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d21e434867) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x121812)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x15222414809)) (.fork (leaf 0x1a22c448889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1308b0)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e638c698b3)) (.fork (leaf 0xfe1dc33857) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe65c5388)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2844f88f) (leaf 0x63e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11762744c)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ca38c52865)) (.fork (leaf 0xe21bc3382f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdb5af24a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xea1942a845)) (.fork (leaf 0x13e2744d893) (leaf 0x152874))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ce12422)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0x15623c45883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf45e1258)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbd5732e4)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x126e46274)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21b43584d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x123896)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x15a29416825)) (.fork (leaf 0x1ae2644b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x106e06262)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x20220430841) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xecdd2254)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb4561234)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11f637270)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e23b4728ad)) (.fork (leaf 0xea1cc32835) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe05b9370)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ba2844e89b) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x111e1c268)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x6a054)) (.fork (leaf 0x15e27c4788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc4d82302)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x13d8ca)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 17 3 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 1 2 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21a433849) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xca58d240)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14620c11803)) (.fork (leaf 0x14224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xffdf825e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023c4748b1)) (.fork (leaf 0xf21dc33857) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd216424809) (leaf 0x128820)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b9))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13683c)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da394718c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd95ab248)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x133836)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1922a444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf25dd256)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xba56d236)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219422825) (leaf 0x125643274)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61ac3182b) (leaf 0x140850))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd1d9c336)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf616c1d81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x105603262)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043f841) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeadce252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb255d2b8)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1388c0)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61ec3b873) (leaf 0x144e82286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdf5b724c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x110e1a268)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5702e)) (.fork (leaf 0x15a2744680d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12e8ac)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc357f23c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x12ce52278)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21a432829) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xce595242)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1a626c49883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x102dfe260)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe75c738c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1a233c668cb)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13783e)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdc5b1360)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b62744d893) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10de14426)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12d82a)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbf57723a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x128e4a276)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023846c8a1)) (.fork (leaf 0xda1ac3282d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd5da4246)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xee19c1b827)) (.fork (leaf 0x16e27c4b893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x10960b264)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14624c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee5d53a8)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xb6565234)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xce19431823) (leaf 0x12163b272)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da394668ad)) (.fork (leaf 0xf21d432835) (leaf 0x144858))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe2dbe24e)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15787e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x113e2026a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2102202402803004)) (.fork (leaf 0x19e2bc4780f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x10c151) (leaf 0xfcdf23e2)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc6d8623e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x130e5a27a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 28 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23dc3ea8eb50fb13d8618583091d913d7e16d82e11d993d766c38d969e2b3c545e34f5b9e2a2f127accf1517853d5e78a8bc09eab3c545df4eff9dfe2b727a9ceff15b53d4677f8ad89e9f3bfc56b4f4d9dfe2b5277ccef9159d3d2e77c8acc9e933be45654f479df22b227a2cef9158d3bf677e8ab09e873bf45574f419dfa2ab279fcefd15553cf677e8aa89e773bec5274f399df6293279bcefb14953cd677d8a489e673c1c5164f019e022872798cf0114353c0e7818a0e9def3c0c5064f0b93fe3c2c77b89f09e5f3c2c4f64f2d91d21402795c8e700ad3ca6131872f11f13c9e45b85310cf53c960468f23874a033a790c8ef0c7a25ec31d4f1f86223b2278ec8f508ba3c6e13c82cc9e3318fc2e686149e2f3b4c29487b90a413c565dd8ed717793c4e35186a50d4e1aa476787a90f562422788c17911dd39760678dbf01a93bce47982bf1b920b1a776ca25144e3bbe299807b11ed3bf65528ed5154d3be65618ac51deb3bd42ee811911e13bd608b88ee9de32acc49b8ab49dff2b4476e8ad29e1f02dc53d4f0d9e1a2a2c53d8f051e1a3c2477d8a8b1e1e28fc5278a611e1a2a345348a749e0b294c4968a549e1f29ec51a8929146d3c367868f0f1df629447848a431e0a28cc7808a231dfe3bc477a8ef91dfa3bbc7768d951b2626ca776ceed13813bbe77789ce9dfb3bf44ec4ef99df2279a77acef513ed3bc67788a069dff3bfc50a4f0f9df63c247838f011e0629945338a5314aa293c51f8a41146a28bc50e8a0f1e1e3bdc77989ef13e227ac4ef8e5d13b93c3e4ff80bd13f13c365348a789e173c2c4ed8ed113b93c2e77989de9df7291476d8a469e133c1c7828a309e0f3c1c7848efb1dee3bcc5008a0313f627bc4f889eb13be396c4ee4f099e062842783cf01143d3c167828f031dfe284a782cf0114413c0e5048ed914153c0650b8ed314313bfe7788efb14093bc677a8ef113e93bd677c8ef513c93be677e8ef913ad3bf677e8eff1b2636444d84eff9dda26fa77eceef13993bee7788ef713e53bc677a8ef113c53bd677c8ef513a93be677c8efb1b22363c4d74efb9dda26f277cceef13953bde7788ef313c13bc677a8ef113a53bd677a8ef71b1e36344d64ef79dda26ea77aceef13913bce77889d11de63bd46c58d8913513bd677689b69de73bbc4e24ef19de23bcc6c68d8b13553bce77689b89de3271c777c8e713853bb647189b49dd700244ba800a9dd300244b9800a9dcf00244b8800a9dcb00244b7800a9dc700244b4800a9dc300244a8800a9dbf001448c80069dbb001448b80069db7001448a80069db3001448980069daf000448880029dab000448780029da7000448680029da3000448580029d9f23a447289049d9b239c47189029d97239447489009d93238c47388fe9d8f237c0054ec591ba002a761c8d500153b06447800a9d7f20fc0054ebd8e82001a75dc73f000d3ae639e80069d6f1cec0034eb58e72001a759c737000d3ac638a80029d5f1c4c0014ead8e22000a755c70f00053aa638680029d4f1c240054ea58e0e002a751c70500153a862f680069d3f17ac0034e9d8bd2001a74dc5e7000d3a662f280069d2f178c0034e958bc2001a749c5df000d3a462e080029d1f16fc0014e8d8b7a000a745c5bb00053a262aa80069d0f154c0034e858aa2001a741c54f000d3a062a680069cff152c0034e7d8a3e000a73dc51d000539e628d80029cef145c0034e758a2a001a739c513000d39c628880069cdf143c0034e6d8a1a001a735c50b000d39a628480069ccf13740014e6589b6000a731c4d90005398626b80029cbf13540014e5d89a6000a72dc4d10005396600384cf0009395e00384cd0009395600384cb0009394e00384c90009394600384c70009393e00384c50009393600184c30001392e00184c10001392600184bf0001391e00184bd0001391600184bb0001390e00184b90001390600484b7001538fe00484b5001538f600484b3001538ee00484b1001538e600484af001538de25680089c6b12ac0044e3389420022718c46b001138be23480089c5b119c0044e2b876a0022714c3b30011389e1d880089c4b0ebc0044e23875a0022710c28f0009387e14680049c3b0a2c0024e1b8512001270cc2870009385e14280049c2b0a0c0024e1385020012708c27f0009383e13e80049c1b092c0004e0b84920002704c2470001381e12180089c0b09040044e03825a0012700c12b000937fe09480049bfb049c0024dfb824a00126fcc123000937de09080049beb047c0024df3823a00126f8c11b000937be07980009bdb03c40004deb81de00026f4c0ed0001379e07580009bcb028c0024de3814200126f0c09f0009377e04e80049bbb026c0024ddb813200126ecc0970009375e04a80049bab024c0024dd3812200126e8c0710001373e03780049b9b01b40024dcb80d600126e4c0690009371e03380049b8b01940024dc380c600126e0c061000936fe02f80049b7b01740024dbb805e00026dcc02d000136de01580009b6b00a40004db3804e00026d8c025000136be0028023000d36b60028021000d36ae002801f000d36a6002801d000d369e002801b000d36960028019000d368e00080170005368600080150005367e00080130005367600080110005366e000800f00053666000800d0005) (ReplayFast.packedGroup 6 0x21844cd8862a1071f4c47b508185f60bd4766507b91e2126483d907f91e240f483ec0851d9941ee478810d207d41e60d58164a0ef23f444c89a311413c7e1868f1ea0eb07e4478507388f241c683188f8a0df23d47af8ecd20db011c7c84e138686384c1a4506b84f20fe2834c61111d9419e47a83a520cb01341665063916a11f447e50618b463b3a82fc1b103663b2270fc8f3058e3bcc47c83db07a6387c6fe8ecca0bb1b7c11488eca0b710dc2218906a0b30e5482bc59111d54156476813711da03f40c3816ca0a7044c0f75051836601ca812d02500a623ba827c8f9087e0f041e9504d8812102c766504b8872111448350498f4e1eb4767504791ee1ca440a87b71162410a822c8f70fb2266c3ed4e039bea380c1ff50438faa23da820c85d11f140fe0ff81f6a07b07bc0fa8df52077080476650399012202c7674ebf9d4e3afc48450378c96242281ac44111f540ce07f8faca06318d4477502f91f2102c07f83d6a05b022405580d4a05709c42049029880624f41fe5027905a20dc484502580aa13fc47a502384e20d8c1a250218b6616d4484501f8a4e162a80ec6570cb624227f3c8ef11ea3f8c2318fd1059a05e47088db79be63b327c9c7cb1f253fae2fa86750d893f164668f8111e136ce6d988fd094e23ea6dac74b1d9536ce47d88eb006623b46d98db50952404e36d90129b6b36cc01988ed11d6371c6da8db10db63f147f588f09b6736cc6d88dc5074223ac01988ed01ae36dc069892511e23f9c7de88fa9f93355c6ac8fc9117223da800c45d20013e5636d8f94a0371bc433786c8a033117421950178db61b1280ac807100a3b3a809c5f10ab21bd4363501189120cba807c93b02fd3f162ac86f10cde3f14364500d8ab208743644fd39fa623ca805cf750ed1402616888f4a00f2c6c598500596ca08145b3500390722042800c27905b13ffe2f886cc9ffb1f7447b4ffb91e63aa475787669f7f231c7df4ff98a463e6a741c8eb1d0e3a0c2c44ff791de3edc49e8f769d373a6c4764ff591e223b47498e9b0d393fce2fa8ff18b92170a7f7cd431dca35127f6cc7f06b232027f5c8ef022a05fc22f88fa9fd33b3c39187dc9fcf1bf437f80d29faf231c4658fb09fbf24940694fbb98a6319a7d4ccc71dc633227f0cd631fc13e8e39488f89b6f23ec6db84a711f93ece47987690f163ecc7d14db791f6371c0198db51b8a36cc6d880371da23b646db8dc9006a249c4778fa91f763f7c37d86f11f6e04544784fdf895223b447586db0ab21b2433788f111de3f7c0f6845f02fd3eee06988ef11da23ac11a86db047a2494478866f11f63f8c11d822f011e23cc36486cb0aca15742fa8ecb0946129c7dd857d1fae117c7c44fbb91e623b44778235047a23ac36d88f10cde1b2c2fa86c90aba3b2c3a188fb1f763ed47d0858908be3a1c7c48fa31d2a1c647d94fe58aca1b227ebc8f31d2a3e347548eab0e3e1c7447b889b11f20c04245838906620e2c1aa8fd69fc723d423182d09dcf3b9c6b64fe19dce35aa7eacfd511ed3f7e364866f1f0223c27eec2650e5a23e27edc8ed0c223a643074e9b9d3e3a6c3064e939d2623b27ecc5570a413f5e7e589069fab0ccc4ab83349fa73b3c7ba87430e321daa7e8c8ef08c63dda7e7c6410c8a24227e5cee51f953f36687840d1a213f2e21a840508a611b27e4cd57091635627e3c78912f61e1a74ac8f30ece267c3b24ee79ace3b9c6b44e939d263a543064fc5895223ea7e1c6770cea3b2a7dcc7c71f713f06479878f10f21da27dfc8cb12113ea67d488fa9f5702344784fa190323e8273ece7d1d953ea601988ed11d6129c47e8fa91dea371c6da8dc51b6636c44938fab124a23c47dd86ff1f793eae7d58fb69f7b12a436d8f958be23e527ddcef511de117c0bf4fab91d61b6c2f88faa9f731f147654fb7830623ba7dac8f10d3e265434b4fb39d0e3a6c7674fb18f1a1e3c4844f8d9f1a23ca7cbc8ed0c1e26243064fa99f5223ac01988ed1b8a36c46d986db0be202341d08f971f553ebe46288c912113eb61eb895707b13eae47580d30dea156425486c69f4b23d43c0899f0efd3ea6477808f11d63bbc01988ed006a23cc6e480371b6a36dc6d88db31da23ea44928235047a031c47886db1f16129c47e866f0d3e117c7c886c90d9615742fa8ecb0e863e842c48e871f121da47d28fa29f5323bc6e38db51b62117c7bb4fa791d61b6c7c54fa59d363dd27c4c87f110e3e2447c4fa391da23cc30687691d3e3dd27d0c821105223dc18083889f3f1ca4458885c9f3b26147ce4eb59d6a23da7cec8f30b923b2c3a1871d0ecd3e6e3e586730abe14827ccc3ff12b610027cbc8f10dfe23ac47686db0be2129c47e866f043a1b2a7cac66f0d953e4e3e48eca9f2323d47c8895905a13e4616a88f49f1f041c2ea88f89f1b1d0c38d87669f1723ac40c85650b153e261dc84329f0f0a641498ec89f0b23d47678f750e661e1a7c1c8f907a60f6c6fe84091d993e06477811508be3c427b4c2a51ed13dfe47888cd0d293df608a83f89ef722dc44d4f7986ae0d4c7664f7782fa23ba7bac7910f163b3a7b9c8f309d61e443b54f718b1e23aa7b7c82b106624227b6c7fd1ed93ad675a87d91edb20047674f6b8b2623aa7b4c29d1d913d9e4a6867a9ecb23c40fc893f03e93d8e3c288f49d6b)) (q (ReplayFast.packedGroup 6 0x3d286bc6f521ad479676a83bf01f203d284ac8ed0c864252846ced321193fc676a8ff0a3c73b4c0458072a3c33b4c828503391f2102c819503f91e2042481f51df9dae09541de824ca03f23ac2ae901ea3bb3b4c7ec4f7d919a233c7be88f09f373b4c7cd4f199e3223b28edc8fd1166210c44d4ee588aa3b9420782e708d947661a4895b0695428e0538ed301120c1c0dd90a2a3af0d344938346a3ab23ac2c6897d1ed5474e4768169126605aa775c7011dd6222c41e88e09fbf3f7c06b4fad9f5a23e27e3cfc711e9474676d80a4a39f18f447751cd8d3a23c28e5c69911e1472634d88f0a38f1a5c4784ee19dc21c2a8e2c63911dd470e31d88eea383185c47651bf865e23da8deced70e2d46ee7728890a373217c47c51b78efe23d28dac58b11d546ce2c488eaa363163447551af8fae23da8d6ced7049946ae04788e90a8d46a63ec88f6a34f3b6428c51a59dc621028d1c76f11e546863b688f2a33f1e2447a519d8f0e23d28cdc78311e946661e988f8a32f3b5407a5195865a23da8c9c33111ed464619988f6a31f0cdc47b518d9dc60eda8c5c33511ed462676e85eea30f3b4c0395185857e23ca8c1ced1006146060bf88eea2ff0af4479517d9dbe0a428bdc3db11f145e61e888f8a2ef0f5c47c517587aa23e28b9c3d911f145c676e812ea2df05ec477516d82de23b28b5c16911d945a60b288eca2cf05ac476516582da23b28b1c43311f5458676a85c2a2bf07cc478515d83ea23c28adc1f111e145667708244a2af07dc4785155859e23d28a9c2c711e5454616288f2a29f0b04479514d90c623e28a5c61311d9452630688eca28f185447651458eca23ca8a1c60f11d9450643288f8a27f1d9c479513d9dd2236a89dc76b11e544e616b88f4a26f0b3447a5135913a23f2899c8a111f944c677588e0a25f226447e512d90b623e2895c8a311f93c1644f88fc9e03226c47e50c79da61482885c40f082a241a7a0cf4111d6442c54c8a69151e2a4454d85a714f629fc53790c714a6159c52a510ba2163c0453d8a6914de3c14863501598fe405464051298d8a26343644feb8db63faa893c16711d9449615482b11d91448e24c811520d5448605780a91d91447e47586d70a623dc288ec8ef028a043c788511b91de04240c38fb6a23308dc02580cea22f2c543238b16a22b0c047bc83389f3f3e7c47c511387863b22888cdcd1d99443e47d89610865430e86189fc9e033c045414fc99f923572886cfc91ab5442e7808a849ddb3bb451450a9a15228e2884c13b02823c7a883c8f30076373c1605105853e23ea881c8f1011a08dc85a51018c6e23ba87fc76911e543f60ed893903bd43ee39487dca1f330bc1718c30a1ef3b4c18590a2a1eb2d943558b66a1e731fc4018c80a1e33c1c1d4859d01a143be3b684f111d543b672e8ecca1d723cc15f8e17058143a632781ab1d9e439e76f8ecca1cb2e847838b9ea1c72dcc5ba8b6516ce2d644a78b50a1c330bc3c98c30a1bf1a5447850dd858623ca86dc8cf04ea100a86cc6f50d85435e2b886c2a1ab1b5436250d391ee3de447b8301071e0cda849cf7521263b3a868c18111dd433e78386ef11de11940288f10a19b044c08888f10dde23ba865c8af11522422864c8f5052a0e8c8374f0b91f2097c24483d29e1f1ffc3fd89089df723e412d840907ad3c2647881fd03ed3dfe47885451efd3c1e11e86f911dd3c361b9880311ed3ce616988f4a0d711948354f3b9da2137a7c7c1051f1e23b277ec7b90f6a3b2a77cc0d3124e036277fc35506a2241a778cc2f05e630c2862d0c51de23bfc77c8f4315823bf479d8f391e1a3c1c7848efb15422a3c5518a5314d23c3c52a8a91144e15d44754f0f945a29047878a53151e02cc51a4f0f949e28f45268a6314ea3c3c5434f399e7229745348a729e7729a479d8a7515123c345514ef1a1722baa862caff15fa43145768ef115dd43167a18abd1e963d4c781d0b915d13d0e7a18f031e022a248628f3b14ed3c0e54f8f01150629ec54e8a9112622a3a780d0c514d229ca863cf3714b1431679b8f3914bd3cde79b90c5218e3c0478190c31e15431e7768a2aa18b42a451d50c393f240944fd50c1975a3b845d750bf97ce3b7c5f450bd97ea42f45fa82a317ed42f647990bd17ea0abc5fb50bd91ea1d245fb506399760ea465c5073a0e6418c47c8d31110234ba839c8f320e6418c47c8d2f110634c2839c8ed1a5e114469850639a5e40d46984fc99f9235648318d569f9323e47e48d5920e6355a7e4cfc911f93cce6bb8ee91af142ee6bf8eeb1b013cee79c8a631e7642a47848a3e9e733ce485d8eed1e6542ee8548a3c9ddb3bb447550b995be42e456f85f915c142e64768ae1028623ea85bcbdb04f62f6285ac1ef11e142ce47c83b91f0542c6477845f215a3de4857c10b030e0602856c8ef031601147bb50ab96ca084c5b350a9946a023c51b50a7951e2a442d885ad1d9d42966148c3d187e30bc6188c2312c63062851c07700e54286270858aa13f23cc3a6881909c61d9a84ec8ef02f237cc0be509b9d9e3b6c766509991e6206447984ed0e961d9a84bc8fd11661984450509589ce185a849c7230edd424635386a51ee9423e76b829b04aa0932846c7bd0a4e1482845c2f90f2623ca844cd0f08263442843c8f72106268c3ed508591f2) (ReplayFast.packedGroup 6 0x1a9c29e91c8a58f149486352c589d643fc73b9068a58744fc73891a29fd323dc75a8f6d0a5e3fa2960c8f70e52230c82152bf91e613b443f913ea57b150486352bb91d6208427688eb0a621b8c8da52ab8db64aaa838c48d20e1440e4788499022a440a95cc0b10466033a95bce751ce246c295ac79f0f3a2422959c1e303d23c42958cf2904c223da957d15f12764572956c491093644ba7dac3f906863bd40478fb4a55717c436752a991ee09741a9918ea54f17fc09f86c2a54b1b0c4c586c8a54714e42d0859ea543138c79d529fa0ba088c364529d91e207fc0849280a53717f42fd8ecaa53304ec76452978bee17d4765529589ca3cea949c8f1040202148af529191f2230c39491b89d6f453475b9040a51f1c748de5093a12623ca946c191032e3de2945c147026e23b42fc9016a5130f2c1dc83c511f222cc78052879dde23aa869c8f711f2097c8cc917b1bfa434a942c8ed03164a0e01d91d2a50323c48ab892b20e9403e477900f1eed444e1e09112a2f323e4081844d04be3c2c4b59178a4ff094c8d6527d84ee46b293dc257235949e60c3818b1ef149de09981390d8549d60879196a4e745a44a09126a4e3061c0c58ecca4df08a4111901aa4db10f447c526b8ad2431a934c2b3056a3b22933c843108a3b2a932c8430e6a46f2794cf290e5623ca931cc8d191e3fb4639926198aa317a92fc5f10daa1b2a92ec5fd0ae61b0a92dc60b0c121b2a92cc407091e100a92bc43d052e458a92ac49902260fe2929cceb1a0949466758cfe9ddb336c6578eeca49f321464c524da3f631d2925cc5b18e9492662d8c6ea48f30d46255245a17a307a7c3cc09183d42fe6048c24a183430485f51f196d62dfa8fccb6b17093d568f78b549ea32cfc5aa4f57967e2d6a79ecf3d166147f65798b0ca17342e4583520795e62c1a904d2051a26482467e5205a0c648246805063a0c648149038cdca0c7418c6765205a4063bb49028cb0a40748049018c9aa40347fc9008c86a3ff47ec8ff8c70a3f747ec8fe8c5ca3f743948fd8c4ca1cb42dc8728c36a16f42f485b8c20a17b42f47ab8f511eaa2f4285ed0bd18153d5e8fb8f5723f22e5a8fbd1f523ee2e028fad1f323ea2db28f9d1ef23e62d5a8f7d1ef23e22d028f7cf3d23de2cca79ecf451e7a2c727a2d0b91e8a2c2285ccf4d21722bd286ac147026e052c86a88ec9b37366c6cc8ed1009a3e1c0184f899f1223ea84dc2fb0f321e8417a909aa1d319240d190e8a48717f437a856d0d853f663e385251da619ac2a08fd89ff33b4c29a8ff89fe73b5442286751fe53ba63728ee9103e221446088daa4831c0c2a4523f911a141a7e4c8d90a093cce46b86b8a0e708fc02d50a9875601627a5cf4b14fe42a48398a969e9b3d2c7a68f3315013fbe7f78fc8a4273fbc909520fa41e484a91ecd0d1a3d48ee6858d1ea473343468e52379a16347291acce319f148ce6718cf6a463329477b522f98fa324a916cc7b192548ae63e8c90a45331ec648522798a631a2912cc2b1881488e6168c40a44330b4621521f9e7e305278acb8b1e2948765c68f14a4372d8c5bb521996c22dda7a1cb6316f13d0659c8b4aa18b43145944f37a18a2c9a7a5cf4b1e6e296a7a5ca5714e13d766b78f5c9ea735bc6b95217a42e2c42781d217161d431690b90c516253d3e7a78af6a42f485c7818f531e963d047a18abea42f3d3c57d52159e9e2be27aecd711eb93b9e6b28ee69f9335547e452139aa63f22886cd51221948466a7910c9fdf34b47f7520f9a563fba861cd292185483669390c29e5f3494797520b9a463cba904cce920c7481c66c4ef7996e3bda798ccb51e613ea66598fa920c633027d4cfa9199d481e9029207195a418c65e52079f52332a902cc972407320c900cc6d23ff31648fecc4923f730cc872cc1d216f42f46034f3f97ae3cfa7a3cbd51e8d3d265e98f48a17f2f3c7a850bd9eaa42f485f8bcd216e2f7285fd0bf17d542f685e8bf89e2b2e7478a4f5b97363d6a7accb991eb143065ca8f569eab47e47aa90c1172643945d150c1a1822ec28fccb7d23ef2da48facb5323e72cf48f8cb2f23df2c6479ecb051e8b42e45784f4d952a42a285cd07321723d347a28ab715263cf285cd0b915c541ce53e8f3394ae29b279ac9eb1e6942ee4f48f349ebb3d7485d8f331af942ee85d8d849ebb3d748398f331af541ce85d8d829fdf3fbc6a090731a6d3fbe7f78d4aa187430c69f90731a69430e7f78d489e5f3cbc69e90731a653cbe7f78d469def3bdc8318cc49def3ea46694f319e62418c6614f319f523342776ceed20c632fa776cfa919993cfe79f8eed216e2f92776d0bf17e53cfe85e8c009e8f3d1c79f90b717c53cfe85f8bf09e8f42f45ff4f499e923d1c85b8be09e8f42fc5f74f49a17a2ff27a8cf511e9242dc5ef4f49a17e2fb27a8d0bd17f53c5678a8f5121ca2eaa7a8d0c117713d6e7ad8f5121ca2ea27a8d0c1176d3d667ac8f5121ca2e9a7a8d0c117693d5e7ab8f5121ca2e927a8d0c117653d3e7a78f511e822aec7a44f4fa1722b9a854d0a91e9e3d1c79f8ab8a15342e45724f359e6a42a47768f311dee3cbc86151ed89de23aa8f5cd3908c234ea8f4c8450b9619a48b04fb39d0e3eca81bc7ff0ff640dc7b6503da07a23c2806cf0720194146769808720a1479e76a8145021e))) (q (q (ReplayFast.packedGroup 6 0x1b2c33793fd91e2455c492915ea7f723bc8c0891d21a13f9e0288fe6a7f31d2c94753f78bf2458a9fac2ef120d4fc678386ef27e223c2716ce291c5a241a9f9cf07046e4e3c952534d91f23b2c933934ca7e3023485a53ef808a4fb611b8f109f4f23ac2768fa6a7d31bbc92e505d91da41749f453eb8dde497a9f4c0f727614f9e04680d0a7cb03fc20583dca7c701e48c84e7d81a637540674e659cca3abc73e53e1983223d461c8c3b1d7343846028f86a587468c9618eb91d9d4f7e2b592bca7bb2c5458b81a303563b329edc3a527b302341a150618b4241829ebc25f11f14f56479825f087a46126fcd1271bf245aa9e9c30304ee49fa710ce211d994f4647c843d1e154f3e6f08ddb03a94f364768103007204f489353cb839a072c8cc53c98ada17dc27c9294a2a33c1c3779156a2ff23cc8bf895f22a1465647b919512ca46fa9e3c8ef0216061c8c053c59dba3b3a969c3f9080637cc96953c3903a209c484534791ee22dc9a3534591ee4d148d753c18aca44a29dfc5590d993d3e79a8b0311de23b4577930d1e9e2c2c58f5205a6c642ec96c92e71e6a4812918d36324613bb685d93631dd9482e8f5920aa0c73cd485d936325b24b9c8318d049f534d8c7d452159e6a4852860d2e7218142f679a92e725b242f46124f49a5ce3d228facf3525b247d45c24f47a5ce3d1a90fd2e7243d3c0e79a8f02a77b3cd47a752179e6a485a8fdd2d925ce3cd48fd8c6ea16f3cd497392d9216d491696c8f3525ce49127aacf3525b23d528f9cf3525b247ca8ffd2d925ce3cd48ff50e5a5b23cd497390e5189542e696c8f35217147de79a92d923ed4eee96c8f3523ea2dfa79ecf3525b23cf27a2cf3525b23d127a6cf3525b23d327a5cf3525b23d2a8f7cf3525b247bc5ad4f419e6e3d02926cf3525ce4b64926520fa3d6483a7f7d1eb1fdd484e8f59212a18747ac861520da3d6483291ad0bb246948ce85d92329e634d8c7984ef7a6c6329c77b53b9a176337a9dbd0bb19c14ed62ae85611d953f76413913c9e533ca47ee88f6a32f044c8cb53b39d923c7c13b8342a763449c6e39164a75f04548ab53ad91ee3b2c9d1871b20854eae0a6814f1d914e768028b72a12b23b484a84e70c864e729d4c6b50d663b3a9d3c3a501aa034c044804d1d914e968d7899723514e8e3dd87bd1d954e8622f81111e214e7e47691c1273b2614834539ba2de25147db509b985e426c618539996ca08445b3539786ba0d94483539585360a84764539391fa19bc466912ea7234ab424c938f8cde23c29c6ca910b4e2a3a98dc8f718ae3fb498d538b91e2126408a915aa7133e3c2e981dea70f19bc80d86f113161b0a9b2d26726ca3b2a9c2cd1b19f6340a9c1c6e322854e0668793511a214dfe96c8f351e8a401c79e911716054df616e82df120d4dee3a89379906220429bbcf5f04de44e2777cf2906563bbc821537591f6111c09b9162a6e7045486853718d8e1b2c2b68fc2a6df306c47a8c3d187e4db687c8c2326d7300c6065369987230ec87c8c031f0d4d9e77392111fc24d7a862c7430e8e3b2a9aec39f06020d0a9b2c8f911621c848204f379e6a3cdc9b28b0125d24d7486253659e064312974d30d15d942ee47d8cd50796335a79acab31f1e2ad28f5d1eb11f54b6696c8f3523da42ea96cc8ed25b23cd447584f121754b6647990bb007a3cd2973d2e711ee4b6497488f2a6c732ac6549361a66e23aa9afcd751eb94d767a792169c6f0fe41fe8e3725a14d6e2b784f725293e467ba90491f214d6688b8aeea6af09e49aac45d07f14d4e0218db323054d4643988711d9d388e7128e2306914d3e138835323ad4d3638e9040a69709e41cf834ca5934b244785349919a126c1a6534791ee3ca42989042a68b25f47fe53439b6601048c1534191e646848d184f1267a449a8eec53f23b94cf6440933ca67f23b443f85d31f2d4cf681a88f8a677095c99c4eb3a1fe3acc89f533984ea46b299bd33710520e5c4795337904a23da738c039230539d673a8e7123653a5e74b9100a66b41347cc52d791e63dd496b8ecea6670fe4200827126633804766532f91de18fc2ec8f20a65b23cc7ba8ecf0e4a468a995cef51e414b9697291a2a6530ba47664f1991da18fc2e68f1912f24702993c63f1d9d4c967e68d18a6472c540ce8b16a643042c2058f98a63f2d943578b66a63b445c5819206a637317c98ccc7319113d2e5348f4aa62f30e498acc0d18454c4e58a8655162d4c463718f26a61f343c4398d10a61b2c540c78b16a61731fc1b48c80a6134b448bd51a5893209e41a18967069d40de81b91a512114c1e1fe895908014c1647685cd0caa451a981c08d019d4c0658a864f162d4bfe59d8b42a5fb2d943588b66a07331fc81c8c80a5f7040c8b952f9a3923a5c86f52f79ffa3a1482152f58e3646f2979c2ad054e3b22978c1b903763b228cdc8f5233626747b152ef98ae317a976cb150c922c5a975c04522dd4ba65e48fdd17954b9e5e48f2917954b4620392d0a5bb1a8c96e52e592f24682971d1611d954b867678f6d0e661fe296fc235019d4b763548908a5b731dc64652d997924ac45e5519f91ea3dd47678733233d4b5e392913aa5ab33cc6838d189e1b3c3476652d3a2163b32968c405120d4b3e3538ecea59b43fc4cb913aa597101422b8400a593) (ReplayFast.packedGroup 6 0x42927bdc8fd0f6e3dea978c10304464bc403b81d6aa3723e4080840b22e54d7e62f8c79245e48c491b920f1dce4d7c7f09211241a34646839421291e32349319519a1e631aa97fcb7321c643d497f551791fa19bc4658f04aa2b106420d8eccaa270f2c47d551189ee53aaa43c8ef09ea521aa87cb150cb22c5aa86cc2f0f4230c2a85d00516dd501e20d9406aa1315ec2bc939ea387112499e88f2a65330bc6188ef12651473e8e791c3204a118489b5147a38225e48a35419a83223daa83cedf1d9d501e20c94069beb23c4119915d1bea42d2a82d35508ba3ad66fb84029bfb37f48bd5419a8323ad2a70c66f29c1532647b87fd2991540e11990b49fe321147f8546b810251aaa80c115282d53fe10181fd120d53f647881ff021a4ff279cc8f52272247c79c54fb8da21bb436554f9985e412461854f791ea11940289136a9eb0c4c89754f391de08c40a38f80a9e323ac2d784e92365485e5c894b1171d48d691a921729de2c2a90bd217164553be58a8b171606252458054ed988e0c4c62254eb8ac24a82a74d26725c53c5e2af8f16a9cf39cc7674e0583ae38140ec4e7b9e0a39ec93354e583620f248cb54e39b8236f48b654e18dde17fc361514d84d646b28dcc8f9237226648a654df91ea01441d19136a9bb06340c48906a9b7149c86354d987423972a6bd06b08ca09e44b583faa9ab23cc1c7825f1de5534e6df8dcb22dd53468d493a5072a23caa67c5590d9d53366448c8b21e631ac92454cb91da18fc2e79146a9931c9c9a254c78726241aa62c8f30e3a4afaa61c1dd1246077aa5dc7b7297553060c9819b1ef152fe5b2820f16cd52f647b918b1246463aa5dc8b11e913d0e25488faa437486c7a18b6516ce2d745a8894f169d52e640a87b710213a068d88e81236952de6ce8da31e3e09cc1cf83429e9323f4780899522554edea4086c4a1db3c7c1d08e1321d940d681a88f89b8f23e48bb9165224e371c8264ef79dee4eda919cef724653d667ac8f489e073c0c5915235a42e2c929dbd3b7246952d69db8cf49e7f3ea46428c9ea4073bb497392d91e6a480a7a3cf4725ce3cfc60b54b39e8e304a9dccf4718213ea67d493b89e63328c79854b1845223b437488eaa6cb4d9447c533b854e0c2499d4de782e6379a9f9c23527e54efe37a93bea75f2334478849d275d4d6e2f9935aa95f0e7c14a8388a74305149d052658f8a4992a56c6650a5249aa92bd25711f549ee1de827724f543be87788f2a9230aa4a4853d3853a0f1c9e953df8f864f7aa55c79921021e849e253f98f924fe2a15cd0f1a224224a1553a5a74a23da9cdd39b11dd4b3696688f2a11f0ef41868277211d458633185c70bea45828fed21523f952a6180839f04f20d2aa53c08101a95296180934aa90b521447854a3916e3c12a50c8cd1e09527e1e383c91d9152763338f00a93713a48d05499916223f2a4bc1d5020623b2a4ac56529271bbc33792aaa9230f1c99c548f99423cc2a46c4ed23da4612a45ceb31d9d52262e59160a6fb4df48a954878c864712a42c2331ec9520e02680d6a06b45d48bd8f8f206a450aa40c56711d551fe39492bea8fb035448e80d6a46348c4919547b980a3032845d4632116241aa3ccf451e7a401c9868b00a8ef3224a3ad3b9193a3ea2a39cdad1b4a1b1c3628f07132640f404088f0a8e31b6ca3252af9b5a3694478903b01024abaa37c86b1a2151b695788f0a8d736b46d288f1046640f2993c643264d51a654880df151d4e166728cef1a1248f49078ee726be3f8490893852419519e45e913ca8cb1b1c4c986c4a11730bc8458c30a8c730c461782ed05ee518647a90e111e5517e61789631861422e84582f111e9493e9278eeca8bb17c437786caa8b723ec223945a9b6b1d346da545ba2c64dd42ff88eea8b323bc0a3941ea8af1bac36986c8a8ab20e440b8810a8a723b48b6891b22c951461c788f6a89f1b0c4c086caa89b16b4475544ba392261c8e554498cbe150c9635447855e0a8c47a874911e5511670e8ecca887075c6ee81dca88323c45a790f526df2d645b7538391da13b49c14fcb9f963bfa96ad21f170e48947ad8fbb1e8e48a46089231184e48cc61e923718a2483c6318ee718ee4d7c6468fe119424844798920d276e4b52852d0a526dd42be85788eea87f378c8ec503b83fe40ea70ac3f91c2a1002a1ec8f90b9e4102a1dc7bf0f863b2a867d0cd219d50e647c848904ba42ca6f3cde71b760542871cb7521c650de5a78b58a86b23ac3719428a8670f1c93e543184a60b22a17c4fb0be63cee2708f3aa85b4c7c97e8ecea857105c483542991d6206427691b0a0a723c424c9052a7532d949d48b66a84f23cc86e8953229d50960d281a9120d441e0449186a1d743ac8838ecca847323468c8ca11a0e3cc4a10d3b719e5507e2318f10a83b1b6443d913ca837254c8c854198a5a3b3aa0bc45f07f1505622f8400a82715cca0254118cde23344524f298a4e1c8476552b1a5623ca44795017a52e405a771cee3121150167238e432809503e37890dea807500c47c540d811a0d227f3c8ef1fce23d4477804908c640246e78fd0a8171b6c07b88eca8131b5c29891b4a80f4d4476c8ecca80b1b5494b86c4a7df4fbc4775403a37226148a054019db20d8c76653ff91e623e412f8e1ea7f3210c9fc5151a2a2)) (q (ReplayFast.packedGroup 6 0x8b48ad532f91de1bbc99752f78e5222c497b56099a1e4d4468854799e0e1bbc9f888f1129602348ad54cd98c231cca6694791911491692290e5248e581e87c8c02ac0b3e1c9235603a6be23e2a4ec8fd116e5272acdcb652b362d9ab00c66f28b9485e90b91ff18d643cc92755ff81023b32afec08301ba0d748e85503aa0623c2afdcc2f256a30c2afcc4e70b464752ac7d58f11f157de1c793feabeb55a4aac50838e52420aaf7c66d2bdd57ce476864309ce41a281ccb01207223ba737ce6f1ee157c6709903ca62f306c47a88f3180a43e498b55ef8a86536a81cd0b9207157b68619212a58314c496055eba50e077a82cd2b51f62454c86e905911e557a69858ecd2bcf31fc1b18c80a073401c9ac9572a6d3306c47a8c0f18464da2a00cc7f19024c2ca009038a3bb149c8ee55e58e52410aaf1c3691d9957863909042abbf19243278eceabbb03dca724f2f8e424d12904c49f092644aa9b1cb652b322d9a85dc3a12605480676d8ece9e6b04348b8535f82064d7a74bce9f1d2d573641093aca0b300f482c4db39b66573296cd245248d4b9e73591b29ddb1e6476754799fda315296ac6a70d4a4b743cb8ecea42348447f0535fa0e222c48cc557fa962088c3624f2ba04a3caaacad5952afd568ead1935ea9db53b4ad192d4aae75654ab994789f5353b4aca95731f51480ea7695732b2a480a90bd4ed2ae6565490b8eed25ce4b6479a920119314e16ad19384a6ff5654ab9937ea40b5654ab994ed242e48128f5d4ed2b2a55cc90b91eb1e6a42ec9b192e725b248247975063a9da5654ab9921720c5491ea769246a17b5654ab99217217947d6ab9959523e9489ea7692269f7753b47dd51fba9da55ccaca921723f542deab99595216d4916ab9959524893d56ab995951ea947ceab9959523e547fea7695952ae6485c8ff50b9aae642e28fbd5732b2a47da9ddd5732b2a4eea79ed5732b2a3cf27a2d5731e893d2eab98f4aa00f565480351efab2a55cc8f74f41ab2a3d0279bd5951e6e2ce45a6524da9da5654ab9921724993b9ead18ee69fc3568c7f055dba9da313aaecd595166d575eaca8b34abab53b462855d3a0e211dc78055d1904213c48da52c190424b02ae7d3b52891573601f9182ab9715648308594a6fb531c9be52cf8d4a4b3aae4cec92242366e01c8d9aab8f020406855c5807202bc6cd55c3a90202c436455c1807254b29b3c22d01b6529a872d59529da55cc85b92472b4a4392909d5a324264d9aadfd005169d56f647680fd28a637fc0ee5351aa2a3b6c9a855bb96e22cec7a855b99b7a0b62adbc4992a0156d61068906ab67123c24b94dca3f347e47ac55b191fa22cca4e55af9e0a269ca7a4dbf9b7e372c7fb55ad9bc63734a2255ab91e2045494055658e525592ad4c8fd0f6e528aad3c49109324e3c47e55a59832517c60d55a39abe126c6b055a196be438aacfcf75209223d422e82ab04f20e7c89c54c19e0e086c364528da51a530477f559d9ee225dc7b5559b8d56082c47855998422083c766559791ee1c8cab655959656564c596539d91e22d445ae939cab2719c40db88f0ab23129c47e558fa2f624e48bb558d9b963b32ab0c8f3104255829b8c6f526e1562ea108d06ab131d3c3a88ecaa533050494c5587a3e24302ac2d1ed007a23b2a17c5630ea250baac1d03b1d9a01e40ef5581869624ac1a6557faae6445c47693dd28d251e2abecb6504122d9aabdc961071155e625388faaac71594ab151bd9d9650ec8de545186261f043d894510711479e07d91e6aaef4e8c47b5575a07641d27a6d5731e9a23aaab9ca5329022952ab8cb4516b2542aa81c08d2a0555be9dc8c26aadb23dc410853121054bee47c843f25f555ae764808b068555a633186651d954e3608081d89e9b3d347a5938d14f5559e47984e30e9a20648d0556591ee20547fe55638db61b1a9adc74d26b5558627191a09e5323dc9a28f29208949063a98757236946ae73f86851d8646ac468924111a5557e6e18dbd21b9557647c825b1df624e48bd54c7871a531aaa5c0832a954f161b1880927893e6e047808d1f3623c27c1c8f91d9a09747c153d989324f62950c56325414f6e13c849927b5556e1ab808323b1556636b9128aaaf199c8945555a0be414a840cc2f210230c2aa9c08d2a8955467ac8b6f1705553e61794ab186155366e58dc101a1552e1b491d8aa930c0c7645547860a54faaa2c34312ca0d12a99d533225d550e01c8ec8aa834c6ca3a553f9ef24d3c1a480831d9954f68df8ddf231d54de47b85312a6d54ee1ac87de9f53485c7d48f3525ce4b649008c9e9eb3485c7ac5203a42e480a860d21721813d6e90b8f5aa43b485c90e4f15a42e3c5285bd217216d491690b9244a1cb485c872553987420c0404691d91cba3de2a9bc8f7116e410aa9ac381070a0d0a865d0cb1e0154ce4c8912aa8ab156ca2a553191ee3b347bc8259231554be2ad881910214f169e28ecc9be30c0c13491ac9be737cc6f89164aa5b02bc0259182aa57176c8f44eb78bf6435a8dcd1b91d6e3a8476752d5a42e2d2490d8b5d1e2a4bfc96a552991f60ee4a93c43f22c5505e77a85db282e23ba6ecc34d1bb20d0aa92c491093644caa91c8f3238610fc759952189da23b2a8fc8eb104213b48da513591fa22dc3d89134aa3b431496650a59852) (q (ReplayFast.packedGroup 6 0x5c1e21f810309120f72b82d2671e9150b6a168ed926c55c0e04491d8ae032084a9b56ff86b247627a9cf531eb9466e7ba919aadfb0ca48cc56fbac964a6ab0fd61f15215a268fc968923e95be627d94eaa00715c480156f799123cc2b7ad4cd1e615bce98f90a6a58752cc6134e9d99163cc2b45d68b29f1466e27a8f62a33f23d47ba919f09ea466a971d29b25c541068e18447087e45048208e9d25853d1e5a788f116762c045778a691e9a481c4758f4711dd5bc65489021151d5bbe8e18447213d5bb629688010fbd577609d95dc9e8f59847a88f46a09341248a256eb983623d460796cd1846300c87c9656aabf557c79556e98cba4b3c33d56e7862e0c841a456e58cce1b5c9e05681980a23ccb2b95db185e30c4b408f86adc7149c8215441a88258aab70c8eb1042138ca044f47ab0e4c7c9cc8f472dbf2a4454790a701ca3b7c9b14e2b9c56241a9dfc6d7277d5b767a59206a4fb309cb1fcc3d2bb159e6b3c963f16de401c76f927cadb716d454756c9ad925892b6cc4a711f549466788d031a3648347f78f531eba58ec9058d151a2e3f346729250adaf300cb6656d5aa1a5822b12d6c12c495b4e59d8b431eae59e2b68cc79191944668909118ad9f2c540d38b16ad9b42fcb2b95db21c2306c7c3510d9a2a4432b65cb3b23e6561cadf93baad93303cb3d56c7a0e24d12b62cdad2d87020481e55ef8aba57baadacb6516ce42acada4f4795de23b4ac393bb25fa43a68748b14a80f343ca038d10abbf2c54aef8b16acb3317cb2c5621a96a4e146838fcd1a3248f4b1052f18ba24622a76cc5529d936666d08d9925e1487690e8f469e2b3c547a3521fa43a487a913cf15243d3d4e7738f52abab575491356c1abaa3192aecd5d518c53c0e78195d8a46b48d4aec4f5b97123d6aaebcb212bad53b679b94eca39f3c848e75035ad2640d28cbc1b1232d5796af288f6abf357e447552f7a5ee23daae8d5d111d556bead788fcaa2317f4a8856bf888e23cc8e1843f1f463a52a91c43d2a455af61ab849906020e7c0428279069d52eea5d88fca87336b46d49438a5834b0447b559dab3a23aa950c74d25415306a4094c09be3093c6f8533b877a4cea9e4c74727914e869d088eea4f70c0c93d5699ad3256eaa66d4cd263555c6ab895baa18350849c25691827a5a428f8d1f121815aee11694d8ad73011c07280d2a81f23c42a2940ead6f021c9439186ad6b099c8d656b3810e033aae0c2a12b81414603b9050ad6302a4b14c07d2c51519e4119466a7774eec8605659991a31ccb2c55c1826a5702b57c41f083a3b32b56c07923a15aae783944eac4748c46469622ab8f037cae356a996de47e2b4cd6992ae13d6677a9478a3eb47d47ac5409a81223aab53ce611d955a968038f56ad473d44b189006a3e33d5480291f0a6334c647984f4f9e9e575ab50c39f2349576e61d95daad3f15643789664ad3b3c1c365569b8dde513ab4cd68916dd578e81195e2a88b51141a6569786025a561c78388ac2709e4b094fe195220394547510d9fde482c773910d1ea63f847ae569391f245ec49a9174ad2302b46cd568f84321b0aa56c53f29595a36391878b2341587e54780e72c3d44067398e6b22015a2e76e9328ad1343d45a85595ab2a4302b43d0a7248950361d0940cad0b08dc067550baa1623c2b41d4b51a0d3cb68128f2cad031e6417a90c12c625656b2191f0acc329a45779661200e3b7caca567f980a23cc47a8c1b21f25812b3ed2ed21353bb66178c312a1a3bb2737ce6f23694f8657788ed11de2c0c9869654a8bf576ca2f93e0acf7308cb2b5679ab7640145b75677a4e253741cc8dd8ac9f0e84b27567598fe32041af8367120d59ce1808eff23b159c61808eff069959be0cf8906acdb0f9c1f2840b1c413c26478822b1e1159ae5c38f5aa50723b4b2892832bd159a64248d10a22b01e488a56679a1e545468856658cba1b5c36453c586d24f12a22cdd91b9e5112b31cb1f2bad49f6980942ca72b4e5493e566194d223ac57788ed200e55cc97690a6aad73c7cab5565f99ca31ac63b922f246223e462f926318e6523c67295a32842343c688930f270a106cb2ed40128ed596e04183690689465e07b9196acb3523c644942128ea4e12874d0e9162d595e61c95da9e4b08dc792564d96de5932b2ad207200d594e62f8c72aca331fc64095e906ce0d7ca12564f81120d0ab26cc2317063d64606564b8cda4772b24c94b22b5441e8909106ac8f076449981daac8b401c5a25643a00e3d42b20cf7920f958feadd8b6f200e4e649ee563d98fe320498593c4ac7744347f053c590164f12b1cd3b11d9958de61782e918614da69b495daabcb22c4af256358dae555ab19d3631dbe50b2b18cb15162e4f7476d95deab772d14add53cd91da088c9e6562f9dbe429ab16c039224d56ee5a7944116b256ea83ec34d069209b483e562b97063d62b14c075230d38861a68dd91c41478e04591e31c2601d4766562791e600ec17090dc9beb02346fa562598ee48bc93192312c47523c91b94211a0e3464b10d20d2425587e0748906ac3b023488c561b80fe461ab0cc8ed031637248e95617890a241ab0ac27323594df6479829526f9584e6ec8f5ea62f4c5caed51f7a3ee4302b08cf552b0d583e0548089019d583627490feac1723c404688f129fe) (ReplayFast.packedGroup 6 0x50f424c8279022a0fec70d841b26a23694b9a575d8de2129c47e866f2eae544c1dc88f911623c043de87bb252e533c475543d91d623cca1e84ed23a95d5e8919756a09323cc7ed9048a3cf06c48f357599d92417c8f35757873e118cbab93f723864ac413c805129ee0b6415c88f311d65d5641084ed1d295c1647e88b12e095d5ebab88f12eaa5d629cdc6db27355d66253974511f209e4231932100a20e9416c8e17094e23f433788eb0db612a4888d44f0d8a3c1ca409110ae8b23f433788eb0db65d12babc4a711fa23c433786f1299e23aabaac4a711fa23c43378463073e5d54bab80511c2e5d62badc8f300a20e7c23182791e3a5c6c86292e4aeb301441cf8463264209e416c88eb0db612a49db944f1e0e444673e911101a55d5e25388fd11e219bc37888eb299f1b6ca675755894e23f43dd87bd134619bc47c8279282e12a447593b5202d5476a6f88f310fe1394b8d951ca82f3fc44229525282d5d4e47c887f0b9221147cf5751a0be4a02ba7c8cd1f8a5d3611b88f0a94323f433794a0ae975624a2a5749822a5052ac6c23700a2118c1d191212d66034c73e958d03095d1eb8e8ec9009e3e02ba2c8fd11623c047a1884510864e6e9da86c4ab8f0e8c11b805111fa22c447586db08c644ac78293751e86211442193b51f861b1c270939f23aa188cae3939b033a5d060ca8ecc9c37386cba057439e0e08c4b9c513d903e44f2ba0ce0f07f555863a39560ae7f44841c454a391fa199ca51573d8322241ab11cc0d214a30a4aec922118ee575491796229d7704dca94543d91e613b441088f9116221fca01943d228a3aec830513d915a44f2b9dc41b2cc15a76b4e80ceae731b6c2ac86c6ae6f3f3468a57359d9a3d7c02482d8ae6708dc7c05527826e549ab98c3cd08055c760a4971c9c03470c8b14df79bee38049fd52e5a5ca23cab97cef50c5a3c42b96c10903f55cae2e49142ae5340ec0fd5727a5d2598ab91d72311e55c960858184a38f471c8e5899311e15c8e89b82d90e8a1e4c8d1546fa8de343ab90c8f31b6a4afa70cce19207543066308ce5299a31cca3a8c8f291e48cc86055698daa55a4362536fa6de58aa98ed1fd2cc64c74aeb571f98aa595cb2c4e179c1e385c16c53078216102c98356b38292051476491212d655c760a28ec8ae3701441d194df0f260b62b8ccf0725f15c5e33386d52d931b144c186caa76f08849db57118dae459e2b286c49b8f2dbc7ad55998d5e541cacc56af95222a3c07296aea72b4e5476456799e963d3453d969f14d55c269428c02ad5f51a4b57961ea4fb4ee493e502f9ca21744b745177846a583ab70c8eb0ac25b8295acf4d25695c562a291c8aabf118447d535fa6be117c47d556d934255b2839cc3d2ba94406a8696569c53561c87a96ca9d73303c8528c232baa3ae4b124f55ad963d547144eb9acae3ae4aed5057a1c23012714d0f52b0d4ad68fe9662a337466c47a5615854e5852b86c8f518324384b02535fa6be129c47d5059a5fa55c69cc90e8a5ab1e5496a5661a6523b6ca7c535f91de23f49af87bd0f764a6c478866f0dde23ec254944f11d55bee479882109c63a52b2ccce52bb231dc91692312cb1506640495969c6b38d4a0c56d991ea306c87c967aa6bf4d7c47888fb2db225b4476842111fa233433796031e0938d63919344ac0722c4b01535f95de4ef45808b0b11de23c44768c6b11f65b6447e8d4d085610a421684211a421bbc33788eb14d23d3490395d726be2bbc9de8b01161629a47a692072bae23c45a7923516922d7497f8f37243623ac47d96d911fa19bc47786ef1a421084216842b1c6a35342308c6b11da22c4a8b8cfb08ba114c47a8c190952128c5bd944f1e923c14b3585fd0bf6210c463849b243a499cb8793b52df63b4c8468527167644a494f945714f63d1c04786910d0a1b841d0966116ce55c4b1594b3181e309c61190a52442575482c83a111d64234047852711ea0df41c28387102e4764709970d11e6454c8c28ef32b0a4ad4714803920ae0bf488082ff278a41cc822955f2ce6039c06b5059992a5c4c4798c052d023e1cb608c77245a498ca478ef720b2212442a8d112e294166b7f8395103616148c28fbf20b200e461893b3248e03dca66916528ea1944a5a9385109a21448dd535f91f2339c9af81032a2e45dc8cc8cfb0952513c7a48f050bf6231c24d845d205e3f341f388f518325c2462a967907020e149e08dd92962371ab3ccc952cf24ed475583a1268a596c826916711de23c437788eb11da23e4081919922ee0f9cb848c5515de4ef45808b0b14d23d3490395d7169e48d45a48b5d25fe2decb35855914f65984ab8962b29663cdc90d921d184e48847dd8fcd19f6339c3378c6b21c25c4461e8f472d91459e4798ef300760de486e944522cd59e64788b4f15de4ef491a8b4916ba4bfc79b921b16f659ac90e88ed22525564a2b94b10dc22cec9d88b432bd22d64b3c962b2966309c9108fbb245248c491b920f1ea648449068d191a0e5084a478c8d18ee5764afd8c3cae2b3394b1256ffa0861f7c18096feae27149c45887291042410c180970cae2323e49af944f104214c4081855d0ac217ecac79199275a0f9cb84570fa76a5562b86c72911624234293808f2bca5bfc3ef570b84e245f2b84c301064a475a7a3ca7b1e8d))))) (q (q (q (ReplayFast.packedGroup 6 0x485491a930d0cde1ef43dd969b16062c2cb318b4927c22d145af90e32cd623ecb3b962b2966309c79b921b243a488422f8ebb19ca04dc69087b7192a1ec463583131346430453d950d2d3e5ccc59d8b4f1ea2561c98f92fd27324d8c776966704e230f4aea96252cae308c6068c0326ea5704a8983c9078e5d8476450c19e9a485491a930d0cde1ef43dd969b16062c2cb318b4927c22d145af90e31e6e486c5bd966b243a2bbc47d845f026e4f1c75d88f90f6e325418987b121825434b998b4f1eaa2a4454794690b623b34b198edf2b0e429c7a88b3b0dae4b3c2e88f26aec35494b275677a61a3d3490a8b031616598c9f081372b7608dc7c050c19e9a4f84986921516062c2cb3181372c5656ec11b8f80ad333d3490a8b0b2cc62d148f7969923e9543647d845f026e4f1caf48ebb19ca23e46908c6b2966303c61392211d72308c8528d0f1a225824aea84170832543491496572d8231dc86092471f0e300c9ba83e307be0f84b3b9180aebf23d41cf827929ed56de13b83c72b6d3e7e22391c31f3e23cab09c27727b15a6e94d969aaad711fc97d505b9a32484e9069212a2ff129c83b50dd91fa1edc780573591da17c478c540389da21fc30c50c78cca431aba1c8ef21a23854938549b8f22526ab44d1f32d114eee5a893baad0b021cb42552d9d9249a4a96529d91d6208480f543d91f20ee482692faae8312a447d532388be3e22bacd1132eb15c36601970ca1fb564c87e50458a6e431a8c3c8f7230e23ac943881720894f7658a8b1727ba23b488b88ef26465d0288ec08f0b36033a8abc8f11d92417c0899156a92f52c436d9496a4eb23b4a588103224d4f56479838f27a947b6337912e9e13564c3339646aa0301449f983a501a5571e0c58049201d3df621f88faab1b41349688045045e038406951f98f6e0e84abd55bf967623c45a8900523f5588667d9620a3eb3d3490a8b0b2cc6481c80396d3167647cc8fa95bf23f140fe6d28da71b5243226f5c4eb273d52be15594aea82f4b743d28f129e4b53f47665717a52e5c5abaec8eb104213b48d9575b873e01240278f1f1c41495e080840b22e94c1e1d28f1cae8b23f4458969ca95f52bc2319745260e262c2fc85f50772495c47988eb2a3e208429392970e365d6a983d30700a25d14a57975d11d61b6c1dc9615095251944788f2523ce448289fcdb52a5d4446293951ea60f52bc1dc9123260d4b7e37a92aaa60f5d1425388fd11e23d0c9c35745a95e0ee4a40974500a23c94ba284a711fa23c433783a300a25204a57975d08c6549c7a188eb0db64c1c9fb910f25be5854044971ca60f157436d84a711fa19bc02894af08c6470c21e88f309da2084ada907709364c1c8158f1d04f23e3416c9297222156d6479882109da56d438d913eab6b157436d9297276a3a348a1513f9d6244fa9d7d3af2b695d162ac88eaa75f0b949fa569da4ce3c026fecdfd23314b7e96f969ca2cf1b6c8b353518aca4a2ab97cf072e5d52be47c94af094e23ac9a893af0746014447e88b108c609e416c82db2e8a0b6c13c83a300a21b6c458846306261ef43dd93db252e23c433784a90d964e6cb0091111e0e505c217909cae8b5d14a8983c71e9237aaba2c8fd1162448c478866f1e925d147828843108a3d0c94b93b5254a1a34a6d53af8746014447e88b108c61ec4a5088f1022a08dc9d7951307920f1c78092092b264abc81f958d1ebe09bc16c53af91fa22c43d894a111e208dc08a83a300a21b6cbae93af108621147a193b51efa09bc13a96b31f0217c489488952b8d3df647e88b10f6252844788115074601442318f7d2a020b642fb82db2b8d4ebea5088f1046e129408a80510db623f42318f0122564824ac993af1efa38549578f09216a40fc10182751de2021cac68f5f23da5c7493a911d030a3e3c2f8864723814d461cf84a711fa23e445893512a2650f48958f4911e2127c78086772b2623aca57846304f20f241e3811507f64a4c94e9743252e1c84a01841908365cd294ed29311e24a7485a8f5f01160b640278ec8a3db47b427690dd22fe0e3482d543da6a223ac2ac84a711fa52bc18987b10f7a1eec94b94cf11e250f4ba1929d073e118c13c83c9078e1264ab59613009e0b62a67c6f10cde533a9a8c8eb0ab21b6c25388fd224623c47a1901a9c37213c4299142a87b564c0d79016abf3022485a50759f863c02b0ac30d2c29547641895891021519e43e9466aea709bc16d82d8a95f23e4479872910fe23ac41084ed1d2a01441d28f1caa03528447888fd2a023df49048f050cee499a6f7d03b05d653fa778c13724e206129facb6516ce42ac9b1820d05d64fd2b1bc5c91b6944f636e913cae574a5cb9552c5a58a23cab75d6572dd658dc77893632b0d55963d788bb0ffe5592705c23722395d5e32a91889c2f22dc7f4547f91e62084a3f88f2aebb0aac231975d074a014470b97571c16544c25388fd077223e44588def1bd63d2418994bb074a382c13c83c905b2448415b94ae9bdf23f447c88b12a2637bc47e87bd11e623e4ba993a304f254726f7cf491e02564c8814deb874a014423188f1011a08dc79280d12d6644846f58def20ea06146e5903a9ef723f43338f7aaebb5d741dc9756aebb0e7cbae88f12eae544c25388fd2562118c47c88b1280623ac36d85592bf2) (ReplayFast.packedGroup 6 0x199c4599132a6634ec499857978c3e1862a46c8ed0db652348a15661acc25812bcac253237d5e4e15588f4af2316ac76754df91ea0aaca6f578f80923ddabc6c8ef046a42b2a6fc46329bd5e2e47685c727055e261d180511cf95e1e47781371d9254b4025815f1fed5e1647c83b925a23eb2bc1cec9078e5dfabc0c07903a95dfe127914caefb25dc89d53e391ee12041ba93e2aef7172477a9403031e4feaa13c447284d5cfe1d1973eaef343446e08f10aeef1b1c4c786c2aeeb5cbc8b7c94122dd5dcea40856507115dc603c835723215da6bb488fca2ab23d4232805122aa53da84ac8ed0db617c484a576f91da17c4a655575aaea23c2bb6c667282655a2bb5c8fd0f825da6a5089a72725437645890dcaecf3534b1051df84ea477a78ec8f5073e3c72bb2cc79245e48c491b920f1ea648449068d191a0e5084a4797639fda3232bb0c8f70606094c8c5538f9e0e08d411b938f289d5c7e2ac9558acab2c0447788ed15da445cb2a4eb59d6a0fe2b79cf552de6561aa31cf8121a23704999562391ea117413a9136a41710942108f38a4bf199c92f5737ad3258aa929d63b24a65cdc9055709a50e3e9a855cc8b28e951b6478808d28d95cb60ff972c9c4b4a1c8df56d59d024c9a75ccdc51b7a0342addd01711d541bea7e906e9b6f373c6db51e391ea53f47668f5f04de3ce286bce2321ad53fe17294feace323bc09b845f269e42b4a76c8ef24e23b3408593faa00f045411b81faa6c3042477851f9845e241a9bac463052e4dd2711c5ff22c538860c3818b24e209c47104e1faa7a387a953c137254e23ba852d33d22c5440636886eb0d91397e94d90d6ab8f23bc09b84632b8d438e22f9374a09f23e4081904e9e271d14a5c4e0b91de118c0288e0aa2ab25748aa5417a82e1e8c78950c19bc637541a4541b91ee506c8c952ff96864e745af92feacef36ac6d280831ef20d227b8c8eb0a62205c7b8575ba962564c10a86c4a283409427e8f1c9c3b12641a7531d9e3e4f629a4cec92242013473e56d3a09a3cd6766903b1e6937661cf82791bb140a604191d91bc60342bafd75f11d538867109028aebf23ecbaf8c19295e23b409b87b104f20e7c60d845f12c212a418987bb0f7a268c337969b2da6544c211917f2a4a4d246ec931d11da04dc22f8051278d4c7698e8e1d00a20b62b69c8fb08be3aec47c81370f6209e41cf83130f7a268c9ba96d3221e23cc8e1872909c64e8c9338ed52a4a3e7c8a08dd920525414745841924e25d6ca278f071fa14c7676680492c320b62bafc8fb08be33ec2548b7b0f6e129c6a689611a4232543d88c6b06261eec3de866f11d629a47a69215246a5d7cb4d8b03263a29a447d84a911d625842538d4d19f65d7c22f84a509463aec986813711f259dc86090e31cbe3b547488e8b1f3e458c1e39101214a061c711804b1d91429609b9101078e19bc3de87bb2d36117c8e98db11d92388c08593fa9cbf33ec47d845f11d629a42548961094e3534baf8ebb261a04dc25184a52cee438c33787bd0f765a6c47c90c127464ed47688e5f2da6108c1e483c71d924294711818b1b7a474a98ec8ed15da4a5c36d94cf202e4c74860944f276e23e46738f0723f20e847e683b926c24c8480384a9289e23b436d8b7b094e35348e1843d2b6a23cc601917f21c213b43478fdb1d2a2d3ca0087cd29d9401e8b1900711f20ee41d0845f0812563c7cc825102e659c2803d00702920e8424c95b7011a417cb8e94d923c5401e5a78f4d242a48d45a48b5d25fe3cdc90d966b243a29ec9039659200e56ecb1594b3184e488475c96d51ea959c6b07971cadab51a47f08eccacb32c549ee81711cf944060c58dbd23a5429609b845f215e3c1c36494b120a9388e33789a32a2654943de87bb2d360f1c1e4813708be1ec418983a1224247e4044964f23b2388c70983f51d9a4fec1b294dcada723ec09b9375221e23cc41096bea1c73d3490a92350cde1ef43dd87b711f612a4b4d8b031616598c5a488f921824f845a28b5f21c63cdc90d8b7b2cd6487457784a71a9a25846908c950f620c4c4d1944f1e0e1bc48578a7b074242b4af496d30f6257a43db83a119ca23e42548b7b094e353464a8c6b0626268c422917f2a4a1a3c34086892a7e2d3cadd8b6729123154b158b3b29663d4461392212b0e3eec6078eb918464294b0491012cb15b4e9da86c50dae5b4cb1594b3184e4884b6a96cb15222a3ca3485850b0602e476696bf1c26458ca899524adab339447c8c6b1d725b546138c3d2baa33946358c0f1d72308cb3396572cb2556c62a50c189521eec3de866f252e4e6ca278ff3108a1a248bf567791f6117c75d88f9026e19bc3de87bb11d65a6cbaf8a692cee3c1cb978f770316430494b950cacef23ec22f81370cde1ef43dd88eb2d364f1c5348f4d16063aecbaf8b7b1a421edc3d88313289e4a5c9f096772c5643040c591811fee403c5a78b7b1e9a485491a930d1616598c5a48b4516be438cb3594b3184e3cdc90d921d24422bbc67288f9192a31ac1d0822f2ce208bc1d08c27244204dc5bd8c9518d65a7c06480c316764764abd8f511c4a0c84a158c551d72561c98f90ab2802412cb849622ace329ec7f08f55181e3ae461190a51a1e4c3c844942b2baa0fb41f794012ce2518cb8f550d9fe24e6a860cb7b1e9a)) (q (ReplayFast.packedGroup 6 0x542ea85962aa937526c3c884e9232949ce0e281c124e561ae58596629beb37d44785869811e150c1d29544a5c739147248e4d0cea4b8a96ec6f325b956be24d831308e656ba999d77926664342c33c5f10bfe54a44765865895223eac31c4a90d8561863a29002b0bf0504a94585d9e0e1bbc8ad585babba3b22bd4d7a911e55576aae903ab0b32d745b9585790d221b4484585581ba0db48e858539fc258cab3dc8f518324384b3d4dd79bae37941a4585187e20fcc788584fa52e533a900d50f24015ec618097b0a5032cec80291f6ac7314c42ca4dfb9bf658e26f9c6e11fb937ee6fd8df32501612683098489ebf3d7c16c584dab4e5492c25c109030e3eda8b2c7b923b937fe88b88ec9bf737ec6ff9164b0931b5cc1d546ba8d623c2a7bc8f504ea53da8a1d14311d94be647886f10a8a4be2c23c8ef00a223bc08884651e21611647684ed22915ad612796b4aedf5dbc4765843831e19544765459a04a3bd43179458b0832bb40b08aeeb07f173ca01548581025212c1ec8fd0f824a22c1dc52b2b3960e6476929710fe174c9c152c5a58a3b3ac1bc8f120a645aac1ad469262658bc9ee5833832e241ac18c52523694af63e392bcaffb3534bfe578f91de062cbc7540f91e219bca07582f91ee0c04954582d91da17d4bc5514389da450ac15c87f22595886a4794751dee588274cce991d3e19ea9d4cecb218a5be29f0d5252a7d46564cc90feaedb1f243e592972ed94f5e47b907111664f5c8ca5679acf24f82acdd59b275160a61dc910eb04f341c91c905ab04b262c8a4546391de045422f95b7010a5c74a315019aa264062827c8f904aa413a8b5c499276543ae47688f3007237e4875916ab04723b42239113020658b2c10c8ef0292012cb994fab88a61014b534e7f9b5a36bc47a82971ebe09bc22e8f389ce305041528e70a39b473473f90dea6234c4447d5755aeaa23ca8b0c8eb25761b8c298897f2eb94c4625488eb0cce1b543de87bb252e1b2c78385d311664c44298939b1ece21148b095251dea19f47d5915aa67f23b4276933ea75343d49d488f11db255f476652959c8636d494a4fe79fce23d27dbc8ef21a224847db4dd59baa607e6f0915aa4034c4c90093dc9c5738bc71551bd9d961cd48de581da02a3b64786581b87425a5ac0cc27106a60d1ac0bc8390e8a54bac0ac8f904ba1024ac75693ad2623f2ad8d2672b61604e47e87bb2e89604647e87b12e89603e15a8db2b01b0224a6c5693a4ce22ccbe45033a0665a4ac05c48729b960264cc91a0b00f15842ae9266b00b0e6c1c5957ab00723f43db9744b00323d41d2827929ed4cd61dc9334a6ef4ddc76652f5a18a4bd2bffd7c1213542d647b83012ee15926b2490b4affb317cbb257fba8ea5fe67f68c88a52b17dc94a56ad810a5ab2bfbc85710862144bf457f584f20e941a7569391f23b348269692afe73bd408a90deafe313c415d91a0afdf430476657ed91d623b4276874511d6159447686db253a4a5c47588211d023f6c8348f7523aa5fae3918770afd323b494b9142a3ab475474094e6afcf38848e957e5a95e23b2bf1d4b1042e1b1abf0c4a711f95f7e11b805103095f7647c843f20655f6e292959cafb323cc14f94d4a6e723bc22f9372aefb23ccbbe91a2a7ab23cc14f93d4afaf52041d0957aab0b561447957d587425dcabe9d3431d913c7647e93a32939495613c9254af275e4c78e557391e236b46d281af20f540e67a69038a6ff4dfcab988ecafa323e4a8d895524ad5f3e89486c50d9223bc78380511e2217e409c88ecaf9b534495891849bf323b401c8df8af97401497e88f0ad33409427e8233019d3c0e7818b15246a4ef45778aed128e2c5a8fac8ef11da04e430057138f7a5c4ab44d68923e938d647b88211c695d1eba388eea72b3c7c9ca5341a5ca4d0279ecf3d2d3154b6b8e952cae6f3cf4b9b52c5a58a23b2b75d6eb11e956d6ada88ecae9f5d3c477519b9ca2466a817ce59205d5eb60d997acaee35dc447b4f9f887e3e7a871d0e311f55cceb9988eea92f1b5ca4b52758db649d2a4dd49b11e54c1e98388f49d77117c75d5527aa4e23ea92bd25711f14b7e2ac92deadf317f4b7c5701ae0223dabe4c8fd22662694780544ba89623c2be3c8a311f9477e14991dea6eb4dd447d511d9e0e447289ec88522795596ab288f6a3cf0f0c8f354678dce519aaccc6b12b3157be3d995ee9e1b3c3463f57c580f2506abe1cda91b4a4f72be0cdaf1b564f72bdfc49906895ef633386d72d915eee77a817523895ee678386f121695ede47b825906a652f2bdac7cb258d5ece11b90c8af633de4ac057af84f61cd49ec4eefa0e23bbabd6c08b21ed4cc68b9933122c944e689c8dc3226d432604694d8af5723e408197aaa08b148c82256c3a9fa40fc47896c321915eae2268f0aa4e749cc47656d7adae23cabd4c43d1de55dbe36d976eaf2b5e5447b51eda3da23f2b2acedd202940e681c9654af4f149c80b5075a0ea23f2ab4d2972ad14b8e2eb85c525c55e9647c84892f495c3e333970eaf4b23e412b904eaf473b248129622a6930e8c9a455ed9a2a3534af656a7880624fc1ff4e8f9d1e5a9abd0c391071653726eecddd1ba6456ab49c25d2d255e061009780af3f0ee4766904d04ba5c1abced1ff249d3c36640930b1e195e6e09b88ecaf33) (q (ReplayFast.packedGroup 6 0x5b726fdcdfb1616575cc448aef2db955b6ab688f6a56b23b457691172569517e8fe964515de445ca2f8aecaadb1ca4461956d25813d067a098869c673d5c86f921b273a38ca741ce9f1d05437686e88fca1231a9c84855d9987e5762b60cc3f2d81575661f95d4a48f30f4b6050b7a16e491aa59d4b324413caea598c28a7734ee49104f5b96e23d6ab15cb712c553c0e7818b46a1533c0c5a44f379e063cda91ad235168d437e91a8b489eaf48d479b537fa6fe3d5a7a8d37f1ea147f69bf8b449e9b3d348fe52159e9a48527a5cf4b23f95606ac090deaf8b5f1447b54638116518a9bbd37711e956ee05895ba9bcf05cc6dd8de721523caa8ded58923794bd672692f4afaf1594beb4f3d9e7a5a22a90c43d2a41420e84188f6a35b46b447d4e0d9c1a38241f5917aa547156c951541fa83e23bac4cd89911dd60a6c1488faa32b4654479585fb0be23eabccd79911f94f5e45b93d6a83b22fca0e58139c96604a94ace45252951b624d946cadd75bac98b519b9c9e466a71fce3f1c8238ec71c960aa357126c8d551e582624792828c0a920a154cea9988fc9f4b557c7d24d9f8622367a8eec7bd23b936ae6d588eea5c72114971580f815e603abf1d4812fc53aee75d88faadf31d1cb7c53798e8a4de2936c5612809476e94b93f723b649b2929cb031e063d3c9298b7b1e2a59aca7196791bad51263e39448b10f486cc434e33acd63c52c43d8871e29538e5a4939c9bf73d2c90a4dd796922d14ad0585991e22d448029858a9af0454a6b540b91e22d3c87a9858a4a73cdc5a4921ab0c73ee49c95825b04a23b2c39c3b930e5549e94b952711d95e6ea57979aaca359440cf81a12ce94eee47593bb0ab21ef43dd929b0dea618a860d5dd22d54eee3de87bb095223acb4d88f109320c4c3d888eb0f7612a43de969b11e20234709929b289e3c1ca3c93bb2b76432406a90c1021a3b329ddc4a90f621ef43dd929b11d6513ca3c83132d3623c40468e131e0e23b49dd80af028236cc06a90c1021a3b329ddc8eb0f7612a43de969b25361ec418993bb11d61eec25487bd2d3623c418987b1011a4a6ca2794791e0e494ca5888ed06261ec47098349094612944788ed5027637a4a0593a32be2375c8ae8dfb29c638cc0fe8f7d084238b48045253a4a602a4478808d22d5494e86495f1036645aa9ddc8eb289e23c40468f07276e44a486493b52be23b540d9916aaa9b3ae4aa691689c53129c47d4fa38bf643628f2c11123c93df622391c31efa23cc7d196faab775204add51f3a3e638a2b86d70d11e541461859050a9cf12a4a275147a28e23b2741d75d1d06539ab42c3a32d094b9e73492e6aeeb23bc7838ef52ee938a671493baad0b0144b4250e7a8d23f8487390a6a64b23e46738cef264a48347f792531ea560267ba980921dd548647991c3087e548474a5063a0c6481468b58b991ee0c04bdb53bfa5364efa975c8ef033a4baa8b7c8ef08ca04549f6823700a245ba975c8ef046e4baa841c8c3210562de47e87b1119a5f1ac5ad513078a52eac59d0691f1e470c8cc58b198d64c6a8d6c43f026e443abfccc5711ee492cbfc562591ea23cc8708c1918064ee46138c3d2baa31ac6068c232cae58928a6c3b9056609448a65731ae6246b2c57c559270d3a0647584ed1d0162b62fc85f11f015d4647881152b6e5d42c55cd0f1a2221c420c8b15162e5f0c900960911da193ca2fd30d11dd5b66b6c945f2cad5ab610083572d5962a625388fcb0b756dcc2d582988be60a2c53c5ff221d370e6e18dcd1fbd629604190c128f942a685481529f0f23bca6e813727f5576eb2b95db2b4a3e1ac51d5872f86543cb1953ed91de014423293eca68f23dc3d89346b14323f43e39768b13f404cc4ed4af11dd626eac98f070d0e41fa8eec67323b9404647b80772021452e11d9672b04b60948a5549986160c54a4c88f6a20f1c7476550dda03243726cfcda11b3e441ac4cc0511fa136ae09b8daf1b56369c22f94eca8e31594a385897856649ea948c8f90b964a42721c8ed1c8e390c43f84e52fd162565488a8f28d25134aa7589387420352c48c6af040a23c2c0fd4a70102607ac47c8fd0f62528ac46d16f1e21581e60d88f524424894b0393b89fc7096c7665397835a4e5ac13d421304d46a617394fe9e3723d41cf8f1ab0df13f4c375715919a5c52afcc49b119a57e2843c8f7210e46a495896029c2323d41d194f6aa231d34a8854df91ea537c15583a300a238447f152a38dfa4a8ac45cfc31cbd437e1a591d7011e126c86f52a389fa20e4951588991de2c0488b986ab10f4bfcb355885893611bc89758839f625df2c40c49b2a7d5b56b6a9068a83f04dca0f4fa5a04a0b2c7d2587f88a6116c48357f1a5625fc2c3ecfc325bd5f167bc97c51d9940e681c8f509baf23c40428dd722b9612ec2588eeb0f7205c8ea5879aa26126c23897c6b0ef1b4c3708908acab5954786587591da13849cf587384de1024b5352238f820c4c9ed5221a442488cad28c26aa8f1244aa351898d4a1744c2b9188a40f3d3490358718a8a61be41d859eac1b1b5c29888c3205d5a36b4688f2a63f23cc40c8745263d43be87788f2a12323cc35290912c194c7e479931f25fa43bac36c8fb088e458a877cf752c1b583499653ed91de04549f6536f969e4dba8cad19521dd) (ReplayFast.packedGroup 6 0x5b74b2295a111de372c6e781a52bb23d5c90d8fe12a9a4ec4a258447088a23e44798c03243e465caba80b111d629a45bd94812df25cdcb3594b3181a3cacaea98a9192a3f0cafa912916765b2c25286d30dc25b5c85f96c11c0a5d94458872910424d043c6878f094e3ebc782576599ca23dc62b84a71a9a5d94a1583512319465e47d954d2bb202344768499015202bc9d9949f232d38168028fc3277a29ec7a590df2f865b74b2295a116f659ac7ab921b243e3f84b9b94b3181a3cacaea8da71b4a4ca476c87b11f721f1c47b8c5725c65a6c2538c5f202a2d446a68c792ec648ac85b97f92c4162a63e09378a2d35be49d48fc3211a45a436156158cea1b0c783808d01a1553647d84312bb223b409f94810276472c8b681551b4a36a493888ef1b9e0234aa68f070d8619dc33a837b224223ac8a78ed7275145a60478f072a9945b6476916d22d2250c47d55d991da5764b0a916d22d2250c47d56159b82372c7ef55d99b7a37147ef57ff9ea2561c60288f32c0a5ffc872577791f24134c6350a19c8a391c8504dfb960223bc6fd90b92eed56564788b51200a5652c5dd8bb19dd4db6b1f936d2bb1508ea119212a9072d649b8d0052aa1609e63b922b191a48c4a479826ae632cecc5e51e1914e3c12bf1d6d92dad37ae476887f29964c9c6f58eceb0e71174c394f83aa363e0a6f2d18f232623ac94393370dae46d270bce1711ed457678386ef22b938767bc8301069d56c6ad888fcb13f117c99a4f77875220c40468e12a72f2c5458b96cf272e4f72832c8f508ba4192bedc6d72fb55e861c583912f42241c22c8f76a1fb502c59d92fea96f23d41558fe6ac731b5cb1c582bb05623e2b5ec8eb289a14ac8d95735ae6a23b2997c5f1265d5cd636a9734ab73481cb219587183223d4b02989521c96126c2488eaa01723cc740900aa1ef022487b537990324de283cc6f32cc9552608883072a91473e7a8964328d243a2b14c0a7037658a2ba9c46500a20e8cba955758e3a4992affc8f12bfe55d28e5c14b0bfe23baaf2c8212bc9512e476843f276147268e4944b2eea472aa30c8ed026e111c94250819a1e21bc68854cd98d65332776c8fd1f725da2a7cd4f91dda23cc87c88f4a6534ca48409460a6af23d41559800a9af23f43e29392abab41ccad295d49c23156494588ef0dea4b7c95388ec9b9323dca6e97a106da4642c44cf4d31122bbaaa9c27909320e94aa9538d83fe4e32bb2d0bf2d9a576462f97649bf72c046fd576599f65d94ad15259ac7e5764ad2d5a5184549560468e5cadc723dc3de96e29ceb23ac767932709ce39d42d891a69efb12a413c83b91efa4954826845d24b23eac6e483a5008e023415582d91b9a0bac068822d047238426e4cdc90ab223aa6e4c27908ba0ee47be9255209a0aac1cf8dc90932535c47798670dea4d5c77a91cf0d8e52c483c849929ae23bc80988eaa0f323b408188ed087e41e26e4cdc92b714956042849929ae23bc22e8279077249647be92551f560aac1cf96bd11ee52dcb5e88f705560ee422e925521fa12a425388fd313e1264a6b839f055623bc22e90fd0952619c37a808504f20c4470e8de511d61564bf191e0b13f627c24c94d711de619c1cf808504f23b5c186973126e238746f2949711d5627e764985f11da627c47554b7894a52dc1cf835d01ba0d3ca418f1ea96f38449b38207224223ac84794b72c2a0c34b9888f3079e3874c5488211bbe4d1c70281d52b26520405894e29c23128c48350fd8952117415583b924aa02141cf82790932377c1a78f1f30be23b4b5e88f7313e23aaa41c0af29055ddeb22935923f95f8e36197e32eee43f28a1c8ed10fe450aa95c5fb2a5536867248e4b0cee4e6a6d1c8f51b4636849798e10aabb0804826955cb1973c1c11986c6b193495c7bc561788fe585ac63c8f90772563aa77c6db11da10fc93a53559e923c04ac99102ab5f149cb82578791f60aac18088f7061e23f418983a5295e23b4bc3823711e219bc13c8ebb11f222c47a494a12b5e544c421884521c64d5447981111e3e3b4447594ef2e095e1e47d830111ee0c44186830f062601441d296ab04f25e4c47e88fb055652bc476866f1d7623e4458971d1e925284ad795131086211480c90e326aa23cc088978711d64ea4a77d3b52e255aae478808d2206252c9c5558589e25612b47d5931e0e5a3a8bbd1772d56583ab31c66f27813d367a696632bae53bc90355a398aa23dc67d95a2b11b623447758c5ac865aa29f5c65d27d546361c5918cb1870e8cc60c8f511de5e247f358bfa7c6241ac5ed6a52aa258ac71dd0051c7562eea3a981d19115ec61cf8da904da5ec2902c39f052a5a5a9f3c23727cd43be1e3827526a93df622e96a69baf23d489298009bdf49c41ad836129b95f96477928d27f53ffe36d8ffea6eb23ec9ba97e4a1434ed436d90a0a0cb09e41d29064a9ff53fc177903aa9ff53fc6f75679a1be4e72a71d4b12251419647a912520ca3b2278ac22d040e02048ae533f8dc64cfab05d2072c8538e694b94709e47014479152d5a5aa4b3a8d1c729102a468a868c8ef21a23ddc08580451ef1536e2af94da9c772d3cb21528fa18a4a3a720c8f309da206487f4e0988be3bc2b44c8f116a24014910cb591b8d621e33384a72d255736ae688f69e973d2cb3195d729de)))) (q (q (ReplayFast.packedGroup 6 0x3c1c812845f2b82583ca4f910e9ed34e847b44dd791ee0c041be8dd6ab67061c0c595b32a7d396e43f8e409baf23ec47b90250c62375c72d8ddb1f16374c0c3818b20e24f5c7838f8111e256746e2976b09360e84a9f559d91ee122447c4dd3a7ae3c1c7fb4f8b9bb64f5c7c588f31bae396c47b85650c621b5c6e9959d24f249c48c792a91c1e23e447d88fd1166371424d8f07204a3f148eb559d8c623c1c81293d71fed374e47b83571ba646426edc4a711f5374e9438f07204a374c6ed959d0b2e0e8406853d782724f5a7c5c8fb1f1623f47b5847b11ed3dae7b588f71d4609640c581872f893a8e47b8f6b24f252f27c5cf07204a3dac4a086311f1622cc6eb8e5b094e37147e2849b11ee061c0c583a12a7d3e2e47b8f6b24f223e412f94bc9ed73dac47d53d782665c427b5c6311e0e409409b8ff69baf23dc3188f070dae40946eb8f6b27ae23ccb148f8b02723984751927923223f5483888f91b8a23ec3408f8111e13a8e8128f070c623e2c09c8ff69f171b5c9eb88f32c5220647b588fd1bae23dc3188f072e223e2c29286791d4649e47ea918b11f24ac4a0e88fb2342409491f94f311e146868d095670e8a1d2c47a945929d13a8e09986311e0e40947fb523f8de6505a9ebd3d7247e074c751523fa47e04e43188f07204a3fda91fd3d7247e074c751523fae2218c40998f07204a3fda9ebcf6b11fa375c47b863127ae48fc0c58187128249e4a988fd52ec223e4b0d8e611b8a23ec34088f11e0e40947c0561bae2223ec3188f07204a4e84110821f2c3548fe3188f07204a48fc09c8ff6a47f18c478390252e2204cc7fb4dc591fa5e6478287cb24cd3dae7b588faa2ab23d413c83a522a93dae47b8f6b11ee371423d8ea29ed711ec36b88f32c5204dc47b86311e0e40948c892791fed3a8e47b92791bae3a8c2b286311e0e1b5c8129191231e4a1c12c91b51ed649c44098e6b0b2e3a1c06f8ef90b6e08842dc9711247e39847964dc5826e18c478390251fed375e3188f070dae40946eb8dc511e658a4c0588fb1b8a23cc36b962911ee18c47839025026e3fdc93c847b2321602ec0588fd0aca62a447a88f71faa49e47e888fab01723e4bb588fb11e204dc7c04fd1826e3f426e2c8fb1bae371447b980b24f2062c0c394bd04b211ecbe24dc5b07a0a7c871580b826e18c478390251fed375e47d8dd70dae602c47996291b8a398409c88f70c6240946de92791faa464447c90710392121c24081cf11fa3c1c22f8f812b561bc4a6e96710936549473d91c89b7b371409c86311e0e40947fb5629a50e3e2a6ebd80b11e623dc36b8dd724f211ecb1491909baf371409c86311e0e40947fb5629a50e3e2aa6ed029074e0e74a6e580b9b8a18c4812813911ee3c1c7fb818b030e49e4a5e825924e25f14aad83a7073a4f8cc054dc591ee18c478390252e2204cc6e2962911f6117c6eb988d30a20fd48eb4dd791e62064a5e92b12e2223dc3188f07204a4e8422f90a31bae3a5499e910eac5340943188f072e2223dc6e294bd11f640943188f0702663fdc12c927104a64e841108e712c523b22b0dce712c363b22c04d80911e53716477813324f23fda6d4c6ef223a012c47756c591e23694b62586190323e4cc30516991f645a46d48dc51b7a5b74b0a8da91b8a36f49f356159602129cb0a916d2bb223b46d4803b14d223ac57794e52bb223b46d4803b11d623ccb7c80a929024a6476b8fc3254e3c1c0468eb8a9cb512ca7280b111e623e46908ce518ae2dec7f08a7b2f865cdc9de8f4b21be47f4ad0966b1806303479592591a9a3d5c90d921f27723eecb7c94811b4e36949948ed7061257d459d96cb200a5b5c62f8c792ec648bc919954d25363cc4c5897f931422d4485b4f3199ca52047989421270a51d464a98a92c25553605896f929023f0c3618f07011a3ae2a72d4e522415b769f388eea2d3129c47e55758e8655d2b0ac8ed1b5223acaec80b1007623cc0549585290237146de88212d7e4ec48e592991dae58548b4516d91da36a401d95d9015223acac2948111e623dc41096bf27624a6409b8ed711de5be48b68fc3254e3c1c0468eb89b5336a48b6c8fd094e23ea6d4caef277a29ec7a590df2f8636944768da922da49c458096dd2c8a5684aec80b116f659ac7f08a692e6e3d5c90d921d296655348a7874311d6520447787472bea5b2c6078f2b2baa401459d80af0152348447d8da726520e1c64a95dd1d92568caec80a9015e23ec476954d229e1d0c47594811b4a36a48b6927111de02c43a395f52bba3b241c38c9515de4ef453d8f4b21be5f0c58096dd2c8a56845bd966b1fc229a4b9b8f5724364874a5996cb181e3cacaea90051676511c6908dcf1b4e4ca4a18954d229e1d0caec948111f636944768da922da49c4477969d094e23eab4ec8eb288e1d1cb4e8fc3277550c647b8c57094e3d8492c8d4d2c2650c460196d718be381463c97632ed248bcb108b51216e5fe2ad1c8f919ce5e94a258fcd18aa538492c84a716a2353485e96572b4550c6223838f2861453eaa6944711f645b46e795d911da23cc223837b229d5a763a38fc311625a743d888b10e8e1ca44108fc32e8a465c782569dae265a72a13d42711e5465e84685270fd61f7aaa6cd2111f62bbc9de8a7b1e96437cbe18da511da36a48b692711602) (ReplayFast.packedGroup 6 0x4c0e47c83a11e0e4094981911d094e23c486a92bf094e23f48128f0707424c0c4788631026e3be4180957b09463fdc71395b32892621a86ac8f711fa23e4846975f2b61630609b944707423c1ca40855d0d7e129cc6090c511fa47a422f9774af17452478b94471d75452678b8e632b9623cc47d86311e0e1b5c47684ed094e23f48a488fb204a572c4798f17095218c436b8f0711da13b4253978b21aa23f47f594b71e0e23ec47992bb1cc223da8a4c8f92286174c43f88b30d7e472c2fa91491fba4d3473685251ece19ec74c94b7015e5f6c8da92411d0e20748968ecf10ce4b74ba84e61a742625c89054b7a88e0e847d098c130624312bc5c8ed288e23cc78383a12c1e23eca40855d0d7e3be473e978b11ee52dc47d982d238655dcc1454b7a76a431476b971d318155dec4b971c9e2f572c479863111f63c1c36b90251e2e23b4abb8dd7296e3c5c47688fb026e10fcc1454b791f252dc05886c51cc2447cb9988f6a96f23f445988ed026e4afc8128f07074218c477c8e7d019e52dc969902507424c0c4788e7d1df223cc4108e6b2c194b4e47b83012af60e2c1c8845f1fee36fcad981892f920d0419f84a52a264b4ab99c301015e23f409b83a12c1e5ccc22f93a1293e23c48569269224237c4a76902928925a4a88fce6111fa23e445986d70a622084735911f1e5a3a942818fc91e66180c8fa8e911d1641dc9488f271ece3b0c3408ea11d0e1adab06c8ed026e23cc36b8531223e5744b0685ad21263b3c8e18edf24e2474aabbc8ed11f63c1c1d094810ac2157435f93031cfa23c4abb88ed11f604dc21f9828aaef23e46eb88fd2b625a4c9338313212e126c34491e92ce255da78bc631204a3c1c1d0960f11f63c5c9d092689e2f572c47983a111f618c48128f1711fa424478b95cb11f618c481296bd21aa49ea848c8f90ba622cc84888f910fe23f478394810ac2157435f9303269a499c7f888f10d1244ca848d0d511f251fc47b83010dae23cc43f88b31fba174c783973308be4e84c008ff711e25cbc37586f31fe64244058912124da50cc9a692b10a4a5df47b992d50cf54246479887f0ba613b41d08ef91f4246c480590910b6a615cbab527b91e613b478383a12c1e23ecb998ebb08be4e84c0098291fee4c8c478909d087660b437584a9094a49b493d88fd11e644f496693a31fae528a93dc8f724f64a348908ec91cfa3e849a1952121fe413476692b10f265c2ab5ec8f309da3c1c1d0960f0dae520435f8ef91cfa3e84bc588f72d7a23cc47d8ebb24f65c74c148ff72646548c98292c4af1723cc1d094811f4213b447d86d70a6252bc47a8ebb08be4e841dc93212f1638040a4971d1e3e453476680e52eb95e2e4798f8d2f164ed278bc4a711f5572e8128f070742583c47d829f2b9623b4ae08f7b91f6527c87155cbab963dec95f88fb053e18c478386d7204a49b478b94050d8a58a436b90251e0e4afc9368f17280a23ec36286310742583c7b4562991f2174c45996290a4a19ecb55867f211a23dc9d093d32b5158a614f92971dae604c47b981b27424482ae5d7e111f53dee25488faab534484c0d5423a46e508aa02c8fb053e0e84b0794810aba5a5c47b8ddb11f24c44ad84ddb91f610f4c14908f2e393c5e25388faa57f4afcbf088faa57f159495f86311e0e23ec86a90250de23e0447852bfa57e23ec2b290d51e2e511c6ed88ed0c62409422f98010e8a23cca0284a911f5501647d85652eda501494488f9087a458a95fc4a711f5476e2448f829e2f3c5c47e8ddb11da159431886d7204a23ec86a91db11e6206427692bf0aca23ec86a86311e0e4094ad486f11f0223c2ad4d1db1e2e23f42b288fb21aa56a46ed8f7aa57f23e42e994c5257e22cc8a1887f30721c9436091490a4a501474c95ca9ef7409436b8f070aca23b447984ed10320e847bd962911f623dc31883b908be3fdc9908dcb06265db43e487c10d820884c1c955b1df236fc7038f791d9a54fc8268fd504e209748be848f092e40d47138e311e21372e479881911f61594812881130525e4c8e187751c813c462418906a3b7159447d90d50c623c1c81291db0de23e0447851db9e2e56a447b8ddb11da18c481291db11f223ec47e856521aa50144598f0701625ccc9e9845f27423fdc77c88f11e225cbc84e8dcb2ed63fccc4083132a920e847688da9258e56c2c40c8fd31023e4c76890a31d9162061d098811e09501647e88b30ba6159478386d7280a5db46e295b11d8a3f1429292c7235619ea8edc6310aca40941d0838723b53da621e83b908be3da49fb51db91f610f486a8f07019e02241dc845f1ed2458a78bc4a711f54de67ed900aa287450c476543ba8764de27bdc525236956a640b8ddb11da23eca5788f52b523dec25388fa9ef723f43db9002ab53376c47688fb295e23d440b85650c623c1c8128dd711fa56a47bd83a10f6e544c86a960f10225ccc22f93a124d21dd4478910f0d1a470c2548f171c82476cb8851438ba6450a6edd0251bb64f5ca238745260e23ea878c4912ce1375e25388faa7af0e149eb8ddb1bae15943188f070dae40941d090f1094e23ea878c8fd2b523deca5c849b0fe6544c8788e211fed376e47d81370c623c1c8128ddb0de23e044784e6b9cd639a4b1c50f1810643c406f8f709bb70e844798447026e)) (q (ReplayFast.packedGroup 6 0x502ca209620a1e3441c18083a12ab629a490a8aef1e9a437c47d88ed026e4c34814964111f222cc672845f0cce325447586d716f644a436490d11606494c78391d9240e42b48789671011a5914a7696671a9a5494a0594412a2659aca598cfb1a42443c223962505565ad4bd05641ac8223ec1dc91070742117c814866711d63794a408ee9053e10f4c0d93f711ee4e3ca5791ad1bb660a4188808922ee40b4c0691d91bce378cc4f4ee991d637942ae96412052199c93688fb0772117c36b88f309da46b47748b7b180629a490a8f5711f60ee4883845f235a2bb47a690df2436489c47988eb1bca5204990964126ae0e8453d90290cce3254180955b2fae4cdc2538d4d1d520e8422f814b2aee4e3c0449177301a3c8c6f393349d5360a48e19521305a4ed47558ea9255a3b0c7f097b323fa23c4a0593eb2cd623cc276929518ae23ec18097d707224cdc7f683b908be46b4690855d19f63f349ab83a118d660a4a0991c3288260b49da90c5298a43fc6738793304e258402890009dd323dc29888b71dd22084bae93ad0bea171cc16944f271e3c9c8a388792d561bcc3548e831d7e565a94ac8fb06025f5c99b83b908be46b4479935707420c848ec80892aee60a48e1982d1f1a4ed26f2c8fb08be0ee49909641074240a433388eb0dae4fcc9459129305210f447984ed257623dc180955b1cc23de4766825d09123792730c0451cc236fabb6c43d251660a2a09c3010742117c08a84a5011a5f948ec5641a5a623b2c60c6c91e0e44a414f981b01826302c25c301073e571cc2596409dfb5abcb9b5029afc223ea883c8eb220e199c36b8fe51e0e5aac8148efd220e199ca0988eb0aca5db436b8fe5252a22ccad88f050d1a5ed294ac8eb0aca441c333929511f63bf4bb6928926a2117c47c843d221d4a5681488fb220e199c77e88eb0aca5db494486d71fca572ca098feb26a2117c4799295103250d4276983111f23a943a59357221e20447e095211d8e20b475590caa053129c47d510791fa129c47d4efd91f623b409b88eb1dfa5b9433386d71fca3c1c22f90ad220e23cc857844707425aac14f982911f222cc81488f706024f84a89910ea05362d48b14efd91fa129c47d5107a20e23e477e866711d65b94b8886d71fca3c1c81488f51ee223ec476813708be5aac85790ad074222cc33390b10cce23ac2b294bb2dc25c4c93350b191ee42c4761849b1b8a0c0433388f711d60e8445993e12a26443cb7792b106fa52f27b8c745061e3dc2814c8eb1dfa23b433386d71fca3c1cb72856522de23c480d88ed11f604dcc4c8189074a014422f978f04f242bc155978705b240a4a228ecd30a2123c24b82e52096458a77ed7e111f53dc647d88ed026e117c85783c5092223ac40c85650dae42b41d0954711ee4b047b885312dc2574446187291dfa420c7488e892082552cbf3510791da23ec21f8137305155f6b0298912afa426a878c3052ab643c294ac8eb0aca23cc7d38819252a14948839720aa1f4c4ca879506b09323ac2ac8e553091498e63592629f6f612c7db818b1bde41f2931d2632b4a31dab60cc6b245a48a463b8fed18aa4c0aad2d2472b4a5b0282dca910b622a3aa11d46f21022422c13d4b326363eecc135621acd65882b2fd31b18d631dc9168cfb19ca48c4b2f965719ca23e47e494f92c12508a88cc08d0742446287bc0a921ed48f65488a8f1fc216c4b1e51f794f647daa11d63d28454c6e60c88f525865832b10d231183255bc62b8cfb11ea31acb068c0d18ee308c6469621291e4c6ca1096571a0e3f24a7c923d2c12416abe9c0cd2a7d434693c86c90d8a3c1c09c90d0a5e74bccbe957a180a20c041cf84650d925f3c3628f070216044409c960f2f1e4bcc7fb953f2e7e062424b848f2f4147dec4a91f69b7f01146df8ef8a127303c61196d89d43415c96c4ec386020e84a9f589196ce62445b251f59b5e36b499454f99c9e3944a7c4f339cae3964a7c4fc99b4a369c9944f2da6e230326f8c8fd0f8e5a4ab06d63f20ae4c0ac5bd267316d39ae47e866731425a4a969c8fb08be0ee48d6575195de481ab93d7271e99468e8d188f2aa0f541c9ee52dd98065b5c85f96c0a99b5334a3a512d8d762042770c6d10dd61a8c770514b845e452a743c8b70f621f7ac43c4a7310e56ca92dc4ed24b63fec94b4e6dad4a4dc28a1d1cb026e450a712c7631c49612672b9848a96f21e483458878cce23f2a41cb51290623c2ad9c4a90d91389ec4a9656a6c34d8476652bfac8a5a22ae5d5cb0cce23ec25388fc9c4b23dc3b0838f04be38948da5685a2425a147645759a0a25d626e4c07927c6372286ad70d18c13f7636b88af1fb9447640e878d21fd62a62b298a89c2f23dc3d88e16a91736d4a4558c391ea0aacc61511fa90208843624dd591e202046ea80d89baf4b0c9b65733a626429a981cc0d24b160d6b22983523f963067c088f0b06731fc640965506ee0dbcc195483ac8a520aaedd0bf2bb55e2e76e9328a2934134071958c9cc751a49944f178106037c06855cb8c62572c37888f111f63c1c8128e111f0149667959258ab9723ecae588f31e2e398c8a4978b204a18c447c98c126063c1cb9990250c6223ecae588f31e2e398c8a4978b11f2630436b930301621b1495d8dd7223d5cce47b8dd72e6560c627698312ad1) (q (ReplayFast.packedGroup 6 0x523ca108d0716b255446068c232cae317c6398c8928ea33bc6818d1b218658ec79b921b243e4ee47dd9229246248ec7f78f5d1dce35d2aaed55d11f1618ec3188fc9c97392c947581fb03e23c288cc4a711f54efe9df88ee9b3b367488c4f639ec623d2c46d88d11f5447688e88f2a937526c47958359e9660d2a7fc43f11f55796af288f6a35346a4a7f4daf9b5e5ec2ba9c2952ea54bd672592f4a3df47f48f74f3b8ac23cea997d32f11dd428685088eaa9b71ee4a6d5649ac9223c278acf1511e14dfe8fe937eb027391cc094dd79bae4c6a8fecf4d23f949ae3239068aedb1bc42ac976ca77f04c408893faa10723cc6019082a33b23d441d919c9e9f2bbc7a58f4d1e9e29ec5358fd9277d52b647e88cd311d44c64459130a7d73034b3d8c5e9dc751bc8408ee328554c4647e86672d255a5614a9694aedb13cc2d19870a44323c45a790f5244155f660c88f514f655f4adc56d99ea25aa2bc6d78d1d8540a647d84a9205151563db9454a70710f48e1843f270623ca909c4a71a9a34849094f3b8bee3cea8fbd65723ee5b628b0d09318bd441e94d90d8a4fb300c47988f51832438493e5083981a59eab20d46f2102409ac61cf070de63ec4c61502991f623ac36b90290cce59042ac908311ee14c445b910722c223ccbb688f90ba64c447b393eb295a49ac047900d27154fae814866711d6420c47b910711f659042ac916111e65db447c931127d5441e814908311ee22dc47588ed220e2084ae896e30e524b4c47c55d191da40a484188f7116e23ac29896410ab2199c36b88fb2dc25744ae686c50d92406c7488e8b1e0e3e7c7b392732b55441e53492151eae2bbc7a690df243623ec4768137261a420c62a88f711d659042ac845f2052199c8838c950dae2dec4798c05053e129c91391290d92406c6a68b031e0e23c4b3c8d2125a661b4903966b094a128c944948327720c4c6068fbb2cbe045424c839f1bb23edab2fcc191846597a841d6412052420c4759013220e0c042ac86670dae23ec952928b20363c1c4788f8109320454c608ed30a4a36e447586d7210640a4333926d2c821564c608e4b266e149447d928b203623c480992a51e0e3e049b98dc1022a1264c2491612fb6168ca3188fb08be23c424c84a5022a1564333928b060260a421d928d1faa377499a546391f222cc2e9887f2c9219eca319513237136e6479829f27a6623447c88b30ba659247b3808f22ae56ac8468db9038e0724b4b833b2835630647d91072052199c47596410ab21b5c80d928b31825904841902911f6199c47585590dae406c47890132516390cb2088eb0dae40a42ac86670d8a420c7f5926d25a61824302934d21a1390e72198290876504ac60d8c111e5623621e9828a69b22cc9a6508391f623b409b830111d659042ac845f2052199c36b908311e2126408a9129046e42bcc4697792fa5434696988f8a10723acb4f964191f640a433388eb0dae590447c90830ba6434447b8f272e9a5c9c2ae908d0cfe56cab93c8fb11d6434447b90292c8223e4841931127d7199c93684a72b614346868974c9c8723e42e988b30dae21fc721982d2699434618090832c8223e447d935711d643449f5855d2fae0e3ca62983911e54fae534921521064fac5818b0b2e4e437c47590d115da29ec90398352b423d5c90d8b7b2cd64874814866724da441c18083a12ab63fb4b2088f90ba622cc67288fb26ae117c64a86d718d64a949f9928b20f2440469095691da6392c292867b205e1aa435386830cfe501ca20908d18ae4cdcabd80af293e443c8e1983127a6129c7648d4d308e33ecc13583191d6149472588f90ba61b5c47984ed30625f6cc2293c31ce63b0496b9241305555a6814866711d623ec945908327e64fac936910706020e84aad964111f222cc9ab845f2ad2499c76b9525298a55ec05480af2242527c0889332a66f23ac99b838f306223caa62d337071e53143a188f2a1a3420c9f588eb2052199c936910706020e84aad964111f222cc36b88fb21a21574beb9267266e0e3ca9284a711e659c4ad88f0724b64e3a868c13711d649b418083a12ab622cc22f93f30d8a4344b38860723b25494a899267221e14940b091b51fee4cdc05e957aae9b5d34b554f638f161cc47b1508391f623b4b2088f9205223ac84183a1060243c4a40961d11f6441c814845f2c8223b409b90f1290223ac2b083012fae23e445986670aba499ca929337071e129cad8975f18ae44cc6a683a11a422dec53492151eae2bbc7a690df2436300c91388f3283a4d5c870934f2ab63fb46728c9518d65ecc252896106024d3c1c788f307224cdc1d0955b026e4d5c22f827900a25c6c16c934b2c9e0d5418d943320d60f24a4f952d26a65614a7691950e865a6a835c279221e41ac75a8e2d022256b411793a6af6730649128fbb24525ecca768ec32d361bbc76e8eaf1d5a539c314861d0c563d8c7ba8fd70b523b82b0ec8f122065874b09905ea10723dc84185610aba129cad8975f11e208dcb555083a052590447c88b30742199c47586d711f644a43648dab1e0e420c479829f2b82438c7bd951307920c4404480a92a4a6294876508391d623dc29888f911660e8433386d725825b8441090832e264e8c73792672522172c75e96e92d555ece90a8f4d21be29ec7f097b323fa) (ReplayFast.packedGroup 6 0x129c377866f29ce17ec776830123963ef447684a916f612942518c950742556caf684992bba02348289613269e47647649121301e55ec761903b063e0c7407e81d5044a59cc20881a11e6957b647b985511de23d447588f32df23bb47f68c5714d2485459d923531124bfcb35927d18d64b6c7a090571f7648a4a478ef716022bbc90388ed1a422d0c5a790592106317c639947719f65a0c91d94b524a2501c9278e4f2bda4922775c8cb1dd547ee90a8b3b246a622497f966b24fa4b6c7a090571f7648a4a478ef7160223d447990e11806306467d8b3b2d0648ec92894b5249e62aca03939923f557b69c0970caae32cec58088ef2d5255c479e5381967662ac9c096432f96561a9c6d0e91f035654b02567b9832308c47a967b2d0156e685390b8acfb2c04b3e97c12b7159f660c88f5160223bcb02967d2b714a8eaa792a314f53c2e8499652a8eb4ef4a5ad4b528e939b682c8d991cda4d649bf4ea1983223d475090e4a1a733ec91d4e2591d623b4a1788f309da21fc3a288191f2e173c7ce855f20155f6659d8a6931122d0c5a78b5911e223cc58088ef11d64164aa89207291b4c7c43f8aeeae13429c7a8585591f65644c2a970922f223dab84d70930aa23bc47d88eb11da17c436d88f711f20ee49e88f8f087a159412f8489071e0a7ca4697d9070a3892becd7d921a55c2647d88f911ee615412f838f091210f414f83b92e1223e4c2a88f7087a3c2c07d829f1f0223bc47586750cee23d49d48ed72242606ab84cef321a545e647c848922f13cee27d8f3ab0ab3e0433788f111ee23ec99b8f8111e623b447598550cde23c48028b3b14d262245a18b5116b22c04576920711de445cb2196a9210623e447b84892b265c249c68c57242a48d497f968924fa23d4c548c6b1fda4b6cb7c8675060261841d08a7b11f6300c90d921d20ae3eec24c953f1fc24a04b8695ecb0ab3e0447d866f11e2615447b9337894a5e02c2ac8ef1f0223ec2538c9518ae2cec53498891686485491a92ff0cde5a2493e921b243a415c7dd8b5116b223c48028b0111da2bb488b92072c863484b54908318be376667388f919f63f346ec4f8191f63e0425388fc9f0323ac7c0948111ee23e424488ef30aa088489486db22f223b2c2ac8fb11d63e0449788ef290244a436d88ed30aa4cdaaaac8f120a2625c04695551d9136669b89058a79b48ac9194f8191f63e0447788eb279a3e0447b88ef11d617c46cc84a922cd366614f981aa79b23dc47c88ed2f564f34217825f071e4044c1194b122520c04beb53cd91da10f424493cd1b32444aa1dc5f10dde539a808c8f7061640427c0c8fb1f02129c47e4f819f0250ec47d88f7094a5e02c2ac8f7094a5e0625188f9087e50e4aee97a50206122482892991d92603ca1e903b010201e4bc0822530aa5e12c2ec08130b950ee62b8f81200a29a490a8b3b246a622497f8b0115da481c5a188ef11da445cb528dc724fa23ec47a88f321c23064601921b243e48947dd88f919ce23ac7e686db09522dec9e09551192a420c2538c5f1a4233ec6ec55ed98ae317c9258cfb11f23f3467388f718d65b047f684a72dea492491995ec9f0323ec7c0933711e23e0447788eb0dde3e54476533791f2040c21f8c5714d2485459d923531124bfc5bd966b24fa23c447788eb1a421bbc47988f521c23064601921b243e48947dd88f70912339c5a18b0107723f34bee92fb266e23c447786ef1f2a23aa99bcaef240e41648418c5f094e513c99b85fb23960ee4b7c8c95314e4f04a1d83e52962512c761533799f637626dcd8bd2aa242e4c60cfe126c53e0625488fa9f6f2cecac3985323e557b679f958b2bd9376694788f6a0b32d3c5ac88f12aa24164c5e5889a42a6222bc6c8fd119a5e3289ac8fd119a44d29ceccfb285658ea854d0a92739597eab78f36abdb34646778d032bd95e363d88f04a473340c7a98d1b247157b6a1095eca15f04cc11a90af2f1956aea208f369ebb31ac7f68f5caa6723f44668fb92a6549ce9618e8aabaf48acb2b92312bad47ae24c92d12e91575e91b8c5f241e5b44aeb4f5da4523d72aebcf53291e575a79bcc0318d623d48418c0d248e5754931922d1e6d484e9079212a03b231480e510dab163464906922b28ee48c467794b51a064432831d06323d54ba69748f4caba357447664f9fab0e5b5aa3dcf3f19dd4676279919ca48f491ca3d95a49d1741ccaea947ba1c251eaae8c36b06e2241ac5dccfb1a32346c6878d11261e340c20d98ba9ebb48c47ae538b91fa2314c475725a4e25c94766500daa260eec9c957b18b8e451a947cfed2e7b48acb688f37a4663cdab1dd2372c7551d69079474a42748e47a94e9da45a49249198e9d246e562c68c9212b0d759ac93e52e9a5d261aac19d8331db25cf2a1dc5652875575eac595d69dcf1574a244f5da5b63cdab64c1470bf25b2282bcc1911ea489482b93b8ae7b31fc6408f0d06ee0dbcb9e53eb91e6300c9f54fefa45a31cc91892191e6f48dca47963ba41e430eac594759ea6575e68c9239a41a48427d4d1ff19163ea279fcc891e7d52d6a5a9238a77b52d46845421a84248e2781cc79191d48b663b922ca43331dc6474f579eae486290dcf572435483e6a6920ea423353490851eba3d63c0c9de8b0b240e575c5a195a12cd655bcb1f8c77191a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6840cf8efeabfb57f4483570791e21b6c2f890132ac64f04783959320a641ecac4d12121914e36aa7938ca4bb4b6ca47939c9b33615477688ef0dde19bcc3288eb289e17ec47b8eb3292a23b42b292a71b32129c67d8c6b18ae29a490a8b3b246a62245bd8f4125fe59ac82b8fbb1fda48a4690966316022bbc903929f183223d45a1925d288e1d14ac48c05071e3b4c7fc956f180a23dc9e98fed18d623b42238c57183223d418083a13172556c9ee970721d6553ca0398bd19ca3b24b1f8c0d2bba417496d8c23169e4d8c91996572c86561c62f960530c14976c2a8eed11de1bbc337986524ba23aca2785fb1f2633ec2b28eb3292a23b49538d99074231ac62b8a69242a2cec91a988916f63d0497f966b20ae3eec47b8fed24523484b3186e128ae2c045779207253e306447a8b4306020e3caad98b9070e4f74c5e931b25b65c1c672923320062064409880d0b0a30145488c0d184644c491b920f1ea648449068d192b165bdc6398c5f2126595c95191f2a00731ac62b8a69242a2cec91a98891e824bfcb3590571f7623dc7f6922916862c04577920711d60e84180955b071e62e49ee98bd26364b6cb838ce524664f4c37088ed088e615460c88f5200644b453d9641246e483c7a99211241a3464ac596f718e6317c8498f4723e61264aee97ad1fc23b246fc8ec2b0c331cc92496f51e7e562ca5a5131a8de42047df913112115c1e47683b904be040ca25904d2e0d366625391129b83371c9cc8dc09d673bb4475856530aa315c47b8c1911ea2cec53498891686485491a92ff24362c0447788f31806438440c87453152487c9128c6b1f763fb49148eb311da2bbc90384a916f659ac93e8d99095223bc47a985511d63bb42b288f310321d1475988ed11ee62a4180949b0dde19bca70929f0742618404695dd27b241448b591d904f6603c9fc8f792d363b7407e8ff9265a567cb6c586191ea615477688eb0aca12a4337945711de598c37088f30e8a2064b7c86ef289e17ec7c988112c826184c5488f71fda31ac62b8a69242a2cec91a988925fe2decb35927d25b63acc476921b1806487c60c90e1244a3eec9148d212fb23d1c841970d18be4924b7a8c731e7e3bdc25394b519f65a0a6ccc8f116a202345ac8d992106317c7f68c6b25b631ccb7b8ef7060223c424c98192bba129c6908b3b074259dcb0993dd2b2a5c349248f3f20a24a64764980f2cce52d467d96829d6f5be4c3086751d6d5b664cc93409d6723cc47586db0be213b443f8e8120163acc993983ea39f2cec534988916862d6447591cf1caa395cbe596d8a39f2cecc448b4316b22c0490388ef21d2473c79e56d9a14e5b6279ecf3d30a65aa26e0cdc71eb64bf487496429ddb23dc47788eb1dda5e7447b84a916f6370447583011dda0e3cbeb84a512c2128c47786ef0cde3ef4a7091292f6e23b422394b127a60c041d0981b015e02a405f9121293e476407b905d30da0d441aa8f7928a6114cb3757b7960229a4577920711da111ca588d2111ee3fb462b9215167648d4c448f4125fe59ac82b8fbb18d648a4180838f2f6e4f4c64a8c1911ea2d0c53d83a13036556c05780a922424f74a4f95dd01ee4174c5e986d169e3d1ca29912726c63b3498d84532126067c76e8eff2ce6317ca5e80b3249e0aec54797fe9b8323ac47b8eed0952129cc2a88ef22265e72927d2db291e3bdc924924f18e651dc928579d91e20c041c797d727a62584c0d808d015e448482f95dd20a623b436d85f131953c2660c8c0531122d0c5ac9551181a308c47a8b0111de595cb409895217161be29d85a130dd55f65808a69240e2d444788b7b167623bc475911720265654abe4f81abbe3e028fdcc19180a303461188f1200a2d4447a8b3b21265a046ffcdff2b29444e33797690f8a444a928ccf1277a33ec8699250a2276284b4d4eed992a23dc7f68c571dda23c480284a916f62cec534988916862d445ac95512106317c8898c6b18e651dc90a923525fe59ac93e96d11e82415c7dd922b291e3bdc24c830111de615447a88f31a42129c58088eb07420234828934f2cee584c9ee91fb23b2584c8288aed2bba4a648b59121301e55ec81d831f063a3c2457794c52f2d47ee90391fb2b2a29ecb869013249223b492795dd253233c48b593bd301e599ca5a51fb98ae23c48028b3b14d262245a18b5116b255448418c5f18e651dc90a923525fe59ac93e96d11e82415c7dd922b291e3bdc47a88f321c2300cc2a8c19160223ac90395952e1a49248fd8e551cae429c67d979ca227315c5349215167648d4c4492ff09522decb35927d11e240145a18b5116b255448418c5f11ee3fb4b688f4120ae3eec9158c95291e3bdc477985511ea23cc69088eb2df2438460184a718322c04aba8fc32f2e57b44768aef14f6481c8b3970d249651dc8898e551cae429c67d979ca22723d469090e118322c0467d96832f3a52d4a349406af3b5a0c91d94b524a262acbce516791e240145a88b3b14d223acaca95871e6b4bb47a891cf1cae429aaf6c4a90ab21bd488395b30a824af42c0986ea3f7485459d923531124bfcb35927d16862d64aa8908318be31cc7818f4120ae3eec916948f1dee47ec927946919e2501ca3a57978db617c4276887f289e4e6c7f985c92f2d3bb647b985511de23d447588f32df2) (ReplayFast.packedGroup 6 0x23cc84198a918be325467d973ca34f306459d8a6931122d0c90a923525fe5a245a88b5911e2401447588f51b3223ec2548b7b2aa24b0c90d921d20ae23e421f83b91f9a339c76c8d2111de023424c8cfb234e33ec4788499011a23ac6cc83a118d623ec47c843f09520ee42528ed911de423ca7384a30be217fc2fd85fd27463c04ae997d12b7a4a0c2ac898114f63cba8d3c8f32df22584a738f370bf6388c64a93a32a6a574c1f392faa4332cec96d921918fe32049858c73101643a48d38c5ea8871ef494d55bda89e17fc476843f020644a494f94ef289600e482f95bd28863b34709825b0622608cb014ed99db2129c47d4ed99db2366445888ef11e21264a3c90cd2a0537fe60c8b3b31122d0c90a923525fe5a245a88b5911e24014aa892c311ea2c046ff88eea34f56548494f2f91f23f346738a69242a2cec91a988925fe486c5a19689243a415c5a88b5911e2401469088fb11d623d460c8b0111de2dec9e09551192a4b0c7459229246248dc9078f532422483468c958b291e4b6c6ffd31b248e3154841933730aa37fc8494ed99db223e447786ed0dee1bd47838a69242a2cec91a988925fe486c5a19689243a415c5a88b5911e223ec47588f51b320e840468f2f094e592483b83b9219a0434a819071114e22b4afd91a70fea1fcc67d93cf035e55cc6fa8fb725724994826827111e63e94b5353cf9b3243cc47c8fcd11d623d447888fb094a129c67388ef131a1bd47838a69242a2cec91a988925fe486c5a19689243a415c5a88b59200a348460c8b7b2aa24b0c74593cf0db6260447681032f025d6c62a88f3210658fc62f98a9192a5cf29e7cc19167629a4c448b43242a48d497f968916a22d64478900516f65544961921b243a415c47a8e8b1b3243cc47c8fcd11d623ec25284a7011a339c47786f514f626347838d211602447c9e098932192325487588ed15da445c9039595181e308cb2b92472e7a31849e79184a34f3c1c478808d2c9223ec47c88f5094e0e8467386f5200a469c47c83b929621b6c476810325f645a4204904d07de40ecbdf8ddf292d469e2548c1911ea2decaa892c31d1631ac0868fcd131a1bd47838d210d8a4f04a408c95219254e4b1e8c5524524c6c91892db291e50849078f532422483468c8cfb2b154f3e7f1970ca1d723e41dc810325f650f487593ce9db323ec25488ef11ea3b64310888918322cec53498891686485491a92ff2d1223c48028b5116b21bd453d88eb20b640e4b5492c329f24c0458090b916f656546078c232cae491c90d921d20ae3a2c27a8e5111f21bb44c686f71e0e348447d8d9907423cbc2539479219a540c45388ad121216bc3cd91a72b0a139c27493d511da2bbc4798c5502064414bad8c5f0aca47fa8c2c8f1200a2d4459d8c5f18c231548c292d89db323d447888ef11d613d476c8e5111f21bb44c686f71e0e23ec6cc83a1011a3cbc253964920ee3bd4a4391c511da39cc3268e7729fe0ee4866950320e2229c45692fb287a24241f496c51036443c0d9814122d61fcc81b55e391e2126404683a129fa5efcaa295e3268947fe64a8c05249a3c0ca4788f319ce23e4a40969718aa47fc90b90ab19e24ef49928fcd021a5084a0093cca1d708948754f2f8936125483b55f1ab2653f478388b111e20e8404695f106260c041868f1f20a63b44c4d8fc320463cbaaf8c8f1011a0e84b0990532be1540e37a8f072f923c0418983a1011a51e4b098e13021a448486497efafde624ab4cc8f1093202c447888ef07420234b4c9502a07b113437a8f0711e20e840468499211e51e48b4903d021a433482f8ecd224200e473e8dbb224d37d647881af09323edc6fa907ea0a723c404690532b115a6677a9699206158b69589344af5f0e8413d97af263a4424c07575b91da23c4aee88f9087a02348479121219249940d9905f2eb64a64b16526591f210f447883b92aba3d92875c22701ba4b428c2d33715d95d2e3db974aaa9f492c92490ab1e06523c77b924f24a231fc640930b2bce202caa793dd242d4436aca9605249d509e9258f03291e509c879922b28ee4432a13cc6b2d82492491890ab28eb33bca3a510da4625d9aa8ccf03291e3fbca8c910ca0bb579c9ee4fa994f63ea2c29d05b30a53ede11980b1219148f653d8a6911d64b6c90c8c7318be48f4849589594f623e41dc8c19167629a44759093312a47cc611905b1fc6303476e97d1180a41c471a4fe391f210f4a348fe11fc65dda91ed23d23e53ea679f8fa91fc258f2c4acc19312a23d2bf5cf752fd63b3a71acf6d1c6962568499657312a47ca729cfe123e55bceb798e531f6d474e47c8489087a4c22c2ac8f90772122490390b915da51a47f0843f1f055d56479872910fe5d526ccc8fb2fc2366447d4ef38742023482888f3071e1264a3c90cd021a3b2413b82531de63872776c5590dea61ba79aca6911d63cd4b21567d960229a490388f1200a2d4459d967d11dd3aceb4194b49b333664c328eb31dda615447a88ef23a623aab3ed1672cf9474e4788499011a23dc9e9829f071e62e4252905106020e84b8388ed088e5774251929922423b24c0780392076474c82e91d311da23dcc549427230a38c495890eb0e9e4992875d8a91da223dc25183a106023f0caf693c1296243ac03c93e326ce57f282ecec30692)) (q (ReplayFast.packedGroup 6 0x4352875cce711f2306459d8a6931122d0c90a923525fe5a24478900516a22d64580955d15da481c47788ed222e590cb5492c32436487482b88eb0db6348447d90eb11e2023447588f518d6339c47c8c19167629a4c448b43242a48d497f9689200a2d445ac8b012aba2bb490388ef11da445cb2196a92586486c90e90571d161b6c69088fb1f9a56f424c908f1e0e1bd4a3c8a7b219a04348908fe32a7253649408c5524ca57a4849931b035e48ac96d8c5f278248cc6398c952dee51dca3a50eb99f63f3425493c1192a3cda93ac4a92735557676c88eb11ea3664477955d1162211442193b524ea2c0453488eb11de23d46cc88f111f612a48758ed92aba211442193b51ffe2bbc90388b118322cecc448b43242a48d497f968916a22d648028b7b2aa24b0c90d921d20ae3a2c71187b129ce3c1494d87f7211949d647996f910421ca49d493a30a4e42343ef808f0fde5bfe1d096fe9c4723ec22388f5053e23c4254884510864ed47ff84a519f622c460c92c316f6544c6908c6b0742023424c94e7094656cc7bb92a7253e17f4711929b180a47ec9d18ed30a4e3034b6090c124c600e4c078df924ea3b0c9418ce518aa48cc62f8c732dee562c91d920f1ea648449068d191a1e3444b3383e71092596c8d7555d98322cec53498891686485491a92ff2d122d445ac88f1200a23ac47a8d9911f612a45bd95512586486c90e90571d16348447c8ce72aba43cc8b48d992aba43cc47d88f9087e23ac0818ce721d6306459d8a6931122d0c90a923525fe5a245a88b5911e2401447a84a916f65544961921b243a415c7458ed92a26348458088ef2f56315498d94e70be217fc577920719f657747e68efb233623ac2ac856514f632548b391612e79466ead9929f29de512c01c8f24a2d323cc84198a9248e325425297811f9a315462f8cfb2e793c964788f1f0932423c764905f2d623c92aaec8fb11f210fc4758d990206339c8758c19167629a4c448b43242a48d497f968916a22d64478900511ea12a45bd955125863b64a89921b243a415c69088ef07420234aae88f32df22584a7384a50be217ec71193a32abe5e047e6849919f63cdc64a8565070a54d475b8745253e476413d83e722d2466cc6392fb278a4ac4b63555d91e2023447588f51b3231ac47d88f9087e040c67390eb18322cec53498891686485491a92ff2d122d445ac900509522decaa892c32436487482b8e8b1db2544c6908b0111de0a7cbd58c55263648b4a7385f10bfe388c5779207243248cc67d8fcd0932423c91b920f1ea648449068d192b16523c64a85651fca54d494f94ef07ee512c01c955d20be457a875ced91b3223d447788eb21d622c44228843276a55fc3d88f052866306459d8a6931122d0c90a923525fe5a245a88b5911e2401447588f51b3223ec2548b7b2aa24b0c90d921d20ae3a2cabf88ef16023b648758843108a26349cd8aef240e1bd453d9167181e59ec92386ed276a1b1437086f70f6222c478288c52bf62584aee8d21088e3bcaa19c8f310421ca48cb93a89de71ec44588f0521e6211442193b519f63c1ca8988f1011a1fdc3f6908d24ce4ea47688c051de63c7ca1988552aaa4d12a19d605268a339463092b1109250cc9ca8d112242417cb9e9187192955fe47888fb1db243ac475884510864ed467d88ef0dea29ec4c68c19167629a4c448b43242a48d497f968916a22d6480288f51b3212a45bd95512586486c90e90571d1634845808c6b0742023424c9479021a3ddc4798c051e123034b609263273655fc577967d18c25bd46398ef72b7e211442183a111e202347bb88f3093251e408688b10dea040c42a903d22d2384c8118ec306264d12adfcce52b1648ec9078f532422483468c8d1b1a1e344498798ab1a0621c4a00909b214e56fca3d4f7791625be4410872927524e8c29396fea1d7306459d8a6931122d0c90a923525fe5a245a88b5911e2401447588f51b3223ec2548b7b2aa24b0c90d921d20ae3a2c69088f919ce43ac4799083248e1294bc08fcd18aa317c7bb90f33152325467d973c9eef23c447d88eb11ea366447c8fcd18322cec53498891686485491a92ff2d122d445ac900509522decaa892c311e6339c47786f51e0e486c90e90571a420e84046849928f2043467d8f37192a15941c283871e263ddc72e97eea1d723ec14f88f9087e040c47786f51e0e3b64a8988f10742023425295dd1df6126484794792242043492a989320fe3b3487580dd20be4d9c23f848530fe617a8d3c82125ee37aa76cc8fb094e3b6447d88eb1b3223bc8d394439162539cc0994431e01469e76c88fb11d623bc8d388ed0be2539aadec8eb11de23ec2f894e6a557159495551a791f23f3467388eb11ea366447888fb094a29a490a8b3b246a622497f921b16865a2490e905716a22d648028d2109525e045bd8c552aa23eec98d91a721e656f45349215167648d4c4492ff24362d0cb44921d20ae23c447d88eb1b321294bc08c551f762d445ac900509522decaa8931b234e1ec447c843f2bba0ee47e68ce71db2348458088ef053e45fcc4294e72f92574c2f885fb0bfa388cb01904f25f633ec57784532562448420383e9240e43cc2548b7b11ea0e8471f87f70fea1fcca638f2f29b646f2797c8f5192a55ecb9e8f1f18be39c47d291faab7b) (q (ReplayFast.packedGroup 6 0x48648fd938d192a5d2caf8956311d623d46cc8ed90cee19d44778c191a4249d463595932b4e53f447888fb09522dec9728c5514d22cec5a8900521aa62245a19215246a4bfcb44931b2586486c90e90571d1648b467d8e4b180a5774af0921923f64e3464a974b14f6317c6398b011e2659f477b924924a231fc640930b2802202c99490e91ca24c3c7d48eb2a4a3306447a8a6911d63cfcb419251296a343c688930f315621c484d90a72405558e57785f12ac54e36a478ef718be2cec9c69683296a4c3cc55940121364432af0d5a7116219d458088ef14d223ac9038aef0db617c48098a7b2be242e43638a910ac24ed42bb857527465782725c8f12bba22c4b7c87292752499c9d18e4b04f65ebcaf152e5811a0e8482893d31d86430494c980ea71b2cec62f8c7328ee42ac63f8c8126164924405938c9e2723ac47a8d9911f612a45bd8ed90cea19dca4796f5192a59f4ba58a7aa4eb306459d8a6931122d0c90a923525fe5a2447588f51b3223ec5a888f1200a3b6486a92c32436487482b8e8b0cea19dc6908b0111de23e4673927511e6420cb7c9247274633ec7e68f1321e6547464a973d18be318462a970d266e23b45769117240e43acaca4f1391f223ac47788f51b323b6493a88f31f9a19dc33a93a90e3633ec5348b3b11f62d44478900521aa300c60690c51042420c6738c1931122d0c90a923525fe5a24961921b243a415c74595931a422c0463596c124c63cdcad39233192a53f491b85652e963c4c9078a7b1ea648449068d192b165bd4b8692e511e212948028b51167612a4bc08b7b18aa561c62f903918e63f84af496f6a5cb23b457691170be24b9490387732b2a5a645bd50eb89522dea93acce711f2306459d8a6931122d0c90a923525fe5a2447588f51b3223ec5a888f1200a3b6486a92c32436487482b8e8b0cea19dc6908b0111de10f493a90eb2a26225c879951d1f9a12a464a8b7b22f223b457691172026481c53d95951bfe424ca108c0521c233ecb9e8c5f230a476c62a542191d623d46cc8ed90cee19d493a889721d6547464a8ce718322cec53498891686485491a92ff2d1223ec5a888f1200a4354961921b243a415c74584a916f623bc8bc88ed202629ec6ff911716022bb49039595212623e47e68d212afa3184a109426a3b751a47f091daa2f323ac47a8d9911f629a459d8b5111e2401476c90d509522dec33b867524ea225c875951d192a23e47e690f31126339c60c98891686485491a92ff2d124b0c90d921d20ae3a2c69088ef22f2315498d9301202629ec67d973d18be424c78495872072416c7f18edd1c694c065348b3b11d623d46cc88fb16a223c48028ed921aa62245a19215246a4bfcb4488ef0cea19dc8bc8c55263612a45bd9275112e43aca8e8c9511f23f34879889319ce3064961921b243a415c7458d2116022bbc9038cfb2e7a317c84991fb2b2a4c049768e34a1ab62245a18b592aa212a45bd555d91da2bb488b960aa4eb339c47c8ed90cea19dc5349215167648d4c4492ff24362d0cb44921d20ae2d445ac88f1200a348447d8d99183223d458088ef11d612a45bd955125863a2c87587b12a3a32547e692f5180a3034611927511d623bc47a8d991db219dc33a90eb0f624bd447c8fcd2a3a32548798c19167629a4c448b43242a48d497f968916a22d64478900511f612a45bd95512586486c90e90571d16339c6908b0122f2315498d8cfb2ab949d64768aed222e404cabe91f718c2491ca139421af3a3152aaed73d18be47ec7849281a40e29ec8098aeea5eb4ea439a92f4a1d7306459d8a6931122d0c90a923525fe5a245a88b5911e2401447588f511f612a45bd95512586486c90e90571d16339c47c8ed92b26348458088ef18d63f34ad394fd1fc643ac47d8ed92b26569ca7e8fe311f223ac47a8d99211e0ee4478808d18322cec53498891686485491a92ff2d122d445ac900509522decaa892c32436487482b8e8b087a2c0447781031df64a0457790132e0e29ec64a90b92ab94a066358c19167629a4c448b43242a48d497f968916a22d64478900511d623d46cc88fb09522decaa892c32436487482b8e8b11de3b6433a867722f2315498d922d11f20ee421e81031df6564cad394fd1fc63f3404683a1094a128c6738d211602481c90c92332aba32541c2974b23b229ec9cb8ea12502424cb7a9421241e3d4c908920d1a3233ecac550eb91da2bb488b9013240e29ecaca8dff1d42303c849922d24c65bd49199421241e3d4c908920d1a3233ecac5555d98d645e462a931b245a339c60c9219246623e47e68d21291e50849078f532422483468c8cfb2b1554762b288172a395a66ac986bd2d313b6647d84a71db223ec47588ef2aba23b42f890eb108a210c93a50eb98322cec53498891686485491a92ff2d1223c48028b5116b22c04aae8aed240e23bc47691172c865aa4961921b243a415c47a8e8b11d6348447d8d9911f2339c87590f321aa366487590f319ce23e460c8b3b14d262245a19215246a4bfcb4488f1200a2d445ac8b012aba2bb490388ef11da445cb2196a92586486c90e905711ea3a2c2f888eb0db6348447d829f1f9a12a49db8b7b20264f04aca8a7b192a424c6ff8cfb2e7a317c1d0969718a9435647990833152491c64a8cfb1f9a12a45bd973d2b2a) (ReplayFast.packedGroup 6 0x23ac6cc810319ce3c2c6018c1914d2485459d923531124bfc47a84a916f659acab788ef11e65be476c86ef0cde539c2fd93a3160250ec57792070bfe2584870921b243e48944108d21168639b41d08fcd0772619c67d8f37192a1594b3183850e8a515c94f86e129de512cb3698c725f65fc48388fd71e095bfe04796fea2ff1574bd5d08d011e3dda99bcc5f18c23154b8693371e8d3c2e76c866f11f623ac47a8d991e161ec446697ab094e45fabd5c8ef0dde13f42ac976d0a8a20ecc37987125c216942ec86a11d2e1ab4444888b30ee56ca8bfced91e16233447788eb11ea3664af787b121e619bc3778d2111f6306459d8a6931122d0c90a923525fe2c0453d84a92876128c25294e722fe2dec8898f0511da2bbc2ff85fb2a263d04b3588f919ce41c42239207221e5474bd58cfb20ae040c7e692fb1cda557c2298c9518aa3bec20396af25863a2c98d973d18be625458b96cf2c62186c8458e5726bd62de45898b69e1723ec2538ed90cde23ec6cc88ef11d63c2c8d5855923ba12a4c099106a6bf306447a8b0111de29a447590932cae47cc61195df181a30148628f63275146ae6cc8f0b116233ec63588fb11d623d414f8ed90cde23bc3778d2118322cec53498891686485491a92ff160229ec1d084a92876510ca738b7b302623b45779513108a17f4a2d8f412cd65a6c9da92072746415c293908d2252515c73695171e0a023c34991ab0dc24b0c74588c71eee2d3c9af8f4716ce57ec6028f0925625814b6092472dfe318440b881b0b0a31cc64a942315225464aa78ce504be3152785ccfb18d63b6433788ef0dde348447d88eb11ea366459d8a6931122d0c90a923525fe2c0447c8ce7087a423c1dc8fcd1e1615648ee84a92876128c25295b316f638447d1974b11da2bbca5894ef1e8259ac64a81032f56481ca29803920ae3bec62a96511f7648a49189237241e3d4c908920d1a32562ca4792db26364164c5e95dd20be4f74aa18f1f2d613c2e47c8fcd11f60ee421e8ce719f631ac4758d99053e3b6433788ef0dde348460c8b3b14d262245a19215246a4bfc58084a92876128c25294e716f623b457785ff0bf617f4c338f412cd6040cbd592072746415c62a8e6d1f764c6c9168f0b15de31ac59d92db247a5f049414f0ba46648dc9078f532422483468c958b291e32542b29663253e514cb288f0b102e23e41dc843d011a1264aee95352a860f9c0d98d9f318e3bbc97d4f0badee3d1c7854e6d94f662f47368a91151e51a4a2690e8a15731ac62f8c7328ee42ac98595e724924f747505543a11e550ca77527598d631cca8c4ed99db2129c47d4ed99db219d433b959311f6366447a88ef11d649d4725927514d22cec47588f511f62d4447890051db24354ac98c19160223bc972942f180a3034611968111da2bb488b92072afa47ecb2b91f716f630bc61891f51f92156437a986f295640eca42557d91d623bc47a8ed925ca366433b86750f62547447d957d2f3a3152abecc19167629a4c448b43242a48d497f968911d623d46cc88fb16a223c48028ed921aa4b0c90d921d20ae3a2c97290f3248e48acb408aed11da23bc93a942f180a19dc33a87b12a3a32546908c5f2da2523c77b9767249612a4abe4e4b91e65d54a178e4b11d95a0660c8a69167623ac47a88fb16a223c48028ed921aa23bc93a92e5285e30146068c2309525a0460c8b3b14d262245a19215246a4bfcb4488eb11ea366447d8b5111e2401476c90d52586486c90e90571d164b9487988ef0cee19d43d8951d2f3a315498d922b2b26569ca7e84a916f6111c93a942f180a33ec64a84a51a42317cb3e96d115de523c2f890131dee29ecbb3924b209a564c47888ef23ea3f2484d9329313618fc9959292a09b5814ac3903915222a3ca348fe1289a03a407394071d9a5cf41388ce502060ee4826825b1f56585c1ee567d960229a490388eb11de23ec47a8d991db219dc33a92e50f625474bce8c5518be348493a8c9518322cecc448b43242a48d497f968916a223c480290d52586491c87996d1291e486c90e90571d1648ac77b9767249622c4a6495a709522dec67d95932cfa29ec2ac86f530de3e04a7e88f12bba47d47e494f920fe582406180cb2e7a39c47928ce4ad032dec60c88f5160223bc53488eb1e124a04b40542f8cea19dcbb7d57527515d9e87994772ecd4b9693a8a69167623ac47a8d9911f62d4447890051db2435433a86772b26306458088ef011a569ca7e92e511da2bb4903976f180a3034611942f11e202349e984a906026064b83979ca85f3154a178c951e0647ecb2b957316f53c0e60c8b3b14d262245a19215246a4bfcb4488eb11ea366447d8b5111e2401476c90d5258623bc33b867524ea0234972976f180a31ac90d921d20ae3a2c923922d19f623b457695932b4e53f46908c5f1e0612a4abe4f0398e63c0ca478ef7249e4924a0090ab261e3acaa17c8f1011a0e8445887b7102e5d2ca178ecb1e523b5c8119707046637d2bb7d09511da22c4b7c88210e5221fc86284ed27465bfcbb7852d2fd555ce119957326514b9676c95932b4e53f4635927518322cec53498891686485491a92ff2d1223ac47a8d9911f62d44478900521aa4b0c90d921d20ae3a2c33a86771a4223bc25495dd16f64b9462a931b245a33ec7258c052bc2)))) (q (q (ReplayFast.packedGroup 6 0x13b447c88f709120ee41d08fa12a424ac48c9958d22ea3e3c85997e89caf395ca8751b5ad725d3425488ed11d65ae49f988f711e649dc85a88f908be0ee488789610db613b4b008e6191f212241dc88eb07423e847309521236a4ac4c649146b15b0144476845f022a08dc9f698ad24d65f7a859ceab29ad574647584ed27e654048da91b12f12451c07280e72ba14bce47c88f726760e8c22f88f311da3e2447586db09da12241dc83011f4209e4c0295212e364ac487f919324ae1d0cac691751f1e03ecbf48ed30aba4bcc8da8f79228d42d625488eb11da1b6c47984ed11f223dc24496b908be0ee493b948101520e0c1bd8feb216a472c213971d28ca368476b825711e24ea4a9e90b33166045497550b5895223b447594812d721b6c47c93f306f623dc244974d312e42d4b0091211cc20444c4f5733967629a45768f4d168623b447593992e6662f2876d27d1eb95cb691996f72739605e3e59816af4f23ac2ac86db2792547c7e197a6ae73051c8e597389b3b08dc0468d9d2e5a43b2b17d62f217147564758821238654847ed90690e464752c61c6eb31853cce8419540ac574e649f5537991e623ac47684ed26f158bec48962eb0f30ffcc3c83faadd7306c6019709181a308c53d8b3b14d25bacb1594691ea158ae59d8a691e9a2d0c5ac8c0311e623d4475962b2cae3d4479996feb0a73254b294f5b91f65c74c4656539bae594a78dc8f508ca013c1568f1aa62b23e421e9776a4ef5ae447a80512f2623ea9c3d38724de19bc378927728a54e6659d8aed1e9a2d0c476937f1e8a55449cc982f967662f4aa897cb2a1d5dc647b830109125dc4c178ecca27f20d43e0913ea3eb595cbf191f51e664804b65562b983658ac98a96eaa32723dc244807906ae0c048c94f4b967629ec7a58b43169e2d644788a69242a48d497f88eb1b8e3d6cc298f50b183485459d923514f63d2c97f8b432d4a371cc608f44ae132cec53d8f4b16862d6453497092aa258ac76f93631fc23d42b52cb3b2d4a38eab84cf4b168629a44758b592aa258acc489708ad2b0e8cb4a4f159e2a4df2a70d4e12d4623eaafbd5f711e54ffe91a921aab8b4424ae290c0a9ab23cc47c848904be53549ff8dfd22295ae647d96b9094e23f2b5cd6b91db223ec7be88f8a0db370c83654758cde1bbca7356b9ad7223e476c88ef11d623c433786ef1f2a23eca2788ed23960aacb51c45d2a5137064778b3b242a48d4c4492ff169e2d0c5ac88f111da2c0457792071b82306cab79059181a308cb5195a49b3333ec7ae52e791de2cec90a923531124bfc5a78b4316b223c44768b0115de481c6e08c1b2ade486c90e96071f7641649738c0d25b6308ca478d9928e9594e60692db1846523cb2b965328e95e2e60d8f35169e2bbc4768a7b1db22cec5348f472f16513463058c5ada25bdca3a568b967629a4c448b4316b23b6458088ef11d641cc9b58f332d16631472a95b8a4c356947ae92611fdd5ae625488fa9cc7300c6068c231cc5451e95892870fa2464ac59d8b3228d529ea5396b91d99522e47584ed0db620646d08feb1d02522a731d6d72cae398c8f954a781be529a7e4cb3b14d223acb028fc91e663b74a5f9686af173034bc5511191d6157c888578b9836308cbc556ffadfe5a2a7e7cfcf296e242298ec3a304f24c72bc8c3130f624f6ac5bcb3b2dae62dcb2b58778efa1de440858b7a3ea3cccc5b4f6f905620cc2b28f6f30ee1bb436356ff9caa429a7e4cb3b2c0a47d47e4932926c65bfaa26cb01289a23ba973d63f26da47d47e493632aa146ce47591b325ce5e42aaecb012aba23ba9accb0111de29a44768aef240e4d62a3ad22b28ee48c4a3a578b967629a447596572dd63ccc81c90a728d25e2ab7fd46921c962deb189594a0bb417496d4d9998e65a8c62f54efa14e439282ccb3b31122d0c58088ef11da2bbc9039058ad475bacb519656a6d741ccaea90f926d5631659d91f51f923ccc9b1963131895bce59d8a69240e590cb7988eaa89b58148fa8fc91e6658c49b1944d248955c68338f1ea89b2a445479469289a5a2ac3dd87b11d53cd64778b3b14f623b45a78b0114d22bbc903935931122d0c5ac88f111d65aa479a92fd20b655c28e7d891297e500279ac8ef16762bbc4768b0114d2481c79a988916862d64b549399239d4d66b2193591e695a8e8fa8f332d453c2e8fa8f332c613b6676c97e111f53b6647d84a711d623bc47a8ed91e1623cca778d992bde23343d896f90cde1bbc47d98b711f20ee4b7f84fd0ab25db42a2883b30de4b8499785d911da1a8421f8e971d3e557cc538f20adff23ac47788f51db23c2c47994ef1b3257bcb7c98b711f23f3467398a9192a43cc8708c1914d2485459d923531124bfc90d8c03243e489469088fb16862c04b7f85f111da2bbc9038cfb09522decb358e6d2ade420c8399247266e5cf2b7fc8eb11f623bc76c86ef0cde539a71dcdc71c763d6aa77c8fb094e23ac76c866f11f623bca77943b11d953be4758d991e1623cc41088ef11ea5be476c866f0dde23eca7385fb274653bc458872930265d149da85272dfe4232a77c8ef11ea23ac78588f32df2366447d8ed90dde19bca7385fb274617fc254882111f2040ca77855923ba441c775901b28ae4a7c862871b0dc24d047d88fd723c153be47d88f9087e) (ReplayFast.packedGroup 6 0x4fdc8798fcd27fe487c9dc86db14f6339c337945d2f1a51c43658b0319f622b44538c950dd61bcc90395fb1cae41cc6068c231c4e491cb9e8c5f29aa31529e8c8eb2d725644476901b11f623dc1c788f904be122421e845f07724f4414f93f72bee387c07d938f06123d84890804b1cf9535614f88f9087a0e3ca6a5011895223ea8fac08f29b5389e57688ed14f6389c8fa501b91f25ae496988ed11f612a4475901b315e23c493b959111f223ec21e96b920225e9c76b98291eb6045424c9738a0235ae447c959111ee097c1c790111bb55ce6b9c808b03665ee29e8c8f907724f42a16d42d1d41406e47d96b92b22406c47c829f1d75587e24d9648aad723e4b57956b2c3d406e47d96b92b2223e41dc84a911da23ac93b901b2fa20a7c21e845f27ee4e3c64a86db2e9a5804a328b032902606c2538cfb301a29a490a8b3b246a2bb47a692ff2d72564447c84a916f659ac7a088ed295e415c62a8fbb14f6481c72b931b211e0e847e68ce70f6243cc690988d1eb65cf4b078c5f02e22c54c4a580da11e0e8422f988d1eb66034b07831102e650fc99a57d191da23e41dc829f087a117c9fb938f09521b6c27688f70912097c1c7943927a25f448bd98b3202262347ad95ff094a128c184927f290254f4bca8e0d07de601498a93cb03a2070c8a891d3033a534c8ac501b853e10f447588ed0db61594ba683b908be19bc25493f70d89395e5348e569cfb39f41bf953cab23564447e84a711f5564647c96b925a65642b8ad71511e15646475959111da23ec25485590db6406cba696b8a7d74fac9475591ab2223eaa1fc083287e51f2ac8d7e12d7223e49699590ae53417cb945591a4ee23cc87095912d7223b4a578c19180629a490a8b3b27fe48d45768f4d25fe487c91288eb0db629ec47c8fcd19ce3484bbb974d0cde4e4cb5c97772e9a19bc6358d2124ee23cc870959111da52bc60c8c0314d2485459d93ff246a2bb47a692ff243e4894ba08c551f7623ac27688210db6407c22f88f9077229ec7e68ce7238654847c687232fda4a5c64a91d51fb656d4853937f094e41dc990849b280240ac90098c12ca643ac9cc5393b052051c9a88b7b28ba3254b358b03094e55bc9038cfb1e6e395e9cc94691cad3676890849920be3672bbbcd212d7223e4bbb9829028e472c253974d2b225ae447694af2e8231545349215167648d45768f4d25fe2decb35927d2eee23ac47992773152325487987b121c2306460193ff243e48947dd913d0db629ec47c8fcd19ce19bc9c99465289e56d43798cfb10f24084b15973caeef5644b5c88ed11f223ac479882124ee1b6c276901f23863e3494b91d50f6256d425393932e9940865488a8f0f62037c07285b320425ddc78788a72c595d0647c848911d649dcac883b911e65ae4ba096b92e9a23ac479927731523254ac890f30f62348487096b911da52bc60c8c0314d2485459d93ff246a2bb47a692ff243e489489e86db14f623e47e68ce70cde233488f87b111d623b436d88f31042470ca9087cf0fa25044ada951ea23f50e4c14814723964a2c5bd9601289e4e3c88f966b16061bccab79073094e47b4a5095b5114e33ec43c96f12732420c923973d18c258148f983a12cb15d06c4b830107425d04aad951b11e623ac47684ed1042470c7c78f8d2fd9546ea1c951b30523e0caff91cb2e3a52049c7980c9f1f0c041d0955b094a23cc47588ed09da208436d901f11f20ee48e1843b2a423e34bf492b10fa23e3ca8f917529026014ac65591ab2223e4b5c92d311ee46d418083a12ab65ae4ba6866f1fda23e4c4b8c6b180629a490a8b3b27fe48d45768f4d25fe487c47588ed0db6315c53d8fcd24ee23cc8708ce71a425d045bd966b27723eecb008b0330aa395c730814523964d44b8e84a722424e3c64a80892ca63c8c60c4e6194f623dc8da83010742556c47c96b92e822dec53488ed2e9a23ac36d96011606615472b8c571806485459d93ff246a2bb47a692ff243e59ac9dc8fbb1a4219bc7f6989718d6117c1dc8fcd24ee23cc8708ce7221e10ec25389612fca398447c88f709120ee447588f307423e84a9092b124ae10ec21a84a5060223b436d92f30aca5742730ce6118321594c294e61860223ac27693f31cc1395e59d8a6915da3d345a188ed317a395cb9957e5894a0e84180845f2242530408893a12fca02f48ec51b5ad725d3447596b924ee23cc25491b5084e472c9c788ed216a129c6908c5714d2485459d923515da3d3497f8b7b2cd662a464a86db21c258045818e6314d229ec47b88ed095223ac36d9601160661548da842728725ae48e5938f029242d42538d2118ae300c90a8b3b27fe48d45768f4d25fe487c5bd966b27723eec4799277315232545a188f91f9a339c1d1933b2cb25d64c5e8b4f181a4c0cb7996cd19f65ff2731cc1924fa29ec47b985511f212241dc951b2872052462b8c03242a2cec9ff92351e9a4bfc90f966b27723eec5a18fcd19ce625c7f683a12e3a5d64b2c980d169e62f47318f8326c6317ca34924d318957fe8e5938f11da36840a486db09da23e4244845f07723fac94594652b2623c408a97592bfe3b5c12b93a925d662ca8dac8f706025ae4ba688eb236a157447b88f324ee62a485a98052d72117c47689611f1223e41dc910f0946129425388ed0db6)) (q (ReplayFast.packedGroup 6 0x2c04a348fe108c60144a6f823726c15316aee905124d14d2647e84a92225601e47e88b30cce12a4be498072ab15c6699d985f1d9157b6b7c95751f8657b2c0ecc811e1a60743f097192f1d41eeb3584a916f54a7647688ef261a29a45778f4d1606481cb22973109522dea999d83b11fa23cc47586db266617c41d0929d20f623d4b7c975511ee0c04254896128ea4d2447894c5011a5f5c1c498cb015202bcc1b507ba66623ac47986db2e4221fc276983b11fa41ec47b88210e5245142548e310ac24d247fd92f72b3d38c647588f311ee208443f84ed0e524514740959ea0f74a7499985f111d660ec47e830128ea4f6c478529d91d623cc36d93332e4221fc276983b11fa4a7483d88eb266617c4c1d88fd28ea12a44798e310ac24d24aba92b69c6323ac99985f1307623f4a3a84a91b4223cc7f5976f256d41ee47a96f92aea3f0c778529d91e623ac47b882125394ade478808d05560e8413c845d093244e4a7e8e1ca53b60ec47e88f311d623dc71a929d11621ca43d8914521f64adc3f6856124ce5f1a6f5cf0711e637ac76f907a9de312a4bcb53499f865e5aa7bc45d07460aac02894df29ee04549a48ef09b5f23ac25490129c6b23dc3d888b11c694cce4779357307623f42548b7b266631ac477902914d2485458192e916762d0c47597551b5e325447b8fed21be4bfcb358c572436300c91393b91f7638c43378c19288a128c98683a1060223cc87086db094a36acaad8d2125a63394c578a7b2982594cb988db921722d647f08b4f09323b0aa60c8ef08be04dcb3390ad045e5304c02942a9b5f23bca22813709524ccc81488eb2eaa23dcc1d88fd1b5e23c433798992e5f014423183010aba1584beb94c51d964a5cb974daf91de01442318137046e36bcae3911b201e05740ad9582a88b23ac479983b11fa12a4baa88f716f64ccc63588ef205229a490a8b0325d22cec5a19445192a3fb486f92ff2cd6315c93e92db291e486c601922727723eec9148ef71c62348460c8aed240e0e8418090e119f65c74aad8b4f16b260bc84195412d063f34c559667280e33947f097cb19de418cc578a7a9c6323dcb8e88f0a88b0e8499984a911d65d5447b983b11fa0aaca228e953131511647b971d11e13a5636d88f309da52042ae85611f423a52c4cd8af09460aac1d088ef00a24004180955b04f2129433784630db656cc9f9928b2f9e433cc4c909d288a38c46db848f07e60b94bbf89072242381ca80533391de4ccc09b983b11fa49dc475987d11ea23ccaba84a908be5dee47786db11fa62847299297276a5dec7f9533391d623ccc1d88fd30fa23d493b84ed10fe12a4aba96caae3b23bc22f8237011a4144adb9821022a1264b8e949f03f608049995277a20623bac3ec8ef26ae12a4c1d88eb313a23acc1d84a930fa23f4479957510fe13b4b65587da20623bab1bce192322523c77b96831f9a339491d569391fa19bcc50926d2d25627647e88f32aea23bc09b845f00a245bc478866f3142394c94b93b52e5f513cb978ff29e1721fc27688fd2ed21f14b65d8a10db65b2c729574791de08dc8288e0b2e8d394e47e866f3142405a909c8eb1c224fb2773cee730714266479887f0e3a4262c5dc9a71e0952461849490aae30cf4ab8523ba3223864918948f2b1648ecc5d9212a1f723dc45890faa91b55e447988eb16b25c24a469550a94b3b2ca9dc8b10e524e8c29396e32a765292a5ad48f1dee5a0eb4194b49ffb23f445887b10fda3ff2888ca6916024442be1ca7b2f86394a8fed2151e9a437c8fe95a12cd64c0cb1f8f0b2e6d4446c2a8dfaac77317c91993192c75430e91b8c5f241e4c6486157e985563aeab8aca6911d631fc640930b2c7a202c87497149f3b308caeb517b863a0c6c8bd4dd999f6339c6ec90f32e7958be67d8fcd1e6d5ec647b93a325815c0e1839702abaf58fcaeb4e6f91d623dc70b8531104239bab9dd73b2cad53ae94b8ecb218a53aa739c8ed11d61b5c47b8e170a622084b7088b72eba4eb473997b0b07355d4c1c4f87aaea5be4a958fb92b9e4ea2c1dc4a711f5385e47b88211c2d3dd6475878b1eea4184c1d51bf827e46fab8ad05b2e6d4c666358fed263146fe8e5944eae4b3f848538edf2e4937ee534988911d637ecb228a91151e51a42d690e8a67f4cfc47657fba4965fea70ccfed2da146467f6922aac8f591c8c88e19237d46068c088eea81f23bc478866f0de2503cb8a8ef50426118c028941f04763e1a6dcca7b167629a44758db9317a58bcaa857218c7e173c2f89402b07f18fcc1f5181831601248c0572b91da1b6c479881910fe13b4b9597209d2b23cc476887f1d2a3e7438e97e8a8ff23ac47686db11e651fcbaa9111313a23d2888c8ed10fe23ac27691112c6e3e5ab65d72b2769628e59d8aed169e3d4447888ed31465b2a9add35b30f955e6b5c957911f95ae6b5c88f924ee4b4c4765277a4ee5ae49e888eb11f25644c5788f10932423c08a88fb311a5ce47ad5277895223eac06cef52c914f4647c93d125a65ae29e8d6b927a223ac476959111f25d3433786db11f662348e593b7271e60329e8c8f92d724f443d89277201a5d3293bc8fb2d725d34b5c88eb11f249dcac888ed202255e46908a69242a2cec91a8aed1e9a4bfc5bd966b203630149e894af183255bc14f843d08be) (q (ReplayFast.packedGroup 6 0x40a4477952b2e1e315c479933307424d84180955b1b3240a4874983b22d623d469090e118323fb46358a69242a2bbc7a690df243623b464a8c03298a4ccc62b983b11e645ac47a93611b3240a46908aef14d22c0490390e118320e84180955b1fda31ac90a8f4d21be486c64a8c0311d6343c6888fcd31564c3ca03887119ca591485398492b4229ec90f907b244a49f47dd92db2452523c91990c109522dea860cc952e6e420caa093bca98b584c87e921f2442489493e8fbb25b648a467d94b52a82420ca2084a916f55c3e47e84a930265c3a874caef14d22c0490388ef1e9a23b46fd964514f661248745613a1ee128c1d083012ab61264aee808d094a584ca6290c1269e503489092991b663b3481d810d01fa07ec1168eff034210448b84d9991e645ac47a90e118320e84c1d88fd2bc619bc9b08a69242a4ccc5778f4d21be486c4768c0311d62cec76c8b4325fe487c91284a916f63664b3586ef2df255bc69092d320e651d467285fb286e510cc09917f24cd50de64a8c6b1fda48a491884a916f643dc1d083012ab6315c93e92db291e4ef4aa090832f9633ec7ae4d99a66623b48b58ed909522dec60c88f311ea43846018a69242a2bbc7a690df24362cec97f921f244a117c252930d026e2d0c25183a126c20c04aad8c9530762c0c6d592072d4a55bc83991d723ca3394b988c0d210656946908d98af9704dca0396672f96603caa8985b286d479687b813723ca625cbcf980f1d91475e68790892cce42b40c5822f27f63bfc1f783ed23ad45ae1d093610602556cc1d88fd2bc619bc534921526662bbc7a690df243623b464a8c0311e623ac15584a92aa6117413c8b7b21fa489cb3593b922d61bbc6909475237e17ec2fe986719ca4e8c62b953b1f7622cc814971f2e1e2c0453d884319f6481c6fd984d2882593c9818f5d280e599c353980f293e3ed2a9dcc95055645ac22e88eb2bc660ec47e9333095251d4c338ce526c231ac7f68a69242a2bbc7a690df2436300c5bd92272aa643f4b3593b918ae3eec9149231169e2cec5a18b591a420e84180955b24f22c0482c9207181a4c0c96d948f277a5504b6b8e4f19f63d729d1c8fd104222c4a2193a324ce3c1424d953a9c9f501c7279380a4f30aac22e88fd11da12a4377866f28ea619c67291bf094612946908b7b04f2554c1d083012ab6325460180510c4e4004ac093af06a249e4aa89303291223b4a03966728564734b0c8dcd044a08bc8ac849b08461ac47da548999f63d728b5ca69242a4ccc5778f4d21be486c60184a916f6489c9b0955321fa59ac9dc8b4f08ba0aac1d083012ab623b464a983b11de2c0c8148137261a1294028920716765914b9896432002128c6068f2b26d65e3c9d7958725ba3484a948ce51b3147e647688ef1806303479593571fda31ac64a8c572c1a4b6ca478ef72a824b02bc7c8ef1a1e34448449667082e5e3c17591f89be722ac43d8df2a58334849698ce52779578e9b0983b11fa23cc47588f12bc61b5c33388b3205223bc96088f52df245ac47b97b10a6217ec42285cb29123d9c77a849927f945ae9b0933311da23c48288301011a0e8424c95dd2c2645aca7e9299301e54fa960d5e3307623f447888f311d64b049b0955311e14b0647b97912581578eaf19361266623b4c1d88fd11e63c7c47555e3a2063b6278fc8f127b6554caee82790626442478f88f7301e22c439495e2a77b33bc9de90d3241e33ec91c536194d248549998aef1e9a437c90d88ed192a60ec47e8c0311e623ac254896116f6489c9b0866f119a4d24bb488ef16061ec469087f10fc604dc986920711ee315c64096452b4259ac9dc8fbb27de1b5c84b8e6b2d3e33eca89856109c629ec22f92d3214a515c362966520f24d5c6728fdd1cce3c1c870911d28465c745a79441181a3cacaeb8c23217e30647aa805128d25c9435291c8a7df12a45bd8a69242a4ccc5778f4d21be23b4475983b26c24d24477930d1606481cb2295a12cd6300c47e97690f62315cb9893032436489c9dc8fbb11ee04dc3f88d21062623343378961192a117c9ab93ef169e4fd499988ed12c223acc1d9361269223f4bb483130f6223dc9f788ef26ae0e842548b7b14d22bbc7a6930d1606481cb228c0318ae5cc460684a3094a23cc028900125a6339471e96cd18be33ec7bf53f5a106317cacc970d19f658daacccb3b11da23bc9868aef14d22c0c903964311d6561cb798b6516ce29ec378976d2fe656640c593faa75f4ebc9fa818d08723b9271ecb3b11da23bc9868aef14d22c0c9038b4f2c862334ac396f316ca4ebc53d8e3d281d3dfe5a784a916f629a490a8f4d21be23ac9a48b03240e5914ad0966b11fa5da43d88c572e624c0c59d921b244e4ee47dd88f71a421f14c50866f0946129464a928f2476343c688930f2112492c43890a7275e439453d85590de23dfc83094e71d1e61c29f7c8ef08be04dc08a95dd3042401c82893ef293e3b24bbf903aa6c323c44b0933311da60ec47e88f311d64d84c0395dd011a440c76c845d1c3a23dc41088b10e521ec4b7190fb0fda5a84be395712df2499a70ec27911e21264a7e808d0742128c252896106023874bfa804706a20d5480082ef2352241c1168f64a6c3440c4775007811a12648035637a4965fecb1b4f4591ea2bbc47692071e8a) (ReplayFast.packedGroup 6 0x5c746d5805111e60e94abc976b04f24c346358c0314d2485458192e921be486c59d92ff243e2d0c22f8cfb05561294254978726ae5c6c8008b7b0e8a59ac9dc963b11e621fcbc9563b95de481cb218e412e6223dc62b8c0d1fda128caad8fbb2606475c9d791e524524b6cac38d212c75390647998b5214a468a861d58724665b34861573b98d623dc7f692db2452523c77b8cfb1eba4ef46878d11261e5cecaa0563bad9a3394b1d571daaf260ec99d95e311d623cc47e8df30aca2064476947f09da1b6c7d3887f213250a447b971d267655e447988ed10fe23acbc988eeae3b23d43a2900b223a526c9bc8fb31f82173c749971d252e609473c86531f7e471abc9c05104f2117c47982ab2f265c6c3a28e40abc7440c477579b9fc247c299dc8f3267623d4475979b2df260ec47e95e32b224b7c84393f111e21bbcae188f3267623d48708c19180629a490a90693112437c90d983b2bc65644bcd92df210e4fc487e921f244a23ac47e88f10dae0e8447c8fcd19f6339c64a83011a42556c2548b7b2c0259ac874956f2b55570e2549074a7e30e8447a88eb2df223f433386d7011a12649f886ef2b86625c37791bf11f210fc1dc83012a8a443c8ec957b07ce45eac4bc4a920e94fc624c808d074223d447596f911fa199c36b93f10932023425283a111f210fc1dc86672fba0c04c4b8ec323b20d44254896109465c7caac977320a60c7418d822d26114fc647b88b70a6212a4b8f955929021574ae68e4d0bf6513c78393f122ba49546f0507591ee14c445b86672ab2513c2ae85fb2b99378606a810d1ece37847468ecd20ea0c4c709508791e64cec47a90e1183229a490a90693112437c90d8c0309522dec913922511d6578cac8983b11fa199cbcd95590aba5c7c53d84a3094a23e496f843f07722c0464a908721ea52b4a1d94752d3623dc62b8aef314e1d0c8888fbb2abe114cad0966b1f9e5544a1c956b1ec647ba843c8f311d6578cac8983b11fa23e496f843f0772421c479933b11ea438460c8a69242a41a4c4490df2436300c2548b7b244e489458090a92cd655bc83988eb2bc65644c1d88fd0cce5e6caac971f14f6258447c92df087e0ee464a965f1f9e315c08183a106025bf4bb9508791ee2084298988f0f621fb48434f63962e58c430d8f629f9f420c62f8e8aadfb0c9cb7e4e8b98063064ab78c0d2106569447c8fcd1a423762b2fcb5122222d64a8552dfabc623e47e68cfb14d24854834988921be486c580979b11e64cec47a90e11832339c64a983b11fa300c47588ed15da445c2f892072c8a568490f922525be12a4a3a8b7b257e520c690965ea5bf23cc99d88f521c230646018a69242a41a4c4490df24365e6c476911716022bb490396452b42487c91288eb307623f4af195910cce4b7c53d85f109da5cd447c8fcd19f61b5c6738c95095251d4a738b7b29f636844788b51257e1bdca418d211ce655bc60690831d1656949478c5f2db7318462b970d0a624e2c89e91f12eba5b6c7e75069abc623e496995e32b225e6cc1d88fd0cce23ac476906911d660ec47e979b11da17c49c788f32bc6564499d95caa0d350ec47855cb8cce23b496f85f109da117c81488f50dae12a44b094e71b4218ccae58623238241a42e38f89275243140bb8ed70e6a46dc1d496b2af3723bcbcd95e325a623e2bcdca69242a23bc58192e921be486caf19591205223cc99d88f521c23064c1d8ce711f2325460188eb11da2bb4903979b09522584a568b7b2d3e23dc62b922714f64894c1a8d211f765684b35927d289233ec7e6928f18be420ca20982125d63b5cbac52ebb04223bc08a845f07721574a4084a3094a258447684ed0dae549c9da8ed50b8e3d848e0980525d6401c8f582072669512647e866724da40a44799449251641e48808feb202e4314a998fb91d56528499188af1152620abcdd10311dd4ceeaf188f9307623f499d979b055623aca3a986388ba619abcdd5e311f24524479983b2bc6564447586d72f3623bc15583a311ee12a447c933b2e9e23b427688fd2052233402884630cce49b425284a32cca52042ae83b91c165e24783938f259217e42fa92972646618c7558eb122763fd47c85149a5a623babc4c05107465e2406780d3229209e41a08402accb23f4333926d11e613b4477902905565124b32928b1fd6405cc318fb91dae3aac75894a12646433c45788a922764484c61574f8ab21b5c47e86670de256cabcdc8fd11de40a4bcd80510f625d3ca51533babc623c47be88f8a42723b41d182ab046e0144b5993233159382e70588ef24264cecc109684abc723acc1d95e31b3223dc47e88b111e6208439496e322d660ec99988ed2bc6366447b88fd11e64d84a62956111ea3b6462a90e1180629a490a8aef1e9a437c90d8b3b25fe487c60c92251f764c345a18b03240e5a9469088ed25a6339464a8c6b24fa48b49188dab18063064ab7930d167633ec2548b7b317a3034841926318be523c6399275261e59749de54c591ee22c447588210e525b8c81485312dc223bca9595ccaac323acc1d95e31b3223dc47e88b111e6208439496e32ac245ae47e866f0952604cb4d556191de118c155983b11fa366447b88b111d623cc41087292dc6578c337827926ae5c6cbaf95612e893666c1d88fd2bc619bc9b088eb1b32))))) (q (q (q (ReplayFast.packedGroup 6 0x588c193832306563ad489c81e52af63b3405a91d0ab2357b460d8c03225e2dec478900516a22cec53488eb2676564cabc88fd0366252c0d8959111f636bc6d1988916862d64aa88c0d184648549ff9227246a6164b3593b92ade4dac580926908ba5c646728cfb1a4232544799303316e23c4475933b2b2655e447e81b30362564447d95ed11e63bc476b9064b16f2bbc90398b718be4a3c91d8d0f1a2262ac987924b08365654b304da388ba49a4478811500a204dc11b8da329be0614a7b952d1c1215647d1924302be02047dc9019310a456aaf6d33b11e206c40d988fb24d211746d7971919ca33ec690959114d2485459d93ff180644bc5bd9227246a6164b3593b9200a2d4447e8c952af2564c47988eb2aea5be4af6979714f62bbcb848c0d1e565754c088c5726065d3458093592b0e5b3462f928f2476343c68898ab261e492c20d90e721c9604647e88210f6222c43949811317615748cb4daf94d2485459d93ff180644bc5bd9227246a6164b3593b911e623f447d95792b2223b46d78b5115da5c246068f2b2baa21fc47584ed0db63e5c2e48a7b212a5c8471a85f1273e445c1d1933b11e206c40d992691a42401464a959319f6117496e88ed0db613b431192130c4a3ffc76b8da30aba53aa96ecb012aba561cb6692dd1f9223cc47e95751de13f2660d8fc918c258dc62b88210f6222c439491452dda41247c88f39009a09d482f5591ae9a23ba881c8fd11ee20843d887291ffa62ea897c21f267562ee47e98bb225d4cee99d88fab0775504a5ad48f296a3bdc7e68ce527794cee475933b0aca60ec47e91032b22199cb8e84a92ab1440eb8e88eb267660ec881856511fa199c2549558a2075c74c1d88fd267623cc47591030cde1bbc95388f52df212a4a2785fb1f2656bc47992a711ea438460c8c0314d2485459d93ff246a23acb8e933b307623f4881949515de3d3497f921f244a3a0476c84a916f659acab790732ed631ac7f692290cde1594a2b8df30e8a2064b7c86ef289e17ec7c988112c8234841d0988b19f6584c9698b4f19ca5c24606908324c648cc91b920f1ea648449068d192b164c6462f8c5730265c148fa8f76ab5f23dcad79046a54f60ec47e91030cde4cec74088eb0aca5c7437792a711e60aaca5d983b2676440cbb583010556300c534921516764ffc91a88eb2e3a23f4a4a8aef1e9a4bfc90f83a10cde3a042b286ef18d6622c53d88f319f6554c22e955b04f22d3c7a593b93002300c534921516764ffc91a88eb2e3a4cecc1d88fd220652545778f4d25fe487cc45976b2aa63d2c9dc8b4f04f2117467d83011fda3a0425182ab074219bc2b286ef254e31ac53d88f31be6206487087452df23484a948ce509522decb319457289e5c242fd8c0d1f263cacaea9877102248a49fc87772c825a6c7208ff918ae58fc96d9233246e483c7a99211241a3464ac5931918be5b5c7a38051094a189c80093af2b02561c7a88a91151e160cad68edd3011600660d9801227255bc79a96672d1630342548b7b29c24fa4a2796eb1b823d1cbc58ce50bf6498ca268c732746315c74e54bb91ee411c39494bb21ba149cb779266a207440c74084a911d623ccc1d88fd2e3a4cec75b98031e3d440e8818ed8b00723cc47e881911ee1edc87d90470a4e22c42b2980311ee159447990470a4e19d46da94b910321edc87d87291be655943f293f91f864a6c84f88751edd600ec018f050e9a4ade3f394b89d6f3adc95b57a38cee3f0c94d8ed12f464a8275bc8eb267623ccc1d88fd1d0262a478f588b9d025c7499d983b11fa23cc475988b1d6e23f447995110cde459447b976b0aca49bc71282ab21ee4c1c22e8279008e0134062949f29523de407e8e0329853ade47a84a91d6d622eb8e933b11e623aca888e81307623f42548eb711ea622c47588f3267660ec47e971d1d0223c482884a309523adc47a82ab0aca0e9437a95112446554c252845d2bba20d4a97874b1f86397c708929f2782126495e85410b02167c8129009226e588c8d491211d92530c9fe918307ea058c86b588b91ee411c293988b1c9a44fc78f4e2591e612a475b516591fa1edc8b297049d0323ac479983b11fa5c7499d8565103223b484a84ed0db6525443f97210be2426474094291c4a23c4a4596d526b623d41108edf0e4a0e94b9582330cee529c9558da71bd55a9653488eb2d4a371c85c98912dbd59c64778237093259c2b8ec8ef2e3a40a4c1d933b11d623f447998a911ea199c9a893ed11e25dac47c97e911d660ec47e933b11e623bcb8e9029315223d4333935108be60f42b282ab1c8a4fb447888ed1e865992722c8fd20523f6489f8f431c8a3934bde93112a4e23e2b8ed71d11d623bc99d983b11fa578c33793512af2117c479975111e65e1c47a90e11832300c534921511de2c0c97490df24362cec97f921f244a5c7499d95e309522decb35956f20e655e4c1d976b094a36ac1d08745261a31ac47588fd0cde4d445a1845f19f63fb418084a32c26556c91491d7169e47946728d21291a30348419263246648dc9078f532422483468c958b26325bd462f970d18ae5154baa8a7b15de5bcaba8c8f7208e62d43948527221e5bbcc01548d96f629a4475948d2e6262bcba84e5b9cb623cabc3c8eb11de4cecc1d88fd2bc619bc9a893ed169e) (ReplayFast.packedGroup 6 0x23bc2318051074a300c47995292002556c67293af2f1e33ec861541f91de014411b941ea54b23ac4778e952676564c9a884633096159402883a511e62064abc84ed0db642649f99017254a46c4be78ed30f9616646f491251e2e3f9c3a28e5b0eee2042c25c21f2675507ea0f81e730953a5647d91032af24cecac988f311d65f8474a88f504f21174155926926ae419c47793a303624c729d1c8f10dde51d42fd85fd08ea4e8a934ce95220623d41cf845d055609e489c97e124d22dec64a8c6b2676300c53488eb11ee315c1808fed26ae556caa988ef2cce23c43778d211f7a11d4a3a92e730c6339274ad10307425f8499d847524d22decabc959311e623ac67d8e952eaa22c4c0988ed24f23b64ba68d2125a65d7c7a48845276a545c58197ab22d5545eabc88b11e922114a8b8ce511e64384534921516764ffc6019227246a23acbaa8aef1e9a4bfcb3593b9183255bc83988ed1db24c345a187291be6325488192072e62303484196c124c652d4a668f372e1a3444840946f108e212cb7896fb26ca47ccb258a7a9d2b33ec88183a12fc24cec23a8a69242a2cec9ff8c0324d22dec9138c9518d648d4abc88f718ae0c047f6955b1d2a23b45778f4d16864bfcb3593b91f7648a47cf8ed924fa5d3496d8d2125a652d467295411eba420ca0397cb25fa06cc9b7527991e61ca441097e124f25f844b088f310421174baa88ed302622c4394974d026e5d7c7a498bb2a26211424d90a52df6529293cc8ef2df25d14478916b0dde39249d157459162554cbc896e32e893e7e62b8a69242a2cec9ff8c0324d22dec913923519f63a545778f4d25fe59ac9dc8fbb1686440c1d088f70602556c4b097e1267611d464a957911e623acaa988f1169e2d647cf947524f23484c318b0120b233949038c0d26065cec7ae8e4f217d3e7e47b91032aa62d3c7f68c6b18ae29a490a8b3b27fe300c9348b7b244e48d45778f4d25fe59ac9dc8fbb24522d0c47683a112c2128c25297e1267611d44778b03261a014490390012e62590c9d78c0d1f3e47e274ad103074223dc180955b18ae258425184a52fc24cec23a88f321c229a490a8b3b27fe300c9348b7b244e325491a95792b2623ac36d8e952e5e306476c922508be5d3409b8fbb287654a46908b0329823394974986b1eb93a5647586db220623dc7f68c5707422584bf0933b08ea29a490a8b3b27fe300c9348b7b244e325463592352af2564c5768e951e9a3484952912925fe23bc581966b2e9a481c9dc86f131323eec53d927d2452395c96d8f32b0d74bfcc35572faaa623c4a1d88ef313204dcb974f339e6652d2934c21f2675582e986960aa207440cabc926911e25dac25388faa4d323ac88188f3267606d447e98a911ea55e4ac9926911f611743a69811288e06bc88c93c10db623b43e084993176600c0d9856509460e141be8381070e129490591cb253210bc708968f04ea5ad487790db20da3ce4a8281e51c5e3b3406a936701ba62fa905c8eb267606bcac99119220606d447e9579036606c447998a924d21d2c47d880f070e0e041be83850f8262ecc01874d3022511c251849924164f042b286f5220e15049ef85812282167a905d20b078e4192905c8f511f6129422e81b10366443c83288f520da11740da88fd04ea5ad487790db241654140f081e51d9a03549b393e31c5549a699d9579220606d447588f311fa564c3e098bb0aca20643f98810a233446493488f511f623bc881957926765dac4788499036606c408a90ef1e363b22934c8fb11d6440c47998a9094e23f2881c8fb094e23acabc910324d223f48979112a4d323ec9348ed92d9604dc98688f311ea438460c8a69242a2cec9ff8c03225e2dec9139225246a2c0c97492ff2cd655bc8398b4311fa55e4aba9103192a4cec475845f12c25da4bbd83130f62348457788f718ae481c93e97312322420c62f8e19291e3bdc9698ce5277a5fecb86978324d223f488195792ed21ec447b8c9518ae2cec76c8a69242a2c0c9748b43225e2decb65930d11d623cc47a9575026e117cbbd8aef240e5cc48418c5f1a4248d497f966b24fa38648708c1927fe300c91392252ade41cc8c8948f1dee4b4c67293bd2ff65c341898961119a4cecac986f10a8a5fccacc93fb169e062c0d981b125666084a4f8ec901765dfcb5694ecaf0729ecbe196f323e62d3ca3481b303626084bc194ecad9749a447588fd225e23d4479910311da55e4aba84ed10fe5b2a934c8fd220623acabc912f222623ec477926926ad3c2e78588eca4d323ec67d82ab11d64cecac99579225e440c477926908ca014475d8ce5167629a490a8b0325d22d0c5bd930d313a2bbc9039731180623f4bb487b118ae233409b8dab22de60746068b4f074623ccb6688fd220655e4bb487b118ae3484534921516764ffc601912f16f6489c91a88ef16064ba497f966b27722d0c9868aef240e5cc46068f2b2baa23ac99d846522de2d3c47990e1119a3254ac986f10a8a5db4acc97f3217e4604b0495d6ad9b29ecb7996cd18be3dfc800526991fa23ccaba88ed09da21fcb655103a2065d3476c5103a67655e4ac988f311d6440c47d845d07464cec47881b1036649a44a588fd2af2564c47988eb2bda564462b87b111626044c5d97c91da2126ca89905f1ec25ad499c827521de)) (q (ReplayFast.packedGroup 6 0x202c73a8aeead8323f4bf088eb205223bcb72933b2b265c7c1d083012ab61b5caab948119f6129425198052fae5b0424c940d06aa0c7418d96e7087e0ee49f28ec32a7250946e1822d1f955b9e47993d911ea438460c8a69242a5f84814988921be486c6018b7b244e489447588ef11fa1b5caab96e506025f5c24c933b2b265c7c1d0808d2dce315c7dd84a3094a5204c02955b192a2c046728d211eba5f8481488ef27b223cc6908ce5011a325453492153112437c99d959311d6078ca1d94d921d2599cad0907b21d93d76854966b24fa3d74b3396bb28555b0647597e1205223bc47e86d72aae157467d88f327b223d48708c1914d24854c4490df2436300c5bd9227244a5b9464a8c6b2676564c47890fd287659ac8748d212ade51048398c0d21065b049318e0b192a45acc1d4e0b91f2339cb1757c1843e4ceab05c8ef1606582aa2fd45f2c8a2c5458b97c13086439a9ecd3d9094e23ea9ecd3d91c1623ccbf096e111d64cecac994ad302223c447c8f7d11f5382e70584a711f5382e47d8e0b2fc240a447788f327b25b8499d959311d655642ae986311e25d3c47e88210e525d12ba7cf7d11f1618e47e82ab28ea45acc3188f89c17087c99d526198d649829ecd3d911f5448e67d8fcd251d4f6625393d911d623f489188f90556618ca3a8f7d11e14f669ec912311f223dc99d95931c154f6625488ef08c623acbf086d727b2448c47c82ab11fa4cecac988f311e22334ba783a300a2129425196652246452447c566591da13b4b3294810aba0ee4bc48f07271e4b248e592971c02535c7fa8eb11d563e44bbe53d991ee554cbf0902911de23ac89188f9055623f4478986328e9448e15597e12676564c47988eb2246159436b93d92ed660f4478849908ba12a478597110d9223bc8e58f07022a62b47228381070e607cba153d9afc240a44778f0ba67623f4bf088eb043e5b92891c8eb2fc21b5c47988fd1be629a490a91233112437c90d88ef267e4cec0e281c1192a22cc1558c5711ee564c601845d09522dec9138f0b06020e7c13c9557290215742b093d92ab63e84ad8926711e243f4c2697990dde51d4a95943b2d3659acb2788cb237e618c7328d2121d233ec38e93b919ca51049a08fbb2606505c7ae8fb52cce603ca4f4f0ba24623bc47598072fc1448e99d9123043e128c47588f32fc23c2c9868b7b2052348447e86d7228637cc2318c9518ae23dc99d9593180629a490a92d319ca601c2528e6b2d3e5a4c5818cfb1c8e158453d8aef24a63d3c9039079310e515c028916f1b56437cb228f072eea3fdc5a790fd244251040c4818f27724c0c6068ee31f764a3c62f96d71eaa2a4454790e70b6a4622785cf0b2051448ebf088f1267640a447e88b32b265f24a899122b15b1b5c8a188ed09da21fcc5657e191f65f8447d933b2af2612c76c91031d2a1edc47588f52eaa23b409b821f11e637cc2b287452b26117cba698b528ae443c8e191a31fae11d4c5d510391f6440c7f686ef309623d447988eb2df255e474a8df30aca1d1476c88192676564c7df821f26753efea2b944f0bf618ac30e8f93102220b423a88f331763efc7eb887523765df442488591e013fb6c25974d1db1440e88188f71fda31ac62b984b1d2a2c0c76c974d167629a490a92e916863e9c98688f511d623cc2b283010742556cb388b4f2d4a52348418c5f18e64cecac9935116f655e422f8dab302e4264a4d970d24923cfc6018c19246a4bfcb35956f181a498c87093ff243e48947dd922926323bdc9605099a132405aa4dd84b1db24c3474a88eb0aca55e447988f50e8a2064a4d8b3b267629a457792072de6590c53d958724de2d9498f9633037e4cf49d856a5843e4ceac0bcb3b30963b64534921516064ba45a18b5922065d349868e9511e623d43a288eb0aca20641d088f71fda31ac62b90e11832300c9ff923525fe487c9128fbb245255e46f9933b2b261f2cc0b881114f64b4c41696a519ca49f496d9233215e2deca4694572106317c98c8c7325823cfc924970d2de62bbc2768fc127e63efc8569547317542beac981bd215e126cc5d4fa791d6612c76c8e952676564c9a888f32af237cc2b288f50e8a2064a4d88ed09da1b6c7d3887f2132396c9f9942926f2402c7d992971d26173c73c98251d4e1954ba693731fae471a960d84b1db24cec23a92c0b09723ac4798e95220655e499d9593309661dc10f84750f6e22c43948819302662ec24d827930d20e149ed586991e25a6ca6d98692dc561dec3b88eb1d2a612c99d9593225a440cabc88fb074a23dc13c845d2aa623c437793e9289e11d42fd8f93055662ec8339139093655146e8949f1d6a3b0ac3bc21f267544b674a88eb2af2612c47b91032676087c2b2959322521b4c47996f90e8a37cc40c82792aa623c4377944f08ea17ec7c998bb225a61dc24d88c71fae409c9fc935d10ea5a6c87f85871f35612e47d88ef00a20e94479957930961ca474a88eb10324cecac9846328fe04dc155847521ba470c13c9722a8ff612c74a947f2af1612e47d8a69242a2cec91a88ef16064ba497f984b16f659ac5a192a515de481c476930d2e62300c6068c57260623ac74a933b2b264d4488188f727fe487c9dc8fbb283e2d3cb21959311de4d447f68c6b25b648a45bd8475094a348425182ab0602) (q (ReplayFast.packedGroup 6 0x420c7e796db1d1555b647b956d1c2e39bc4108531116e23e4274855d268e4eb41dc85fb1ce6040cb5f81c9233150e647993d911ea23acb4996f91c5223f4c548c9511f644d4bf086d721c2306499d9593180629a490a821f12c2601c5bd95572e3e4a2447c855d14f64b4c21f91113112437c90d95a1244e59ac912956f20e650e43a190c52d364a6cb2f94e71f9e3c1c62b85310f6222dc081988f293a3eb424d8e8d1ece07240d997a522ae4a64c2f980f07d26174a1e543991e64f6447a933b043e23ac71488fd11f65a4cbf098072b265c7cb7c92890dae555ca408961094644d4a1c88f327b223d48708c192676087c5bd8c0314d248544758e2911fa23ecb4997e1300e23e4969988921be486c91392252b265c7c53d91112b4259acab790732df24a24bee90e7160242e4c548c950dae13b42f89117287653eca418fcf18ae2084298913d311e5d74b468fc11f5e20bc8d994f10b563e12a1cc8fb11f210fc0e481c1038a06cc0d897a525f650e494c8ec92a52449c998955f07d20f9c1f28db11db602048cf83a9019e3f7c9b380dd1c6d5a4e47588f31c5223f4bf086d711de5a4c534921511de2c0c97490df243623ec22f9135022a23ac71493d911ea23cc47e98a9192a348467d97e10dae438460c933b2b26300c87a88ed15da13b4903821f094a128c4b08b7b046e49b49139225251244743a18ee711f2339c7e695cf1c923b542fa982d0b8e5c5c9db888510f21d543ad8e01238229ec0a498351ec25684c02966b25a255bc9b89073181a420cad2928f18be315c298975d311e4e2c74388c91d7d573e7e688f327b223d43a1933b2b265f8471488eb24da4a248708c1914d248544778b0325d2437c90d8c0316f6489c9129135046e481c22f88fd3152325467d95cf27364ed476590a90bf24fdc95d8fd92cd64dcc21a8c5714f655bcc198fbb304260d4aeb94491e5a308a88ec8f327b223d48708c1914d248544778b0325d2437c90d8c032676087c5bd9227244a23ac71488fd11f6258425184a521ea2bb490388ed09da117cc548c951a4233ec89a97e10dae564c88e933d10fe38049fb88f919ce37b40a496c9276e3f347b08a7b300a60d4ad0966b2ade41cc9689371181a420cad2928f18be318462b970d10425a34a569815214e566c9008b512c21447647993d911ea438460c8a69242a23bc58192e921be486c601933b043e2dec913922511d643d447697e12b2649b471488fd11f62584576920709da117c89a8115315232546908cfb305a4474c248fb914f66084c1a95a12cd655bc839940911fa3f7447684ed11de1b5c8a185d331764fecc1288c92039502647c8ce71f9a51249b88c0d210656949478c5f18ae2084a0495b51e395a4e47b956d1cde1ec447c855d2e024b4c38d969311d93b9e47e8ee7307237c4c5d855d0a4a431c24d808f2c914a2647e83b9251237c447c52d191da2c0c5348aed240e23acc1a88f309da44d447781152fc21b5c99d8b5928922d442e381eb23825d2496596af25a247bc0cc8b14a89344d49ec88f52fc24cec4758b5916a251249da8ed720bd612647988eb09da38a4bf086d727b223d4c2485591fb24f247ba8ecb0e6a46747e950f5a67623ec89a982111de06ccc2d4f8796f6597c7e75135a26a129c47d5693a52e39caae7c7431f72573c862513591e238a447597e12676564c47988fd226a23ec47588f311e223f49ec88f51c525f84b498f8711f21bbcc548c9521ea29a490a8b4f1eae438460c933b2b26300c10f8fbd12c22decb8f94ad11da2bbc75d922714f6315c7a69111244a437c87e94411f7659ac7e7513591ee55b44108531226a5b84af788b711f223ec9a39513275a3a447469383039207148cc569391f623c471497e111d65a4c2b08e6b19ce34846f993d914d248544778b0325d2437c87e933b043e2decb3594ad18ae49f447988f521c2306460190f5169e3d5c90f92251f765a7c53d88fd315232548918c5f21065104c2a945ead2737cc47593d911ea2584477933b043e23c4bf0944925a623b26f9c8eb11e64f6447a8e2911fa2584534921511de2c0c97490df21fa4cec10f8b7b2cd623c4bf094ad18ae49f48708c19180643d45a78f57243e48947dd98a9192a233436b959311f233947738df322865a4c73597991a424c3467d8aef09c61d1c2b0951308be481c83c9457214a591488e944128464faa714ce29094e23ea714d7e1205223bc71488ed27b223d447988fd11f6438460c8c0314d24854c4490df2436445c5808aed240e5914ad0921f244a23ac99f8ce711f217c499d821f28ea2decb7292bf2906348464a956f2c5d38a671497c111fa23cc9ec88f511d65f8481488ef2df21b5c99d821f2aae23ec2ae89612d820e8447b92e320ea14c445b88f90dde5734081843f077223c476a81c922e612640d9808d276651e4bd8c3e930bd4b8e97197b0af8323ac47997e127b223d481488ef11fa5f0447d90e1183229a490a988921be486c6018b7b244e4894b728c952df22c0463586d72676564c67d95572e3e52042ae8a7b07422584b608fa111ee315483a8531116e3eec78386bf0dde573447890a90932023485d92552cd6624c812956f24fa48b4b8a980d23d15c5647c8ce71f9a48c491b8d212c5e483c7a99211241a3464ac5948f25b631fc64097152832) (ReplayFast.packedGroup 6 0x629c3dd8c19180a040c9038f1d08a6489c6fd8eab2b4254dcb35857720ae55bc5488fbb23fa48b49189237241e3d4c908920d1a32562ca4792db2cea59441129452a3d34f4c47e88b109522decaa98c5523ba31ac67d93d914d248544758d2123d22cec91a979111d647a49ec829f11fa22c4377866f1f2a51d4a2188ed0bfe111cbaf90191db15e464788b512e9a616424c808d200a2c04c448ed92cd638cc5a182791efa5e449ed8b592a6a33944768aed2aba554464a911720261b6c2f88da12b0e52cc53d9593181e3eeca7e8f2b24b248b493097e3217e42f4602983f21cd47a647e88b10cce5c3c2fd884523d2513cc268f589b4317c436d88fd1e0244a46d0856124cd4f6e9ed8311074a0234ae25553a7a6477447e93d911d612a4aa9838f06020a7cbea96352af23b64458974d29265d7c47653d3a7a6477447e88eb2b523b64ba6955b095223eaaadc66f0dde23eca2785f127b223b4223946111ee23ac1d0838f060262e414f97d52ab64a7c82a8eccab5323dc8ee88fd27b223acad484a911f556a6b1a96e52902606c14f88faa7a723dc8ee88fd11f6554eaa988f10dde19bc1d2827927b223ac9e9845d052e56a49ec93d311d638a4851949527565a4447655a9a89e17c42fe85fb0bfe23b4223945b20320f24ad485651f264a7c9c895450112020ca4f804d1bf23d7ab48c29708ba5a44a4f986ca3bb4f6447788fd23ba40a4abc88b12e9a5d7c4768b0314d24f6447790292e9a4774abc88fd116223ac8aa975f15da481c90a92e921be2cec97f866f11f612a45bd966b1e823484c098c6b19f61b6ca6794af14f6306482b8e57258649cc71c8c951b4a5f5c62a960d245a599c534921511de2c0c97490df20522cec97f957911fa5d3433791dd11d64f648aa88fb09522decb3594af1e82415ca678a7b11625d7c57692071cae49cc6358c1925861b6c71c97d718aa58349168da5192a348467d8dad261651a404192db296a51dc6398c5f2126628c24c8115046e6084adb9728accf599c672988d313e17e477a950caccf48c463593d92cce48dc9078f532422483468c958b291e417491e57d7a7b20a7c47788eb071e0c049e9981b2fae128c94597e49b4b23ac47790292af25d3447e866f23ba4f6447d84a90db638e464a8a69242a2c0c97490df16764bfc5bd966b295e3d0482b94cf14f622c4baf8aed240e395c9398c19258634846358cfb1b4a369c7f097c3181e424c93195a5245a42ac47793d911d60e3c18093d32fae4a2c9f98dbea1573154a5a9261215633945a7908f23ce60846ce4e39b02623f43db8e391fca536c34698baaebf23ec14f88fd21c65d7ca899354a3bb4f6447e88f723ba23bcba6866f11d60e841c783012ab662e447d845f2fae4a2c9e984a5315e4fcc6df8ecd021637dc84e93fb0792012c76484a3251a5c0a6dfc8ef008a36fc9d09120b15f23b44778dab28c23b328eec8fd11de5d3437888eb0ab223dc33793d907420e3c180955b31724774c57944f11da04e4938938701fa3b3402292851fee113c22580c92295477625488faa99f23f433794cf23ba604c94b4df791de042c6fb8f98a4c331ac9318c5f24c252d4639930f2cb942ae6358c5f215631cc8e79476a4e723d460c9272a85b21c4a164dbf9b7e23ba714c92f24094f669ec84a711f54f6647593d911ea23cc714933b043e5a4c89a97e10dae564c47e98a91ca25be4b9a88fb300e555cb8f928912c2129425188f9290210fc87088210a62623c08194ad093607240d992fb23324ac49a3825706323a1c94c905f300a1f9c3f49529301e5e147d283e9206608b46ea50e191e64f6447a90e118324cec10f8b7b180629a490a97e12d263944b9a88eb1c5223f447d8961300e23e4ac98ebb3112437c90d9227244a2c04b8f8a7b09461294b7c928925da62a464a88f718ae44447dd98912b4251d4a1d966b30ce2bbc7e784532ad65cda728c8fb11e64f6447a90e118324cec10f8b7b180629a490a88ef16064ba486f921b244e48944759593226a5f8436b8237022a38a447e98a9192a5a4c4b08e511f9a348475d88ed15da4c4c93692071dce5914ad0966b2ade41cc8418b0314d23944475896111de3aec57692072d2623b498983b90946129490a92e9226a045499d821f16f65f84a4181eb2d3e50549658a7b1df9420e60690832b4a4bbc47685cd09da14c445b8f271d323a6c8e085f926454bbe9778dd89ca323bc22f88eb27b223d44798e2912c2438460c933b043e2dec6018a69242a2c0c97490df2436489c9129593226a5f8436b8237022a23f4c548c9519f65a4c72888f919ca4c3caba88b322863484be493732ef2544c42298432caa458c9da8b17308256cc90396452b4259acab790732bae045472c8e5103d64b3c345941510e64bc2aebd483181a308caeb8c572dc26042c48c8f327b223d48708c1918065a4cc488a69242a2d447ab9889160242a490f92251f765f84b9a911116b2371c4758e2911fa62a464a8f86ad2744d499d81b511f638a447597e10dae4f6447a933b11e623f4b4996f92ada5a4c4758e2927b223d447988fd3152325447d91352fc21b5c8708c192676564c6018a69242a50e44768aed267e4ad427685f1222e087ca1d94e716f6404ca7d8b512cf238cc78386f72cd629ec91295cb2ade2c0483992072906)))) (q (q (ReplayFast.packedGroup 6 0x52844788cfb011a3df488491a519ca4d14b34973ca5eb5b945349215167648d447e9579278223dc45891dd0f625284c2c93d930ca2decb3588fb11e240145a888eb29923154780912b2412564c33a867711922314a7e951d25ea3014ae08b0121aa303498192b118be576cac38eed14f640e47f094669ddb2dec53488eb20263bb457795df240e5652a33ced92af22cec53488eb26b240e4a339469214e5bc476688690b9e21dcc399084a56347749e088f721e63154b728a69242a2cec91a88fd2af222c43d894a130b24ffc9ec986516f659ac90e8c0527723eec47d88f12b823b6464a8447053e12946908cfb11d63df43f68ce509464d14b9e92b11a1e34448449627082e3c54a8a55c191f60a7c08a82372b8257e47bd53c191f64f04b728ed925d2444cba652e9adca4f0476c92e930424144c2d92e92dca4f0476c84a92af2477447597692e99616ec2d88ecaed323f4337976931421f1494b950d0d16513a974d3c12dca3b64534921516064ba459d923509522dec7a092ff2cd6415cbb68a7b18324f641c7957923ba33ec47e88f1169e5da4bb587b11a42325462b8fbb28c25b9425491dd11fa55e4478976927b20a7c1c783130f8a23acbea8e52a8c323b45779461253a4c346d58dd72de63c348498c5f2ee262e467298af28d248eabb6ca69242a5b9459d923527823b6458192e925fe306447a84a916f63d04b3590572eda608482892f927825b9476c91dd2af223acc27974ca5f3616c476576d94d24854b728b3b246a2c0c97492ff16f659ac4758b4308be55e48ee8cfb11fa4f644788b4f119a19bcbb4976b2eda613c2a28b5925f238443d88d21192a40544768aef28c2566462b84471b56582cb1996091f7660a484d96a919ca4b0c7ce53c1a7b24f04add9481240956eeadd9113292223b425488eb0db644a4ac98e1ca78356ec4759491222623b425486db2782564c70e5491ab76444c47893d929225774828929920a25722889d6e52af2477447e88eb0952444aaddd3d9292223f4add866f2e8e23c2addd3d929220a7cb72957923ba23f4add96e511de11749ec9491053e0e3cabc91dd11fa111c09b90192f9241c445894d711e25774ae394991d92013c9e38e7107065f12addc8ed07465d1c478976931421f14add9450b09f23f4bb498a10f8a613abe2d8b92f89526683894992c8d535eb72957911fa47749ec829f088e23bc09b90192f9222c483884a308ba52441c788cd2ed66284a6b94f5094a5a54b9f97532b764efc6e498aeac8f01dc0d99646adcb23ec47591dd2dca23f447b87b1311e22dcbc692b10fda4d12bc6d6e50952477447e88f72f1a437c77d88ed0be23c6492f8f070f62527447596352902199cb8f93d9053e128c252970f11f210f4a8988f1311e22dc298958f0816101c20483a1011a1fb4c4990c929a23b348a993671c553bee86f91dd11fa5b9447b87b1293a23ac9ec829f2e1e23e421e95132f1a23c4c4788b70a62040c77d981b2e021fb49a294d12f9a4ac4bd480392bba3c92b80c8f7116e23ac29887b127b25c049d2875d0eb21f9c3f48fc6b037437c8ee96e511ee23acb8788f92f1a3df4478570f91fa23dc3d8949d0cce2114b8788faadcb23ec86f88fd11d64f64254829f2dca58d4a40981aa1bf23f447586d70cce477467d93d914d248544778b0325d2437c90d8fe911f2339c7e692d311da2bb490388fb1a42117c1dc843d26a2325414f98290952129425193f71c222deca2793b714f63c1cc1a95a12cd648749ba88ef25a623b447588fb11fa199c9ec8fe911f210f422f83b926a20a7c9fb86d7276e606a9bac8f718aa43ccbc6988f26ea23c45a8849b1832415c08a8b5925965d2470a8fbb26e25abc98d973d18be424c8f883a12cb14d4647d93d911d64d4414f9162a5a723bc7f492d311f13fa647e88eb0dae199c8ee93d9116623ecbe49513108621149da829f21c623b47f488fd0cce22ccbe48843108a4ed42fb92971cd637c496388f13176023c08a82372c3d3fa625486c49e3323ac47686e3116e1ec44108f191fd2554caf9578d91fa22dc330978caf9b5f348d74f9d981e3e72a35d46b23c552461299490a477315c47b923b2e7a492c687942d1a2147768ee88faaaa74f64475875f2e0147768ee8c6b19f623f49ec8a69242a23acaa98c5509522dec8f488f919ce5ae47e6843d07725b943339029192a5c7c5809889094a128c53d8d211f2a23c45a890a91c663df4b358c1920ae3eec6fd955318aa12a45bd8a69242a23f48f496b9205262247ca8e3311f223c47be8b01215259ac82b8fbb183202345a888eb23ba4f4c69086672e3e29ec9ec96e5211e128c252829f074258d4a408c951f9a339c6358cfb222e497c783989324aa520c47e96b928f24f62a41caed240e520c98d922d1fde48c462f909323e22a4482d80e901ce58f492e4dfb91da2bbc08192071df637ec5ac950b263648b47f7923118be48dc849920f1ea648449068d192b16523c96d8c7f261659449cb979b2da551e678388f1011a126447c83b928f249940e4905f2f624bea7cac8eb23ba4f4c25488fd23d25ae447c83b91a4229a490a90293112437c90d86672e3e29ecb7284a3094a58d42b0855d160232549ec843d1f9a339c5bd955318aa31ac67d86ef1f2a51d4b4d986320ea23b457785fb0bfe) (ReplayFast.packedGroup 5 0x31545349215167648d4c2c986516f659ac9ff921d2c0e3eec47a83a308ba306caee8447053e40145a890f32a26210c80c90e328b60504580988909462d0c5ac955125864db491590d92b263f0c88488f714d223ac9b493172b2a579441090fb240e4a1c7428aef264e1b6c0ac93892805442662f96d1221232541c28817070e5bdcac995e52d6e5e8ab7bd6f72cfe565490395eb15dd43668ee93c111ee43cc62a96e514d2485459d923511fa55e445887b1294261649ec986516f659ac9ff921d25ea581c7dd8c1b11e240145a888fb053e544c871988916862d64aa892c311ea4db4915844709462c0480c814111d6211442193b508ba516ca648e7f2c620e8c81f84a51a423c1486c944f2736126c53d8f0715de3d14b61959520be4da4877827518be043479c96d122124ddc16e8c9528d20e141c3924523be4d9c9258ce52e5944ae780912b2412564ca3694fd21aa4a049b491dd278223dc62a96e514d2485459d923511fa55e445887b1294261649ec986516f659ac60d88f1200a2d4447d9593207e39fc81d946d21aa4b0c47a936d11d6317c9588c1b27823154b728a69242a2cec91a88fd2af223dc45891dd0f625284c2c93d930ca2decb3588f1200a2d4447d9593207e39fc81d946d21aa4b0c47a936d21e65b449ff921d2c0e3eec91586770cea23ac40b85651ffa59fc47b87b121f636d495b4ffd91ea23f445887b1294223c447d95dd070e3ff40a08d9a9ffb23ec25183852ded4ac6958872910423ff2940cb0111fa4774b72957911ee22c43d8912b118a23245bd94a111e240145a888eb29922cec53495872b2a4a04a3355eb82b2055caf590a0adef564c47e88b10f625284879924b2dee3bdcad388f5074623ec22e8e7f053e23c42528d212d8641bc11696b11d9209d48ef8f3919ca0b749ce52f5adca29a490a8b3b246a23f4abc93c111ee22c48ee87b1294261649ff93d930ca2decb35921d11f6111c14f88f1200a2d4462a88eb25ea544c421884521c64ed4c448ed9168640645ac85ff2aa252cc7dd925927823154b728a69242a2cec91a88fd2af223dc45891dd0f625284c2c93d930ca2decb3593ff243a23c48028b5111f60a7c97a951321c662245a18b592aa252cc7dd84471db2128c80c85ff08ba2c044228843094a23aca6486771f865474bb784fb192a301460693032212317caed95871dda29ec9ac90391e762a445479469214e3f843bd80e901ce3b7431f8ecd2f7609bc8859878a4b33c1486c939b14f64d64ac38c0f24b2536cb7c9810a9b73014aed8c5f2212325440b951d29b64dec3f58f28a21323dc87983a31a4223ec47e88b10f62)) (q (ReplayFast.packedGroup 4 0x576cac384a916f53b6660c8ed9255e4ca4254965716f659329aad3c111ee23f48ee87b12dca55e44588f0126aa23ac9e088f711fa47743d8867527b219dca8e8c9518aa5b945349215167648d4abc88b1294261649ff9865256a2d0cb44921d11da17c4a6486db234e30149dc8fbb222e2bb469088fb11e240145a890f319f652bc58090d5260648acb68948f1dee5d9c9258f7d095233945bd90132e7a29ec98794eea6ab4d5476c587591da23dcc3a84e10c7e3db470d9344a7b34f0462a96e514d2485459d923511fa55e447b88b123ba1ec4a50985927fe619495a8b432d12487447588ed0be2532436d91a7180a4ee47dd8b5116b242549ec88fb053e3484478900521e633ec47a8c1b207e39fc87c845d074652bcab796092aba58fcb54931718be41bc4218845276a5b0c47588fd108a210c9da88ed0be21b6c33b8fc330ea138431f97f730f6339464a973cad873c14362849b046606bcb61506f91da17c447586db11e223f447b88b127b23c0490495930cea41bca358edb28e64c9c9da939f2a121c842bf9042b0cb23ecb7288fd2af24f0447b88b123ba1ec4a5088f1200a2d4447594c916764f64534986525ea40fc73f903b2c6244acb72957911d623f48ee93c111ee1ec445894c911f64f6497a8e7f2c625284478903f2076) (q (ReplayFast.packedGroup 2 0x23b484a86db0be24ad44218845276a61d47658fc3211a411478287eb1d9e4d1442794caa56b4f0462a96e514d22cec47e957911ee22c48ee87b12942619495a8b4311d623b42f894c90db6469c6028b5116b223ec47890051e024824ac994fd26aa317c76c88ed11f623dcb728b3b14d252bcaae90d5181a) (ReplayFast.packedGroup 1 0x5b9425388faadcb23f4b729579278223dc45891dd0f625284a64974d11dd5326b72957911d623f48ee93c111ee1ec445894c930ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400044000000000080000000000000008000080088000000020000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400044000000000080000000000000008000080088000000020000090000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400044000000000080000000000000008000080088000000020000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 87, 91, 103, 123, 187, 230, 234, 250] 0x400044000000000080000000000000008000080088000000020000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
