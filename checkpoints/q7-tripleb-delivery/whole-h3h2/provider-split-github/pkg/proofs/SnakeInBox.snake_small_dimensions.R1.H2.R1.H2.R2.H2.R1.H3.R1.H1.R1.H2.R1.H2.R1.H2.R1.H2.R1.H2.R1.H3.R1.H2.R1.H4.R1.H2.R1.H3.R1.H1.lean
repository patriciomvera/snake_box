import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ba354668c5)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x128820)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d2394718a5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xffdf83ee)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc39833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbcd722e2)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4e01c)) (.fork (leaf 0x1762744d88b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf25dd256)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2744688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12589a)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xea1cc32863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x133836)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235464859)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11a804)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b817) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeadce252)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3a473867)) (.fork (leaf 0x18622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x123816)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e891) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x105e04262)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc4581300)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2844e895) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12e8ac)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3582f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1be36c6b8d3)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe75c738c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021f43d875) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x122814)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f899) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x102dfe3fa)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1d439855) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc0d7a2f2)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x73066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12d82a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2b44680d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdd5b324a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15229c52889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10de14426)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021c437851) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b22644a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xee5d53a8)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee39c63867)) (.fork (leaf 0x19226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124818)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10960b264)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba13425845) (leaf 0xc7d8830e)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x19222424809)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1a22c448889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe24e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c578a7)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x11361f26a)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43282d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1a233c668cb)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe65c5388)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca38c62865)) (.fork (leaf 0xf61cc3583b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xcdd94242)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x101dfc260)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x109147) (leaf 0x11d88a)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x5b036)) (.fork (leaf 0x17627c4d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf45e1258)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2744888d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdc5b124a)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x10ce12422)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f637c6e8db)) (.fork (leaf 0x10a16f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb5d64234)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10ea1b)) (.fork (leaf 0x1722644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xecdd2254)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee39c71867)) (.fork (leaf 0x13224444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd55a3246)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x107607262)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc658523e)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x18620c21803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfbdf025c)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x14224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba372)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762b45582b) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x111e1c268)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb1d5c2b6)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1298a2)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043f841) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xde19c17827)) (.fork (leaf 0x14227c48821) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x103e003fe)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc2d7e23c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf85e925a)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239464869)) (.fork (leaf 0x15e27c4788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1348b8)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61dc3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb9d6c236)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5)) (.fork (leaf 0x17627c4e89b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf05d9256)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623c45883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd8daa248)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee1cc2b853)) (.fork (leaf 0x16a2b452825) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10a60d264)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43a859) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc9d8c240)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfedf63ea)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de39c678af)) (.fork (leaf 0x1a625c49883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc024e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2ec578ab)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x114621440)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1b43582d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1be35c678c7)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da39471865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x121892)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x130830)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61cc31833) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbdd742e6)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12c8a8)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x142854))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdbdb024a)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023c440871)) (.fork (leaf 0x16e2bc538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10c611266)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23646a859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11de34270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4d62234)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x110197) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12a824)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c63867)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd45a1246)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227448821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11f80e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x12620c09803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfb5ef25c)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11161b268)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe7dc838e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021fc3785f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd0d9a244)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x15a29416825)) (.fork (leaf 0x1822844f891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1035ff3fc)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ea1d439865) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e80c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x79072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf75e725a)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x12681c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10e615428)) (leaf 0x10f1d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 7 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc60881)) (.fork (leaf 0x1b22844c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12b826)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11e23445883) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd7da8248)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x109e0c264)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x106a0b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x120810)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xba1340e80d)) (.fork (leaf 0x13e26c4b81f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfe5f525e)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13625c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1622bc568ab)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x113e2043e)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc35867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1be36c678cb)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744a815) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe6dc638a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3a472865)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xced96242)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1025fd3f8)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d439855) (leaf 0x13b846))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbfd782ee)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x6a054)) (.fork (leaf 0x17627c4d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf55e3258)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239c64869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdcdb224a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10d613424)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1422644a889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeddd4254)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce38c53867)) (.fork (leaf 0x19224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd5da4346)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1328b4)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1cc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xc758723e)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1322240c809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfc5f13e0)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16228448889) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12789e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3945a8a5)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x13583a)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe9dcc252)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744d895) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xf95eb25a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x14227c4e89b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x110619268)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61d439833) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbbd702de)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7)) (.fork (leaf 0x1762744d893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf15db256)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd9dac248)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x20238440861)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e264)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021e434839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xcad8e240)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xff5f73ec)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x17a2ec5a8b3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x114e22442)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be35c4b857)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394668c5)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14585a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1288a0)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da394718a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x121812)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1005f93f0)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc31853) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbd5732e4)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x4f01e)) (.fork (leaf 0x1b62744d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12c828)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2744688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdb5af24a)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1338b6)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb4561234)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xeb5cf252)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a473867)) (.fork (leaf 0x14624c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x123896)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844e891) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x105e04406)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4d82302)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfadee25c)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe05b924c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e2b45582b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x110e1a432)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d239c728e3)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe7dc8250)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x122894)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xda19416825)) (.fork (leaf 0x14227c4c821) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1035ff260)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc157b2f4)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12d8aa)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23a472869)) (.fork (leaf 0x15e2444788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xdd5b3364)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x10e615266)) (leaf 0x3a43c86b0d41a630849052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 7 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c437831) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb8569236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722844c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xeedd63aa)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc214426811) (leaf 0x124898)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10960b414)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xc8589310)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12f82e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x12e25449883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c5b8a7)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x113e2026a)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba36c668cb)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca38c52865)) (.fork (leaf 0x1f61ec3986b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xce595242)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1025fd260)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21d439865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbf57723a)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf4de2258)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23a473869)) (.fork (leaf 0x19a2b44888d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdc5b1360)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10d613266)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba36c6989b)) (.fork (leaf 0x10c16f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x110a1f)) (.fork (leaf 0x1b22644b889) (leaf 0x148860))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xed5d3254)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce38c63867)) (.fork (leaf 0x15224444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd5da4246)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x132834)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xc6d8623e)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12222408809)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfbdf03de)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12781e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da394568a5)) (.fork (leaf 0x1762bc558a3) (leaf 0x63e))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb255d2b8)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe95cb252)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043c871) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xd1d9c336)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844e899) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x131832)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc357f23c)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf8dea25a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdf5b724c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722c454889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10fe18268)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61d439853) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xba56d236)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x85)) (.fork (leaf 0x1b627c4e89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf0dda256)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623c45883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd95ab248)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ca2d452825) (leaf 0x154878))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10a60d418)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce39471863)) (.fork (leaf 0x1021e43a839) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xca58d240)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xff5f725e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a626c49883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xe3dc037e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1722dc5a8b3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x114e2226a)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae31c4b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de39c678c7)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea39471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xcd593242)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61cc29833) (leaf 0x125e44274))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11d80a)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x5a034)) (.fork (leaf 0x1762744d81b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf3de0258)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744888d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb035e)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10ce12266)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b23544c859)) (.fork (leaf 0x10616f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb5563234)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1422644b889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12a8a4)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c71867)) (.fork (leaf 0x18628c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd4da2246)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xf61cc1d833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39857) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f88e)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c868))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfb5ef3dc)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da394668ad)) (.fork (leaf 0x1a224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762b45588b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3384f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb155b2b4)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x129822)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f891) (leaf 0x150870))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x103e00260)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d432855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11e88c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf7de825a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x134838)) (leaf 0x1ea3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb956b236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023e478881)) (.fork (leaf 0x1b22e44c889) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12b8a6)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x109e0c416)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x120890)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfedf625e)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16625c49883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe35bf37c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec568ab)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11462126a)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe75c7250)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da39452865)) (.fork (leaf 0x1f61ec3583b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xcf597242)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1422741081d)) (.fork (leaf 0x1822844f899) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x102dfe260)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1d439865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc05792f0)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x72064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf5de4258)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744680d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdcdb2362)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10de14266)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021c437869) (leaf 0x139842))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11b806)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xee5d5254)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15226444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd65a5348)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x108e0a264)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be35c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xc758730c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xfcdf225c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1a228448889) (leaf 0x144858))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x17e2dc578a7)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1358ba)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb355f2bc)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xea5cd252)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd2d9e33a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1422744c821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105603262)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc3d802fe)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12e82c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdfdb824c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x110619430)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61dc39853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbc5712e0)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x87)) (.fork (leaf 0x1b62744d893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf1ddc256)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12581a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xd219c32863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10ae0e41a)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021e42c839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xcb58f240)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2ec5b8b3)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11562326a)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ac427544ed8f3e281c3d144eb8f5e1ea417144e989961ebc3c044e78ad22502272c85b10ca2582271c80d09c509f613e87e709c7204417144db8ada250226ac25f055d12ee31989f10c5912e6287850b1282035425bc0f701f20ada22bc2cd05960aba13ec94d0fc609f43f342c5858e0b1415742a18f8e115a14fc29f05420ada25acddb1bd5109e2138c3a8967109c61c44b1884e30da257c427186912b62138c3286ab0d545a744ab86aa2d32254c3551695129e1aa8b48894b0d545a3435b86b62d02251c35b167d12861ad8b3c893f0d6c59d449d86b62ce21afc35f1645126e1af8b2089330d7c58f449786be2c7224ac35f1635124e0058b1289230e8c55d447f87462ae223ec3a3156d11ee1d18ab488f307cc54c438d871a2a2223bc38d150d0e3e1c78a7a880b0e3c53c435d94d610141ae8a5c88eb101452c4467927e1d1a232c93f0a45118e41a8a0d107111764a18091069e03aa22bc8631065110631989d50c6110fe2e08630886b18dc2d885fa886716542cb89608863253c39388c3112d10be39388c30ea510b617985050f9613f2215c0ef128510a66268745189d109e617800118610e9e59285b9164d016e4a180eb00b603c21cac07d00f10e2e5488a93070f14344a34095812a25221afcb1706322c621adcb35166e05062e78949028225421accb25132a2c9a1abcb5116a605860b085e312890d565a1832b168902ee2a380bb129503765818b0115aa263c56b40d995d60364576400b80162bf45758aed0402002c1bd83a315fa03745558abb159a002c1d181f315fa037457f8ae315ca2b5456b8ac91572109c5544201957e263456040dd95da2bac55089851545002e21480dd07462af41bd8aaf072a2a7c1c68a8f04020d5c1ac835b06be0d540058de91bce287a005c00b14590d561aa8a3a86bf0e1c522435b86be294a1acc35b14c50d5e1ab8a7284030e2c54040dd87460dec0f9838d071e2b445698abf15822aec5558aad15422a8c54d8a8914f603741ae835914b6297452b8a4b0402292206eca6b14ca299c06e83a688530e8c1bd81f315ce2ba456a8ad7084a2b3455d8aad084f2a64548897f1525109656b8ad5157e262c5604405880a291c1728a48880b0d6452543a78ae6250a1d1cab106522aca1bdc1f3072a2a720f9c3a3074e0dec1ae835914da29bc5338a5b14ba295c52581f314910e9e1c78a7c87470e345454395872a0e3c1c58a7e872b0e34546438f94ea000c53b438d95060bcc542438b86ae0dec538435786b60d5c530435b86be0d6c528435f870e0d7c5214387870e0e2c6f38de514390e2e0058a2a870f0d5451c437b86ae0d7452f435786b60d5c527435b86be0d6c520435f86be0dec6f28de314350dee0058a2886bf0d5451b435d86ae0d64526435786b60d5c51f435b86b60d746f18de114310d760058a2686b70d5451a435986ae28f41ac835b1bbe377450a435b8016288a1acc35514610d5e1ab83591bc2377c50b4359801628921abca3306ab24f4517400b92722882004c0091396002a1a6c0091392002a199c009138e002a198c009138a002a196c009137a002a003c0091356002a002c00512e2001a195c00512de001a194c00512da001a001c00512d6001a000c00112d2000a18cc00112ce000a179c00112ca000a172c00112c6000a171c93f1276257215bc93d1272256a159c93b127e2562157c939127a255a155c00b126e0022154c93100150a0648f800a84ff1d44003427d8e9e001a13ac74d000d09ce38c800284e31c5c001426f8e2a000a136c711001509ae2ed800684d3176400342558baa001a129c5d3000d094629b8006849f14d4003424d8a66001a125c531000d09262978006848f14b4003422b8a4e001a10ec4fb0005086e27c8002842f13dc001421589ea000a109c4ef000d08462758006841f13a4003420989ce001a103c4b90005080625b800283e712d400141f1800e12cc00241dd800e12c400241d1800e12bc00241cf800e12b400241cd800e12ac00241c7800e12a400241c18006129c00041bf8006128c00041bd8006128400041bb8006127c000419580061274000418b80121264005417f892e00220a9c495001105462498008829f1244004414d88f200220a5c4770011052621a8008828f10cc0044145885e00220a1c35d001104ee1ad800882470954002412184a6001208fc25100090476127800482330934002410984960012083c21d000103a610d800081cb054c00240df82a20012064c14f000902de0a680048153052c00240a782920012052c1470009028e0a280048143050c002409f8242000204ec11d0001026e05480048133029c0024097814a0012049c0a30009020e050800480ef027c0024075813a0012039c09b000901c604c800480db025c002406b80ee0002034c0730001019e036800480cb01ac002406380d20012030c0650009017e031800480bb0184002405b80be001201ac035000100ce0198000806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b6c38e838e84032b5456d8201071d1c7655f80b31581174e67785d319e11c664a586d313f21b5a0bac17512891c5e424854508c51c561318267055d02e64a8846f12a204fc1ad40b5817202d415747139066282c41c463592a60fdc49389b30c691c465c2863f170d145643587570f450db61b682ae80cf019c02f851481e303c44a144bd85ca1d6426e84bc8e1b18dc21f470b9036208c4b0470992a626cc1fb46a38d4629a223ec47d15e9115622a8db08e0b11546d746ff88fa2bda1abc35715291a5634a8aa48dfb2524048820b0d311bee4a6872b10ae1f8a151cc9f0546328237accef102633c22bec20506a615f407646b78c9a06bc17186b1800a0ada357cc15040a304a356cbe717962f0a355cc9f0f623282354c81d12c11a9e22b84390601032e4a080cd1312032a352c7010da119e62a886d08c6b1d8c419441b91f6106c4a8457184860eea2aec13f0771143e275867905c5124e09e894888f3142c287894101aa25d40684425929e08c42298396876b11bc34c43a3898a1df2102c705129608144a4438b865e204c4a6437b929e0da41ff839686bf0ed44a8435b884218d21acc2e509790d564a3868313da19fa156c5af0cf507ce3e587c9056503d64a1842b130603d206cc313061e257a06bcc9f055a328205ec837141e20ca005c3590d4a0d541ad838d16660d7c23c838b001607cc1bd83a316262c0458a8abf084a035c5608abf16062c045488a93017a15744a040d795322ab406c8ac1157e2c0c5808aa11546035c2b8894281b32aec5548ab9159e2b8c06c8af887170e2c564849301ba2b7a23cc49301ba11e45718afb00162c52352c16516b90d665b88b6f0d4a2d7c1ac8b608d4b0e3459784a30956126e0b28b5a871b126c352847d15f60e3423c8ae48d4b2c4423e8af515d62bb45878b0313222c0223ec38d15c22b7c212838f86ba2b121c6c35d07162b2a1aec47d0d4a1a9c1c6838f0d460d72353c357152d1a9634a8aa68d4729942708a668d4330840038c228d3f316c0028c5c8d3b31a43b18c6a8d371a6c4a18d2106a6347a34dcd1f10e634822f4c5e9129e36144748d828bd3360c2018d8488ab25546d684551b5512466e5834d1b9911fe6e980091ba911e61c58acf09221a541bd8aaa871711fc1c5835708f10e2e34a8aa886af2a444a38a93071602044a0416596a205945a88357129617a45a94165928a2d4c0b289528853313c2148951048a313234cc1d312911a5e2db867a8d2b2a8404a8aa28d272c0458185a50b3e0b8a348c94d057a0894178468f89821592346c2e30d170ca415b468986d608a41d04687847a098c10f46858e521faa33cc7250f0919ce340894687bb359c1ee8d68879b359c1e68d688ce3196c35985268ccb1f844a646638362257a129c62904a618b232dc6b70d7613aa32cc08b056d195e5eb8bd90d7e251a32accef19e2165c412894c88ab1154319894e82330c0408c83068c6b090c1d845f78bee25120b0c1610bd2252a319c90b128d185e2c582e28c2b1b8c37086e71282251402580ce8ad715ac4a043c3827a074a1c0c3c3078a0ada1bfc38106fe0aba309c7bf0f8a0b8a115c9430b0208ac2bf46078fc625322d1c893129d168647c86288b3b16842d189608b37231446088bf11860b8c2cd859d12c118066b388c71ad117ce27183030bc7208441382e28bb720ec4f3883c8807100c4a945d9825614622ebc94f078a04ac1cd448b929e0f14095839c8893254411d83c3077626641da4061929204dc0f381d4807b0afc224403b90ba21a44b0403984760c84181402797ae07b45ec4025807200ec4a0894512aa00942af8952804b255401d894500722504012848b12a500964a18061004a009c215803d01e9157e244855f0dd2252a245c48b0912252c2a286e90bbe1c1436a45d58eb60aca239cdb308e636d22e9c817102a0b8a2e8c4eb0efd173e5c58ba08b9b21ac41f40f381e6250a2e5c94b0bbe1b6a2e4c7eb129917163a188f90a250f8e1f1895e8b5b16b42d345c39b2e0cc46cc45bf8eae20ea2cbccef062e33c22cacd671ad2233446782e28b0b082c07a456d81ea250a2b4c2e30e4a1faa077c943130203ba2b0ccc319ad148e695832d1a59039e6db8584807b00ec4a28039128215a401e8873012a039c291895512a6157e244848b129614e42ef84fe8a47157c2b085230ad914c62988dc08b0b14c46df45478a8e25322c1c8c1117e25822b9c8b912a1148e4e88584846708cc291456d8abe15842c145238e5e253a224c453089100f62b4803b0072250401e8945109a148c37689468ad3260c4a145638cba169a2a3c2ed135a0bba29bc6390c7a258229ac3310a690f1e6b383c71ad114d61fc83bf081a10da299c7a513aa1e8a298cdbb066636f2297c84d0a5514b63b2876d0f3d148e29189408a5714ec294c86b106d149e3d587ad12c1148e2b289dd0ac514863a289508a3f25142fa89f50be5147639d879a8a330e6c4d6839c8a2f2f5c0f18bd88a2b04fc20c818c8a271e74504879a8a23250437484f884fb09f44a6450d876e26c41dc44ff8e021b52240c333090113ee224895489f3250442685450ac909761b083f684b3097412c82ae81030204287894c89ef253c1cb839f016e0f0c15b44d584c2135227ac13f076113ce2e3862889e30c5418882b689df) (ReplayFast.packedGroup 6 0x332c67247bb9996337a3cacca519751bbe2148c8e8d8731ec64746a198f6325234ec6a10d391ade5ee8bf28d5f2f745fc46a397622f1a34fcbb117990e561ca8ba082cb05945be468d96ca2df22f4c16516ed12b65b28b76893f11dc3578ca688ef10a434f8c90885310a423b849f095a3112214c42918f911de2e184770f82302a2e1c4a50f7e2fd2252c49d0f7a2f7a24ec49d0f762f2224ec49d0f2a2eca24ec3950d462e8a1cac2c5094a2e32162c165093a2de215cc2f300260b141ca4165892a05945b342b185721edc3dc82b10d19158e32281a70d6d14962f588790632171c2d78562869b1bbc1a6885311da241c49744b592561492251c9290d850d761ae84a2880b0d7457884050bd22c2224ac35d092a12d457944558b86115234dc69b08a91f162e187c490271a6c3e248119aca35d2407cd631ae920366b28d729017358c6b948079a82354a400cd411aa11ff668784b28ff333b468047f799d634023facced19fd1fbe6758cfe8fd7330c66c47e9993632c23f3cc9d19611f9664e8cb28fc712a4643442797fe109a3f0cc01084d1f7e5ea8bea8fbb2ea45de400b80162e62255c00b172d128e578849486bb128c1ae8ac689472b0c56e447f9b8611fa24dcdc31b8d08061008b8088eb08045bf400b8402002c5c1438d88ea2da2100c7dd093612ac2518201071a2cc23eec47516d91f6e23a8b6a88ff371423f45319b7214c222acda908a91f166d384548e0b369438247c39b461c122e1cd810b851a6e6bf85c28d2b35ec34a45bb9af216ea259cd1d096512c668d84b08a473464291869b1a49148e2918d308d5f323434fc42918f112a662584a8894f312425344a1988e128234ecc43093d10a6256869d0d3e31042148c508d3f1a7c62f469d8d3a31b2213cc11084d125e607849688f7303423d46a1981211da256c7c1095a1a8460386af182d1a863508c248f832fc43dfcbdb0f7b2f143ddcbaf0f2b2e7c351cb89094b2dd424ec16516c51256583840482cb17a40b284a5093a2ca4582849482cb05945aa45e995de12d65618ad886af295c1ab449194aa0d5a23fc4b508fe12446e8447f88fe376225ac4b50bd212446e745e988fe375a2e1c5c31b2a17a46c545c38b86367a34ac6951b2617a46c446958b8636722ddc5bb1b2217a46c345bb8b86366a259c4b30d3634a2259c5231a6912c6258869b1a4d12c62918d32895f12bc34d8d22895f148c69744a9895212bc2148c58895f1a7c63344a98d3a31d2253c4a7095210a462b44a98d3e3192253c69d18e5128625084a708523152253c69f18c5128634e8c70893f127c250842918a5128634f8c60893f1a746374427884e127c3578c1e893f1a8461644978966125c3578c1c892f1a84615447b896211ec3578c1a88f71a846144477895e11dc3578c1888ef1a84613447588ea12a41008b2d094111d60b28b58880b1014253849f092e2caa202c16516ad0d5e23d869506ae11dc20284750d450de62dd894686df0de44a8836f10f6253a38dcd8d0836363a1a9c87306a6250a092c31902ce04e409246a999de33c432a86a88d0f00043af873d0e351a164a688190d0919e64a587010cf115c64a884690ae11766000868686cf0c641b38129024901e617980ad011a01e22d0c05509c2168201ec03d12a916b618c85ac8b3b253c1e285d88b3722fc460859d0b35087e000822706ca087a21ac4351289074e4a483a9075a074a217c005085d1e4e18389b1061110b62ab865f085901b6049806d06091e46038809906091c3e185898306091a0e41a89e510791a064a3868313b21a02004c70f001223f4438893281df03bc07945198a32253a055c32901550ec61d889508cff19fc4a3467d8cfa251a3c6c683128d17f62fe894485d30ba44a6477580021c6a3b2c895129d1d4e45a89508ea30ccc490474f91662542068c0d1128115962b289408acf159c4a046d78dae252a369c6d312951d363f4894c8e971f944a647478002087a232c09508c91d163f3894c865b0cb443a4397872e253a39fc31902490b9e173894c85d70bac4a642ed85da2532178c2f112990bbe177894c8bbb0cac2ee473985e601e206ac0d5128103360668940819f033c4a040d381a6250201bc2e5006d095e0028256873f0e7c4a7439b8736253a1ccc399129d0e761ce894e87670ecc4a843bb877625421dcc3b912a10ede1db895082ab0cac0aa4437866210da0bec17d128905de0bb894480df000c037417382e625120bcc179128905ee0bd894487ef0fdc4a945a78632169a0ebc1d7129107660ec894883ab07544a44219800e08620edc1db12911cce44b894e8e5322644a745f98bf225122fdc5fb128917d62fa89448e3b226c4a746ff869a24ba36dc00912651b6636c894a8dab19ec4a346d19122253a076c0ed128503ae075894289fb0bcc27e457f8afe250a2c0c6db129513462c0894289331b544a543cf8da2252a1e4c3c9079e257a1c7c94f11ce18cc2d1404d809a13444a24201893208045858b0d16062c0406e86ff04022c2c06e8b0116062c342c6894315da2bc456d838f157e02ec56046ff928203fc4a18aeb15e22b6c1c7847d957e155456042018dfe11f45768aeb040211f457587290dfe1c741c78add158611ec34a835708ee1014351847514aa25dc52b472988fa2bac37f894115ae))) (q (q (ReplayFast.packedGroup 6 0x13fe2a884fe8d370cac17145e98db2279c2c043a78a7216021cac3a716e625044ac8ad70bd2173c4b683948923124434d471b905a1ff2257c71b105a12ba2ddc4910b75148e41685228d3b0e9c3ed442990b21a721abc3a710b20d5c2148c948943216425044a5874e0d5c2528bf8894f216425347e390b21f8a23ac3a708e90e361d3838c82cb0d5c1d3816484030e9c1004477874e21641ab84768ddf0d5c1d388590ddd12761d383570939127e1ab83a710b2127c65d49bb86ae0e9c2f445c3874e0d5c2e149b386ae0e9c2528bf293630e9c1ab8394858b0e9c1ab82c4892b0e9c1ab849481bb0e9c1ab80dc8fbb002c3ee48138922204a22ac49108a91f1624887c48d2b124434a48078e36201a400c71b100112c641684b0896720b468884b2935b1c6c69e472d8e3634fa29ec53d0a820aca119c72d046625324d5c94101f2011406a49a9827a1cfa4d2c24106011a96352894a933f04fc0ed499d933e0fda4ccc6ad17562ed235cc6bd0d720b8a290c943069e03c4215808f00ae0aba122c2450a410346069897301a1265e3a58a010e8926564a285fd13d617da158cc9f056232824b1c84912c50c8e26f88f90f350c6e18d832312bd020604089468b1b2c0c2c68b0086bb2534663859706b926466b78d710c02355c6ad498f8dda17d24c6cd67116235a24c5c357074e0b1438885ce930b1d7442388349307254c203815b07ed26061518c9318ee31fa4bfc4911ac2256c40887c50d2a25de29887c301ce25d24b8c7550eb20aca48fc8c707ae2542255c6e1128d002e1d384ab123e2dcc48e89710015247e23a800a923b065c5af471b92a634dc1b78d38874f2c9438d8b25164e24741d38946923b04b44a2471b929e0de459344918e36254a1abc35712b22504267849090b3247448f894c905b3454689882d10b225024bacdc908fd25c61c6820092df25441d8835f02fe23fa4b6c71116c124f64a88243082e0ec246dc94d0a12209c332421d843a086c2bf435b86b62542458c8db11b20b8a19cc339067e257a3c8c93d11620ada129c7a104a613aa036c06d0f2203524b5c23b06221c3a4b4cb0301fe2c022a7c05510d6250a2a5c54b0a9e0aca4b3c05711bf00fc01b458b9282162c26488df12cb275c2b348df91be25024b1c50b0c0d22f63a188bc91d323a4201451f928a239c2db851e8807100c4a742758efe09d43be42698daa09a433f4917847e1d1a021c043006d242e39e82b284ab0954315459187021432042c0851215163e2c8858f12c11e06275878105c518de48b87848b63106c3cf42a7854e0ada21ac9450c6e16c421a89cf0bf90fe61fc895e92bb18dc171495b9ade35c41e38d551ab510164a88135078a14321aecccf19c633da06ec35d01ba10124acc491009a0d5a4abcc7f192519465c28651170d24fe6b388db1ad124f64a6807f062a151a0cbcb85032e2e1a49dccef064e33c249cc945056e214c022817c926f11bc121830113760c3249acd491ab524ce4a1809101d524c65c2864d170d24be0798119096d24b607c89428bc733bc2f18cf0849717241258606878325440ea83b907820e041df81e112bd24ae04380aa92531e7c50287a092432e143228b86923f30f41198c3e905b344c4168d14923b30f43968c3e91ff0f0447f491b97ae1ae45ec4919896e033a48bc9cf0f05245626f8942918b16d446286d09227020428580cc82232c0c5808111022e0ada488c5a7056524366738cfa921701ec39c4145828a257a39ac4eb05c61cd43d247818e4e1e021c5c38b056d23fe1df895e91f71cd429944138826254247bcbb5179523d63bf8a010f0123c626f85c488270efc20983b891db140427e44bf897e0d622b4c72b04231df4108878484fb253413e84e30a1215a246fc4c90b1615aa460c94d0e56242430348bb899a239c3be48b99282142c3768564916f2524237813f0df911664868459129922264a685091111226e36a82490ce522064a7887d1101108e276842290a3226c18046fb929a242437d45cb8dc2172a422c84510a2160a45ac1d7132e0762459c2b311420d62402c245100a0c0236ec6e10bbe1b720bec94502ee264c0be48b1929a08bc18882f0915f0f3c4fb86d69147130c1ac48a18bda17ac159489f82ba0aba44dc095012215fa383c94f12c2160c46f87328df31be43838582913308ac268821310f9225e2f385e50565225626283588847254409f846f01721e8c3cf824508460ec2449c32b09e122464a6850512122222447c55112821b8c2c48507109a139a446c94f12121cac3b245ad8bca16b2444c94d0e5620a2441c2e309d61cdc3d24881929e1c7439487270b6a0b8a43fc87710f20aca343c7210ee9067e43b8686833306640cf84f090fb230c46282e2870f0e1c4a046878e461a1a1b6c36b06d921ee112874690eb09043a34873837206dc157486d84521d1a432c6f90dbe1b5a430c18f032613c242dc1f703fa1b5a42bc1390e7d214e0c78193056d20fe3bb87790b4511663198459129d01264a28049032605e2418c04102d200da416c34110ae2532415ccfb19fa165c6718cc5199d20a64a688470c0d206e4a585df0dc21b6240cc94b0bda15641e7446192a20f0423083ba902f250406a897d019d20564a8846f027a0ec23e0cd471ab112be69d8d17095d1efe6798d048f7b) (ReplayFast.packedGroup 6 0x1bd466d450f89d6143c26588f494d70f5448f82b686df0dbc4a944d989b22962534c6b9128d194e5c28653170d246e48d89468f73327c3dc8ca0940b2f8c5d586a28da323a41ff86d0939f247c50247538ec213743cd474f92a21d3c5098752854f211c3ab85da81af327c65080d7054d17f62fe89cf0bf504b6096894694cf211c2df4a6589ae18ec31644e58c7218f42724a0587aa2812531c0a5077529864a7837b07fe297e05b839e8407080c34c4a1b92a204fc50d45bf90c616fa52ec08712f527d64a8813713e9296e36f86f70db1184e64f8613194110864a8842109e91cb660281fd18050806396820113462dea100c2011725268e5c28b8713462dca3e6ccb7196a0b0c3e6894c94b315044514a57929e16dc3958a238da2168e50985a293a3142c45c8565128a1b8c0af894a8b27164c2cc82e2937f121c4aa44f592a211ac27a489982c620123b2c941067a012c0654729943e0ae2330c94f0eca280c394454d8cc2251a2a4c5490a9a0aca1d9c9430696016a1adc95106b6108412189bf0765224e5b0868d128a2e3c5c8819716e612b242cc1f31445214615f8a3b14462532403c71f03e61dd20d0ccf719f21bd466d87ba8337066c0d084f08ea324043a847df8fbe2f3c5e142478ace091c2b2472f893212344aa42818b460a0439946338aa61b4a1e0c3c1129110c6440894f10fa18cc4f689090e6610c439782e311260bc237cc9430df22262400c94f0b06258448087648e3711b442846f38e361bca259c4b30de51286259880088f711ec250447588ea2e4a396c20117291bce396880689531cb46a744a7894e21642548c888de3129c642464b894e320a258cd0d0961191e2cb894d0bc6192c32386a88aab02cc2aa894283fb1bc44a386f303fa2502378c9450de2251a2a9c0b30aa6250a2d3c1cd0b4d18be010862e92cf250407c8a1f01a5045616481148bd317a44a5486d824e27421d3c94b0e020e9a402c0af12cd11c623888048b97172c4a5486590ca252a418c26110610d961b2824110d915764a8846b0ab90ae600682b882b301540ac490b84be0dd44854a27898a289a1e9cd671ad20f341e9436b86d60af411485d8932f265c4a6499d933a254a457c8af1295067e3e4819e8d1b1a743464a55891e254a375c943010e03c22cdc5830b361bac2734a5386ea0ddc1574a5189921e0a527c37f0e8d293639589090fd9292e1b989509493342c2584a4789be18a22d3c5a7129d29164a78409077e0e7a2d3c87d0b6a1d9205dc5af0b4d02ce05980bb128125e64a180f112f203ca521c71b10010566057815911bd29063008950947f0b144d885cf032e2dca4bdc94301e225ec2b649ad99ee148e4d68d070a45234e4698d68916b22d44a4495d8c762572082c021003e2c0c5808111020a25042c689429323253c6a18d491ac22044409853112ea039c3e189910d2928de51d8463108e28da4dacc9f0f6232823dfcc9f136a3282257c7bf095d28ee3e68a3a947b02f451dc2bf129928ce4a98407146528e624c820503b128de15f894c946b27c42eac75d0ba928ce2f783f6946321ac26f879e891b1234493894a8aff250c435857e93bf252c1e789df0db1116622c8946945f250c10180f081a303444a04115857e25343e68716821f23fc0878115070127865e58be0931f2514266898e905b250456b882c92c720f44f088329257258c4a64027804e145c4af462f896e24aa315c3b1023a0ee22e0c5c111f218ac4fc862e945b1f3c3e882b287fb03ec07e83c9096d0fe61fe83f8944b25043768a2494570dd443a4a29844a09ea2f0c4dd0bc213041ac43d387a6257a513c5e1097928964a0884d099a159a511c849106928864a4846f078513fe27f894a87c7359c6b483dd07c516e65eb86b917b112061928480835b287c40b41a9835206b44af412d825a16e44a24739811e1ce250fc0ad015e0aba50ec72d1a99238e048897c8dff1b9447186fe9437254420c83b0918f254420c83b887ab0f544638950943315642ab82b29313253411782ea81d703ac4c480ec942f213c42382ec93ff252c2ac89fe86f3253c1bc86d0935f0914387497d860e26bc18242eb929a0bc44be82ea93ff06f40ca89ff1295285604883069417014c0774a098122250a503c6e3128d0e1e371850b0ac902060408386940b22c400182b69403014c15b49ff8dc2225c36949fb80060c8415b49f780a20ada4fac0b706bd1d063a0877493e7218c2e2455b8ab624b406849f18a8a213441a49ef8eb61a1a4f5c1a9035a03624f2c20513ca25224f4c5df09fd279604886988dcf1b8c2ad892d0dcd27762ef85fa8a2325042668510925b15142a8892d12811b9e4a086e10dce251402280ce93b72514096817893af1b84373817693ab024407649d18262057439f43a182560f141d0442b885601c4075412d825a0de44a749cb9392016c08c82b6816702cc2aa894284ff1aac65442118f0a084413f82e2836b06d44a449c9928603dc04480f080ef033403b80ce938f2e145c381a7035e0ada4e2c34f0c2f024418045898b12185a053c175014e05da4e0c757109a20da4dec4df09a1256607d80fd12bd242e15e824110f50d0619b83410eae176a416c0dd092a25a457547fd91f213cc4858512871f253c390838e85cf253417389b705d11f6e43585511065)) (q (ReplayFast.packedGroup 6 0x333c4158d671ad2338c52483e7119e28740978a8f0f99159649885ce841f083c2b24b51848a26da0a2c12b028909fe13f8aee969f00fc4a04b4d99262cd208dcb0302362c025a5c55303ea0f3a5a4ccef19e22d1e18e8b45864a257a3a2c31d0e8906260c48b729687044c0874b4197f6125a535cd6714d635a234dc3270d352cfe43a82ae934b11a4157845713492cf65c78ae69677350c66d8ce70ff2290c4a78ccf1056338c5248d4308e628746b38d69127e25fc1eb812f13592ca61668b28967302241938302966f158c5c34b3599522bba599c8471432118a598c4ad0b9d2cbe039809b12f90cd61a983350bb52cb6026804b0ef914fe29f8858965733bc67889fb064a0c740d44b29811e0c02593c1390df92c3e5878d68964b173c5db4a478e02291a591c5cf0d450c2e278830a8e0b33bc678893b0d35039e38280e696433204649469b904e1a6a58fcce3163b32a45778cce95e32e145c389c706522bc2589ca1d1b422c4a32ccce313590c2e1858307046e196258dcbf708f52c662e78bb717952c5e11e8300962b339c3fc882b148629244058a1d1627357c588cd6f0b871a544bb41a196c2251467b81a112761dd439689c70d86170c2144b0f87ca0f9c15b4b0d9ace22c46b4498b89ae18b242bccd119c606844c58cf6906307e40bb465b80aa02bc41844ef836e215a0a9c65b09dd01064a18091008203d40a9895892eb25d415746ef80022862020c94301de0104075417f812203aa020c17f12b100de02080368a931524352c7010d4a27f424c44778dde11dc39682a318ed2c2e01d883c961316d444e4b078d861cb2582c0eb12852bfe25b80ee8d2f251c484869695a72f5c5698bd88db71c0c36d4af98ac22be257ec6b512c12bee4a58aa9153119963958664921f243c4b048518592214257cc7ef14851c8e5b98722841f083c2734af78a160ab648482ac8e4726ec39146718a1619c257acad3056d27ee49d82b70eeb33bc1908cf08e47173c4b680b2825f33bc678893b13f6178a093c12f024d1916391873d0ee9170632285c095e71c8c3034af18c8a19341714ae397ae2f82567c32905c509561358254947f09141814025804a2b8a4e9c6ef0e59232e677831d19e1232646488cb12c1150e2a184c30ac926463d089d30f4924ae391892a9317165c662497588ae17623e1c7c301cd113e225844f12bd20ee22c8909072d14ee29d8867107511ce239897481672b3c0598a3e92ff11cc4c847cd88e625fa1cac0b3159e0e523cacacf0166262a396c7cd0f290d5e56780b30e5a0d5a252c0b3159e12923f5c7cd0fd515863e6856082cb02cc0b246ef81662b3c377449d81662b3c24e49bb816626ea2e1c0b3159e170a4d9c0b3159e26ca4d8c0b3159e26c2162c0b30589037605980dc8b9f2b3c2e747dd959e1f72005cacf00162ea45df453188e614c2073c47301cd2bbe3e68cbe95d32b3c5d34ae7959e2e92572c7cd198119c642a88c089df19c4277852695c7013c01b4ae1836a06cc38c46eb83c6075224fc1290e7d052e0ff81010dd505161cd8145072e052c1cd4477959e1f3405984770f2a1efc24f497788e61f144bb48b194d60ca445844938926279256fc46f14351abe357847a95bb21ac1534adb84820c124dec94310d626f2091c12315b3039415b49cd8e562a9a098c131024f049c39f47bf8f7e322a239c4731291066e5e886ac833306640cd80d889b7139c4e684da95a707ac4a448578252215a567cb9b036a2e724cccbc3179e2662101c94b0932080c5674ad1821603b2031c063056d2a3e67b8a8e959f1c044a14acd943a357a565c75f0ec20aca564c95506d22b1e4aa846d0079080e4f2820309312b164a7823106f5227e0b1889e95871adc2144ac1929e08c4229839e808f011c13d4abf8a861d842f044af8f7612ba55ec7370f41261e184898706152aee5eb81e717b12ae60f58bab17b22ed44f04ab7825605e255ac0b312862bb44b482c4954b1514552482d856628b43ba449588da1bf223ec0b3092a20b2059cabf158211f405989428a9b2edc5e58a04836b06d42a6894a9567137c43787a69563211c0f98682955f21ac3d342038122080a556c64b192d2aae42689409553197432f82b28e9725343328a0f0e95125624a80dd0b1a2bb2553c94d108e1722552c6e909312a8e4a1846f01220c0c4a182450476090c25b8aa30f411a6e19088210d352a8e27080f28f0701340258782954313744514a9f929e0adc11784f6953b250407c8a768c2f11bc30b48a38a86228a54dc24308de271254cc94b0dc61c6254bc091136d2a5623d8be117ed2a4e15e82ae95230afc5454a8f8a4635224dbc301136e0c0a546c35d0a452a2e278896b060e022415b4a8982520e5a543c2e901260bc21b3c13d06cd11ee396847a88531cb421444978e5a125a3f0c72d0fc1109e396842688ef1cb423b46ef8e5a1bba24fc72d093d2a1612185329233250405389188d371a6c15b45b1882e16c2541c2bd150308d43a34a7f867a253253ec307060a0d4c12287a494f725441218571014a0ec253cc45709f529de4a08045102d29d64a585eb0cf129ce4a9837307ed29c64a9836114df10041fb4a6d827e0ef215dc2bb0586118a4bacccf19d21fe4521880b102614c44ba80e70f861a546b78d5f143a292467d882b11eb) (ReplayFast.packedGroup 6 0x10b44488a4d012a1fc423682bf062e0c1a0d3c489154e252a0a1cc77139d034e2818a34818f228435240bb9b422f0c4a4895309122fb44a58d77090e340c24183e907e605442468b61071a080400589450832105c206846b16e6322c5bd871712822b5c423847d08c612b42a88aa112862bb45dd899912d20e543ef8b410a9a129c58d86f1192e1f943ab86ab054e0cd465688630fd6336c0488947154e355c05d81f917560c7c6628adf19ce1fe413b8953090e1234244894b082e1c5c4a2894102a20fcc1f484831a0635dc4a4840d0832322c1f8884708c62fb45e18b61071a2dcc5bd8ad708fa12b45508551128625a457683950a9a2c6c1538757066a08045dd899916821bc464b86ab195a002c3ef84a70fca1fac05d897308d6218c04881f9063e230404085550e561d340a180d3198a2b7c5d586a3154e355c2ab83ef083607b44a2894103f20c7c5d58973154e355c35587570aa215546458b730d9a1b2c0d389090eae1cac19e833b018e22243a6895f01e60c9427082570605069e13d87b10e56250c56b8941128a23043a680810cce00e40698bd912b212dc15c81a683db0544235894301220c7c66281fd17da252c246833b018e009c4af80f115860c941028c810f260c0c2f48c93087609141d288a1166a12044f78b3b03da222c340427798ee31fc6498b35199e2cec4158ce3078e2924379880b1026126c23f87c30d2a35bc6af84a90a4609dc67b81d79196009a0a1c94908d6024401c8959096e050c09b81e50f26111c0eb431f857e036418342b988960e8212bc24504a502ee5538d57121215444a1886301221aac3958555128211ac4a2825718ee31fc6498b35063e15444a188630122336c3ab85570ab2155401f80450f062cb43d78789161a11e46a188850d0e286455488a1063202ec4d285bd03720ae444484ea863f1bec0538959096e08ec18f830282ef07e40538b2b02ed2a9e2928aa68df70354067881701021bea572c479136620424c9c943069e11b404880ef05220c02489c863054d13ce2a889430aae15541a784f30e3e1d6c41e87f312921d3456381b7037225d2279ca1911420c64279897509c21cb604780f2828b05144a744b9814e12e2356c94b0a8a2a6223ccae7162906be4c9894e834f2d841c6820116f611f42568aa1177625144a1896915da02cc5db8bd10d5a002c3ef8b41094e1fa42528b1b0de2325c65687eb198a1d3456f8b3b166a324c6408ac30d4612745e08b85170e24c40d381af0d362a8a13bc46919b62d844a288570e5a1b0c561849d170a2e1c0d38b2b035e33dc6718ccf1522331212bc4691282251402580a704ae0afc54e8a8a84af1cac460874d08f212e448980fb07fa050c11d827704ad2a9e0cf8a18940b33a467d49d9812225e20d5cb8503562e1a4e7c6a10d562cd2408cc811699053e07b80fb01f2053a3a6c847154e1c964ec874c8acb2f0c4a485650e4a2812403cb37170917766b389cf1ad1170e254897f1abe0f1c6b788110b8516d62da85dc8e53004c00a87288fc31d6c0e08806837f06540df44a78fc2129a213c427094d1f8e3f087e28a63109c3f1449b8a62126a3f5cae50fd52b9e5728cd495bf2b94669447588ea2ba2100c20115d1125e5fe849695432e445734203840625222a4c549129529f64be8a7c93a327444a04a8389122552505cb4512951426284894c873f0e7c4a646a58d4a252a322c8770c89150e2a18940892b12544a448a395be2542317c75d154113662f684d88b4f07442d3455b8a8a156c4a04371803e18ba0abc37102ad19c6338894c89b7136c4a0486d8eba228a110c22115051436286895086ef0ddc4364365857a0d9242bc85706b9048e04d8122889f28744bf4429808a03e40c9805100dd0f865b3842887bf0f7c1f084b6828b03ec07e8959028a113c1ef839889a7250c07c8a0a897f134c25f4b5796062c045ab8110919323246b44b71928221541c384c315510ab61568946936726cc2144b0f961e359a0efc1df02a9076e34c807303b52dbe5f086ae8297052c4a144a59786153223dc4a508f50e1e1c3894096db1ebc26b87a695fb2f5c5ec865715f92dae2e7869e96d3218c3a946158a4618525b3cbab1365166e2cd894096cb2a742784b63809e0ada0bdc17b12e605e2449c89315cd2bbe6558aee8c2b352425487cc83ef25040258615019e07dc36c4b458a721a92594c85313b5264e47f8992829f03f44a78363089e13da08dc11b004d05360a7814d12bd050e0a18b4488cf09142334ab989d628c24c9c44f07311c962e780051572271a085cb0302162c0229fc34f16510e7e3928821154d0e661cc894e837f06fc29f4399873e264c1cc4b5d9082217441e4b5b83520ada4cbc943012205fc2708b5a8a13142441389968c0f1164229860696b70c044e58245065613ac3d04145929e03ec07e8145096d2d66293879e8d17359c6b4859507ce0f943454b57800a164a588c46d0602110e4a7844308762a2422b40eb81d6250a2bbc577085905fe0bf894295eb2f5c5ec883183ce2bd2277cad512822d844a2894315d61634059415782ae13ba075c091041603aa2b2cbc317c228142b285b88d6f10a435b81eb97ae2f642dc81eb03ce1ac2066cd5f0f9a20446a48d450c022c42034c069019906460c8883096ab12a46af4b5388e6)))) (q (q (q (ReplayFast.packedGroup 6 0x1a62044c01f0032022427883068da72504285884909cd07be0fe81b503de1b4a53dc2bd04821c3a055c315011203dc05545f1825a07f402685f102e929e623e869d16f62cf42524191832225121bac95104820dd44514a6f8482185a536cd6f12ef1a544bb4435928a177c21a4a5f899a239c2ff4a518f5e294252ecbc3136523264648d6682f705ec4a249c792862bb44b489ba8e6b31dc39a4977924e25da448c94d0f962242343c73d0d0d03964e387111289029607280a503a929664a481330df9295e0be80a700c5278e27882ea81930c1c1a9879a8143028406481d490c325142788861156d244e3d688f30f4122e63af8a188b87355c2e189508e73278c4a7457b88d2090c29f87148aef239c39c44c188d613ea069c0d312a90ed64a4813f0769034e49380d30aee25044a3865d090e21242a288b909822aa43ad88588aef15dc4ba89488aef034c49389470dc2197432f84870912175455885e70aa212644a3865d0cbe121c2bd40d3924e15dc4a086e90a8a244c2f385e503e6121c069491389121b4a2bbc57712ea2522402ca5f072d1a0e3e389128aef249c2438489128e1b844ff88050bca07cc42385510d0622bc38985770ba9034e4a080d30a2115063748540949b15843f74a3f82660ada50ac15b10a60632507c899055d17ee282869687471b842db85fa84230e8c10845f98c7617e24f1c90913c527be285869693c7253c4738a56918f254409f88c69357148c58f8cf68da32cbc15b457b8baa02f4558857b1129168e2d186d0933f21ac56580bc93272c144a0498582b629ba392c8670aa21c4a271c9410a16144221bc27d09c61c920b3c16902cd0f6e1ed843691e3252410588f092f7247459e497992a211a453d497592860164105881092e735dc34a4939826a231a469c8d31acd24562ac8557072922ee2ea88ba889f33446a1885719c6148c67e8a490942113a488c95108d224f21d1ca0f0f9607cc2ea83a291e32524235813f0d3123762358a6c91972524235899e917f1b8455486d290df2ed44f08b1a90ab1a343888b3c907711b453c4839928603dc52e481192860d3c0bf416782ce0aba402c6d313c61b62319c1f50c651fc637185418a8a1b4a24bcbe1092d05463258150835f25042a081ae8a87250442a85428837106c4a947b992822b5c55a47898036006400e89388efb32b43f5474592aa0d8c23484fa8e731cac3be45438a8607ca39acc8b0d562c1a396c5ed03e5035e06b83290c251bee00d8a6a8de714f454c457f922a15fa24dc94513f62cac022817288ff126c23f439f8e3e20a21cdc08901e506860d0894a82f3253c4a2812b0736037c0bc426b873e142417140d584d619f2049c09301a9110e2758442806700bc01980ee86cf06dc1b346ad8372020403c45bd859216f2321c6b90cf9130e261887e8c8321bc47845d98e8621bc19145d789be08aa2e6c4dd14b116f61a583868b27068c15b4211849608442e4413b864204ea2bec5510b99159667b84b08a9b237445f871c8a431bc464b450388ae2694279c1b900f112060fe89aa8887135c3d0440f88ae1ce21f7c4eb0e6a135c49443a78a4a0aca1d2c8a112210e5643f89ef05650e1e2368a148677252423681b7164d0b3e3a188630a4a1d4c15942b9928602b439642b5859e0b5418342778aca2b8a12bc1f9102d07b658185931601075e320864312c106be4a0885509860e1a0d3c9470cba1b8c57b41a181ba11f45768ad70dc60e9a0c3c0dd0959054664b814d995a2b7a0a3c1870d31051659a8aef0f721b0c2dc8ac282770c9c18e8b5a817712344a98487091225141f783e90176251c0f6884716c20e34100800b17562ee43ef8d45129e2f0c4a48bed129635dc681848308360fc40a88da10276254c2438847091a051c4a9840f091a121c244894507de0fa405d894703da211c4a789491296120c1f983f102a20514402814d12a60fcc4a2848d090e12241f783e90176251c0f683f1100a0544241840f028a25244a585550aa206844a2895307de0fa405d841f091a121c244894703da252c2a8894902a2120c20781450aaa0fcc1f88805082e2544423894f083602444bd820509e506862218992829b20d441c89850eb60d4c554814d128a12242468487130a251c42388350eb6252c5548839100a219c22188030bb210b415988a106320f3c50f82050a4105360d3846d0122110c14888e30afa0f3c45082f30a0a10b44ba8579036e04a40bf84fb007a20ec0ff87450299051e4a187570d0504ee645871708c61d5c355891315ae15542a8833519b611f44a18aed156a1a344b48aa1016626642a68b411636129c37887e9192e32b43f5813b082210340a383dd16e635545c28ae482772d8423e868d156a2a844a28aed128625a4059854d16362eac351809108da336c6458d45129e0514079897901e213845b981ff063e331456f8ce70ff2290c0d08943012211b466d8c8b1a8a253c02581d70096175c0d7833b04f60ad409d8aa283af35540eb833b04f60ad409d8a3f0f41075e01383e31586095a0d0cc7718fe324c59a8ccf1056338c5248a1d0f9a35242918cf703ae068212bc81108f107b64a589410a8a27c4356875b16e1069e4028091162102ee4a489530912252c243848d017625444238947034e20d441c89850eb60d4c29282b30a0a) (ReplayFast.packedGroup 6 0x2fb257cc94d01b20baa4f4c25f0e8d22e64f4894a8ba7155c2ac88b90ba5258e0108023003a253c22989628c5b106c20c85df0c59288e511894e94ef177c2f78a711289297e243895490e3137c43888fd0a25295e0b18a70822708140ea40cf81b213c40fc811314ed01de067807714ad27b62438954828b1a840a248d5979e2f92468c8d111aa2582327c955129612244a9430799161aac5a6414597a20512039c07301360c1a324cb85170e192432789608b270c444f58592930f0d0c18789868ca3194c328456f9092142c2b748bb8fd22be2280c6e3109a177c2db84cd0a22297c123850112ba1c9c45d496b909a16fa104c2090f491cce15985d512d516ce2d98a5e8e3b1c744f68732942320dc50888348bff16dc2ff4ad1909a2f12440c8e91101263e55d8b568d632aec35885b890ab239c2db898e8d5f250c0288ad08b871dbc3b685f48a531d5c294447b8f2a2eac351847d10aa12944a386af08f62b4c2dc800501c9088e1118a808a3f2514370851e87fb251c37085fa87a3292429184b30b850f2e1fe83cb07a22562501c095012215fe4a187010aa215fa4b8c2b312e217322b1cb87170a2f5c5ec8ad30d7a158a3bfc94d09a3114c3c8422b94061dfa109c22b09a2084c1714bdb8b6e225a5eac949027212525e9c13707712f463df8b34979b2b3c56147b799262cd43db8ca0959f2b4c5674bc982660752536cd5f101a29b212ec3ff04b92f1e4a8840d077e0eda5e2c5d5106d2f06058855310652efe3af851c8b93092c2e4881f05c515c64a8841706e615c25dec2bf09e20c3222ec701040a11744a44bb383e62cca5d8c16304c2010a2d1cd55075e355a2bbc4c50aed100e20185a2975f2514266851e959f16e44a4800315760ada2f3c1950baa179a031c0df00c519463288acf01c90f7e1ef8958905b06cc4a445d385661cec416438b8ba6000c1c5496b945a1d022cec469057e25aa224c337164d030e2ce80c2880b25441b08419080a250c2248939096e2eb602880f4893f29ec5a240678326014407c804500ce01ba20ec411083a257a1b6c2af06da127a542c245150916464a883610b212ea64aa845306c613023dbcb35028a1edc64f48958a46165c67b45e78bce22524b1c94f06c6030a41ec83312c620f42aa884f164d08be121834f0619030e4a782b7070208ba05fc0bf01860ba2038c94308da0244105811901da01c415b49258a8a249443489c0912f251444b85f4974f082c02c818c973f253c200859c964f250425b8b27056d2d8e4a2812b031e05ea53cc951048620524d0c1b703721c52391c47d0e451e563ca80b3128907b61218b9e83a307740e8896903da250a3e9c353052e144a23ac475170a08041c68b6116be26845c342c3929a0b0c3e9466b8c4a19aa4d8cb6312850846108894c874b06ec1d24437886e253223dc47b136229e25bec9b116f9110e0e68442907720ec4aa46f38de6252a55bcab712a52c1e5838952974b1b8c4a3468790ee1a1a3a0c8770e8126164c289528a8315044a547f18fe2252a2e6c5ed0b991cb62f5872c8a9b15344a748c5918a253a4e6c9cd12992e561be81b71351159e2b3894a858f0b1c5ca40ab80fe02aa4c1c98312a518ce49386329133099c44c4b4b924e2d2a3f0c1bd0fc10e2e1c58cee90ab21544494ba3803a00640724ba18046007c0724b9f88de0c0a083c0e9020e0ec24ecc9d912852e76122873d0e76185c4a84b4781b22d1c3a6c74d1299296e52d894a9737149c01d84ec973308ec09b84b6821f043c4a648bf917e252a5c1c6e909fd1c8e3918b829337252c1ddc897117d0ede4a883bb13360eda335c6f70c462d6226dc66d0cd6136a03ac09b00ea0752117c22f07310e2e678893b07152d0e4a0894500962cba087c22505d104360878b43021a0e0228cc94f06c223fc28c4637846618da11cc23912a1079625b81e512b12e5e2a8886b0179159e24c89fd079d139e371856709ce1324283887c843f090410f434986a60d243894a4f949e0aba5cac07d09e52e4e4ce8b91924e252a11cc23908412e3e67487f91486202c409847f0f861a546b78d5f143a29242cb8cfa8bf717ec4a342bd929a0af411282ee91d7005c008845708da0c02201c8eb08052e361a9834b106d2e2e4a5853915312e2659e87111125057e0af85ef12952ae63ab8ab897072dcc4a28b5f0e222cc2531ca6307612e06206841512b11d0639087408b172504426858a956723e455944f7848a1d0c18240fd928603f41a280f0845b253c15b822d09ed2d8e08c8b630e512dfe09b89ca96fb29e458d4b7986a6218c183437b929e089c1bd493992a20adc1c089388a3b218c28e4b7799f2148a255c08109561b525bac5a705c52d9e4a7823114c12d164a18a1f16892d6e10280f4968b0abc02a80f4966f252c5448678965f250405384b7102d2c9e03f80d082770c9409d4b1584ae0aba507c715141d260e20f825b13052a262f783f6925f253c2008a89129d1ca649789428737250c07b839a84af2504057803f12be256412b408f811e1ca2588c85d106d2c1e20f898486e30dc40f081e912bd2bde47483f695d307e410c4ae59296228433c4ae3808a032a55bc41913050e962e383a4898313044aa4aa3891a25524e2c1fd0dc21b8c3b28944813311b44e24071813201c418346998282)) (q (ReplayFast.packedGroup 6 0x192e32581a095df2f8c58d447588ea2ee2568c4751775002e23a800a840308045dc489d84022eea3cac20100151a7e3ca869e8d471e54351468d8f2a2eda23ec47d0d191a7623e869c81bb037434645018a022502273c4e7128119ae381866a8b27239c44e4347802a0d1a201c403129d062e0c58592956725244a880a517a517262e4894c874b07041d249ef93de251a2fbc5f71299295e243895494a7295c4a946ff920a1bfa2f3c1bb0bcd110e0e384428fa7255423681b9059a1c8a277c41b09dd15ae2b589408eb31c8c4aa475588361f4a343c7550d0d17363ac85cc83e307340f848938d0625323bcc89314a625522fac77b0ef217d2529c48912a5282e3ab884703e615f2449ca0b15ae29a45058ad708fa294c44986e10bbe13fa529cbed14162b5c23e869d0402294c5dd842716822662534cbed08fa1a7410089e7171229a2505c955141612244a94a91945a1c9244ec5b710fa1cac484889c8e831d6c3e78740941715145f6895514162a4457680dd0d3a08045298bbb084e2d044cc4a9197da29a4100838d15222d82534ca5314d1282e3718ab30dc6282c38c85eb0cbe254c435848715a12ace4a18aed01ba1a74449882d0e3206d432f865d1566121c4a94ab3957e28d455481f30002254c4a6865b011e2f541574a918bbe282a545c9450dc22f6a53fcb7b0ca62cf23f3c7df0fcd29a62138a69168129b65a084268fcf1f9c2134a6997762662358c0dd0d390d6e09f835a8ca72b4c5d186530d61294e0058bbb0fbd279e4a18aed12d205920d1cb2b034606945a449e39916324c13f4989909a151450845fd8bfa2512477c52712c223bc3d248e980ae03ba386c8f914ca1c341714311862225321b6cb63096d0c4618889888047227c1b6401d80460072332c943056e12dc02780ee847f226411f45f7921219920d6c9410042007c25b81ac872f17dc09688e9072d263e4a682bf13c5246e66d835c8b031b644f38580891f2b0c4d9891b131d11e63558c8b18ee192c64b8cad0fd6336c63f8c93166a11e4493848f12950826104879a94971d5c1f7424792821334123464d970a2e1c5d1864d16190196243895480bf017c03280ee9477120c4aa498394762552361cb3515de1efc361423f869e2a2a087ca7f021d079e4a8823f084105560f38154910713ac27688f909ae220a4b2c92712fd1d9e3b387710f3d228e122873d114514464a085070a2124465258910912f254409b83c506bd22364a88a53127915ae4b2856a903b253c2d7888c8ebb0b1c1bf4439928a06f40ca88e7098a225a0f8c1f114d10bbe677881d19e1007600e8237177906c60d8831a813728745364083950e020c21c81d88107026c04182ee8787252423583c289b31d7426c416f82de2e9a416cb730e222f123f3c99916811f9637086e3169e2512391c9c309f5173e4a989c3130513be270829b0a2512b6206841512bd12961a9886b16090d1e20c8a5304820ef2185c7230d4508f6236823c854b2524045807303b108f615f830a846b2a0443941a18fca1f9c3df8c96822311a454840b3928e04440d08aeb01ba224c252894316c225140da848d134e2e2c56b80b316062c040828599046904460d08aeb01ba224c2528943105a1c042778b6100360074088879515ae14e4371834683432d844a281b503422bb406e8893094a20b411e81970b9e1ee42a289490366251c4938a98847b068457680dd112612945b984ac846b252435884c883432c5c4a4823515ae11f41528945169a25044a98a0f15021c540d08951069e08f45e78b7300b2107c14e87570f622aca5e7c893094a12b2559c74315652c5e11a8ad708fa224c0d0895111f2251c2648bd717b2246c35e8ab8956b137c47c85eb114221ac39e8acb0f352a2e1578457162d08d611a894895030d3c048823d11d512b64a38b61128a224c25684c90ac6173a11ac1b3128e252c37185390e020d1a0e2c2351502047c38741a1929206cc4a58947038a2d844a281b50bde068444984a50992158c2e784ad16e6056c4a94a5188fa12b20e2c1c508fa2b5c4a481b312960374576853910d629420e2c893094a2d840e28b73095a173c4a389450ac61322302cba11746167423484f115e22a2c38787a906a62a12222c46901b21c3a1a3c1b5091a269c36b42a5801e005c5e741c5838a2522054c0a9022507164a981b317da2c6c4498bab176a07144a3820b027e11ac2528945032e173c4168605088a2d840da84c903aa2f6448d86bd054a268455c8bdf0f710a964a38ad31576246c4a98419036625140da83f7091a121424183fb004e2f7420c820b16c225144a08ad7156a019c0ac8ab9056e21cc02c823f068e0a925efc545124e2a625eec54515310a96152829c8c0b2d844a281b5129206cc4a3894b0c0a11f456b89490366252c06e8aed0a72251c0da89271531181644984a5099218142b185cf095a2dcc312848d13be0f3c4a08ad70aa22ad25e8c953080e0fda598c54510c62702528c953091a121c4e046058c3618145b98b871661230e4a681f30ce11c9e4a7872711861c72264c949178606cc5d58bed10dd09de13b8b1a845729443d784c9045520b64a5882c979f21cc4a44bc596f62cf25abc1f3054d27865a0882d17d907160e28bc317ae278238ec71d129d2d360dc8948894b129458d89490366) (ReplayFast.packedGroup 6 0x21dc43c854b012a12341a489b71122251a2f8c943115621ac3ab83228bc3250c27e8955091a21dc43c853c8a9325544d08ba88a7b152c0b8894689fb254c244895485db251447382ec8963254c2438954888b14f4374868e87470e8c4a2442d88ae2a6a201c8351422260c54d43cf8e1625720c5c94b0bbe159c0c588be875f22744cc437983fe078404381d8835b12244aa418b91ce17b437085e7098a18242ff4171929617b4352408f92a6255404784890afe252a070c6ed175d023e4a98955011e12244a5408f835a21dc43c8a1912a625541b78469090e12242468a37080625141e7803d01c2023c4a381950bda18bc4a0895508d221dc43c8a190ace152410289e512920ebc5c4828f1021023e4aa848d12a6121c3ab887710f2286445588a702e220dc04784dd0bda12f43b787a6811f06b41b7895508d2254c43b887914321d5c0b88359129a251c2468487138225040478a370eb21134419883708b212142418489031622ac45488a714262aa451689490be22a6c44f84450f4a0fdc57b83170ed20fec1c38379068a26a458a40e19a8621dc43c8a19035a25540708953090e1224246840316c20e343ca8945146e2fb468187570d5631dc6bb8da110fe2ecc5dc894d198e336c3028597128e2eac57d820112922b5c3ef8a9b08fa14c46458b3d0fd226642b08b410fde2ab4521814d19ce33ec5248a1d12ca148c1ae8b35192631fc23e8b3d176a2f0c45b8bcb16e610b457743cf90ee21e450c895512a61d5c4a683cf06b110b65288b228807177c51388bf128d05c60d6895312aa11a4243887710f228642468a370eb212240c5836f06a6218c1e78947054221fc5548afb05e6252438c85f112820e1c0fe889f05a60b6c1fb80cb007e05c44d482ae85430b942f682a0879f218c1a981ad12a62554234848710ee21e450c848d146e1d64244894d16662ecc39682e5128e0a8624684690ace27942498949075e02443534251892618a2070c95508d206b443b88791432254c2438489091a038412889e5092625241d782a112a62554244848d10ee21e407085ef14320f3c43b88791432289a1e7c8bf128d0a864a2816308ae0a840ca876109ba2e244598a9b0ef62842150c95310fe0bcc44f890b129a10b44a342518bde21dc43c8a190ace251a070c8a7115a06b445b818b01c20f3c43b894912aa12344a9848708d221e450c836f13ca124c1d7825117a20fdc4a282a110ee0b9455489468543115c20182f310fe2b2c5c485e115362504150808f1299100e4a983ff12aa0dbc22b883b149e116411984030b6e251a1e7c3cf09ba17b431443cf90ee2aa44a340e190ee21e44a981ad12aa11a4244848d1432062c1b7871901c2279424983af04a22f444a286e1128d03861b7887710f225544a9818b035a121c244848d08d2286438c81fd1292024440c88af079e21fc4a282f31466101c3b184d5177228845038947128210b4025894d057e1d942ce833d0eb20b6c48c80e1070d09464a9895504b6098426a845705e62e22124c24904a21d2a1acc487091a02f2176c4c5151506ce1a98863022106b60da887710f228644aa88ab1152251c1ac842d129a0afc0d688630fa213f447688090102250418b8341087a0bb20d6c955036a25240d98359128e10b44a685f1169a0afc54d8c8b0b3a336c2cb8cc717562fb40db81b910ee21e450c8d7712a6368435581ad091a25520d6c7190de607f437087e512822b5c0d6894516c202cc50f869d08fa039444f8b2f04022cf4200840713321acc6a18c7713c21fa463f85210ac2324c0a687ef166a339c48d882b0962128450e89650a46121c68145f192aa0afc54d8091128e11ac43b8879143222ac45488a7142609043ab88eb14f60d4c18b848d088b1e943d587190db61b9436f88ef02a61d421acc949012225540db81b91156229c43f82e508ae111443b88a110f22864565887f09ba0d644a9886316560194551876f1421111654d8b4e8317254c4aa8487082e0eac244894b0afe062c2238b89115206d44a48947085a253443b88791432123438c86df0dca120c1d683a9082a103445588a7142602443ab8bb90e1e185c222831706a62e3437587510db6210c477418b90ee21e44a98955090e12244a58a19082e15fc24683ab075222ac4538a370eae1d645c48195176625344a3865f15f61c644a481fd0dc225145dc870f0c2e062c30b8353176e2e320c5c2db06a62e343d287690eca254c1d48955090e21dc43c84891296286420b848d146e1d6422c88a711561d5c221857f07d2120c1f983ab082a1034509819517662534229894706f2288c32f88c515f616dc38c8941128a19dc0bd85f109fa1e043e883290e1e062c2224bb990c61f444194bb78eda1e925c4c8ab114e21fc3a98b6912920d4c30b4b4f85ca1d4c1a989a48dd725240ff86ea9497218c5254b4d90e62522595c8f90e861e9a58dc35306961c4a536c41914290d6e1ad895080d301ac0344779924e1de23f3cbed128a2d7c388838d178a0cb206ec0dd167a2a844d181868fbb1ac45bd8aa1105a2d840c346bb8d1a2c943888b608d671f743f3432d8f2a22743ef899914d90936359824d04a21aec4b0803b0659033e067894082cb1ac40b24adf995e2b7a573ccaf15cd1fae65787ea8de332b457341a18de2068258bc6f11931))) (q (q (ReplayFast.packedGroup 6 0x1e60a68adf00d71efc649405f9286023402c84b7015a161202dc9430122016a014c02909122552015c84d0a7500a64a88361082e29e4237894b12aa00a43b18265134200f44a6802b12861a0c2bd402992a2252c014834f1286154420b8a77124e1a944a3402b90d615441ac402992a2090c1b0802900560e0420b805f12a2105c1b0894b08de0d6c53b8955127a05042a9806b1296154c4a88243082e0d844aa8a79012201943ab807906ca224c4754079943e25044268927080501ae4a18701148e1e5c3c78487124e0d640358b4a80bf01e44a1805f00a60a7203cc951082e252c237835b14ee0d8449e8141148e1e5c3c7806512a2252c20b8a7712aa154449383590cf201ae51e894d036a2ea2015c02b0716252c2a8895108de0d8420b895500d61d8c4d0803d10d60d644a6406b929629dc49386a5128d00ae1c58951082e0d8453c802b0e2a099c2378943069e24f44a580970a8a01ac4a081cb00f601e422b8954812f254423e802b124e1d8c4a180970056254420b836114f21c54133826312860d3c237893d143e01ec4e481cb00f2115c4aa40979556100a015c02b090a2552035c5450aaa27244a0402b92a2090c1b08bc7005601ac18d848312a901ae4a1834f01162544237841704860d8453c830d012e11f40458943069e2544121846f061a260c0f6802b082e0d84230802914f224f41c1838507f2040c076806b12860d3c2aa80f101e6072c02b883a80d70404427884700d62532080c9830b7d03b64a080ed145e07d432740ed929615144b54097972626741fb894b14ee03b44a08545012e00c422b8954812f052c04b81008297252c2a28943069e022c07882050ace251a080cba50e3206d451c40ed92a2105c237894b08fa022c4a1834f04860c344c1836114f203dc076894d07d6115c4aa40ed928603dc1a7808b12a2105c1b08a7908de24f41b580ab143e0724078406b80fe0b9a015c943069e022c4a8846f04860d8420b8a79029604040ff80ed005612c44a1834f0296040404581ff01da00ac4a88361082e29e4035845712a901ae4a88361082e0c544a6808b12a2090c1a7846f06021f1c1938a7900d6254448b82330e9a251a035c2af00d60de2258c30d08ae255223ec48712a9113e592896d0d190fae4a1834f00ae1c5c07780af12810e2e244895486ef253c2db890511ca288a1b7c12d0b6e253c2298ac48693250c07c8bac85e711f459e8aa1134629420cec91f03390b3e662894d1aae11ca150c48b045909465d58aef17862c8a10bc6b90d6a1afc3d98960842b0814380817e840f2b0c0728b22833b148c1c58cf683172cf448e80dc819b12a4066897e82b32c8c48e86a2812b214c15b819d0bf9023e4a1820b13a900a64a88417076d005e4a3801592a62554103808f002a085c0c5808f002a086c10a82f300520d24258809512aa1b8c3708941128a056424687570e262ee41a989a5002e14f210bc215042e2554246895309121c62103c4891295062e4aa808f002a0854258848d146e255424682510316252c0478015042a085c38c86e1128a12c410d8955129211ac1798029069202544a9836f0eae22445dc890b113e081a128c18b17da023c00a821510ee065457d8ad70d3a2dcc5bd894b042e1c643708b6114a22a841d78b41065a25141a4894112d225544a4846b1786086c1798029085a322c2588d03012a35dc4a98da1115621e44538c770d561d5c448844316362ecc3258aad0efa2ee43ed8597060229bc6638cdb0c0a2bb45d5847b0756227c0a687ef136631fc5388ce70e6a273c2274207928a2f441d58b1b0601062e4aa848912a500564a48955002a0b2c4a989550912229c456808f069221fc172801512aa21cc235809510ee252c29e84dd04a2115a00ac95512a6062c4a98a83129621dc45388ab12aa21fc216808f012a0b3c00b8015169d062e244887710f2252c50c887f085a0d244a988ab114e0b3c150402992a60fd44aa8953040e25342ba82bf128e21dc43c81ad129628642168349011e025445588a70bc2023c10d821705e625544a98949040e25342ba82bf128e21dc43c84b1035a252c50c846b0ec60d2404a848d07d620cc41a8b1b13e22de44278a6f1282062c38c894503fa00a40db875906ee0b6c57184f0805325042ce89a5143e00a459745e190fe0a8400a8017169d0a86172894b12aa252423588730eb20a841a987528aeb255424688ab085a229c3b184b110ee21e44a981ad129628645dc8b6910fd14f64a4887311e109464508250840f1d8c21684b1011e22ac45382070962211c3b18349011e02544a9895510f221dc2348489091a252c50c8bb3146e2e3418082410a7a0b944aa8873129114f63ac82a1128d081e3e3886314ce1e6c10a820710fd13f602c8628885b255424684fd12a612244a58949096214f443f808f10f20d2443b8a190aea17b404a8205078610b42ea840310c615e626e84bd0ede2caa2bac9550912252c24685ed0ace251a2a5c5d5131114fe23482430a7d10b6244894b091a10b454d834f00ae04544c943c3836e0f0a29ec08f043621dc43c84b112aa254c244894b1432123404a871306a6200c2348243136e22444a344fd92aa123427e808f069215e42ba84b110f221dc389821b0a7a21fa1a4c9430bc221fc2f8824312aa11a4047851b0436) (ReplayFast.packedGroup 6 0xd2404882b713960b9c05581e103d20d4419c42e79282250c1a48b2684ff3204649827e83e31aac4e941cd94ba1cd20e3cbd903e22f5a060c1c7039a184a05fc2e7017e03040be45198d560532126c24d19010ff648486e10b6e0ff444d85188b2725ec179447b88f61ee2257c94d198e165c257458f90961bfa2c2c94d057e0cf4025840b02d21e2443045759ace35a4469898d11ae163a2b7cb23020a26ea2b6c2bf09e225f209ac9430b3a03d407b84b7026a29b22aac5050cf5150656b8a5112822c8c247451990fe164a23dcb610dc2188c30c858088e7155c5dc444f800e0f4a0a2cac3028911164a78879103910ae4aa85450dc6254c31184890c321cba1f9cb6b04a10fb616384d4816b252405a8942874f1b0c66743a596f6062a0b7c41b083e1e9209cc13902de1cfa1cdc2c7141d02d610580b481372f0c04d438589ba0e9a126c24d15850d8e32d875c86af251430789dc85530aa4487426d929209b441886c084131a2c587820906a610aa178cb3515cd0ba615c868d17950b3e1188453150d01f64a6833d00fa052a046c5210119050e0c38bc312922eac0a1847b070a2c8a15cca950ca6094203ccc7f00f1026e592809a853f2c945b540b592860d2c4a4833b016a24ca024c945129a04a40b4804909e10a764188bc880f32c5c03c4259890e254a126cbab164508b641881d4842b1d8c0ddc41914e505ae4a98369160d039e0738d770b7505a64a6823108a60bc20a5c94d0462114c174414395da03745d58bb51796251c4a1847b16de047e08581ea821316ac1d240ff92a20f141b1813708d60d7a054c943010e03dc2b640638212047c184403d837606f4222403597161c0456b881b16c20bca018cb73012e26ec227402d928e05ac0b1894502d22d7c1c6882d00c62dcc0a1822d008e2554201803d129a121c01a884700c605ac20189431296058c4a286e1006200b42a284cd154a03fc5ad403586b632040b58163128a018c0a1803d12962534271803505ca2524018802d1756052c0548353042a2a92054cad702d6058c0b48063028600f40168031129200d44aa8da108da253c6a2894516be0e344168b73045a011c5f6889d13322d0458b800b0fbe129c0d08cc50ac2252c4a684e305ca35dc2018aed128602a46818969129202445e1871117da252c5b982e50036007c55d8b0f06ae2b7c35588f90d06093459a8cdb06a6333c6738ce3042a1fe44158a65148629243828cf70c290936681894b0dc21aac5ab8b350cba16ac239881b0d0235541028060815302a40a5c945069a211c4a582630dc21d5c5ab865d0b56206c2fe86810e06117431e8153049a220a054c945129a0d344a584e3108e0b9420189490dc20d4c10a839b0ace206c1f5882f1552001438f870d0e9a2174434824b104619bc29b85fc807b058c4a2816b02d2252403181430806250c048895508da00d44a586e11b4235dc5768bc304c62fb45af838d105a22744cc8b4116e6002c3ef84a7045a011c0d0894f06d235143888031005a114c01e8487036a2b8468185410bd22eac242848307da250456b835b040a117410a8969190203d407e8c8b13c60d4c58b814b01ee24b407d83e30eae1aac44186f1038e07ac4e98cd1171e355454f8519026e02a207fc9d101fe15ba116c94b14a2061c56b8b8315d9050e0b58927129502360a6898115bd011e3888b25028500d64aa84871a0635dc35585551282253c01a894d12aa114c663816316be0e344a28169105a22743888b7315ae2944592819b00161f7c0b58bed1682129c6d08951078e355c1b48d45129600b4008800f00c611a401e82bf124e0fb40da83110cf2250c576835b12d22df40d08c810ac22c5c046814d18ee2e3c19e8b670462333c4f18943069e287c25b839b057208b414f8259008d050e3888bed1786026e5e58250806b058c5af838d128a05a4416889d0e222dcc2aa8ad714a22c940cd800b0fbe05ac5f68b41094e25046d0894f12a20f1c4aa83691a8a252c018802d006a018c493848707e6340c6bb857512862bb41ad896916fa06846408b1702961aac3418cdb0136050c59a8c931916090c4bc834f053a0e6c14f409b9aae1bc41678ce70b2e026a2bdcce701371fd467d8a431492026a2bac403128d09f63e3827c8aab05ac4a5892702d6252c2a28163128a25444aa894f06d20b940318541036a2524235803d14be253438b89470a771f2457d44fd93062ea21dcc3cb0771134612285328963250c1a5817e84f708c413d44818942026a23ec35306960a9a230c6f519b6338a21ac73d0411100e4a585510d490fe610281d887d7250c057866487b725142008b6287170d4c4358863141204620d8cb85170e06ac0d880e4870b04140724383951a03321bcc4e109f90d6e4a0894312d22b5c5768bed128a1c445af83e117850c2618189b90611017606f805d056d0c6e1b4803c834b12340d2430d8d9e1b3441942c1928a25342008b6309a1099636c89df0901098e4a286e1086908be12385d083eb320435041ed85822a4a0d2c487106505863518b23020a201a0afc1a507b5018e0b0815f12890176031805d01e507266b388d71ad1052e3be806b0fd5040e179882d16c10406121846f069e2a5a076c091045d023635089cf15be333c046409796e61f72046cd57171e0b3a03dc6511645)) (q (ReplayFast.packedGroup 6 0x25342cb8cc71b42322c43586ab13821fa456b856105e61fbc4cc8a431682202c556814d19ce33ec5248a1d1abe35bc6bb8976823735dc1fb897707f635bc6af8a1d149233ec673807905ce2a5408d82c4830b255423682bf05160a34501830083070cec540839a81d32eac437407d8136254c06c89548093254c4a2815b12aa01c41b4840107b603a44a682bf0306012c2c2807d067a06440fd816900920c3c18984d5083a2f420c1cc7712aa03a44a68597198e254c04d8d5512a22d841c68da117da336c24684871a06060c4aa8953091a03a44a6894508020da404d841f12922b240da89a1166d060e64586ab0eae14bc56b82f3113a2eac4cc86b316821fa45568561029a1fbc6738cfb149212cc4a48ac9016631fc1838d77070503a64aa89530136036624684870eae2e5a04dc953128a056c4aa80711286252419d809b129a0b1c06c865b0096101c1b1833d09aa0abc0c88a290f62031206cc95112a601c44aa894306762524105809b129a0b1c05f894f0c02350c5b08aed01ba2eac5da897517da0e341d78b41012211b4196820f1a0635544a281971b42336c63b864b1aee123408a84790f7202cc2a289c10dfa061425240c58eae0afc048846d02b612142418bd10836104406c8a7c817f253415f8943128a056c20083db08a60c441b68b450452263c3c481930692031405f409b9aee03a44a78d4300e225244ba8bed16c2250c4aa846d0676083c4a98945032e3684246809b0cb6115c0d3409b92a2067c300838d15da03741d78b41065a340c6aa8c770eae192c23c809b0f7206fc0c141a780e225244ba8951033e18046458bed16c20e3457680dd075e2d041968bc31286355435587e9154e1d5c4238b6101ba2eac5da8bcb191602441058d0300e225a45f680bd08c612941c587cb00a22bd454a85210856320456186a315ae069c4b841838a4a25c2074c07112aa12340c18953128a056c200804b0322120c2428d7707b60da44a4897517da2d841c68aed01ba0ebc5a089430122082c1968bc3041e340c6aa8951032e03a42a98545069203f43dc89fb07c6026c5538c8b0a421aac3f48da112aa336c6a2857b085633141268ac1004e0f6457a41839aee254c4a2815b00e20f6c4aa8369129225d46458bed16c20e3457680dd075e2d044a18091041611b4196820f1a0635544a881971b42336c63b87570d56192c556877d01d2154c2a283490f7227ec04d87ef18fe0c1c0358a49096603342918cf719c6333c6628aa711f20afc2788d45135e032415584e1041103a64a48757108e250c048820b08da0cec05e8a37171a12941c58b790602272c0288a1f056e03a403a8183130910ae35583070557336c3be86f100d6339c52487f7090109be4398ac8849f2eac1f9420f92aa121c4a942038f521cc43d041159b422534663859705ce15ea038c92700e225444a0895312aa1d5c10181b5116e121c08a4203928215143718718822b14bc4a1407180e2255205ac94f129211b455f85df11f2151437188b915c22bec24c820300021d7c39e88770c3e1bdc3818185027e15cc05a884504dd01c64a085450dc60454107848d057e01c44a48a0308da04544a7852511f225042a286e312a62a64570865f0eb22b2c22c84c3049e188c30c8566849f07a406484f1000617344b882ab0f5221fc390850716e9083e4a688490da6142c107824e8557253c2928acb1292280c47c8941085607a44a78525159623e44a085450dc621342e6858f09f225c43d587730ed621fc39e871d05561e6a261c949026629641018ab5128504564a989410a8a1b8c4a48377129a1b4c24689530dc615144a48377129a280c2368a99022a2b8432e865f14be2b2c1ac899f06a60e2c4a180730416296435782b686ef2b245518ae0807b27bc01e8aa883d72a544dd810b0b4a07aa155c8690b3509be4a785b708c620dc137885d06ee20041558706888b1f244cd439f80e60ada127c941129a142c426894f088a17dc127887c85cf2eac1f94071928225544a982e701a6253415f85450dc628942468955117201c2173c955091a25044aa854515322524236865f0cba06d437189530baa21443ac8459073e25042a28a99036a254c4aa894908da197432f85d510a21d6422c884d128a056c371831b05ce253c261807109fe13642c5888f114221fc43e87210cc222042d3866d0b1213e400284cf1651130e4a7865f1282136c273856b098619821cfc94d0a162dc42a1839e80e325244a18071069e082c04886ae888b253c4a0894d0ce2142c222854280e325244a18059069e01c2218cb03160207442cc81170861185642f8843106d01ae66d806a81172b0c4108ace80e7022c03988b480e3250c236807114b206d438c406b905601ac6734449858a0562035c6f100d62b9a177c021003e00644a080b10891075e32a82ef03ad169658185a51601184e46981c912c115ee0d083390ac215ea307c52714f918165e18c8b19b6026c5918c7f0f6e324c5738ce7105517c66ab895116761aac59a437d86fa04c22f4c0bd0ab22d5a2f0cbcd0e69174615385bf86a6129402a89a48b7713ac55e82e28a33336c67387f7148633145a9894c83af075c32343519282142c424803d10b10ce664585210a310b9e045831512f9032627b80c883d313b43d0835316a107864a1820b1282) (ReplayFast.packedGroup 6 0x121c3ab89ff01722b5c53487e918ee2fb457686b113ce164c1d78b41155a1df466d85970fde340c4a888471292046c6a28a431756250c16382bf06762f0c3708d77041625a4241848508da35546d08c7f08f20c1c6b38d6907ba01ac1f283e7119a0f7c5248acf168a033400085231766215c2f287350c662b0c0f08b5f0891051e662814d14d21fa43be8bc312a235dc423834d1a0635546d08bab02362ed46a28bcb0a320c1c63f8a9517ae2f640e386570d7a1ad440d866b0a1e238401d413192aa12344a480150dc201c445c8974822b253415f845306222e8c5d08115067e1dfa03dc07b1585046e47385690aee0ff208ac757129a0afc5c28ba3174219440728199131e1ea403f8a170c6d02e62a281bf088a1c5a024cc7f060d00564aa89531292012400a80b9128a0dcc55b84870ec6249c2a885cf10d620dc3b884df084502e60248949002a254c4aa80711286024432d80b912a6012400a894312aa25140ad8407042a01c432d89490122082c45b853d0676111c0dc825f06ea087c2df894f154e0d6205cc94d121614f204dc7b90a8a2a6200ac09b026202e44aa848d12a6121c2a885290eae1854435811b129201245d58115129e01f46a18c7706e611a45b08cdb09be108c3d480151aae286c0d38245127e144c3128212802b253c00a86f9028b1da43b6871c813704c405c8955091a254c24385510a5221ac3ab811b129201245d581151a86253c63b837308d225145b0807119b605144aa886b0eae253c4a9804906e6005420184df0c360c8c211852d114a026a0a2cd571436231c0d382451ad204d44c88627084504d63d887af085222c2098c1151a8625544a984871a06046c4a6859719b6331c5f68c7716c20e343ca8bab04021f7c29880b919161aac3f485610fde290c4a281971b422bb406e8999176a2d04556814d19ce33ec5248a1d026215143dc82e718fe0c1c1ae85231aee2592098c1151a8625544a984871a06046c4a6859719b602e43558cc718ee322c5f68b61071a25240248bab04022bb406e899916822ab40a68ce719f6292450e8bb500e2250c163809104161e543ef85310fd215843f78a43091a25140cb8da1026216fc4e087b91aee0b9c4bf8c7f0a460c1c1ae413192aa0cea05ccbed18ee2d841c6879512aa046c4a682bf12a625240248bab04021f7c2988597198e04546a1894f090e340c2418485091a0dcc20c894502b6065c0388cdb048602e44ba8101130e10b42a88aeb01ba26645da8b410c9615843f78a430eae0614297852915ee2b5c427872708620b141738c7f00f2339c67d8a49143a04c45758b6108922f0a098c15b1b4225546bb81bb12fe0fec2918027028a0d7208dc115129e25244aa8953090e340c2468c7700922d841c68795128a36840388bed0236322c35580d912862bb44b480dd113a1f7c29887e9028e151456b87b90d1a066c5a08aad0efa05ac4a1820b0aa60d244a9837302b60b1c09a805503061d5c18c81b7026206cc2f44183855e2a9c1ba416b998a35dc0b58c7f128a065c5d583f282d71aac0a68c8b129e324c55385f0828f02441058757108e01c451b80bd171a129453780550a79046e4a980d912e904564a4895512a6121c2468049128a056c0388367022a252408d86ab1916254c4a2815b009225541b3807107b610042438d03091a31dc5b0838d0f2a065c6d08bed19b603644a18aed12d2082c04880dd113a1f7c29887e9028e154c2a2834915ae1ee44fd868d03362d04556877d0fde05ac127818318fe0c1c03581891286082c4a2836708d20b1c2ce84f106da127a0c4ccc5199e338c67b8d77154e0f420c1c953128a056c03883db1292255408d80d91286082c024848d090e0d9c04881470aa60d244fd8cdb0d56322c5f68c7716c20e343ca8aed01ba22743ef85310fd225a42a28ad70d1a066c5a08aad0efa1fbc6818d4514861ee41b981971b42093c63f830700d6292450e8183128611a4229859d164e07841708a44830733146678ce319ee148c6a48d770f9904564a684530fa602fc2a8894d159206d415f8529109e04540fe8718817f250c10580be82d70b344c185d0828f250c423875708d228dc05e8b8d0b7e02b44e5411b92a62514024895500e225d406c894d057e15240b54115928a056c3c482c0818b234c0e4803a81371da438e407d9246163a024c95500fa25342cb8cc712a201244a786011a86026c6aa8b61071a254c4a2815b032e36840388bed19b6121c4e18d0302361de4025840703222eac100894908da060c6bb80c51aee25544a8809b00fa12344a984870236060c5e1894916c20e344a68071175608043bc8d030b2e331c024894f0c02350c6aa8da117da336c0fd8aeb01ba26645da8b41179615ec54a8bd717b2071c35e8209080503165e88115090e154424680c50a51045657580dd13322ed45a0857b022a02cc0c381891406051a104c61b157107ee19d83ec818b270c3b880c4830725544a285cf0237026c4aa8953090e15446818483090a270c246807d129a165c66389510092253c3008d431aaa2d841c68795128a056c0cb8da100e22fb466d8c7712922eac10087df0a62069c20f8bc303062bac06e8999176a2d045e5864b0ac221ac4e081850fde2b5c521880b0235069e5f6838d0f2a08043ef853112aa121c2a88d03091a))))) (q (q (q (ReplayFast.packedGroup 6 0x25244aa8951083204fc0ad8943174e063c105805911320dcc210823903ce29b402f8873010e283c5828139050e29ca05bc9510832034c00a88630d061d5c4a680cd0aa2154c4a1895506e6252409f846b0aba13d410582c70c56091429987b1026a10a408d8757002a218c4a88373083213d41228533027e11ac3158943041615740ad807d0c42184447e81530b6a13ac1948a6d056e015405b8b9506ea0aba08dc79b09c2046a066c757002a218c4938473019a25544a4895106e6106424484f50ace091431186250a25046e0548a6c822b15442a98838821f27fc1dd410990fa0512075ca19117d034e4a286e10b6e005449380eb0bbe17f431f860d01a6251437085b7087214943a08aa9021d034e4aa85df12a6034c4a689490212250c0d68402821f286436e410992a20dcc0f3813f083e0b1c0b38ba681d7254c4a286e10b6e239c00a88630eae25542ef83570b8a17f44a8861108320dcc3cd824509ea2522066c8a10c32186c28e40bf924e2cc205cc79d141a1e8200ac953002a12244aa40b580fe0c541b8405180a229b2055c36b141d026e4a689430122101407e89d9062a01fc17d8547067e0dc204ac7370f5210ba047c00b0fbe2eac23a4083909e0cdc2944073928a250c0ab82c7017d01c646981c9086615d2035cc7719161aac0a84015802a2554246806b0dc222e2035c94900e201ac039894d12aa250c2ce82c70122082c09f846912a600543708757010625544a98483090a12344a4807112ea01cc4a68943058e024410582bf00d604fc1b98469083200543708ba9036a06dc2df85df06ee206c31186330aae18941a480fd0f360f0445188ab02122862041c94f0b6e12540ea81b50106004453d834702460d242ef86328107250c19d813f092a082c20c8167143e21cc5a285df0692015407b8095031901ce039895301b22552039c95512a6121c2418485091a25244a1809104160054035813f06e611a420c86e100e21d5c1da833b03aa06d40dc89ff0b7e2d5c1ac85ab0aa61a041a480fd03c620c411d83c911b901ae4aa801500d6123437088b880d725544a989c3091a005404d894f0b6e01ac4a880711286196c4a4846d0416024419d8457010625544a989c312862524038806b0cb60cec22b8091041611b4246809b129e01cc4a84083929a0cf416381fb055e0884000887b044a023c0da865d0cbe20ec52c808314322b2c22c82b700a2239c0758a230eee2e32047c94d044a0cf44a18091041611b42db86e10156116421e84ab14b2020c15e84b7056e0bdc04740ab929a0cf44a180910416043c348808105ee0d540758051053a13c2047c051011d01ce0cf80ab036a197432f8a59159628641ac8353071601ca055c95300d625540388943002a25440cf85b70cb60cec22b8091041611b437089ff0d2e17ec340899b010221fc159855309e616b41a484d5055e05040e2822c80e701cc252409b92a6255400a86e1091a252404d855101b2253456481b50e31026e4aa8953090e01c4035848d12921d5c23689430416024432d809b129a02ac0da865d14b217a419d8353094a115c08c8072815725544a9848701362534423894900e201ac00a848d0eae25444ff80ab0172239c39580b507f902e64a989430cb60cec22b809104161234236848707fe0da4370843d037221cc26a8001038a089c3a3837b17662984122812d0bca12dc340863301ea0d244ec84e110621d540ea818107ed02ae4aa807112a6250c32d833b08ae00544ff83690122082c23686e10eb2076422c80ab0cf61554340808109e613541578223000220c44cd8553069101ce03989f6816b132c3d787868157211c1b4812d0b5604940f98bb300021c7c15786ad0c0d026e4a4895312aa0da4038806b1286196c048820b002a11b437082bf067a08c41b78453159209bc4f481b50002097c0e2809b002a25542468953090e2b240da89ff12860244105846d0dc201c43408bb30bca18cc1a4883103aa02ac51f409b8d22052c17b808101d61e340288791106204cc0ea406b802a1b844aa848d117204c43558c8b12aa254c2438d03091a31dc6aa8951002a36840388bed19b62bb43588795016a2bb4358895512a612144a480150dc201c4035894d022a026c59e89e715ae15141bb409b978601ac4a6859719b6331c09886ab19162fb463b8aed0d621e544a9894912aa2eac10087df0a621fa42b087ef002a25442468487159206d46bb82bf00e2114c1888485022a250c048820b0eae340c6aa8da113322ed45a08bcb155a05346738cfb149212cc066852306ba0c1c63f8a9505ce2f5c5698af5159e026c0e180510f521cdc5af8a15094a05ba05ac94f1a861ce4300894d198e35dc2cb8bab04021f7c29887e90ac21fbc521880b12ee35bc6af8a1d149233ec673814d155a2d044cc818b13ce02d456b406b9292250c048820b12aa254c2438757091a11b4038806b036a197452c85e906760d4c252854f00a2115c1c5839e80d704c43558c7719162fb457686b100e200544aa848d12a6121c3ab89ff01722b5c4f38593075e2d045568147178601c457686b1002a25542468953090e04c43ab89ff01722b5c4f385931292250c048846d12a22fb45d58bb5179601ac15c8a9508f62f5c5ec81c70d7a23e427581e880d704c43558c8b00e22554246801512a6) (q (ReplayFast.packedGroup 6 0x26b20fdcaed042a2dcc5b0894515aa25040fd85a5020907ee5b08aed15aa2dcc10a810b0d6d076e66d8597121906365aa880f031a076a0f5cad51282250c575858d0d45076e0c08695124e079a0c6cd6f1ae208240c641d999b612ba0e0c5970ac9047e01284f081bb2f0c56a8b6105e62ed45e58949128a2a5413b80dd058a073c08f403180622552085caed12862e8c08541bf85120a441fb41af95aa25040f583f2830704945e5413f84aa19ca087c46f04ce1c5409e888c80631234018405188d6082c09f841903b6232c3158051021d050e2b18ac2820b2b0c2b183e081c30fcc388856316c207ea024c44d08b61c8a018c941035e0aac4a385cd1292254c15d8941035e04141558b3118ee251c64586ab19b600542a28a370eae21342958aed0b9a252423689530eb235dc4e0838b06a6250c1c38ad50d3a040c44e818316e6340c4a78d43045601f4070821716c22944018819b0fc61fa4024848912a501265f681c116822534663806b0b2e0c3c2288561121a050c5248049199e12140ec8ce3037e113c06242bb959212240e0894c8557121c4a941af929612244a9410585760aac4a38105035e25040e08a5712a507062a28a9915f6197c0e042bb8912254a082c94b0912254a018cad5020625040188b2516062c04082859f100d0aae4a48941055621346818953198e25344a38c7715aa1a74244894b17da15145e18a990cba197c2a58cdb002a165c5648b7302062eac4a78d43040e0cb45da80e10a022d045e58b610c9629442b087ef14860aec3008d77057a25042a2884d020214a44a142bd9aaa202c0c0847f02d61a546b78acd1492243403c83f30ac62a5215dc951020214a44a142ab890e254a150c44d08be1d62070c0e112890a7642a894483b325446aa860103b10a361048d42850f11643ac41c183821f2451a427b8f7a225213ac597140906fe3fa89ad148606fa028c01900a1093e1a2831e849b29545c8420f99c61aac58e41e1929a331c2cb81e081bb03745da8ad512822f2c54a8aef038e083a02fc955091a35144a98d77090e017c6818a8e848f0e5c2fe42398e061bdc354421596e62b544a28b6114a2085206bc9ad01ae2c7a117c5e303ae10fa112c93b04490856591896d042908b613f8cce844b1dd4072410b82162972111c927090e270210acad512820854591422185762e343c9421792821ba42ef84cd11ce091c117827512ba16ca10ac9210d4605840ee86928323352c0c841f1991607c2109c18f101e18046ab420f8d261a8a104c3c71481040e34e8102840f2b444cc41ed855e07b456d40a98a4202a203dcacf00f504ce4a18aed12d204ca0dfc18f1a9206040c881be822f045c03741fb82662a520f4c3bf15f1078e5a483310d5107563e38436837707ec179419397860ebc53f88d4831b350c49a415b8e0a2432087c951027e11ac2ae862b15b1041e39a87bc81531aac3be409b998e25344d68b7719de33c449d87bb065e081c39a4073842e1ed435c405f9a8a02a44a74055802a01543418955090e254a02cc94f08160a8202ac95512a6249c00a80550912121c39287d10f9e22842014055929225d43ab8055002a176404d8059129e25344a9895500e6252202ac059129e254402a836112a501564aa801500aa219c2a88951013625144a68059129e017c022819312a610640ad8401124e275c4a4863513062b845d4405f8136251402c895112aa253c00a805510ce15444a9841902b61004493870907ee18d43b189831422213c160405592a201644a7805506c2254a010c01f00420bbc41e405592aa254404d894512a6056c02c894f080225345cf8419002a218c4b189430eae1c241fb8949027e11ac02f81071272078c02a84fc8137005404d88670aa2254c0ea8059129e25344aa8949124e122438987d10f9e043c0da8ac88137026c4ba8948815306344ad869502d606ec23f40559286082c0db8873143e0154054409b92a625544a48059129e25342448aa3002a026c56481b503d107ee48e8bc483d327cc311881a83cf05ac23f409b8bbe25544a682bf12aa01644a7894912a2250c4a9894d06d22ea40da86e10c66106427a846b027e104c105855d078a18ac25b84850135078e493883c83b306246718a4303160762060cce301822c72066c0dd123a03320f0c7ef029a290c48681d99016292458941d592aa121c4a941bf9ade11fc34a816a83771154407818f078e35520d3cd490319066664586ab0fd1065e3e08d6c832b12a44064191895235820c7ca1d1019063650e8d60831733a467e418999ce1fda0c2cce719f9060e3ca87de8017002c3ef41819b42204a0b7cda10f8905ae6d087c282cf24a40f440c992fa03220a1caed02850596006840e806b00d44a5415f859e25320abc19505d90546552894a8297121c4aa41478b02252a09cc40902bd04d61e189488267049434f41318ab2179a046c08d06710496179868c82372bb45af80dd128a2b5c3dc82e881a708a4439405980b2254a066c1651679031e2b087f4816f102c13d4067871e2aa2024cc770091016602c848712a9017e0ad820b00cd01664a9801500b214943a08955143212244938087002a0164493805f12ea2522043c1711521017e3a089f30eae11cc1c24059802a249c02c85510e4a25543e787d10912031a02cc0d3016e) (ReplayFast.packedGroup 6 0x1b4210fc25f043d07560ea894c86b312244aa435792a20e041b0859117320eda1a8c951127604bc2f186470036135c220862d02821642148c79905210306662894d121a061406085e286872a7441e40c381f203dc061433f867e25120c1c10316e626ec0c1423d96e6058408241ab97462e840d5834304790d262ce8469057e2e8c0d88af103661c3c3d48a8483a32bb404b8b73138e060e0c1896d163105865b98187061607440b04347928621ac2eb4139827225620c9c03f03250846473894d1212211c3958210867f132c2fc427d908e09f219dc8470a0a1fb219bc1570e6500ae081802b012d0c5666d85970cb10bb63558b1c80572b5c0158aec85c3025c5b9894516be1c440c38b1885472814230818a84bb09744a9409b8d56331c58f809a80f7359c6b483e5119a01ea144c73d155d02d61ee80b5161d096e4a9848912a9089664582b912ae089200ac01512a900c65b98b61006225120d7cc8b0a4206ba112c6ab163908065d58225128d07ee11681eb99c6062c52484b3135a06545aa822a80a3336c556814d037a290c405818108fe05ac1108acd149224340c2893b0eea338c0728315163900f60b581a7044100c64d68b7719de33c449d87bb104e201c070401592a6251c01880150912252a018c94712a6250401886ed091212344a589490a8a2b8401e8ac909c6253201ec9530912252c0188947129e00f44a989c31282252423684891296151424686ed15c20afc27d894f0b6e014454c865f157e21fc1c78aa8807b251c4a086ed129a0a24424850b007900c65b98ad516c229444a98031128a1a745d58201020626644a38cdb00a225044a48bc311ee0cdc4a68cc7057e165c17682a3091212344e1848712962fb468185450dc61acc5a0827715c206845648a4d129e350c521860103d62a6c6aa880b030211fc0b58221159a2924486814d041607ec426852883d7336c2cb8ad50d3a2eac100810313322fb45a086b303422934521894b0062254c12d82a3128a101c5b08b73128e25044a18aeb03d6163420181051512082c20b814d1aaa076c17042ed866e25342cb8cc717562b540818bc311ee25245b98b6114a2251434e82011332251c66d895300a2250417685450dc61224246848717da2b8438c8d03168209dc0548ac90cbe0ce4526894f1a86076c52186011492063c0c0847f02d608840d389ad19c608b40fd8ab509fd0bb64a9848912950b8652482e0844b26b411282ec866f25044a3850b12a60cdc2a286e30912123424387190e2e19742a1433792a612244a5428d851a3512005c1bb00150cc623a800a837706ec568427f84fe2b42197c1b1063f2974116431584a2255a158c2b11355094614f825083831ef413a81c0835f1aac0d742cf99162c8416741cf936a06ba039cbd717b22b3c0e78072860f07d41d342fb99c60bce561822c85df08b467142ed99b626b45bb8cef19e21dd43dd8821159e0382174c245061108b6645822c833b2b34407818108fe05ac11082471ad224fc0ce893485c32b341704051928e25044aa895300a2250c244894b0a72121c2468b8b02e22aa44a1875f0a5d0b9e12d8bd085c3203c115c2210456079a167c6ab05e10af6110816a843f0b2c10f42098bba082449a41bb8d3a06ec081427f812e1ac41d2416f9ae205ba123cd7112e508ae6b7816e844335bc4b9420b99022c5a0c0cd77030107866bb849083131df40c441bd8ac206220d7c77d0fdd066e3f587ee824b04940cd41ad966a3342070c47703e1033606680e0804326541234019803200820c9c20b1289043e087895082cb064c4a4415982b20c2a009c01302c9055e0de8156819b033435d40dd894e0662054c6b3033101464a389510456254c4aa8949035a252c4a0848d0a8a2a6432f865d090e014455f818d0202322c4a0895312aa01442af8aed091a121c4a8822b06e625240d6894b128e151454c865d0cbe2b2c1a885df0dc62b846818bed1aee355c56a869d19b600545638b7302062eac4a78d43040e0cb45da8b4101ba066405485210d56239c28881e1035e26320c6ca2d057901464a8822b12a625544a481ad1296251c4a0848d0a8a2a6432e865f090e01442a5810080a3254c4aa81ad091a25044a58545128e2a6432e865f090e152c56a869d12a208ac4a9895506e625240d68bed16c20bcc196889d13322d040cc8c8b091a25044a58545128e1b8c570894500a22dcc5288a990cba197c56584871a062f0c6bb8d5719b60afc2cb8091158e13045d58221129e350c5da8cc71796158413b87ef011a290c0ed8a49031a21342948a8d03f609fa162c25b082e14fc160c89f17a10af64318acb10650aee5c38ba10c060442127c469079a093c1e9411188d206cc08884f1069e26bc3cd422190920b7411042ab929a242457942918f2e18a2144c94d12121f24495422b92aa08ac4a5848912a508ae4a3894112a608ac2a28955129a1234244871715321f245b8422b890e255206ecbc3179603744a441ab970a2e1c0d58662835f1bb411540dd81ba1c440d742679786252457a82b70ade2b0a12ac6390c7a0f3a066c0cd020508ae31d84c70bfd02a664580a8842f249c2438b30806325544a3821712821b8c01885451292123457042178062252c4d38954839b07340ec421587560ea4387420b88020e4c0ba42099276))) (q (q (ReplayFast.packedGroup 6 0x25a403e807f078e2b240a581b5049a340c3f88ad706162bbc0d7810502da058c057804115660f7c538416d8296340c4a88073090a28ec5648161129601545e1870115da025c5d588f70b3a0b1c15f8205012204d43ab86ab19b60dcc2358d5703da0abc4d28313061e0bdc0ef80ff178e0ec425b84f112be070c4f58ae8820b05845f6894b00aa2dcc3808aed012e081c5a08c8b178623dc4b489f90fe22b5c1858aef0a42023c06e8597035e25145af851f06b61c442db804d059e2c840f58b1d035a331c39a81f112120cf44858af50956259a03fc161129601f44a880730b3a02441b9846b1aae0154380820507da120c1268485020a058c05780fd00822acc25b80f5009e00bc27882b714e601fc1fd8370820b121c6818485049a05844a5805512a2355c03983ed0906350c5e1870115da025c5d588f70b3a165c16382bf16e6023c5f68207168203746458205012204d43ab86ab19b60dcc23581ed055e26940d8890b06a631dc55681cf1486077c55981050a8a088a082c16117da252c02a8b730e022bb404b82071682322c556807d0e061bdc56b89c70c0a2924566880f03020ebc0b58221079a184c06788430aa62e32024c94f1a8a2b240a581b5049a340c3f88ad706162bbc0d7852114860eec524890d05e20b3c4ab835b1586041463b840115ea2d84212890b09aa05b41ee802510e50106102816112961c0403980af01fa120c15f87570122254423587030dee095c02086e30a8a2b8402441df921631dc1878313049a05844a5807d0b2e2fb402a8b730e022bb404b820716821c0c37b83f1081a2e0443a802705b20b5c1688a95198e03441e08b8d1086184a020c0af01fa0afc048895106e611ac20d840d095a2e0402080f109c2013c1a9879b0222091409b89f5014a02840ef43ed9a86252c03e859716e6023c5f6870115da025c1038b4101ba322c3ab8cdb0e061bdc4fc8945053a0ae41ad88e7035e148416783a303b6182c30484a1090e340c52483e7959a203c0c083af02d608840e480c516b10f7e25b802f01e9095e20d840d082a095c19983130c1d01ce03983df0052253a1efc95100e6105c1b9895108d605844a58701040a25e41a7809100ae20441218a7908ae014c49b8bbd129a1f1c48489cc80e705844a5805517861c04576809712a2121c341894d175623dc2cb82c7198e340c1028091026a1d5c43186ab16e6023c5f6820716820374645896907da05844a5805517861c04576809712a2121c341894d175623dc2cb82c7057e331c6818205012204d43ab88630d562dcc0478bed040e2d0406e8c8b06e6355c381896900fa0f7c10b848515ae271c1858277011a031c0398c8b12ae2c8463b8ac309aa0f9a039cb1d04ea2924039875710c61c0c37b81c90c26149c42185330ff6176a039c4b3101606041d7816b04422b345aa8d4304f6114c188822b00e50fb64a78d45017e2b5c1858aef011a031c52183bb090a292413a8b1d045a255c1ad822b18ed01ce39a8073158508ae200894d09060afc1b9804b067a13540b483e105820c4c187822b055d0f861f08a2887cf2f5c5ec81c702a61af429983ef048a106c43d82c087c321ec3d884d087bf01f43ab87030dee27e44a2826302ae239c37085b70746182c3048a4b177e24a455485271202226a1edcb6102c2252c02a8bed07b50bb65e18c8b11ee09dc4ab82ec87bb11ac50f81b702c2252c2a98a1f0926159a1edcbab04790f0603c83c087af250c1a782cb12a215c448883cb027a115c50f88e88783255c4868b1d1492338c1e042b1921a29246ab82b1159a359c1eb43d999de05dc17a8bc6877725446ab83c707750f5e10983b487a333bc4fd82f5112d0f064d683c08563355c4a8890d14922b344078181075e05ac11082471ad224fc49a83d705610f3e15488bc858b0b144a94177928a05dc5a443c9834e0ed21e1cce31492017a1dfc1a7077d0f062598b55077f06541da43bb90162b341dac181076901a64a2891900d2227a152cae10dde21ca14bc943069e024410283f913ca204415280a314010a4e501829705260c021dbca49159a0ed6110816b075f093423f43938726252a1d4c187019a255c17643a7949208b4671805e874b05844a5805516e6271c4a1896915da2fb45d580cc873f254453c8b3e872f192457888410d090e4e38b8545157e14ea1c7c94b0dc2177c38085510e5d0e164ab81848707250c048820516fe27921c0c955012211b41c0897c81a3154c2a280d087030b743ac437b99c609340f5860100bd015e0b0894b00ae02bc22e437992962ad4201422b881a095a0f3c24702de079a0cec19d159a359c109822a86ef13744368ad686eb178c323898a86df25441e28bd286c30d8447a89ac86db1d5c47987ad146100164a182e30b7600142708afe86c7254454285b110290a86150895486c326b45bb8cef19e21dd43dd88210bc107064a68cc7163a07021afc9450eae17f42fa863d0c722c2a0b9c22d0629037e4a8813713ea0d7c06f817281fb024407e407380e623ec567435990d61d9c294433f8b6e253447388470e560cfc21b42e188da0244408869906f105861ac895282872f0c0b0894916e6050c24742b9978625245b9894516be0b840c382b884fb09f44a6420f8206025c56b8aed109214aa0c2ccdb198a083c0c2435d8232) (ReplayFast.packedGroup 6 0x16c2438d0302c2252c02a8b73011e2fb43808aed012e081c5a080dd0b2e336c6638a4d1486009c300852517862eac47b859d058e0814048813508da322c05682af03da0d4c000890b062e286463b806b012a27040ed8acf15ae292454a89c7031e255c04d83c881e31004242816112960dcc2298aa3159211b415781ed054a0d9411481fd0dc20fd41d0898f008a27ac0be40e980fa23e43ab87030dee27e44a282630a3e239c37085b709960e8c304863d173616ec480889a808305844a58b8d00822eca01ec3af062a00f205cc16302c2252c02a8b73011e2fb43808aed012e081c5a080dd0b2e336c5268a43178623dc38186f715ae095c4e382770672076c524818f03020ebc0b58221034e0c541768c7704c22f42039c07d11f21d5c38186f713f2251428f88e70b6e0e8c304863d1736059c3b5828080b705844a58055004e23e43ab86ab16e6023c5f6870115da025c1038b4101ba322c5e186f7040a25a44f988630e86138430e84d70a661ea43d587ad0b72016c039894f1a8a12c40bf8d030d0602fc17e82f9129a331c56b8cef08a62b2417584c904622eac19c8c770616031c4ab8ac314862c7439a81c10f7a017a039c07d05521d3a02dc1611296015437b8703004e23e44f9861d0eae218c3a185330f561eb402d8d45129e135c3d485b90c122e1c27086ab16e6023c5f6870115da025c1038b4101ba322c5e18205096205fc6818683017e0bf417c894d198e2b5c6778ac908a6271c5d584c905d62c8c19c82311586031c590822d0e6a290c0e080618f7a017a02dc01700fa160c1e74027840a25440398091026a009c54d805708ad010617280ac806f02bc07a84e1009e0442013c073012225441b9816112961c041028041129a3314013894f1a8a018420084870906121468180e9005a02bc07e805b015e09344a883c7108e05844a5805516e6023c5f6870115da025c1038b4101ba322c3ab86ab19b6355c5e18353171a15145d58ad711ee271c13b8051067231dc0de8261006e0974521802509c2106c1dd879f14921ebc0ad405b80b6272407880fb06ae12b4206844b017103a62438d03049a01840208027129e25441e38d45129a211c6628161129601545b9808f17da1c045768097040e2d0406e8c8b040a01cc04881350eae1aac66d846b1aae2f0c22b80ad171a2eac2a985450d961b1447b8ad7138e09dc028833918ee06f410f8a4310e60abc1dd874513ca004c5248459026e02044868269025d02e60a7848b00c60faa030c041004e253c6a28cc5129a05844a5805516e6023c5f6870115da025c1038b4101ba322c0398cdb128a098c15c8339037a093424383931a060d6c5218b21077603045244027808233144a680730122336c4a8837308d6355c0b0894b0e061bdc380820500fa1cac0748d43051a04142438483090a05b405780fd0172340c126890902c2252c03e884700aa2dcc0478bed0e022bb404b8207168203743ab80911aae25445e18703040a25a41a98335171a17a42a286cb0d8a16bc5d58ad700c21a0447b89c7061629340a98277150a0ce45e381eb004e0bca05cc17f00b6272407884e101f60d5c5c0841b081a0ccc29380b9048a0c2430b8983168d05b62438d03049a355c0398cdb0082253466280e9051a04146a18909108e05844a5805516e6023c5f6870115da025c1038b4101ba322c1028951012204d43ab86ab08d62f0c22b80ad06a60cd45c68bab0bd2151436586c511ee2b5c03082ad138e2934040827709e60f04157821f18ed04160b0894b00aa2dcc0478bed0e022bb404b8207168203744fc894504c6147c14e82b906b6132c19c822d0bc606f44868ce30aca12cc4058181075e05ac1108b55135a121c68140e9808205844a5807d198a253402a8b73011e2fb43808aed012e081c5a080dd00e6024466d895106e6355c5e187030dee081403f84870906121468180e9049a211c3ab809112a211ac0b0894b171a1b2c08240e982fe02b4027802f001a004405780fd139203c453580fb03c62934521880b03020ebc0b58221159a2924486833900d60b04206802701d102b610281611296024409a846b0e02115c4d281b9015a0e0a082c161129627e43f88ad7121201f4423875706a60d2c23e8b8d0bd21f2436285af11360d2c6818161129611f402a8bc30e022bb404b8bab11ee24245b9808f17da081c5a080dd19b6355c4a88205138e09dc19c81bd148604143638061121a2924566880f03020ebc0b58221048e359c6b4864d131a24d405283d5000626b413382ee820b0d2c681847d06a6242466d8d570e0617a45c685af0d8a1b5434087d902a633c4299890d14922b344078181075e05ac1108d671ad224fc0e4898d11b20f54001846704da128c3a4406199e21f641aa826900c204ba03fc94b00fa33144a68b73011e2fb43808aed012e081c5a080dd19161d5c38186f713f22514131851f053a0ae41ad88e709960ce4590822d0746178c0de80c119c6182c30484a10aca0f9a024c0910a0501060b0894b00aa2dcc0478bed0e022bb404b820716820374645820512a201cc04881350d56336c1b98bc313f225a416385970b3a2eac47b804902c2252c02a8bc30e022bb404b807312a22eac47b859d0b2e2dcc0478bed040e2d0406e8c8b040a024409a86ab19b60dcc2358d5713f2)) (q (ReplayFast.packedGroup 6 0x322c5e1870313f208144b482c70b2e121c5648d03154606d40db87f117562b5c47b830b15de14840d78a43008201cc03a8161129601541858bed047a2b0c5b0834d005901d61678b2103b6292402c8735035a0dea039c16117da252c02a8aed012e23dc56b830b15de165c66d86ab19162dcc4a28b5f06b61c441a682cf164200b40ed80e1149206b41bd40419a063514521816117da252c02a8aed012e253c5648bab11ee2a8c0da87f115ae0c2c5778b73138e165c66d8cc70672076c5248acd00e6203c0b08bed1296015404b88f706162bbc0c0837b075e08b40b5823d0082088202cc94f080212142418453057e0da40b0894b00960cf45608b6709aa02dc0a487b114fa0b7c06789c50c65010603d8b60805f1d5c4218b10802309340b0894b00fa009c30080550a4a00346aa805b012211b466d88f90eae1aac5b9808f17da1c045768097040e2d0406e8c8b178625a40088041005e00440b0894b00fa009c3008055001a355402d809108da336c3ab86ab16e6023c5f6870115da025c1038b4101ba322c5e1870313f208144b482bf0b2e121c564802d1a0606d426487f1175614840d78ad706162b0c1678b2103d62c740d68cc70e6a2a9c05e804b067a07bc5bc82df019501064a68cc51122211c553872b1212067c4b882b3171a2b5c26e8a27138e074413b8521067206240208d03146e0c04122891307b608e40fd404188da05844a58701040a02c42de82c911b6265a01bc33d02be0392017c011004e18040b0894b00aa14940068d5500b6024466d87570d562dcc0478bed0e022bb404b8207168203746458bc313f208144b48d43005e05844a5807d004e180402a8525001a355402d809108da336c3558b73011e2fb43808aed012e081c5a080dd19162f0c38189f9040a25a42cb84871a062eac47b802d152a14840d78a43101606041d7816b04422b34524890d029a0b3c6638ac3033e0c2c1bb8bb2805f25346628891154e067c39c897105662d8456b84bf030e074413b8521067206240178bab047900be662894d19b6322c590822d030a338c250880b03020ebc0b58221159a29242b28d030e0a02c41d9402d91f21d5c5eb8bd9038e1af40a9888302ce13842524011804e18040b0894b00aa00346aa805b012211b466d8011005a2b240da80e8805b253466281048023252c38187570dee01f44fc894511ce0e8c304863d173624042db851f11f2350c511807f0ed6059a006c24d004e016c01b8041014200b44a78095080225344238cc501221d5c0b0894b0e0208142438d03018600344c185db094a00bc539844703a5003601f80af129e10046a2809108da336c0b0894b00aa2dcc0478bed0e022bb404b8207168203741028bab0906121405c8011001a0dcc13082c1004a08541d681d300ea10f402c40b9817231dc0358a4d121a0bb452183c281872bb40b0894b00aa2dcc0c389c716c20e4c56b40b982c2252c47c8701040a33bc67881a3104e275c4cb835308fa2e3444187d90fae1b2c13440a1812a009c02d80370082253c1e38d45129a211c662820502c2252c02a8091026a336c3ab86ab16e6023c5f6870115da025c1038b4101ba322c5e18969015a0d4c1a58b8d1756340c2a286cb0d8a23dc56b89c7061609dc29083390312290c050821f0135028622b809108da0abc43987d309e60fe422c80810cfe09a435e8882813733145e188f704ee0ce44a68cdb191631dc1c282ed1492338c0c7836107910256013805b006e01044a783c71a8a331466d8161129601543558b73011e2fb43808aed012e081c5a080dd19162f0c4b482630572148419c8189128a2d7c662894d19b6322c5768bed090e340c1c98a4315ae0d6c590822d0182338c5248201077d01064a68847040a05844a58091026a11b447c875713f2149400b8891154e1cac484819f05660b9425f84bd09ba115c05680c906a6236c276888310fa1dcc584403786e6016c0b0894b004e23e43ab8701040a0afc020894f08a62a8c04d809508022e7c0618037108e0b1c10281611296024409a846d015a07b45c682df05aa034204ac0411a8a016c2438d0302c2252c02a8b73011e2fb43808aed012e081c5a080dd0b2e336c5e18bab11ee25a44fc894f15462b240da87f115ae0c2c57781af1486322c290848514761aac102894516be0d6c38886e1059e2c8431981db01fa2924050894f06e607c439a851707fe0252050c1ad19c6017a04dc0411a8a016c2438d0302c2252c02a8b73011e2fb43808aed012e081c5a080dd0b2e336c5e18bab11ee25a44fc8373129e2a8c56481b50fe22b5c1858aef035e290c4e384851476331c19c81db149201cc200809b198e05845f6894b00aa2f0c3808aed012e23dc577894f08a60afc11682ed158631dc28b8ac1046207a204dcce300bd025647f8ac080e70d6c1168ce300bd010602d8487057e1674163820502c2252c048813506e611b43ab80270e061bdc4fc87010a4a01f40398161129614943ab8847154e067c551804080e701cc5648a3b154606d424287f101d203c405780fd04ae294c01784a501ea043425b81370142044c1de81e5150a1ec429a4073849a331c0b0894b004e016c2368091002e01cc2418d4300fa18042438d0317560afc1b987570e02081404a80af01fa02e43718545109a2b845c68382812b) (ReplayFast.packedGroup 6 0x6d415c8b4115920934046894f1a860544521835b005a2c841588c76805b322c5f6847513322d045568d43129e331c4a6894516be1c440c3829f0c0a08945248315159a24d410981e6802300444a681611296121c3414027838e0062010cacd101e06041d7816b0442091c6b38d69127e24d448f80d680332fb45618bc306150046008800d12d205844a5805516e62fb4163846d057e165c2438d03003200840b0894b0032121c00685250e82286412685670bda28b443187128043253c6a2845306362a8c0da81b7103620640558bab16c202cc0138c8b0c8211d456b86ab0eae218c341874315da29a409287e908e6331c188853316821ea419c8af1018e2974521822d04ea292401085eb031a013439a80608043331c236894f063605844a5800d057e2a8c0da881b01660b1c0db80ab045a1d5c2cb85670db2154c0fe802d06d20cf4010402d8e6a1ef402f402b896e01a200cc48708da0044241800d02c2252c4a88373003225441b98487057e024423682c7002200340b0894b069e2264488810f082e090c076839f026e04f45de82d105ae0e6c551855b00021d5c239805a803300646ab8487002200b4126816112961d5c43180550bda17ac51685db109a2b5c5f68b73175611d40158999168202a418683410bbe2d843418cc71916340c2cb82bf12d22a44239871315da2284364804d0e421cec63b806b0ba614cc1d480c704ea292425980411a86114c443888b06221b5444d808109d6156c195883c805b05844a5805516e62eac23a8bed00ae2b5c0818999168205845f6894b00aa2dcc4a88bab0662109c0cc800d0022121c3418cc710c61d5c1b98d571a06165c4b48ad70206093424285670806156457689c7019a0ce4063804316c21c4440d88e7053e2f0c0da865d15520564563804d0e421cec6a18c7709d214cc52182250f5209d42dc8a49158600b2021c161129601542018aed15ae004423684870d06331c4318757191625445d58d571a060b1c4b48b7317da010c6a1828d063606dc1158c77075209d452484b3101606041d7816b04422d5413d8735047a2f0a021c161129601545b98ad70806271c5f68951175625a40088aed019a00342b385590aa611b42438683198e218c6ab8d0301220b1c521804312961a0c66388630eae340c5f687111036297432e8aa9045a28b439d82750bb614cc52487710059010e020804b080e0cf4485889f009a0c6432e84d5055e051c0fb8a73004a010c0fe80db09de029c1228bbc80331d5c4318683129e258c5cf831b017e12dc55181b508e6206403485eb114228b45488001178220f400c834310e6013c0fc83eb01ea0bfc1a281cb12dd01a60da845302c2252c2b386d90aa607f454e8817131e00fc069405b9142159a02bc217129501362ac88630eae2864516873b0bb61dc42994041991631dc1d4827514922b340ce880f0f7a060439a83af14ba193415e402d820e0672013c94b131215143ad8afa8043100402584d502d202dc1f0812100d1004600681611296251413185df0dc2051c32e865f0baa0084048846d02c2252c4a285df001a1b840a3865f0cba06d456489bf057e253c3ac851f053a055c0088337009a0acc1a789511222000412180ed026e04f45de82d305b6259a010c94d108e1f1c19f894f06d2297c2ed87f30e9a1c7c50c82b30ace248c4a68847128a12fc26281d504fa08cc22c890309ca0082008c8630baa251437085df02ae16dc51682b30bb61cec2e18532801b25a40b0894b040a1c04013800d090a00440168a8108da02441a78057102221cc056805313ca0fe46aa80a306ba0b3422b837f013e027418c8161129611b41fc835d0592260c4fd8701040a20442708cdb13f201d403d8401124e120c21d805b02c2252c098804080b705ec02d839d024606fc184407b82c2252c23683f906ba0b244c18701040a204427089f9128a04c4126804080eb340c662894d02c22fb44a5805516e62bb404b820716821ac41968bc3129e350c39c86010ce225145b08ad7030e074413b81a1149a290c4058181075e05ac1108acd1492243403c8c77051e0a6c5e8405b929a211c448872b0baa1d3441a813b05d22452020c94d108e05844a580410eb61c7c41a8115056e08dc18183210e990106075894a805b05844a58011129a121c3414011801a05844a5870100820034008894f00ae00b2020ca8108da02441a78057057e21cc00e8296802309340b0894b004e27e4008402d86d609ba008c161129614943a08a190eae218c243883708e615e4399400d849a009c02d800d0022253c01684871a8a35542368161129601544a6807315ae1c040618d03198a024466d86ab16e6023c5f68aed012e081c5a080dd19162f0c1028969175623dc03a82770a420ce40c48a430616010203acd03198a253466d86ab16e6023c5f68aed012e081c5a080dd19162f0c4a5894516be098c15c83930a420ce456b835b03122c841168a430182338c5248201159a24d4407816f075e091c0b540738eae252c2e685450a7627c2020c041159a292448682a319de33c43ba808b045901064078181075e05ac1238221126a359c6b480a5119a0f94467812f159e0bec4d6402d8022253c6a2800d1aaa016c048846d19b605844a58055004e23e43ab86ab16e6023c5f6870115da025c1038b4101ba)))) (q (q (q (ReplayFast.packedGroup 6 0x1aac1b98d57012211b466d8241043e0c1407f8bc718ee0f046788775034627ec5a487d9104212dc00181ff0c860862027c04f037202143e9801307120e44040867d0492201c52e822d03d6068c24d813702a9013e0b08bed129601545b9827f16c204945a089bb019a0ce41e3889f055e00fc0be81a303d608b411e8bc2809b3514025c27f024a2d040148c8b1376336c5d580cd067214840c48a43090612141dd8a49121a0a8c6778775065d002e008895102c2252c02a8969001a336c00f802b005a159c2438d030806151456b8a6916e62bb44dd80970ab21aac1b98d57198a211c5f6894f1a862424005865d15522f0c10381f300020aac0e88b411112199c13b8bab17b206840ac8ac3041605340c48a4300b608b418382c518ed002e0b0840312a20044241848500b205845f68969129601542018aed16e609fc00685670a8a2b5c40d8b61024a2d040a381fd14b6007c4a7890900fa350c008895119b600ac0168553090e340c00589bb012e1d5c3558d57198a211c048846d191603740268983059a0b2c19a88c1139a0a9c44f8039018a2eac0288c770096101c25c404d82c2252c02a8b73001a159c2a28ad7001625a42018aed04fe206c5b0812517da2d0406e8c8b003e253c484872b1a86004466d802b005a154c2438d03137615643558d57198a010c0f985af009a06e4042801317560204066867d0672148412481890bba201c5218a5d101608b40c082a3076d013600f8161129600342b3855900aa0044015896919b600b44a88553090e253c02181f3063220bc5b9854515ae002c2018aed04fe206c5b0812517da2d0406e8c8b090a120c0a381fd12121cac6a18d031376025c3ab86ab06e6355c662884708da013c46d80610482013402b8c7717560142030c1fd15ae25a40b0894b00aa2dcc5f682af113e00fc03080f701250186005827f024a2d0406e8c8b1a86253c6628cdb0bba201c5be83390a420624521880b03020ebc0b58221159a29241c2890d18ee068c20389d6809f05844a5805516e6002c4b48aed04fe04945f68b4101ba350c4a7846d19b633bc1c389af0e1e29341a28533048208ec52187a90f5e0abc5788b7d067224345248acd101e06041d7816b0442359c58683d30796013c0ff80f480b70a8c6718a49159a203c0c083af02d60884104824680b30f5c54d405792a209040fe8161129615142a9804b080e097c4f4806d01be071413c86e7056d010e52d8909129601f42b385530eae211c048846d066a23044e682a706020e1c0408245104a0994021404d927e1774275878300d9010e01d869b09ae244a016ca57049a340c5f68b7316be0e344a28711178a081c5a0894b0dc2051c32e8bc30fce098c3ab86ab1aae25446628567080601cc1a685e914320d6c08d8869105e1c7c10581a1029a06240168945069a1b841318757108e147c48482110b6e132c2e4835e805b253c01483c706a207ea015c24d02c2252c02a8b730022007c243800d005a01343ab846d00562eac23a88f90d56322c6818597058e024466d896917da159c201820f00e6030c5538aed0d66266456b894f1a8a1fa45a080cd063606bc29081b5036e290c40d805916c231dc4ab82f103b6292402f8ce3035a1cd411e8bc2805709340b0801f090e1d5c15f809108da252c02181b50cba00ac391404382c2252c00685670aa60044243802d00e625442ce83730eae120c15f82c7012211b40a3881b03fa2a74242804300ae0c640db815d0bd20df40d9405792a207b415782d916ca090451583f114c5010e4a88163007e205c59784b707960fa409b850c805b0afc048846d1296251437081470eae06d432e8723049a00ae16e8b790bd1007e3ab8011129a121c6818597057e0b1c663809108da336c006896902c2252c02a8b7317da00b40218483009a322c02b86ab08a60c6c2008aa3062206d40db802b0ace100c0a389df10362eac00d801f17422aec095855315da07f456b8b61016611d452e8133161e29a4092822d092e1fa4671808d149a062c2b281eb0966355402f83c50a4a1a24078889f007e2cba02bc24d02c2252c02a802d11f21aac645894f0c0214946a1800d002211b44a682bf0086121c6818597198e336c4b48b7317da159c201854514322bb456b86870e7a025c13f89bb14d22eac4178443133203343f485331682023452687a903b6290c2dc8a49031e06041d7816b0442069c18a822d0031013600882c7012211b4006889915020d3c11f823506fe227c093856d049a05844a585670806154c2694043929625143708147036a197c5648759129e055c2db887f00cd00b6008894d090e340c163846d001a05844a5805512a20dcc080859d0d562eac016804308a60c6c2008aa3036a051c40d81fd00562e7c07f83a1048221cc44f8192808705844a58055001a00444a684871a06254408086ab175600b42ce8d57198e25a44a78d43049a05844a5805516e611d4645859719b62fb42b384030a8a2bb456b809714d226ec06689990fd22d04526808d1486076c5248acd101e06041d7816b0442091c6b38d69126a236418a8acf003208b2015c161036a277c015894c8083091c0f083af01ce35ac0cb864d039900b65b984751916355c4a68597198e336c5f6894b128a2d7c3f387110dc20e3c1c687e9178a051c5768165149a) (ReplayFast.packedGroup 6 0x2d045268a43090a2eac066833903b6292400586010d0e063c50c8181034a0ebc5bc838b02d606c41108a5d02e6069a005c94d03762bb40928b41198e0ce40ed8a490b2e350c4a78c8b19b6355c566880f0016060415883af164205ac0858a5d044224c4586400b998e25346a1894f191631dc1d48315126a0102001c24d02c2252c001800d0ace1564015801f00aa1d5c016803b002200b41a78a8102c2252c02a800311f200342b385530806002c00f809108da226443982e1041a004c4c1809905261d6424182950506112c394813901dd004e4f688730aa6211c15382910282171c0118a190fa6004c38f8030807725141a6881b0cba2aa452f81f316ae1c7c5ae88690f321d3425d8537103e0952018c0810c0d00b60b0894b00aa000c47c87570d5600b46a28403001a159c2a28ad714d22dcc4e38aed012e15640158cc5003e004466d896917da322c3f48043006219745548a5f1786081c5ab873d1a06060c5a08869088609dc19c85210312290c01d89070cd208bc5d58bd9121a00641d3403b802200ec166802d1a8a002c0b0894b000600342b38031036a297c68186ab17da01542018aed012e2dcc1038b411916151456b89c719b6007c0158a690fd2010c4b48bc3030609dc2908cc50672062452185590cba07cc554871f0e9a1d5c47c873d088611f40008553108e0244414824b0cce16541298bab17b2138418580ef1586026c07c822d17621c1434d802303d6168c184403b803e05844a5800d0ace1564018865d03e606d400188f9005600442368287009900c60b0894b00aa00340088cdb003e00ac0018b730806159c2a28ad7138e00b43558a6919161fa402187571a8a2bb413f8cc512d22fb40a3881b14b61b945b081251682015c481867500ca2eac5ec8d03019a0ce42908189148600ec4c182a716ba21a4464864914ba08b41518ce31492063c0c083af02d608840d38031178500ee0168d4502c2252c001800d0ace0044005836908da015c22c80651a061aac5f6896900aa100c5768b7304fe151456b881b16c204945a08c8b138e336c00f802b14d21fa40218147175603342908cc50672062452187d312061b940fe8a5b0eae15642ab85530eb2120c24281b7007620bc3eb87fd19e21384486804f1492017c671822d075229740138c771106135419481c501c900ee6a280651a061aac0b08bed12d22bb44a5805516e609fc5b081251682322c4e380cd0a4229a43f48cdb198a0ce40c48a430fa610043ab8097012211f41538b5d060221a401d8649048a2324489849d09c21ca4027809b044e201202bc16117da25a44a5805508062bb45b9827f001a159c2a28ad710362d840928b41028e1b940fe800b0022336c00f802b0006271c01686ab14d2322c3f4804311f235142a98cc5090e120c2428d0300ae260c16682cb054e21a402c8869113e05845f6894b00aa2dcc13f8b61024a2d042008c8b11f21d5c6a28cc5108e336c39e871f0886092c1178253149a13843c58bab14861e0c0668175067204a4027405994320c642e384570c6216845d58bb103ae03340358a4d1486013a02bc16117da25a44a5805508062bb45b9827f0ace151456b881b16c204945a086ab14d2322c3f488f91a8a271c2ac8557198a336c5d580cd067214840c48a43009a20bc0f987fd0b8e135c3188057121a292402f8ce3045a08f45e1405799e2178c3ec85a901a9013e0b08bed129601545b98b61198a336c44f82af11be00fc130817d18ee068c1d48385078501363ab81611296159c2a9805508060244236847d06020e1c12285090886094c2708047812211b40b0894b08fa0e1c394832b04d5010e64588f91a8a2dcc2018aed04fe025c358894b0ace15146628bed128a098c1ad8165008e29941168b2116820ce429085e30546338c0cd84a10aca017a016c161129600342b38003154e007a005c24d02c2003400f80031296253c5538566800709340b0894b00aa25a4006801119b6007c015802d0eae1aac4a88cc5012211b45b98bed0ace100c2a2855915da2b5c04b89bb14d2121c681800b0052322c3f480030cba2aa45e182070bd207cc38f81d116820d4c3a6827700720ce4290818900860044355816117da252c02a840315da025c5b98003040e2d040058029191625a400685670a8a2b5c4dd8cdb003e00ac0168bc303a209dc2908a690fd2331419c8189012211b44a88553090e1d5c32e85e906a615640f98aa90e3e1d3401c8869000206d41e38d0306e6355c423807d05560204333801317562f6444f815906ce2b0c157822d03d624ec1f5832b06de106c1ba40439a8a290c1dd8a49121a0a8c677822d10422b3c5d5801880070044355816112960154201800d0ace151456b8a69001600a464587e912d2336c00f802b005a121c6818b7315da33145f6881b16c201340b0800d028e07f44a58055103625a40088cdb003e00ac016800b0802159c2a98951108e024423689090006260c16682cb08fa23044e6889f007202041b38049007e12e2001c01f12121cac0b08bed12d2252c02a840315da2dcc13f800d0ace151456b881b16c204945a0814703fa00443558a69001600a464587e912a20f1c66d802b005a10042a984871a0626ec2ac8d57198a2eac06683390a4206242418485008607cc18c85af009e25440148c8b078e)) (q (ReplayFast.packedGroup 6 0xce40de8a4315da05844a5805511f21d5c66d896916e62fb401682f519de2434524837b045a009c52e8ba115e20774002401b812211b41c38119064e006c34d40378eae05844a58055004a23e400185ed003217ac00485df1416121c5d9873d0886211c0f984630d92154c0cf801108fa251420083690bde024415280370876115c094892f024e0e740bd8063096e0174079832909c2170400240378eae05844a58055004a23e400185ed003217ac00485df1416121c5d9873d088607cc011871f0e9a211c23186c90aa6121424180110bde251423e840108da00341c38759104e0c9418e88210d3611640d482e3008a011c4ed84e1027d00ce031832107320474184403182c2252c00185ed0bd6282c00885ef0bbe25143ab88f9004607cc23e884708020da4048846d090e0d9c5d984630e3e1cf40cf86c90e9a110c01c802d07562a24018803301f212dc34d848b08760e1a018c16112960a94024845700621d12016c09108da0c0459c85f308ae0cac1f54025849a2eac00881611296015400185ef0bbe002400c85eb0bda07cc23e80231416007c5b0803519161aac56b8a690fd22fb44b48b7315a22bb40928b41128a25442438bb3012211b438f874d00720e942428483198a336c19c81bd108e118c2a98d0306ce0f1c6ab840106d21d5c01682cd08ae00fc01b8951078e355c2ef894508022d842f784d517622a2401284e108360f4410181eb15e20c7a01bcc7707b20f02016c01102c2252c02a80030bde177c00480190bd617b40f9847d0046282c00f8b61006a322c3558ad714d21fa45f6896916e62b445768125168225144a8848717660244236871f0e9a00e41d284850906331466d8339037a211c23186c916ae21a46818367078e355c20083690eae0e1c5ce804b03621f846a28a5d1116221403e8909118208b43398b2d010207ac0a984f302ee1e1420684d51465006e00d83ea804705844a58011000617ac2f681f308fa211c2ef894508020da42f7809108da0afc243831b01120ad41c38add15460b6416f8bb308c602ec00085530ab6034443989b106ae00fc5538178803305844a580550006177c4a2800908021d5c3558c8b0bd617bc008809108da336c0068b7317da253466382c7057e165c24384530636120c6818aa3062206dc0598bab08ea007c4cc8b4101520ce40d7802d11f2121401a8ad70032154443583230106137c1ac885b048a13dc63b89b7061e255c0718b1d004602d41f181f91539008e03b81eb007e03c46aa4019802211b44a681611296015447c81db090e340c52484b306362eac00185df01660afc22983110b2e331c6458b61128a336c4b48b7317da2bb401b801108da253418d8bab02c2252c02a80030bbe02cc0db84871a06251424182c7198e1d5c5b085eb0bde02444b48b7317da0f1c0788023003208b439a831503b206540c883b4806f35541bd822d0752297401b8c76806b2f744a5402395da0afc011402d82c2252c00185df002211b44a6831b016606dc2438d03128a120c2cb82c7198e1aac64585eb0bde024466d89511aae0f1c1e080f1003231da00fc097006a2bb200cc0af129a114c15f840106d20cf411884d502d20e8408f400982c2252c00185eb0bda00444a7800903e61cac484847d0032067c450889106760afc18b8386803309340048011012211b40b0894b00aa000c2f585ed03e611f44a8894f0e5600643a68039108e230c56b8d5700fa350c3558c8b0bbe2d844a28cdb12d2282c5768a690fd2121c6818b5710d22eac5f68b73037604945a08a511212092c66280cd067206f4521805b045a009c52e89310b920e5a00cc95106e605844a58011000617ac2f681f308fa211c3ab85df128a024423682bf090e120c04482b50b3a0e1c5378add05ba0b6416f8aa30e4602ec41a887301a20fac09b8485077100261268008800f137c0e48071049e161c003821b0a4e228413887a2802f0fac37d8220801300444a684871a06165c6638d43129e1d5c3558c8b02c2252c02a80030bbe2d844a28cdb12d22dcc5f68013175611d4004860111f2005c0b0894b00aa23e45b984750bd6165c3ab86ab1916177c5b0894519b62fb42a28551143220bc56b8aed0f7229a41388435024a03343f4853316820ce40d787a903b6290c2dc8a490032063c11681810079005e54c8ad7020629444cc8b4101522934521802b10d60c8c29484df14620d6463b80511aaa005c45281448013270c0b0894b00aa2dcc008894d00062eac23a84871a06165c15f8cc7129e01f46a187570d56322c2ef8b61128a17bc048846d19b600344b48bed12a2355c2ce800902c2252c5f685450aa2007c56b8aed0f720332004c02f10b61b5c54c86df15ae040c5288999168202a45268a43001621ac29484df001225444a2840712161dc45a18363143d002663b80511ace35a4309891f10e200244d7847101c62d92015ca51057e2bb4066833903b629240c78181075e05ac1108acd034e355418a822d0047042c15d8a5c8017294457680cd0015007e4a68597198e350c3558c8b19b605844a5805516e62fb42a2855115ae29a445d800a802700444a684871a0605844a580550006177c4a284830b2e0afc6638d43129e1d5c3558c8b16c217ac048846d19b625a45b98bed13e21f6c56b87b915da06ec53481250fd2) (ReplayFast.packedGroup 5 0x8b403881ea800b0584000824d1296250c3808551129e01f41a384df10d61d5c43284870fb614a4017821d15ca09c413988710a66051446884ea8007250c4a585510afe21ac3ab87ff034900060b0894b0022000c2f685eb000a06d432f86cf0d9a175400c80070002211c0f98a57106900060b0894b0bbe251444c834f0bda2aa400081b50bde0244236894d058e0afc241801d07360a844db837f11c6049c187856d096e014c0228008800f05844a580030bd6001432f85d50bda1b343678007108e07cc52b8834800f270c0b0894b00aa2dcc0088005129a2eac23a81b508da0afc3ac845900061b343678487005e340c2f68aa9002609cc13885df128a120c2cb8cc7129e1c8403e8d43000217ac32f85d517862d840488cdb001a25a45f68485000e2ad447c86010a9a2bb404b8187040e23dc13b8b4101520ce40d781db14862924015818f15ae060449289c1075e2bf45bc838b02d606c41108b23034e2b0c0b9400782c2252c02a8b7308ea00bc681894d057e0b1c663894f00fa350c3558c8b1786177c5b089450bde02442368bed12a2355c2ce80071aae254423a8d030b2e350c1c6809119b6049c5ca8a21069204b40ff8bc5049e081c5a080a9149a290c4058181075e05ac1108acd1492076c19c806b04a220fc0078186800f0abc005852f10d60db429484df10e214540038ad715fa1dc40818a5111aa31dc5a080a900a1002e6ab8161129601545b98475129a165c6638d43129e2f0c66d896917da2bb404b8187040e23dc13b8b4101520ce40d781db148629240058acd15ae203c4268181171a0ebc044801702d500665648a5f129a211c0f98834801f14a4576400582c2252c00185df128a00440028899046a003c1b4802908022b24493848702c2252c2f585ed129a07cc4238235069e177c4a285ef012211b43ab857d1766118c322871f0aa61d3426980190876115c0198127096e0adc077829516710066236809905260a2c544400f800a00440b0894b0006177c4a288990bd617b44a78019108e07cc007889111822284040801b0e7a0e5200dc34f12a2244409e804880332534008846d0122000c0b0894b0bbe25140028483069e26dc44c82c706fe0afc4718313061e17bc11a8a810736049c278801d096e014c0228008801f08d415f838080130a0c03784850351001612681611296004402a80030bbe25143ab80090032009447c8023198a17ac2f681f308fa211c1b486ab19162d840488cdb12d22dcc5f68a0b003e00d45768ad115ae29a409287e9168200c46aa84871a062ecc231871f0e7a067c2a9874d0886351401b800f003610ec0198bab074a))) (q (q (ReplayFast.packedGroup 4 0x5844a5800112861c042a885cb128a000c4a6800506d210040a5824d0ace05c453a8a9108da0afc56489a105262a22002c24d129a002400280011286121c242886b02c2252c00089430aa21c4c0b8894f0e021d5c2bf84df068e14a447c80070436091443f8b6d02121e9a003c161129600044a187010aa2172c4a287570afe137c1a3800711f2086c1958ae509d60a22004c94d000600140b0894b0002250c38085510b9625144a88911048604dc242886b000f0afc2368483000605844a580011286154438089bd09be280c38d897d0ada0a64142804513d6045a002c1610002252c4a1857f0a3609344a5855102e229d4243818c800705844a5800112860364001894d000a06d45644005800625346638001128605844a5805509be21ac3ab86ab19162dcc575827f012e15443808bed0b9611b418d8597154602cc0b88a75175609644cc80a91a0614a43ed8a911682087466d837915ca06bc4a88d5704e20f1c1e085330ee231da001c161129600044a180d9129e00140b0894b00aa00044a187010aa20d1c2bf894d0006197c23284b50faa165c66d8cc719161aac57580970d622fb419687e9149a2dcc1038b4117562f0c47b807d137a21ac3ab838f14ae25145b0824d034a088c681818706f20b0c56b82771aae09c40a1833910e2) (ReplayFast.packedGroup 3 0x1432e865f0baa00044a18551000e350c4a7816117da252c02a800115d6025c5b98005040e2d0432e865f0baa1ac41968bc313fa06d400189430aa21c044a68cc70012336c2368597057e1d645d582a108a20934243848513861cbc45c8d030bde25145b081ab030e09440d08a4d1486002c300800d18ee0a4c173400d9a0601e40ed8a49031e06041d7816b0442069c18a83070a5e1502005c4871a06270c5d5859719b6350c4a7855112a2355c20b82e718ee01e40ed8a49004207d42a0886b044500260b0894b000a197400089430aa209342438086800b05844a58001128603640024007849a121c0b88ab0800b)) (q (ReplayFast.packedGroup 1 0x96c4a5400392aa254c243824d002a250443189c0800325244a98161129600044a18551000a197432f85d5000e000c00281b515922532001c1611296) (ReplayFast.packedGroup 0 0x955128e00044a080030a8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000004080000000000008000000008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000004080000000000008000000008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000004080000000000008000000008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 123, 175, 182, 205, 207, 219, 234, 242] 0x404000800a000004080000000000008000000008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
