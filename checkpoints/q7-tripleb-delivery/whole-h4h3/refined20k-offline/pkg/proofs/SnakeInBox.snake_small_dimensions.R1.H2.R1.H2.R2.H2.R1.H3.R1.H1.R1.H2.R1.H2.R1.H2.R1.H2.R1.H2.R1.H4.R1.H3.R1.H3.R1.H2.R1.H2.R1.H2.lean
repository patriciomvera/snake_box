import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742a81d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a472869)) (.fork (leaf 0x15623c45883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c63897)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a452889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c457891) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca354628c3)) (.fork (leaf 0xe61ac33863) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13625c49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021c436851) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a433849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1c22844f821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1f61ec3983b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb4561234)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x10aa13) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da39462865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1762d459833) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xda1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5602c)) (.fork (leaf 0x10e1a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12622c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2d45683d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a23346288d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea394718c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622b448831) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1c61cc35863) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc29833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c45782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21a432849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de39c63867)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb8569236)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a224446889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xda19416825)) (.fork (leaf 0x1622b44682d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234466851)) (.fork (leaf 0xe21a433865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63cc758e3)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d232463889)) (.fork (leaf 0x1ca1d436865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d439865) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x73066)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a473869)) (.fork (leaf 0x19224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc157b2f4)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239464869)) (.fork (leaf 0x19a2444688b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12222408809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1a433863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d639c71863)) (.fork (leaf 0xf21dc39867) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee1d439833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5588f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b635469853)) (.fork (leaf 0x1d21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x10ea1b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee39c71867)) (.fork (leaf 0x102a03) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb6565234)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1021842c821) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16224447889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622b45588d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344668c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43b869) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1151c7)) (.fork (leaf 0xd219422825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xd219c32863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x18624c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbf57723a)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63b47586b)) (.fork (leaf 0x11318d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646b899)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62b45588b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x128820))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1b432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1cc31833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xba56d236)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1822844f891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb255d2b8)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x179eec2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a453889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c64869)) (.fork (leaf 0x11e23445883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xc357f23c)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x14620c11803)) (.fork (leaf 0x1d22c454889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d639c718c3)) (.fork (leaf 0x108175) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e22c457831) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334648c5)) (.fork (leaf 0xd619c31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f636c6589b)) (.fork (leaf 0xf61dc3a873) (leaf 0x132834))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x16629c51883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c63867)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842e851) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63ac718cb)) (.fork (leaf 0x12223c46889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x106a0b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1da3ac668cb)) (.fork (leaf 0x16a2cc51833) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1101c7)) (.fork (leaf 0xea1a432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c5786f)) (.fork (leaf 0x114197) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1b23542c855)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x5b036)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1141bd)) (.fork (leaf 0xbe16c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3ac718ab)) (.fork (leaf 0x10e18d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b42682d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3346284d)) (.fork (leaf 0xde19c31847) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e26c4781f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2d4598a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219431825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae15429813) (leaf 0xde19c27847)) (.fork (leaf 0x15e2ac5382f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea35469855)) (.fork (leaf 0x1d21a432849) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb956b236)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xce19431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a228448889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63746d89b)) (.fork (leaf 0x108a0f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x17a2b44682d) (leaf 0x167ec829a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0xd219c32849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x107145) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844f899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c71867)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb155b2b4)) (.fork (leaf 0x17a2d4598a5) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1b232462889)) (.fork (leaf 0xea19422825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d439865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c63857)) (.fork (leaf 0xe21b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc53827) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19226444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11e88c)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 52 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x19a2b44888d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15222414809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d636c6584b)) (.fork (leaf 0xd219c31847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xf21dc39837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c456891) (leaf 0x180efa2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca33462845)) (.fork (leaf 0xe61ac31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba15426845)) (.fork (leaf 0x1de2fc588af) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c69893)) (.fork (leaf 0xe21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16a2a4528a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1021f43a85d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14224446889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233464851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1101f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac728e3)) (.fork (leaf 0x10d1b3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1a432825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc05792f0)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15e2444788b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239462865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1da394668c5)) (.fork (leaf 0x1762d4598a3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca19431825) (leaf 0x12581a))) (.fork (.fork (leaf 0x10613d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0xe618c29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d452825) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043f841) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbc5712e0)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16625449883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021c437831) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc758db)) (.fork (leaf 0x14227c48821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0xf61cc3583b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d236464889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d439855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a452889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15623445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc3d802fe)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45a839)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15626c45883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be35c63857)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12620c09803)) (.fork (leaf 0x1722c454889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d636c668cb)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc48831) (leaf 0x17d6f32a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16629451883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c638a7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842e859) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15e27c4780f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x10d1c7)) (.fork (leaf 0xea1a432845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5a034)) (.fork (leaf 0x1131a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbdd742e6)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0xfe17c2d84f) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ba3346288d)) (.fork (leaf 0xee1bc33863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1dc39857) (leaf 0x114621440))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x10f1c5)) (.fork (leaf 0xda1a432863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x10e1ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16eed629e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d21e434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021fc3783f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb8d6a236)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 54 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18e31461883)) (.fork (leaf 0xce19431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16228448889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x1da2c45682d) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0xf21a433865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844f899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1722d459895) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0x12689c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x202384688a1)) (.fork (leaf 0xf21d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21b43584d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x79072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15226444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11e80c)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44688b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1a433863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39857) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622b454831) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61cc33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61d439863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x20230440841)) (.fork (leaf 0x17e2c45788f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x110a1f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021f43a86d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10218428821) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e2344668c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43a869) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1d239c728e3)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1a432845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4688b1)) (.fork (leaf 0x1722644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1101df)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1766e55c8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x18628c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3ac658ab)) (.fork (leaf 0x13e2444788b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc558a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce19c31847) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3a472865)) (.fork (leaf 0xee1cc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e2d459833) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xca18c22825) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235462895)) (.fork (leaf 0x1d61b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x16a2b452825) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f861) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10c159) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13625449883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021c437869) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c22844f891) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba)) (.fork (leaf 0x16a2cc52895) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d234464889)) (.fork (leaf 0x1ca19422825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f63cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae34c63857)) (.fork (leaf 0xda1ac3282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22a453889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1d239c54869)) (.fork (leaf 0x13623445883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc357f2fc)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2d857) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2444688b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x18620c21803)) (.fork (leaf 0x1d22e454889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11419b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c718a3)) (.fork (leaf 0x10a175) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c4568a9) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31843) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f636c6585b)) (.fork (leaf 0xee1d439863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2c4578ab) (leaf 0x16b6cf29c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c62cc51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c53867)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb5d64234)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 53 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021842c851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14224447889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43b875) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1e62d459893) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1131c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x114a27)) (.fork (leaf 0x13225c4a889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec35863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x5d03a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c728c9)) (.fork (leaf 0x14624c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11d88a)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63b4758ab)) (.fork (leaf 0x10f18d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762b45582b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19a3144684d)) (.fork (leaf 0xde19c31827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be27c4b88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ca38c62865)) (.fork (leaf 0xee1cc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x16e2d459893) (leaf 0x184f02602)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0xda19431845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61dc39863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d21a432829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043f87d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb9d6c236)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a22c448889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63746d85b)) (.fork (leaf 0x10c16f) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2b44682d) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x109145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb1d5c2b6)) (.fork (leaf 0x17a2d459895) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1d432845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a473869)) (.fork (leaf 0x1922a444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc2d7e23c)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x10e1e9)) (.fork (leaf 0x19a2b44680d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45588b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1da344668c5)) (.fork (leaf 0xee1bc34867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4781f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c456891) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac31823) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc31833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xda19426845)) (.fork (leaf 0x1de2c45788f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235469895)) (.fork (leaf 0x1d21c434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1de39c638a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb7d68236)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c32863) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45588d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234466891)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1161f7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43a839) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1141b3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232463889)) (.fork (leaf 0xea1b432845) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c4578ad) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x72064)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15224444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15e27c4888f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239452865)) (.fork (leaf 0xee19c2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d459893) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xea1b434865) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1726dd2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d61bc35863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x4f01e)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043c861) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619431823) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a625449883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021c436869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822844f821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11a804)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c457831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13623c45883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc4581300)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe1e441889c870b15e42b6438193b62bc21bfcae9034606e444d420d95ca0834571837b8fd21f8a1b1caa506c50de61c88b5107250dde3b7876686e71dbc3b98afe86df3c7c25c8f2086d33dd42c08f76840f3e241038f8a86c71bcc3ec435d8ebe2e4c3b0423f847e2b9a180c30115d90d56575833516aa0cc219ac33515d50cfe17182dd03a901c6038864f15d90cf623f848700d612d40f3433b83f21b3c38a86c8867307e4100820d15ca1bc43644325968e08fa190c3c1077a079a18ec80d101e2bfa18dc95f12c62bfa17fc91105fd0c364a9894d15fd0c1e1b5836d03a90c0e5788a9910b227cc4eb4301832223b417fc91503d10bf63b48b8f0ec50be63278add01de0bc608b811903cd0b9e45d88bf03b10b6e1b3836503a9064657688e9032223b216ccadd07fa01b407342d786ba0d6c0ea42d586760d040f342d39f5a3ef211bc2371ba90b4611b8dd2859f08dc6e842cd846e373a15ec2371b9904060808ce6856f040467242b58202338a159c10119c10ab60808cde842b085466c42a3842a335a14cc21519a90a5e10a8cd2852708546684217842e32ea148c21719710a3e10b8cb6851b085c65a4289842e32ca143c23518b10a1611a8c56850708d462a427d846a314a13bc21d186d088e1118c2684d3088c6124225844a306211cc225182d0866604823904322fea132c23917ed097e56d885e84bb2b5c309408f95b2023a03acad500e9096e56f8089048f106408442458dd21d9a121c76d0da61d02120c10d15bd08f66f38de904770b3457542379b9200046e5422b997a1b6c65f42218fce1fa43f587ed03d2087e45788b315fd086e1a883bd05760ed2046c661011a2b9210bccaf03f232c210acccd199e059637a86f715ca05945784213997a2ccc65f421199d233ac0c7c18f0e262b82080ccdb03fa337207acc8301ea3212005c00b192a320c6428211001608bc11a8c950202312462c8c6b0016325c6398c7c842331745968c5e820332146418c3f16463102005c23b020208d462d822f189a08ac61e8223185a085410982170436087c108800b1f763ee45de400b80162f2a108c21117b1087e10f8be28437086c5f84217842e3002109c213182108561108c1e820308d4117821d044608946378c7118ba317c62c8c49189630fc6208c39184e30640808219042a2fe45fd8bf517d204e45f341019812300c6028101046d08ee6398c80847308e45f281ef17cd08e610a8be8846f1a4456f4235989e07ec628422f843a08ac61d421d845e08d410e8219042a302c6068c0517f22fec5fa8be9026e2f9a11ac225183508be1118c28845708ac1128221183908ae1118c2a844b304c0018c14844730840f98c228443084c10e8c0e8427085c1098bfe842f086c10b8bee8437087c10d8be0843f087c1108fb91f6e2eea110c00b1791087e1088bd6843b084c10c8bfc8427085c1098bec842f086c10b8bde8437086c10e8fb71f6a2ee210ec00b178d086e1088bd48433084c10a8bea8427085c1098bdc842f085c10c8fb51f662eda10cc00b1789085e1088bd2842b084c5ed8215042e3ec47d78bb2842f002c5e0421584222f3a109c213042a3ecc7d88bb4842b002c5e1421397a2084656c8bcc80172b545df400980122de4005420f80122ddc005420780122dd4005420580122dcc00541ff80122d9c005400780122d2c0054005800a2c3c00341fd800a2c3400341fb800a2c2c0034003800a2c24003400180022c1c00141f980022c1400141f380022c0c00141ef80022c0400141e995b62b5c57d41e795b22b5457c41d995ae2b6c57b41d595aa2b6457a41cd94d6002a0e4c971001506fe4b7800a837b21f400341b990f6001a0d3c879000d068e43b8006832321d4003418190e6001a0bfc871000d05f6437800682f721b4003417990d6001a0bbc707000d05d6382800682e71c0c00341718dfe001a0b7c6fb000d05b637c800682d719e400341698ce6001a0b3c671000d058e336800682c319ac003415d8cce001a0acc6410005055e31b800682ab18d400341538c66001a0a8c631000d053e3178006828f18b400341458c56001a0a1c629000d05063138006827f1894003413d8c06000a09dc5ff000504e62fd8002826f17e40014133800e17dc002412d800e17d40024127800e17cc0024123800e17c40024121800e17bc0024107800e17b400240ff800617ac00040e3800617a400040dd8006179c00040d38006179400040c38006178c00040ad8006178400040ab8012177c00540a98012177400540a78012176c00540a58012176400540a38012175c00540a18ba6002204fc5cd001102762d68008813714f400440978a76002204ac4270011021e21280088107108c004408185b2001203ec2d7000901ee169800480f30a1c0044073850a0022035c17b000901a60bb800480cf05d4002406582e60012031c1710009017e0b7800480bb04fc000405b814e001202cc0a50009015e051800480ab02840024053813a0012028c09b0009012e0338000808b017c002403d80ba0012012c0530009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x13a229acaf10b2e14d2275c00109d50f96579857907c912b657983530af22d1c2b6445194ba2bc4531845109590836100820c86ff28d452a8a2e8487090c570427984d609e201dc1a315d206e401d837e8bf71dec0f68c9b19321adc2a0812b15b917e602c8051076117de029805b076117d61db8b21076117ce57187cf16fe1f322f8c64d03f61ffc496867a8bdf2bcc2b68b468bdb15b457944a389462bc22f5c7e115c917a63ee8ae48bcf1f2c57145e58f922b8a2f1c7df15c917863ed8ae4800f001c41845df8e862b821c6c38d15d9177600088348bb7275c57845d993be2bc22ebc9d915e117564ea8af08b9f2774578420f841e173a075c0eb15b9174e0fd867a8ba323bc57645cd91d62bb2047c08b011d0a5600082948b9723b457645c3800618e22ddc1ff12e916c64528ae88b5f228c574438b87162bb21c7c38f15d90e461c88aec872b0e54576442d83fe10b22d6c1fd0e1103960728adc81df03bc56e40e781ce2b72074c0e915b903b60768adc86170c2c57445ab83de009a184c30915d1150e2568af0895712ac5784205840a150a0dbc1b715c106c60d88ae080c3000c03041ad835a2b820d9c1b315c106d60da8ae08b5307e4364428b800e0a2a197c32f15d50c4e1898ae886230c4457445a78e7e2b822cfc73915c116763a08ae08b33226c57445958e762b822c8c89d15d116364508ae8866f0cdc575432d865a2baa2c3ca7f15e516163e38ae28217042c56f410982122b7a192c32515cd160e0f986448afb1a9456f457b8d5a2b7a2b7c6a715bd15763548ade801300242ea428f95c21c44520873e850707e43d282010d921bb4572403b9746228201cc03b00722ba43078ae0844b0a3c1418ca3194a326c64c8c7315ba047c56f8c83191231dc1128c5d0d06317a141c2831906157456e8c7318ee089462e80b518bd06be0d78ae08ad70bbc17a81d48ad334743ba8d1e887710ec0ea410f821e2b7a2b3c76d048905b617e816d0ee207a22b2c925125a2bfa198caeb065a0cc415f803d03cd146628c8c0685070a0c646436986d23df22b1c3691ef515761418c8e89fb13f461944f589ea310a2adcaed109225744744559913e2ba22abcae30fd61f2a2a6cf4f1ea215342978af08aab14a428d8afc8aa72bb41f883f515d22124478454d9e9e297c7a8454b9c760d0c71e45479ae21fbc6b945459d1a245c74745418f0607d40f4800503cd14fe6d7826b1b5914f66bf8d811ae235cc6b28b491ab914ee4938afe8a731f64572430f861e2ba229ac2cb0959149e489890f15fd061e292818709dd148e44384a78c162272139c7150e320762135c82315ce09ac1398ae5105a2b7a1dfcae70777082c10481d4869b1bcc3af4333805606ba142cae9028e055444d427786662baa11ac4a715e108be29684bc843b07bc30242178e461c740ec4215875639e2109cae50dd61fa43ee4113918e230c0ec410195be0904590811281eb0efc1dd8afc81e738ec1a68e3c8017084c2918101042a088c6658217050a09dc005821d045e08d46558c99195a317463980f318ba326461780cf15b903ce61b8c4b01ea317c62e8c9b193230fc62080f30d122b7a07acc59188e315c6368c7d01ea324213bc27718ce31cc63d428598e60a1463e8c93001632b2291c21119e9084e6848d070a4633dc1098cf88a47088c66382a3056e0a461088cf284470a4429182831926088c1428c7e8a4732a41418c8d190632146538c9b165e3262141c22318e631ea112c21918c5088e10c827718d1086614185230a4e088c11285190431149e27e8c348a4713d462245198a322b7c602862318051466601804f180914566dd80071b7914466fa80051bed142e701888d1c09141676383931d91140e7a1848d1e890da61b48f770af63dd21b4c36915e513fe7ce820f1f3d0a1e7d280091f4d0a1613b8c6d050e13d41178c4884ef0a1427f84fd04ed13fe27a8c4689fb30bc5718c3100e22b72108cce904222b9c3938cea89eb30fc0458c4089e707ec0f344eb858a0bbc14a44e98dd21d92273c57b14de15b226ec7cd15c5136e36c87cc89973c7c2678f20898b239c57644c38f8a2b8a0b6c75f02da1d8a260c8250dda1d7a25fce8d1d1e0f8c4978aec897b0b2c25144bb92fe26040ec44b58e7a2b820c7c18f0e2e2b9a254c4b5096e079a252c0b701720752227c44f089a0752250c8ad116e07a224ec8e915d9126e5208a4505560c2a24bcf1f13d63c8224ac92b126207a2249c92b124e24c40f4877d15fd12362888a4315d1121625b814b0909122e573826d0913060c192446b8e6606cc59d81ac88a30b2c575443595e20b0c25a8433895a2cd4253404f809e2baa014c02915b910ae43f81d888533dfc2d18f8086d33dd47bb8369150e2bb2213c6f315e110963b38b7d0ec9108e4f689f315fd10864c3898503b110761988aea8837348c69c4413907a23ba208c84303d104460888ade881723c4576440788620e121f4c4d315f90f9e7ad82051eb90f9621b856c87c73a341e18e8e87af3c7c79089f913f607a21eac11315bd0f460f4884311e10f3e4128829048102363888a2e8117022c0468ade878f397c73a43a99daa07fc76b43a19f0a0e82086cadf04da04321d2c7e315c9081e1038f908743081c7c7437986f22bb21ccc9e513c62bfa1c9c41b15d5) (ReplayFast.packedGroup 6 0x19d43228eaf0c920b4438b47378fce1cda39dc73b15e11d1642185b1034e102a3a1cb7b0b5d1b0e57287e90d85136e1268ae104a6136c57147418c96076239fc597154e2bc239ec07101cd13765718253049a13743698ae08257326c64c812b0262079a39dc2c9086514ae137852b00111ce60f783ba8e6f1fb457f47359d0a3a6a394c157028a1da2393ce9b1d5d1c8602481848e3f051c09f856e8b3f2b8425a8ae10b3e2b9a2cac595029e167238dc65d0a710a3e14784b5970e12d238cca5d06991c5e32a8eef0e161c5678087139e2e3caa385c6130a0a081c30a829107420a1a245c48b15cd1c262588afc8e0f05140aa856e89170934245470584022b943718b8304191c0e3f581e88e0309bc57e46ff85e60bb41dd46fd9a9e35922cfc59f0b4e094c0c783248df72ba43068a410df315645cd858c8def193447946f582ae12d2377c83d02a11826304821c8dc72b9437387e90bd505de0bb816f0bd50f465748a39109205462c881510b610c06576830105fe19341e846e185fe07a442185d0841b08041068ae4830f13ec0c346df95da2124549849c8a2f145c27746dd95ce092c13083248dab22a457f420d8dce0832367caed03d20bfc32685d08d932b94379865f154a14e22c0ca970b022bb2363c58502ce1372353c6a715c9156e5768a930ab51b165748501006e0c2a361c6eb0bd506de57081b1166206da35dcaed05520ef41ca46b98c160872225c98b15e6112c4c48af08d5f2bb432586ad952619ce57688490ce50dee57286eb06f51aae36b85e48d5325e44bd81d88d4f194c3f586a5874a2e442f1468f93ce27a40f4443b887210ea344c29d0529061601580bb030a16aa340c2c90529101e2038af28cf70a8414a41e183ba078419044498892111c0ea41ad835a2ce40d7467983ba07840f3467795d20aac287830a886710cc57844038806257457643ff8cee25541ff8aec8cef256457442af855e212c57446759d363a741f18e811cc639b2339caed12a212721a1c8ad06862ba22c7caf10966163c2a1467195ba03bc58e80e88cdf01bc075466d9df23c52335cef91e1d0b3e7748ebd059d19a67498ea68ccf39a474146659cd239f230cce411cad184611e8e2a8c1f385c71545159c2e38c2285c5150a1518166bb8d8c8c0735dc6c946018a0635822ffcd4b1ac114fe6a58d66855b0ab469c421184223452288ccfd1a290af61088d0e853333f4687427d84fa14fc721427d847a1444716423d847a09f414c82bd1bbd08f611e8e1884fb172413e86111b4917262d2860f1b1d16962a086051af1150628186031ac5140e28186011a99140e15685ff1a750ab614982ad1a490a4e10882931a210846144821119fd009e007800d03de011c19f802687270e4c4b444ff8ef607b42a043e794ce1862140cacb12d509fe565886484cb0a0413f409985020262049c5a5012501de2e480768433086464482650a063282144c219051213fc645436987ce0da2312c3e70c49184e30986248cc73c7479846619e363cc232dcf1d1e5d195678d8f2e8c9f3bc478346499de23c12322ceb309e9190e7458ea08c833a24750463f9d163a7a31ece891d3d18ee72f8e768c7338dc72646379c72393231ace391c9d18ce1668e22846f366411b46319b3608da317cd6f1b0518b66b68d828c5735bc6c246299a82355a15bcd431ab1002e0058d308547002c69742198546086463242a398c231e2143cf93050d0a467c98f988447088c68c42698446345a005c2230016346a112c2691a01088e3148291056e0a8c1128223199118a61348d048c4f09a468142879f2a0a1a103cf87040d0da67b983688c4b3dc41b445639ede158a30acf6d0ac50f9e7a083e68c273cfc1f345199e7a1462282cf3b0a3113f679b84fc89eb3b1427a42d19d860b421d4cec10752141476743a987523b7229fce290a2308f470a42cd9bca0b3215acde305690ace6f082b28a17377414c423d857a142c2888ddb047a37aa288c5111bf1142e2858e06846f36ac11b42979b520a5a146cda7051914566d1827c857b184415e85151b4214fc6d845158a2a36fa308cd8b0c1f35d4302cd5f0c073524300cd370bff3484156cd0d0527084467d4289993e0992108c50304220ab41498cc1193a0a22108c21119d9140e64384ff98c231d211ccbf504710b4e5f98238850f0b4c14384ff1f450a1e1438faa85a70b4c28184ff1f41140e1438fa887cf0f9c7ac85031e990f9e1f38f648a3314647ab85031e9514661f38f6289fb13f47aa85031e9113f61f38f6089eb13d42828ed289eb0ea477042d185a2141476842d187523b7a167c2cf0a0a3b32167c3a91db50b3616682cf047a37ca167c5111c010b362858e0e856b0ad4166823d1be10b362888dfe856b142c70642b385660ad411e8dee856b14446fe42b38a16382a14cc299056608f46f642b38a2237ea14cc50b1c1108de11b82990a7e36e214cc5151b8d0a5e16882970a7e36da14bc5151b890a36167828d0a7e36d2146c5151b8509f6166827d0a7e36ca13ec5151b8109a613482b5044a331414c4269842233c2132c26505660a5c1468cc284cb0844677423984fa13d427e82690472099428c45fd80722b722b6ceb91d6e15b475b83ff1d7115b64aa8aec892724bc249453b9d1a3a3c25f853a8aa70fbc2a944e98eda))) (q (ReplayFast.packedGroup 6 0x2bac13b8b53083919ee16283510cf522660ea84a50b550fa678f8f2109960fa244bcd710ffa35ca36dcae1049a06c20a6c14d0db62b823cdc4b909aa2bc40f389f90f3522561588f0090bb0b2c2fa482b81160ec2263c4c713d62bc2154caed05520e3a404c109164e042a1d8c3b316a60ec21c7caed072a2c741c7479190b61e42038c07115b91f3600183cd03cd057e0af84a288272bb44a884128f37000c0f4475190b617723a7c85b10ba150a341c26b0bd502d605a868315bd069e2d88151034d19265748849147216c41e881a7834e07a2101c79b04062b9228bcadf022e01fc087405781ce015c07444f189e2145a1a7c34f017a103c40446459a3a347c0f681f503cd01a60d780690361157656f855d170215ea11ac1650de608d22a6c11b023a2bf2040c08103cd100e017838b831606ba144c2190512204c64142bd95da0e2c5af838c855b07f40f442398a9a1f32115c22b1a162b7411c8c73057a106c41c82ac85a31534201874f1c6a18d41e3863d0c8a19243a88f011dde0b447578e9b1d0a39c472e882b1c951f562a684030e9e392c72e8e450fa91c5e2a684030e9e1c5a449c54d0ea11c2e2a6870a8e9b100c32242cf8e9e100c16744fd8a9a13f21d4c4030751189e11586268a1715b4285423d845615b43a6823d1c610ace2b682b28b4b08ac3a685a51b250ad62b682b48c6715b43194269845609a2112c22b044908463a6822b0421088e11582228c231d34115856d0c211806115874d0c011506115874d0a8109f63a6822b0ada09f472b48918e9a08ac15e45c984561d342e4488f8e9a08ac2d28d8c90fb08ac3a682ac852708ac3a68292851308ac3a68288843308ac3a682188a0708ac3a685031acd18a60058628856f002c15b46138a9a184a1b4c54d06d118962a686248a33153428c45058a9a1412327c74f0c9d21ee3a7864890f3100c16844f588063ad427a48778e9e3bb2158c74f1ddd0abe15782b115d921d656e8119006203ba439c2c90759064e0c9819503a906760ce819f03a921c629e8d451a9d20065188a3715fd1ff640087fd03d103b6570824d031a06ba075c0ed162203aa437c5cd1736172a174ca5d15e101c60388ae285cb0b9417481d490db2bb473283e30f8121ae42089b08c371d3411582930ad2106a303c3ff07e2252a10ec61b0c0e0872434ce2715d6392472588678a9638bc7088e1a90c73914723854b1c22183a2f0c5e1172e14e23cdc79b15c513263f586530bd10a8e4f584c915e1002e11582a310ce342c43288630015219e134800a90cb1ec467b474f9dc6112c772422b997a32fc3a7822b15c51d3e0a68ae08a9b1534575474d84722b722b6c74d15da1d3a201cadd0ada100c5744863844a088a370c6e115d9218633e86590b05217e57380b104da1d5a028c05300a203aa429c0b103161fda0c0cae90c16148c0c0855890a30634427c51f09dd213633f86210d71212e2508354908b2b7405c824d0056039a41cc56919f120de57882cb0a3e128a41ac6e70ef61d9a419c18b0fe920c6576864d12621312417c37506e2039a01fc03f005216aa117c22f15e120b65798597080d20ae7138e2e9053282c50481e890470fdc2008afc89172b9c058848a8bf31ecc35d81e68bef17e42fb80ee9043076410b881b8cfe188410e4819906e205642b85dc9027326c08f8c9882ff05fc2e7428383b21b4410b8ae303b212ec141480987de0faa403c2cb081e0eda402c67d0cfe07623a2caed0e8a2ba238dcae50e921bcc38d821690072b843b8828f8e220a3a3ffc1d908421bc419d476395d225443b147f981c2036c1c647f7808e1fd601585aa8287050c0a9856e8fe704e409b857c8fe32bcc55185868fc72a8c2d083b68fc32ba44558a330b61148629084ee8d572b8c3f486aa8fbf15640c085908fbb2b84388824282e316140b885e6858f0b1c14a46b5805e16aa0bfc17f0ba91ace35a86b315fd1f6e573824d031a08fa3ecc76d0dce1da23eace5b0e2f39cc74287168e871d0c2d845df868a079a121cae10eda1b4c1218b7b0bbd1f4e2788afc8f9f1db40f447cd9e32198c38587cb9e563cb41b78f091e251f2641c85dc8f8f070c0db47c595c61fac32687bc8f8715fc10747c19cda3a0474b47bd95c617945c385e6843331cc10c42d380de19e211cc2d3007208e23ddce450f6b386c717478b9a3a1e2c68f47b395da01bc1e083788f6334740f28d1e8f5f3a341e98e8e8f5b2b840f38679006206da3d5c6e90b9e05d43b346f595e208d45aa84aa89bb183437a86fa84a72b8c570825309ba1b4c0b9859c8f533bf478947a7896a169a3d2c291050d1d1e1a686f30e8d1e8e68e87831a3d1e7e6a38d4e8f3b2b94373876702e60e923c8c23b076d1e3e57286e70bd605cc3b3478d805606da3c4c26d047d1e1e0ae83a48d9709cc36544959d1a1254747415d82c605742e5416782d6059c2e5477f881605a424e476b84c609c43844763855e05423aec253049a2b8452082428eb70bcc17681d48eb3098c11f475795ce09340c1823e8eab2b8c3f484dc8ea734743bd8d1e8ea32bc4785836f0caa3c5c795870a8e9f375c1588dd888073adc2018eb88e9b375c1578dd88e1312cc384474b909226c2125c25104962bf2365c6cb0b51161e5d885868e931bcc52e834d0e8f050c3b347178c86) (q (ReplayFast.packedGroup 6 0x180c14649b995c200dc57081490a1e06ba02dca3b132100f602d803d00f9105e20b8008936f18340f449b59092264a3f7cae90a1e0c22214c4290fde2bc47bf8aa71f0110a62148ae48fdf3dfc2d08f80856f26bc69f82b6850b35ac29e42298fde08a4572415595d20a140aa8ba50b5d1cfe2cb873f116926be3d08d3490e32b946ae8d6910e10d0e71d83431c7926b644a8f1693570c3420548158e46085c0898814811b290404649a98c0a142a4d3c2ab0af2121a4d2c3b5164a0eda1cbc32106a60e5a113cd71044e35ca4cfcadd00de0ff4075489f829606ca2eec1d9113e17724cdc2891333317405a8c5e930735446b289828f43080c3d08ae6932b21dc71948879102221c0ec44c595da13145d485cc93272bb44a8840a910b2b9c101470f910a1c3a4c8cba7145d263e52e8977145d057e57884490596057a4c6c3811742173a364cae5104a1b221c5cae100560e2a156c3cd12560ab24c5c039006e16ba499c28d1af636422abc8e31df905c62ab81708db7052423f4059871a01641ca42978ef61d82146c56d051908de2b6862b1ad608dc6bf86331b2a18e414b83c710ee18f471988eb1c92195472e89330e15142e2b6850a8c6315b414b46118ada18c2251c56d046d0e462b6861084fb15b413e42ad855a079a15dcadf0162047c087406385760a5202fc06300be06d2169cf0915e20ea478b82390cc63bf43858ef5092e3caa152c39507220a94169406795e20b2c29a8067094500c601881f50db515de2bb820e93132b9441286f30ca6178202ac3b700aa0eb24c0ce3510d11b464c086d091b7151473c479f9afe14f42a3879e91af2b7c02681008d0708fc4968682898f1ebc24a8003095105a60b488db11ae069a151c4c70546079a3fec7fd15c51e76572879d17061e3a4c1cd7d1a8a17fa4becf0909223c2a4bdcf1f1e4227ec4a945df9c7638f407985de92eb20140ec8885129505360a68ae28247048c09686e08d8b0ffc4a886c486371dbc3b9831a92e702c456f497180d6121a4b7c6210c5d25b671d84a11c7925ae36987e90eda16b24b4c6f10b51259e55e8af292c7062c013495d9086248c2e8495995be105402385ab01be09023f6cae515361fb42f4456d9b3e09646ce42238ada088c4ab8d128447088c69549579a3a347c5a18d0a86af394c728835711922bb24a9cf1f0f363c824a2c6b70d7a07a24a1c34515d524fe1f583f307da2bf2304c8850c111e863d08ae29273078c0ef8afc926b2bfc3f68a8d0bcd24ce7388f2b1d0a3c5c74d8917112924be67c851115c2349c69487b11a160a62496cae7168a08fa0b8c17103d1240641e81130bb923be10b875e8c473a5c74c85451cf21992027c623009e2b7a45acaf10de629742ea487b86ae2314576462f904a0d32315c62f0c5635c46b98d691aba2d246ad474d8b0a15e42f7464f9c7638f42a588b515d115ee0aa81450af50ac63a682b089eb13d415842b389ea21ea146c28d056509a61348d2a8adb088c69642b18562193a1d4c2b11e050b361d48e931d590ad615a856d059a389243cc2b51c4121de15a8e1e87530ea443b40cd9d6221e2065c0cb01991df61f18aed092a1e043be853a902314bc52e8af08a5f14bc57542599022096456e481195c2204457148c18976240245ec01511791aa642b86a8909b038c460443b8ad6075421d867a84a7093412947ab8f562bc2382c2030e091c3e387884c8993132457247f7815e1fda437ca5d15e22bac165852f09450e164c18af313120e12291c52315d1111e07f88ee86b7111c1ad479b89ae1e6a21cc43906a20a84275483390de2bb2323c0b91065160e3cb86470ca2160a37cc6f915d101d603880748a23189c288481f84d6207c192466f8cde2b72492c01f00320c8244ec7971139248613582670bc31784572491f911622240ec410b95be0444595810a85070a0c571444584161fc45714443888611140ea491d90922a4c479491b88822bc248cc84915d1245e757887892130654024c0490b552416289820e9203076410b86ed0f2a1b4245ec449058d1fc657988bd150a1e643f840cd819a0752368c6d10b5123fe0bf81e88b0f161c579476982a605043b448fb954a23ec57848fd91de07622c2c43d087e0752261cae30986161247dcaa9154617bc2188af2913b192c44e48f1882a0faa477c0dd01861e543ff40bf817e03140ea40b5816a2b72476cadf021e2c5c08848eb8e9a21ea474c49715e1239e45f883b15f90a4e149887d08361ec468543d595be043c58c83d491cb3a5c471c8771d560ea2086cadf009a0432470c3a71cf11f3e3b887ce91bb008400f812b15b91c9e742872710f123361b783d715e120ee71d86691c791aa6354883b0bb9230625d88410bb922fe71e8e3b06922baa1a5c34906962bf2334c34b15d50b3e33482ce915f23241a98aec8857221421545c18b822b1c57345e38bc62e342f445818b022b8a456c18903160752075c0eb15b9130e5cb84c2825f1c24094812f095101f603e81e6914b2b946ad85471aca35ea144cadd18e60a2238ac50505621c52451c76d0dce1d9a450cae30fd21ef21b1c36315c9227e46588cd03b12276466865d0b050d6e1ad829d05ba0b1a44dc19f001a0bac01688988fa713dc3e9453d9b0214f46ad8d648e5315643ef872903d1107634785ce84ef) (ReplayFast.packedGroup 6 0x365431843d387a60ab203ec59703aa0b6c4394045808a01f2185cd27138d0c26184830a83db07b42354a4d81720c3a524c33f146d286e1b38a1a948f01fc1e983ae948b13fc68f4a43918228fe3258796946f0b6c45e81d4946b39144ea4a3183fa2512515cd1d0bf6347a184c317061128466bd8a1094430a6420d430f95d20b8c1874a1d807200dc2c848618fee0b6a3cbc79710c1286e04283ac942338bc6c8828d1c351f463e88f20941b1bac4f486d70fd216b24fbc41b1aa1279e20d85fe8f4b38ec71e864f11622bfa2b1ce8d1d1e1ebc15644fd8d8a238a1d0c7a509fa158c1d049dd9c3a38ba156c9310559275e2ff89a8937739144ea8e6c868b38ec1a28e3c935f218c4ea47ff8c3e1d82050c7470ffd026e050881101351a8e68e8d1f0c8a07ec4f545379cf235a43cf8d950c6221dc6b28d7b0c6e38cc6c88e49051a271470d863b1c5e1f52299cc8519061a8c31742659aa226ba04dc09b00e614cc13c82650a6d100e2018ae0935f356c4528d651375257e74088e49247364414648ff883635446b248ed809e18bc56f4893858a0eb242bc48d13210c461888ae886270b1414a431186262c541884399946e2bc440083991536173a2e4c5c90a151ffe3d588fe8e27195444a87130c311f4626a84d703cd1e1e014851f15d50a8e78f82a31e411b167378e810c46275c74b45e780fe23b22f2c5e70bca09644ee4423909228e4211461d8da617ca014cac3005118264d781d4804f00b401345fd86c20fc405e83ea8b3f022440444e1861a199226dc61d0c1105a61f88a391526156c2a9864b110e05a21c8c39104fa15b4268c54b1c21068e5bf8300805300a42928aea805300a45738a0d03462b7456f84e309be2b842688aea89b31fac3c344d18412214c4fb41a3941a2b9c10484d109c62b740148ae115e2137c272882503462bac5168719009e1fd41dd82db09d5068e26f80b9094a0b6c0d144d195ce2834572820088471b5c4d8430d8c1e15b2129c83d0ea1068e2758aea82fb2094353417982fa05e4205409795e221644af84230bb501ae31084210c962182014ca0d15ba137c26c8a2b145a286451487a100522b8c04b85811526224c5bf8487029a01ac0d1852515d5068e57384e509c208045728ae315e2204437981a315be02c419287db04b217cc2ca8703000a05fc17887d10202013c38c41a395ca20944914097812e1494575409795ce28342728add09c200a41008ae50f421f145718abb157228a450c8a2d157a2bc426f84d909c6204437981a3104a2b7c05883250fb60964129809702fe1f443de85f309b6192c0a6847f090615444fc83810476215c14a87390ffd068e57886f30ace1d1c3b381e90ede1dcc0d140978f9e07a42cf813f0ec900a6014852515d500a61868581014209ac55d8ab90f4228a450c8a2d14562af45738a0d15e22b7426f84d909c61384408856704160824100822d15ca2b8c38c87470de62a4c546889316fe013c3b38487029a1dbc3b98373012e01ac36281ff12462b7c1318a111456137c27184e509c2270c268836505b6226444d85fd005213cc4f34a1195fa083c202840115d225743e787030aca17ac1d28413154e139c32882db03de1ffa491cae50e321a9c310886102da1f243ff430d861a1494575430d84d62aec55c87a1145228b455e8ae715e2137c408856712462b943a386f30ece1dbc3b987c503d2068e0bf8aa7153612b41b9830d0345248e5738a0d0401059e571864d02ce1ef20d1c9230816068c0bc8380929b1e543cb81d88e8320643a081908d8b2534362830d06e620342ce4a0f908e26c2506cabd15e528264048ade940f1d140f442299ae208a46b94a0195e2216450047c990ae1f22501c6ed0b5105b62b381e90c3e05b2500c9f90bb5130e2618ae293fb153408044c395261b6426149f7935e0eea4f8cd0b13e11eee7138aeb15d2384c2a587ba8da31c7437686d093e72bcc34083ba93e3224441c49ed8f5e079c1e6ce8d079a3a3a41cc41b10720a4a431ce2715d6387471788628f9b3a3474787af0f9a12524f5c77b0f0607a22c3c7991542161a4f3ca2d14321ca24f2c3910ad903b60a480ec93bf27c44fb8afe8bab2bc42ea81d893bb05340da49db8fd61fa437049d9837a05f41c0475995ce09243ac457195e615c42c485ec861f2ba401785ab06460c3a4ebc3e31cc526be16d84ea8c2b18541d049998ae215d457e48938b022a4c23f442992ca252a144c99905110b4e21482d286af10a41d48892852726bc4cc8292846f0d5c2148236847310a411c47d586ae10a43ea42d186ae10a4168422b933226bc115461b935e266430d471788521c5a385c42911251866214870a8adb0d5c30c423d935e26642b6823c8b4b26644d785a48c770d5c31d43c786ae0f1a108c99904210e464cc89af072118064cc89af0c0115064cc89af0a8122464cc88908b9326644d785c8911f26644d7888e90fb26644d7887c8433266410c441b935e106a281c9af1332140a314c9af0c51002e4d7800b1a823562103c429040d0e8621483a093ab0d5c72d49d1935e34fa4e3c9af1a7927161ab8e5c8bab108437885d493872bcc2b8858b0bd9123e243848f0bd926f631088ee8e071fa43814829805e009a13ec9af06ae2664713827c85470a8c0fd8828937735f46a385fe8c07)))) (q (q (ReplayFast.packedGroup 6 0x14dc6c88f1f1e420a344fd84d71c361f347178e9b1c8a245c35b43f38a1a15d41f98257041d06162a68240821f022c178810e80d71bcc4c28825147e01ac477409b813606145738200830b2af457941538dfe061411b409b95c6026c57385c715ba2bc4572858315c202f40a985c30d0e2baa0a9cae702a62baa2e1cae115ce09340c5802b036e170c11f46878dfe295411b413b83b204ec47746858d4e1b0c0f445879702084a2c1caf3150a161a140c93515c508b65708183045a1f1a0a9c6ff046d05060a981410ec106fe0fe85de81372b0c5738abd15e6026c10040bf8a8e357204dcabd15e6170405f8af115c62b84572809b15ba06fc42f8adf147e2b8442f8adf15ce060c12688831022076c0e388010f4200040db803910362084210896905022642299ca3912ee2642140c14d091a06d20dfcaf1017e220c04d81591dea342c56e8cf9044a088c15b89d11a8a354c3158d890946356c6b48ae315ca151c6bf8d950c620ad455e8af30b823da47518f091cf22b844088f3315d6389c1408c73051224bc14c89c71a9e22946c8828d10f238cc31a8869138a18ec0df8cf9044a088c15b89d11aa618ac2518d5b1ad22b942a38d7f1b2a18c415a88791c4e38cc31a8869138a18ec44181591dea1bcc4a88ea31e6618bc412861f0c421d9c21085830c5e320c29986948b0713f42ff86050a16218c4ea87171e420f5c35389890f2a26fc48081d8837f2b7c6428813037d13f667c8a5315c113ce194824087cf3c7c79083d709ae135427942819c4e2bac6858cf9044a088c15b89d11aa618ac6c484a31ab635a457285471afe365431882b51d463c245788e7915c2192c3cb828915be32144978813138e353c4528d91051a21e4719863510d2271431d8c73037f08ac2ff86050a16218c4ea8e730e2e3a1478f8f210c8619d44fc84d511d6245c35182d3072213f20acca39131d04f65708a1d036d026e5708ae715ba09345138a170e4a35145718abd15e617047b48abb157202fc73c81bf016a0c940ed8ae115ce093439280b5064a296c13587a1027a2bac5728d89110625445788f330de6026c67c822504460adc4e88d530c56128c6ad8d6915ca151c6bf8d950c620ad4144892f138e353c4528d91051a21e47138e330c6a21a44e2863b18e62bc437980b515d625447518ae10c961e5c0ac8adf190a0e943f688130fce1fac3d2822b0bfe1814285886313aa39cc74286430cea245c27a82d311c61b141c8856d1a3a347c307878509fe27ac7088737022e267c4ae409b842e000441e8819077e28740db809b004e16c42c88151044209741d283e70d261a1c34241bf95c22b9c56e824d144e285c3928d4515c62b9455e8af30b823da455d8ab9017e06fc42f8adf147e24a20dfc289125e271c6a789511106252c7138aeb15c22b9c126872519f2089411182b713a2354c3158d890946356c6b48ae50a8e35fc6ca8631056a3a8c7848af11cf23ccc38e86f30e4606fc1448cf91a160a641128223056e27446a9862b0946356c6b48ae50a8e35fc6ca8631056a24bc4e38d4f114a364414688791c4e38cc31a8869138a18ec6398aeb15c209344a88f0915e2192c3cb858315be32140588813107217fc302850b10c627547398e850c8619d448b84f505a6238c36283911a3a347c3d184ff13d60f5c08b88430e2e287477a86710d5906fe10b8001107a20644808801143a26845708ae7049a20041358a1d15e22b943798aeb036e026c05883bf0f42009c1e885b10b221c0c0df825d074a185c34e828093433bd40db809b01620efc3d08853004e0c5c70885b11c76088429b8683137e3c821c9c00512890a0614083929253076c10b800110032b9c19280b90775167e2cf8ade817f2af405f47c195e6080205fcac315e602fc5728ae704011b060c4818b14ce22b235bc2d313aa1f0447143a987523c5a05fcac3017d17f620782df0bf902fe55e8ae715e602fc2df8ae915d6103c16f85fd15b90e6628586a313ce181211bc20b04120eec2c28a66817f2b84574850f1d4602fc5798ae30a8e2bc46a28e7910223ccc5758add18e60a2401b892f0612271c1ff83fd1a9e08dc2e08af2846f08dc245881314d63214299862f174e1a5211bce6315d22bac2a58e271d463da46c485471c263c245788cf9044a088c4e88d53056e20447998adf190629ac64d8c9911ba1af435b813107ae2aec11b86bf0d822bc44bb8a93132226844008399081624a453642379dea08dc52f8e8c8d2b1a544a54a6d8dd62512535ce1319f2089411182b713a2354c3158d89094618cc7138ae915d6152c31c82851b2a18c443b8e331c92271431d8f6915e62b9c57082930a7e35ec6c8828d0f7627547398e850c8619d448b84f505a6238c362830f0a1618142ff8d5b040111f62418b6b08f90c3e7098ae915d6389c2a5830c817f2b845798ae70e4a29ac5758ae90a1e0824105833f017e0d9421e8312817f08241dd80bf061d29ae5708ae915c62bcc573820104121c9456f8a3f15ba00dc12681b70b860c942528001042d29a6104820b15d20cfc52683bb14cf0b6c1894a6380020efa2e1c1c30135050e0a185c293fb27f456f4a5f855a3a3a52dc1db1a152956179885294a7106c14985fb1a39294611a875e949f2b84287840290e73a6c73689171d0213d4472835688d7) (q (ReplayFast.packedGroup 6 0xa2456e895115e62bc455d8ab9093e11945798ae70401127e100845f15ca1bcc45a817f120623d44858aeb15c62b9c1268adf04022b9437980b1102224842f08325102e1e84392818b0bd21fb44c88221146608dc57f8329093e16ea2fbcaf315ce2b742fb846515be2bac57386868bef2bcc100413b84d6248432e813a8b8f259440283c4893f047c080446595e20e84571445f95ce2a94572820085132af45718af315d22b9c56e828904f22baa144c06b0a8a384c6c48cf9044a088c15b89d1051224bc4e38d550c56128c3198add08be2b7c4098ae118e632141498d51050a3654318887715ce2bcc232820104ca36441468e1b1c6a18d44c089c50c76127c7318e710c7e2b942a38d5b1d463da479987bb13aa39b47438e9b122e13d416988e31d2e199c187850b0c0a35142ff44fd8e0617a224fcae9006e0ff4287830915d511962e08af288bf01ac57883a115e62b9c10043cb95e22a9442d898511690f165d3894a87432b94552865f104a1bcc2f04399939627242f042c395c2117c23281b3836a2c440d942ad925e271a13dce4713a901ae561806a84f316fc2fe4249912a1c2a07bc70901ed027e08e809e824b2b8412681891371027e21889990679027605f8d7a8137295456f4093813a2bf2035c06b157a2bca03ccc85043100f601e807905e1024668e8d1f0c8a07c41e283cb0aa901e616185f480d701ac04f407591c63cac77e85051e260da47938207074101ae570809b00d601d457540779e663da430c8f2b1e2e225477a84ad0d5e2134141407586c2165c165852d0a52103c02a83ad15ce16fc1b0843115ba02f412686ff0412082c340834f146e1b0452a802b1002023c048809300ee09ec03a807904f103de4cc84f280f301e4077406b95ce01ac10040eb9936049464c406b813603ac218836f1dea3514571806b0b2e39e4575852d1a160a242e08ea31b122b9c7998abd1ed212b455d8ab91cc6389c67c822504460adc4e88d530c56128c57285471ab635a46bf8d950c620ad4785892f0532271c6a788a51b220a3443c8e330c6a21a41e389c50e2e39c44ea8e8510c6190c28588eb0c0a1c2c2ff88950836245c68f87530efa3a6a075c249157a2b8c54988491472220c4a88d451b122b942a38d5b00d6026c2cb8ae715c22bac165852d0b82342c56e8289049a287449789c71a9e22946c8828d01d633e44418aeb05120a6457088491472254456e8a1d15ce093463982cb1526165c7998abd01ee320c20c80b107920f4421884ad0dbe26d40388a4710ea03bc15680f9075d03de7b48cf9044a088c15b89d11aa618ac6c484a31ad235fc6ca8631056a21e47138e330c6a21a44e2863b15d63a8c2cb8ae71cf22b8424c85ff0c0a142c43189d51ce63a143218675122e13d41ab88e30d8a10c42568e631cda3a0474b8e8d079a032c3518487072103ae56f841901620f2450d83d1086212b407586df136a0d940388a47115a200443a80ef055a03dc1d743459cda0d0e2568e62867321a44e28aeb1cf20ce43ea89d506860d141cc88628933106c27e8d1e84930924575448799363264518812a867339e42e0871684932ba404d8ae715c209240c4818b1492082a124c24915ce2b7419c43c98596165c09e83678832286a19ccae10b8e2ba2124c09b086106ae44588891181027e573820080d72b9c035820081072ba401b84050a260c22035cae100d6020c56e809f15d5032e421892b1325027e573868681072b7c5758ae700d616fc1b08ae50136127c24c859715c62b842078807075a1bcc412808b0bc22a842f7809d0dfe0824105868113e6032c36083eb013e020c2aa8add049200ac4008073036d01ae57585c115c601ac56f809b093e124424c859715ce2b8420c8a1b174e2af419c8ae90bee127c2cb8adf0832286c248849915ce2b843258add049a0d9c1e48365115a0efc0158551036e121c0d584808bef2b7405885f715ce0934574895115ca1bcc424897702b20f4439287230e3a085c11f88150f42213413587030d3917de075855109e7121c598848081d72b9c56f80b1049a1064294851b0b2e17bc42e89c3079215d410480710a9a03ac07780830056266451b826309e50f262cb8ae7095a2b7c05884190a52146c2f7885d138616042ba88330a9a0f244cc875904c613cc36043678c9625442cb86af123a0d4c5b2885c86732b7409ecae7016200dc4b18a4904110316062882880d72bac04d8ae515ba2b8c51f849f092212645738ae1102214b437988250d5a01ac1b38365115a1a545d38ae115ce093419c895115ca20943798ba7147e285c391871d042e20f440c8901027a274c4c485e113d61d8434b869112950ce62998a2f091a121c2a8406b92a22b944128abd174e28fc2cb8ae70bde16043d0820900d612b419c8ae5104a1a9c4a886f3174e2b841268a3f0e4a285c391871d042e1d04000883d1202129450e813d13a617dc27f87ff0d090ce6299862f0e9228bc310848d0906053419c81d90e821a4c48046ad81362b745748ae115ce1264104820b067e29243608a4d0a1d1a764e985ea8d2b26144de84208d27274c34245c78a1e29a204dcac30135170e32689311065160e2c08579093914de31c83c71ab635a457285471afe3bd47848af11cf2353c4528d970c6221dc7198e49138a39c4742864311d6) (ReplayFast.packedGroup 6 0x2a4c3d08ae1049a02f44248a39129224f449b8947143a156c1c180710e7a0b7c1f783d106d60c021c1cadf0cbe2b8c549884911e61aac48882ff128a15ec2ae813f114d0dae57188250e090d6e027876486af136c17f42f78c4212ea172c64d0cae174a07ecae70272212451c881100ee01ac2e08ae1174e254456e824d15c60d5c0358139174e2b745718ae115ce093451c884912a2287440882e50b8201dc09c8abd174e2b745718ae115ce093451c884912a2287405882090ab6047408d82f70e460d6c07e8aea86b72b9c357828315d6000406283be85ef2b9c104820b15c6093451c884912a22874408899108960bdc1fe83890b121524482855515d50bde4a886af0dbe12ec39e81ef05ee28dc57542e595be16ec32f89650bfa02d433f820b0412156c25d89910e4a207c2fb82830e0a2bac2ee8001067e2154172889886af0f441ad8abd174e2b7451c884912a216c41e8859115c62b84573824d143a2aec55c848b01621a042fb87a10ab6047408d83110c9619341ab8a270e4a1c8c10b85dd047e2154135870503d10d5e39e8a3910222644225897f06ae20bc20083830bda2bac2c4855486af1e84549895110921abc38b830105061e743738137102e0d5c3b2435b95be16ec2fe80b50cfe1e8425d831113221934392881f0bee290c38285dd10aa07a2188cae3152623cc355831086af07342934311922a1922172c945009e15ba09ccac3027104f610c8298827304f456e8ae10b8204e457542659c921a4a09ecaeb15862b9c1b58e131586362467c82250446002c03b852d1a16344c035899b0532168c6aa862b05222ba42a5813d15be320c63984991aa235ac29e846b10ee18dc57182a515ba2b9c55e8f691d46151479985c115c2151c7138e331c9218ec100820b041235146ad8265067e17fc49189a91c3614541878a351cde1a54743863f1d360b9448b864709ea0d5c19188e306223a5c1fe835a86d72b94100435b9cc6199a09ecac300ee2ba45708add15ce082c09e431f9c66392431d863d0fa90b967b48e6f1d0e3a6c48b84f506ae238c74b86671cc60d6c1dd42df806e0fc407340fd818a1b4207dcae7017a0fc412680370e4a08fc10480fb01fa0b9444c836b07d504e657380bd15d20fc416f8311063e0c8c1f5864702711f567178693146a3a1443947d195c635142a389d68f8f38443a047bb86a603d41d9455b81de03a433880710ab51e5e02787608f0b010c030474d9d0e3a6a0f8cd1d03e2347a3a0c51504f6389c307409f822e046c08c809e8e2f25444c985d196fe1742384ca451a391be645683248da30d6c16c81d48d8b34744f58d1e87132b741fe882f01ce0e242f746c18dae16b22dfc36b058d0a9603b806b0b7e2b741528ae70b7e0802152cae315d22b8457383a115be082c09e415f95da0ff415240138026003c0af40bb81760bcc4ac46b7802e0eea356c87f01fe2402354caed12b6257234ec0d301c61aa2308c011001e226a15ac6110569128e25182b48c6718443194291894618ca103c207052118ee4e2863a8d2b27147394693938a39c2134c26913a1088e11189d08c63365c31845a39a52271a2d0c5a115e22a9c2d18ae489b31364572416782ce2bb22f2c7bd0bc91a463a68af28d0f247c41045c38b862bb2065c0cb15d900c60188ae08d030804573467d81a62132302c011117917f64638a3e87e716cc1f945f78f2a1b42013c0af004d05564c68af0828f051c0aa425f8476097a2e5c6c510d911f6210847c8b7f2af457940c58316031223ec1d9118211f43ca814d12d1119621084648727326c64c8393025516964ef8f2085730ae414a42b79c7638f407982b71e5501de56180768a17223c28544fd8fa23c7a146cd7b0c05027604e898283af1694146407780ee075c573820083af2af4579407780d62b9403b87f115c5054e56f80b50b7501de578806b15c22b9c56e824d09fa01dc0c1848b15be054c572865f154a19fc05a867d0842207c23286f10f4214e20a9c4fd00d62b8456e807709162b7c57385bb0b7e02f43ab81d702a62baa2ddc95112ca0f122ccc5af174a166227ecae915c22b9c03b8183038e2b741268037036d127e57387250347085c192865d1241048e0d1812288cb221c12981d888bf15b471d8e3d01e60ade45b83e68513106c29f413b8bfe1a8c20d413986d60efa04bcae7040101de55e806b15c217dc57982891b122b9c578806b19f2089411189d1056e2b844088ea312a22b7412684650896261c4c280770b822bca03bcae31a8a354c31584a30b8e2b7c64288130162080422f821915ca356c49786f30a8e35a44e3879f1a9e365445286311b220ad4146887915762ae4509822b0bfe18142858e1d130238d44e286350c7601dc5138ab915762bc457286f3120e24ec2f0889d102e10843d0809709b613f203bc3c502760c94222807701162bac20c86c10652202203bcaf3041201ac57284450f422bc43798ae30896220c4a88ae10bc217a410987ed102e1fac57586c102722bc45798ae30c9602b41048ae103160b6c56f80b112ee3bd4225888312a23c24035854508321b043d285171c4e218c19f832912a6275470888091ce6183c1d5863f0ada0e142f788eb1cde160432a8e870b963a6c47a891700ed04e619f842102721be43ef822088cb2b84573881100d6))) (q (q (ReplayFast.packedGroup 6 0x1541db8e3b012228d420d86750292245c30788950ada08e42e5855682a701cc4628af2825f2324462812e826b1ce4141412f93e6082c104833e81ef085c785897d0842215c23e40ab9a9e2292039c073005201da03ac2ff0f02149a039c0f700e62b0c573820b15ba02f4570824d00ea0fcc21885c115d602ac57385c10aa2054c57540ab8a5204d437f84f3077622b4055802b0aa60f7c09780e882a71bfc055413585da16fa07bcae503ae1fc45714075812a259a039c073005201da039cadd158601cc2e080f680e705fc0eb8cf9044a342c68987871e66266c55e829915e6168c03a80730f4103de5608af280e72b842878e111b122b946ad8cf9044a088c6aa8d690f3e11ac43b800b0c560a447138e330c6a2bac5738ae902a614342838ef51d461514039818b0312068468e841b1306248c43481490c7603ec30786950c7e23ac07b8ae70a522bcc2188f691dea0c5c19383291c7615b47378e8706563a6c2b88917112a1c2c3648233030a2b7a07bcaf308620b6c4f940739b122b946ad8cf9044a088c6aa8d690f3e11ac43b800b0c560a447138e330c6a2bac2948ae702a62bcc2188ef515c209347518545047e09ac5718d451a9e22944918e1b10d238bc31d807315ce093411f826b0a522bcc2188f691dea0c5c19383291c7628d434a863f11d603dc7b48ef501160d8c3858895122e3a6c7428e87042a0d1207bc0f70d921c2c44a891704563a6a07bc43115ce2b7c0858759023a03da039c1f110a600ac3238adf036e013c191865f0b762e140398e3b0ade03dc51a81350d2a19c431f8e6311d60db2115ce871cda165c1a141f195ce0efc10482db0c0905fe04a896682ef173c0bf817703d1075e035802900d6147c57541499ab61f4457240e3845617fa04fc6530749020e2c0830080eb33e41128d0b1a26356c57280950f0e01dc1b7843100d615147998ef50b82088c0058ae115c635142a38d530c5a35a46bf81d71d46266c14c85a31a9e229431882b515d614a428d809f15d2384c04180370a9621dc71383090c6e38cc1fe83f91c92398c07b863b0d2607c431f841b11d617fc3018e1b1c5e28d47368e871d36245c44a865b1586362415289a91e160c3c78b866700e9027e3c3807715c2025421885c11586027c2bc847f0292038c573837106ea211416b40e3957a123a04fc78700d6075c5618ae702a62b94570809500ee2b8c2a38d5b19f208941118d451aa635a46bf8d0b1a26266c14c85a31a9e22943188d89124621e44a88aeb001618b415a8ea30a8a3ccc77a85c11cc6113c7138e330c6a21a41e386930c7e23ac1b685610a3614a404f8ef50a8a398c7138e330c6a0f1c43486930c7e23ac573824d1b122b942188ae30a8e35146ad8f6908ca3bd42a28e271c6618d41e388690d2618fc4758d8915ca151c6ad84310f46038c20d826b104a17fc1ea89a911c2154470e84f309220b42232c32b1cda03ec4d485ff0836347468f875303ea0c042c08b7f067a07ec370432b9dea3a1c74d8917112a0caa227ce630f0e01ac0eb8ac315ce2b94570809500ee2b8c2a38d5b19f208941118d451aa635a46bf8d0b1a26266c14c85a31a9e22943188d89124621e4575800b0c5a0ad475185451e663bd42e084990b8202543c3807708622b84571844f1cc601ac0eb8ac315ce054c57285471ab633e411282231a8a354c6b48d7f1a16344c4cd82990b46353c45286311b12248c43c824d12a22bac28d8529001618b415a8ea30a8a3ccc77a832706520c5c7138e3b1c6618e472483c70d2618fc475836d013e0f3c55e8464893318147138e330c6a21a41e386930c7e23ac1b68853077511967318ae71ed2038c180870481c7362457285471ab615143d1841b0bfe26a407d8e6d1d0e3a6c48b88950e161d2455286f30e461c7424f80e308c90db67518ae50a8e356c2a28adf19062af41d08f6918e61c2c24c88950bfe245c4d48e9b01f639b474341538162054a195c4310ac214f20ebcac315c202543c380770b822bac0eb8ae70dfd075e05584310b7e2b9c05e824d06da0f7c45681d70aa200ac01f8057067902ae21885bf0a3614a457380bd15c20fcc10583bb115a191c2a9832b01ee02ac49f455395ce02f4570824d047e075c039878c8a7b15447b484f309221c2a088c07f022101d674b807489b725cc34144c18196170c0f4444f8b022a1424743f1827e16ba0ebcae70775033e067842c817f180c05f81d687c31dfc0d3840a819b3a5c06640b3816623c21eec8791c650e2674c80cc837f06fc4b642df95ca1b9c3f482de8707113c304436b922a1bda1abcb83074905ae0b58163074a1e82188c6f30e8e1d9c09c81e881f7389c5758e1d0e8238bc708854b146902563c380fa8127025404942878de605fa103c207050d0be637485da81f72b0c07d42df874a2e0c37141cd914a248a0b4cc9b128a326209cc7770ef22bfa07ec04f098103ee07d8ae515ce080207dc13900d6204403b85c101fa2b7416f8ae115ce2b8c24585f71526082c3d0824d017a212451c8949127a24dc4a38ab9157628742ad81691472212450e8ae3113a2a4c573824d017a181c07d873d132223cc3558357097505a62d883110e7a0fbc1f083dd0aa605a4487891303fa1c1437382f904d6205c4a1832515fe0d5439281cd06b50b7e56f8ae715c6) (ReplayFast.packedGroup 6 0x79a153c1e7054e0cf2145ce9911c5057e0f0815e82232b7c08b811080cb019414543878a4e26aa19ccae910922ba451c8386863f100419c40ed95c213ec076429d853a1132110c31f11520882226c33f06250fde22684ea81cb2b7403783f70252039223ecadd07fa015a232ca5d1321117e57384a504160eca227cae7049a122220dc795140501260c98048882f353c4388d6b0f3d0ece573824d0df1063e00f801900fe0c841d9405b831e016a208c1d9100a1ae2125cadd049619c20dac48d148206d202ac2cb00a902764cd86271a260c2c6a88503013a2b8a121cae10e1a090a1f7c3ef0165100e78489c11e1502fe2a080be87eb2b7c08b85e687d7357428543df8b4a3c7a0d9c1b315c10f2656f8c85102622421c0c8af118a165c2f6437d95da231c357437587ea2b721b8cabd15e50db6322856915c10d7e045869b02110d16190838e86872b8419081e1113d0ce628687c2865714044284327910e19f40ec43238e5a1cac2c8431f8e6e22ac11040f395d2292c07942c189520b042a1431785e2022c1ea430992e211fa057c0af0b5506161af818485db0f1c31e426184c21c02169c41105a306841f042b791722a2448989b4854b1dc42d3417395c61b4c2ce81730be50a0e45c836a84eb0c0417f85d0846f118c2a142318e862ba2115c4cd0409019e578859700cd087656f804d04ea04d210ac21d03b1076e2c98afc838f2bc42cb883683432ba45d488c7022610ac25341538b26105a009caf10b2e004a0a4caf102b612dc37a413595be10642cf40d1881e0faa048cd7b0c6101de2ec8b91070101ce3528ae4805320445618073005214b457540298342170456e8029117239e44628f69042a3ccc6c48ae100e61ec467c81a1133614441858ae51ab608941118d551ad21e7c2358ae31a8a353c452892310f2002c31582b515e204d45738183049a217c6418aeb1c4e2c6c0a98e3301222ba4708863510d23a8c2998e1b0c763bd403b814903b6071c3ab81b701a231cc64c829283e3006c0f8421580e6149457541f5922e0ac20f8c019003a1eb20ebce490c75068657988c5005105fe4d4854715c501de7848af10e82183c34a8e850c8619d4475891705a622544718f170b96198c2b682b70c3100a6014807682ef2b8c3008547135104d609a88c71186085a048cae70dfe02420a9cb1b15c22b9c092820b067e024209ac13500e601dc2968aea826b01cc2928aea80e701cc3d040f39232164203cc079053101ce56180728123191c11b407382a617045728073104a054c56f80f315d62b9c57080c5034101ce572809115e2299409a834d009e05dc03988c701e6054c5738ae115d605fc573815301e62bac57080c5034105fe56f8621084205fc4c8814d091a075c0c582e3080608c435a41a1841206820ebc11303f20686105833f046d05de5738ae515c20684135882515be05dc56e41a195c22b9c0398153119204d40488af114ca2b941a6804f09be138c56e864715d613ac1df417f918e044c2108a0281e7054c2e080f281fb2b9457886f30e8e03ee29c80fd0bd503ce03989411d4604d40488af114ca05fc57485331dea01cc45c815314f23da47998aeb1c2236245728ae30a8e356c67c8225044635146a98d691afe11ac43b800b0c5a0a446858d1315c203cc4128c8504320a642d18d4f114a248c70d89811c6a18d431d80fa81e73a8c0bf807315d638446c48d5b19f20894111800b15ca2b8c2a3862d052235146a98153026a2b9c0488af114ca1bcc6858d1315c21d1c3b380f313360a62079caf114ca2ba42998ef5117229e47b48f331c222b9457185471ab635a46bf846b10ee351446486f31e12168c6a788a51246386c4c08e350c6a18ec0d0818b1c4e38bc19c83e707ae03cc3f585370bd6398c2d08691041506867088ae515c6151c6ad8d691afe11ac43b8d451a9e22944918e1b130238d431a863b15e2299457485331dea22e453c8f691e661bcc7848e271c5e0ce478f83e707ae03cc0fa87eb0c9a14dc2f58e630b42235425684530bc90616176831281f7384470d8e7915ca2b8c2a38d4515d23c245788d5b1c4e38bc19c8f1f1e4227ec4fc84d709aa1f34351863d083623ac0a4860f01f61a547428675122e0b4c471845f0b9505fe5758b5d15c22b9c0c6807302a6232409a809115e2299457284df15ba13ac126880104d60d340278647077505de05887da82a701cc4628af2826b01cc391871d022504be573820a81fb05840bb40919586024207bc5df03f625b2048c7a115ca02445748ae10a5e054c0398aeb15ba22e457388c3118e085c1e48adf01ee04bc218409195c201cc0a9809115ba14bc5728aeb15ce22e446188c70792085c56f80f7086204ba07bc1ef05c6191c07e81128123054c2e080731282362467c82251a16344c4cd82990b462b946ad82231aaa35a43cf846b1c2221dc0a9800b0c560ad40398ae11d46389c7198635110610c4575851f1e66389c7198b551172165c4628f691cf2231c4618e1111923624573852f1ab62b942f78ae31a8a151c6a788a51246386c4348e2f0c76024446288c90bde160446388c3042e3ccc7b488b91cf2254429983d1026a0c4c1938317076e38ec1be8e63063e3a3c24a88cf0d55024677a836f095a15d419c8e6301ee1a4c0f78e85046e190c193831711d6)) (q (ReplayFast.packedGroup 6 0x162c2b985ee8d27045c6a384168c0b386c3024559944a284c2ac4635809e18d2189c43706250ebe1d78b63076916ae2c08a93150616aa2fcc7050af5090e570880b04850676105819c85d7387428a40a785d6066c05344df8bf2137a115cae701621e220f5c1eb045501562cb80548d1f25b4574854b15d5177e2ef8aea8d13192430c467f890a14c467c4677827a279a311cd0b0c45198e31086499c4e38ba288c01103a90a3614687b4885710ac3e481d880832b7c08c8040890b144418585a312ae0a62153c485054d180e6a28ae31266180c2a38d5d13cd19160f4868f141d190e1858865043118ee4f388650b7d18de525874a8c6b01343af40f381e62ba21b3c59705960d9a03ac913027201d22b2c5650f9d18c614c89e6848f01341234309909225442d84081934e0c2404046279aca024210cc2190616168c4ab813c8c4715f468985a30a6233e409e45138c52144a2ccc53f0bca18ac08b8598842315f410846219c961a4a30dce4b0d291866725863a8c1f392434a45d790f2175a304c8791c69181e43b85d68c0b21dc71a46039afa248a300cd691b0109a61348d528bff09a46aa400b84d2002a111c2231aa517961118d548a7f088c0054293852614fa2dfc2930bfd166e1498d508a23266c28845779336189a10cc2190a2102860508af08abb292c2f24521934a15da285c50b15e10a7600a829c86270b842ae40a7885e1482051c0a3014d02fe19f83128093012405f44bd897a2bc2213c20115cd0a7e16e829e85f30be4578401185c6004207fc59b084d027607f809c87f7195c2df424f87f6093a128c88104a1176609085d88a072b7c64288130a05179636c868f10922a4c4d8433d90fe232c19e45af844a1742289c62b0a2515062f28d890a823554251846b1a8a105a2ccc46b0945144e28984a28afb0864313411795ca356c2a385ae81e3045c03780f087d72b0c1f545418016355431543eb9336189c111800b1b120a443158d451aa50d461a8857c803b0084011801d0b422a94160417f8a8205fa124cef50c7e23ac393824882ff05fc1f543bd8b322ba2154caed077a0aa22fcc6670c450d165768353068912f62cb84bc8beb0eec57944df9cca2bb433384de8b7f19343f589150ba50a562df8ae4846f08dc14a44c395c61934261441d883a2bc220fc8af10f62bca13dc27b1c4e183a004c41f0a5200222f3c41908c11796111899b0c4d178e17081970ab9071e0b286f31236071a221caf1088620da2eec5c5040d176609987fc8b6b3a344938e8e89a3389c57585d70c72134443b41158232010c08a407b877a01ec0358aec8aef0ed42fa808b0b4214e2298cd0b0ad21742289c41708d505d655e8af282df05d40b78764882310442ff41538a62054a127c24f0b6a144c2bb45d78c6a389c71942ad93360ab456180aa88d31964210446183aa0b6c449429993360a620d9c46108d206ca2d5c5ab15d9101e08b807f02290d661ac8406812b044c04a40ab95ce362405589228ba3344c185440b95da03d41c740e795da102c4aa80e683ef07dc3ba8ae08b9b2bb445c840a8b972bc42eb8baf0bb5004e578852d002513e65798597086212b2244c2e109f1034e0698adf104a1a1c4b284888b7f209432f85e08b5f35a46bf45ab95e6165c1a985ee8b4f27fc5028afe8b4b1b9c4b5459f95e60d4c416459d95e225dc52e85ce8b1301bc16a457d858a1a222bdc1e90e06195c3f244f989f2213a290c4f90a4115b657483fd006e19da2aec4f90a4a13ba2abc1dd036d0ae614d82b880c70a6c031428795da15e42fc41b1850e2bc20afc15f036108a64d482278452089a2a9caf10a3e110429a43138b0a075416d829f853e0c4a0b0c5eb02c214e229ec3a50f4114de0f487cf028a1d92079c60b01e5089e2a3889715ca000c11381e685fb187c3b882fc8a5f2b844db852e85f327ec17c42ff92a2171a172c70305fe0b940f442538c9a174a128c98504a502a6135826d0e91004605c802d0021029e05480a70aaa054a03bc07715e102ae1008ae31a8a02aa107c251041d14be57087110f9e1e9a11fc26b103a08fa213cae50b42165c21385e08a4f253c39b436395ca0d8c32b8aa50de61e743a381e90d1e21644f0450b95ca2a9407e44eb95e60eea020c0410201039e2e6807101cd139e52e856689c7238c26fc3e31d2d122632f87f281af1c4422640d581aa035c1c643ef86b20fba0edc58b03b51196570814b03ba06ca208c99b08c90a4e30d829315c100be570802f00d105a60968127102605a456f426984d23474111822519f233dc5a08d1e84bb2b7401c825c870f0e1c57642d185a22bb213ac42b082102fe05f8ae281bb09d4576409d81ba1222024c87d01390046008804882e705cc57044239526108a174c437089610c4174808c867b25e419e44cd8f262212007c00f0d6d094e45d8252894f26d4576431f8bc62b9212bc257063d0d5e57283570bd50fde1b283f686bf09ac1af42b7856e2bb2179c2f30e41127e06986ac8933007400c836c803f008c00f836c84933bd412443378e2e2bb2012c337004a0cb20d6c1ad15c112462d084e688cb27c4232433595d60cd458d8336891f199414544898dca1b2a02cc57d023e1ac2022c059008a0e52232cd0b15c233dc2b48a20889b25dc232433d907e1d42160caf10582) (ReplayFast.packedGroup 6 0x122c570800f01662bac10e8ae5060e2b9c0588ae912a2220c136803d064a09643d0840d00822ba452086d9152625dc1e884c30c89010677a8e111b12321467b82191a8a353c0e68e1b0a8e356c40988d718e616fc4d487c70afa179408b846b0c1214540258ea30b32181c3448407008213f455e811f009a3ccc0b88f330a8e321456f88130b7e26a4574888312a2384455e854511720fec070863f037e3bd44758e27061a39bc11c874d1e12245c05d41719cf21be433a891709ea0da43098511040e12242828f2b135a3c24296843109520b2c2cb84f9095e398c0ad8e6d13da257a01ecac31b1232142be8adf091633dc10c8aeb043a16642f2811708d60c1c708860715ce02c41368d451a9e073470d86090d1204340a9840700822b84059800f15d213f4441895115ca2af412380850116235c08d811f083201340cb819503263ccc2c282db00020b1455c8abb13860fd477a803d15d62b0c5738adf016209b4123808503260b14086819505b6122c57080b3001e0c1c574858502a6220c4a8821d157a235c08d8419039e01341d588b9095a17b43d0858113320a7428e8301065e19a437d403d9cf21be401e82c50eb624fc28e832c807b3a8c4758e2702e21064026852d0952165c257832f02b600f20b8cf090caa178c2888e3b1c7a11cc00d864f037e081c11088b10c9a17c4244825315fe141440687a11e5605c44d688df122e398c31085630e690fd65748a9312ee03cc1e8894d0db50dae2bc8396860f2b0c5738aeb00222b7c058826d048e021405f810d95ce0822070cae9152625dc42483d106d6157205dcf3315be26b43308511040e12242828f2b1e3e3c8426a84d705e20402059caeb15862b7c573826d016201041fa404b84122b7c026826d0162105405d83070096043407080b28bdf236412945e387ba386c37c8e2f11d628d432a86750bc510b678489ac881b1fa430e439b8bde119c21941cf95be02c4206811d0219036e7958f2709ee19042ee400f957a2b0c56f848b15da0d4c2bc8ae704da02c457081cf064a2bac02688d7048e1fe406d80df01c2021400782ab054222641bc8ae9111a0e7417484ac839f2bb41a98ae715be09b40588579032a0eec00a82a10d220e3c0e7839a8563245c47282b10752195431543699dea0da2153c50f054d0fd6578852d15be1b7c20c83f509510e360088aed05ae0e321a4c34908590eae56f84190756282232dc8650ba118a628886288423086443282108c83146424443699dfa0da2316c63d0e6a23ac365462b8a223cac314c629040d178e28889170bc6081a314c5050911178e38a848886d33bd42f187cb0a0a122410383690c4f1984309836f1e11189677e85e2859b3a5c16645a39a26168a30ac66b1e51184e44a865a8bc7225478c45b79d0e3a722cdce850c8116567428e9c8a7f14fc316400b801618b22bfc6290c5915ce005862a8a233da430944f79ed21892244cf690c290d4619f835086170c2c5744075921e01d21acc35915e5027e04f8ae481a70d4c2b940c38d622bca056c0ad0186034a052c42f0911028e05280a2841f16dc10741eb8a0e07aa149c40105250046006801089bb1ad45754401890a166a185ca4109b909267b48ae50a8e356c29f862d0bca045c3198639078e09241328995080235146a7414995e214b40a4429d95ca2a9414e421184220c2a26fc3c70c7d0c56287831482e71654363817303d1066e03c89e6815f01340cd82f5015d10065728d5b0a8e189a11ccef51ed22bcc7378e871d36245c44a82391dfa238c26f859f1cc50d461a88510841f13dc2bf8401041d12061578480880f10640268406834323440d0425591062ba42f18aea83bf2b840ef8255036d0e0e157838287cb2bcc1a983e4848f091c56f470b802202fa33ace790ce9116623884590bd91c06239801b0d1e06fc342837b0782168441546758cea192474246f99cf2190431e8e8507c6398c33141b194ba06c2324c6490c351b9625f85b50dc91bde41d86f68b672bcc2d985750d611bde0ed87ba8473170411c46d18036008436846e582721df21a1cae1030609341a146df95e210c429a45d980520abc50e415f95da2b8401b815e804735cc2ec8d708043008c01085de88e7041c090868e803704b4099868e8033006400d85de87e32bb41a9857908e613dc1f2859308150c261848ae8828b05141f845159c221f1c28a861a853b0a741af82128db71f142ae434395da0d4c1fe80370a1e0e540f883428da3121c2df43b186a60c841d8409f8fd6027a365c9171ed21c4a364c01f072515b6574803707fa0aac2b68b570fdd00ee09b803a8d73194c29e467795c233dc3c586768857044c21541b5836a287235bc27b1cd9190e6898642853b2b9455286c281830d4c00b843d0539012e56f84150eb603040254109946a186a025c04b021105260a482c0871b1444036caed07fa01b41c646b587ba1882331ce1b0cc50a264fb82888d4332143508c828d63165c21885ec8cc71824331428d93ce0a32357cd4513cd0e6e1cd839d02111ab67b48af10492167c73186628d5710fc36d46a595e6165c22085ec872b2bb4155857907290e3657682ab0af20e3234dc20b041215aa224caf10b2e11242a1462184ca219c31046958c1a200a2c5c8b906010c561558314886b2bc421884348ae7))))) (q (q (q (ReplayFast.packedGroup 6 0x14401e80d480a32af45618ae715da034c7328d89030e00f467c8ae10916320c10c85e5049a109c08b846b0b320ab42eb83c707c6082c575820906a23844331863f1c3604347518051001e1e845728183103e1a9c227826f0dba03647848353009a095c02b8f3311ce389c0a1ce2f146a39b43a6812b0561035605c8aed06a62b84126818303e215e41dd82a101aa155c1a2412b9d020e8473c40d995da2b0c5738abd09f1035e0ad84b7095d02760f881b30689024e578859715c209340c181f1041212a439d84a480a32af45618ae715da2bc427c404195da0d4c570824d0306093c0af83050a12102a01ecac315ce0804561805115ce2bac02081970b7a10dc189825515d229044a8803d000220f42c8803901260eea01ecac315d60104007803d00a22b9457385bd032e0c4c57485fd0e1e23f2049c0b905ea2422020c5c100810186098806080832bac5728051007a003c5618ae70412029c0208093013a0004252409d95d225445208ae704161e8457284470bfa247c04980011186261441e849f1032064c2c88703013a2ba44a88ae50d4e207c12c85f3064626444e789cd099102760f486eb081a09643978683139a2642020cae912a2290422385fd123e1bbc020409395d22544520820b0f422b9422385fd123e09cc47e827503de148c0c083bb0b0a0abc3818185012607a4375815312ea234446987bc81272b9432986a70f8a1a342f740859476035a028cac315ce2bac028843f087a0e34574888305d101465618ae704022af42e0805080b72b9434785870e0101465618aed15ce2b94575803d001e12b4104820b014e2ba402d8051017210ec049405180a23bd45618ae715da0824575820b1cca061c6a28223022e356c57285470a7e362423582b5014e384430383c7001e00f42568ae900b6220c52085930af2034c1a9809d15da2b0c57380a715d22904104820b021a3a8c70883530af216843d0859f1e120f8c732803d001e065c0cc818303263ccc4c88cf705420e3c1cf83c11cf218f447580850caa144410384890a0a3cac4d689170e6a198c24280aa813b1b74049856b041e10ec278890903b6102c07a88230072102415783790b1a03641a4409391062094046870f08d203fa02bc05715d90216790897b1366132202dca5d0079015e265897b10461eca028cac315da2b9c57580a715d2220c104820b007a25dc02880b908762974046405195862b9c57580a715d200f44bb88830412082c0288a5d0079014602886dd011a15ac29284ef09e20fc2028c19700b500f655e8ac315ce08046a281870446045c57285471ab615fc6c4846b056a00f457580a71c22181c5a38ae911062bc429686df096210c42cb822f0596163c033805706de3bd478581710b3e398c1e3809d0286389c4ca805106ca28a45138f33010a38445748ae704022b943d08259049a103418580f704ca024a042c1d3100101465618ae704022b94578803d086205c45a385970bda16040c38aeb014e389c165852d0b1e1b7c258800f15d2220c04e81431d46167c73185fd097210d4033812b00ae28a45138f33010a08ac0288c83016a037c73c85a51c222ba457880f7098e0924639821081bf22e42dd40858f42080457287c51cc62ba44a88e11168e096412680850eaa0c2c67b88b901be03dc2428e790491050e573820b04122d1c2cb80bd06c2103c3ad86dd0a5624fa04ecaf10862165c0e5822e81272b9c1008ae50f420964126840d19ee125404e40879172037202bc711157a003c02b8ac315ce080457285fd15d61e8457884310b2e08bc0b2833b123e029c5748209168e167c0e580870b0215443e2814300a21294000870f03b1021e5788ac315ce2d1c2cf800f00ae080457285fd15d61e842188597045e059419d891f014e2ba452089510a5a1b7c25c820901860e0416d81ef03b220f419b88250b4a027c0d340518aea2bc429686df096210c4165858f0b2e08bc57386dd064a09bc0e8826108120cbc1a380870126052402883b882872ba44a88a4104b209343aa830b05a5029e10582090e15027631f8ae7168e3a8c47586550a22081c24485051e5626b448b874d1cda28d471784850156386a02bcabd028500f63888af1086200f45788aeb0a5a14d425c403d957a06545498ac315ce0804572800f0bfa1b641048af10b2e00f422584bb03de0b6c2fa82c9073500f63d08ae704022b943e28a3b041608245a38af10b2e18dc4d88ae9086a211c4208173007a12dc23384b10966030c1b282db094a064c40081ef005a076404e81e90006079c02b83f9080a098201ecaf108622d1c3d085970e760eec0f780a703b2264401e85a882e709641268172832b2af45768ac315ce2d1c578859e830f08942be8cf70916320a0b8caed15e22b0c5738b470b3d054e34b869f0749051e32d848482872bc45618ae715da2d1c2cf410d8eb60d3a070cf330a09037e7478495119e2282020c447123e09cc02040bb9e561462059cae5016a201440f86f10bc102be383871f028a051c0a1408595d22b84520874504b21d540f483e1061620f4139404d8ad6061a025c9af146a1b444d44041900a085201ec165102212aa007c5c115862b7c5758ae701622af41368247010a235c08d81cf02a6043401e832501be003c292856b086e13bc05787d305b6270a007cac315be) (q (ReplayFast.packedGroup 6 0x7162c089a30901070e1c88aea836716e40d941878b7a061a0e0c63b082106ee2818adf190a204c20040d381a62bca0dac0c50a1e1aac0ea41b384e2028a0d8c2ab0af2143c35580c505ad061e2208186835b0d9c06280be833311dc23380290891065e1b380c51491065616a8314808b011418a41938ede1dcc2b2418f813e02cc0f4418785c20caa0c1cae51ab6151c4f240c9882a03241af407f86a624940c7807f076a08ec39f41738ad6057a0b8c6e50a76205c3b3415f89f610bc428405d85ea01742b5415b9cf20f8c39a40f584d6098c07a852080bb017422141538002085a0a6c04706bd03f65788a5d01f905260d88af082872b9432b87eb063d04ee3768768825727a421141298cce138a086c3e30e9903961e9879081b307ac0f340d782ae0ef206ace81003226ea01ac3410069033e572882515e21bcc1ae861f01f502ce3c187fe814f09ac31a409d842e25ba025cd0b009500d601a8314812712543728244807b1ebc01e405b804204ea02bc021009b006c09d404b95c233dc2b48630807b0f341b640398dd20a5a009c36f11d1003e2bb867e801b003455e8af2801b2b0c01e8ae1001e2b9c21f843d094a113c0e2800c8023114c22a838a801b2b0c573803d15c2003c21e8183049a004400683be80232b840db802b0b09003e2e08ac315ce109c5728039001e004c4418ae90bfa247c57581f900220b6c14f83be8027004c5748ac315ce2bac0534013957a2b0c01e8ae115ce0934009818306ca20041df802b038a06da009caeb158636240c3803d19f22b842458c8304322b9c12684270b32179408b846b013a38443038ae50a8e356c01c8183001e07c46a28d4f039a386c3048689016602f405c80b71d46254405a80df1cf21be400985791cc601347998e271c5e015c77a854911d617d4162804b0cea39b448b8e8106d223943d7856313da13f423984650bc611bc784802901ad012e67c8c730095015e5708849147211e42388056809b2b9c570804d0411004e5618ae7007a00e4575809d1c223624570824d084e33e42458c83043235146a781cd1c36061c2f2811708d618242cc86070d1202cc00780bd016a037c73c801315ca3a8c05b80b91386060c0f885471ab617b406187a104120eec2d085931e1201347998e271c5e016c7088ac31b1200f45708ae7049a109c67c848b190608646a781cd1c3638bc0c385e5022e11ac2cc86070c121a2400780bd007202d406f86f912a23a8c0c181f115ca212451c83d105460c2450e8563036e077c0f181dd03ca283407b8a350c1e050c731825705420784411834b12720e5c20480ce80b73bd40498e2f0c4219247318a351312016a049c0d51d1a3a3c3d7893109fa024a06ac0c31e121cd4316891709fa0f9c4d688dd08e6035451a8e811cde0c344d48c730b7d024e0df85e2802702f44a88ea3016e2b841268af10026024c2cb80c3009a1ebc06c8f330d5902ce5618d89030e00f467c8ae10916320c10c8ae7049a109c2cc85e5022e11ac04e8e110c0e35146a781cd1c36182434489c315d62b9401c8183001e1b74227881f04de1e84104820b12a20134799815b0d4e389c71781711d4602cc2ba85790a92239c73180d9146a09947368ef5025616dc48b80e5158600f457589c300722b84573818312a205c47518d89049a109c67c848b190608646a28d4f039a061c2f2811708d602747088e1b0c12113c13786dd016615d447385791cc609947138e2f146a39b4007815b025616dc48b854901b23bd40a482090416013479985990c0e1a240f882cb06de035c4f6863f11ca23ac0a940e59e12057a059cac3007a2bac4e1803915c22b9c0c1895102e23a8c71387a1001e09342138ae5103e113c0ad86a70412082c0268f3304de1b746c4818719f2122c64182190b32179408b846b013a38443038d451a9e073470d86090d1217b406185a11e121b0c0598ac31b1200f45708ae7049a109c67c848b190608646a781cd030e179408b846b1c22386c30487a1001e1a9c361868f1c4e38bc51a860f0072254413785990c0e1a240c181f11526212451c83d1054625dc3228309143a158c34281b7029a1284116863f000a070433c81ad04ee143437f893901ca3a8c731814281671a3c77a82191a9e073470d86091c5e28d430780c31e1205cc0618f09049a095c08680b30bc6132c4bd83e9104604a433741739cc639b409585b7122e057a0b8cae715c2113c13781830dba093437f82f3081e24fc1df81e3030a0b140db82af066a19a44c5415f935a03543d7854512f6178a059cae5117216ec128865f0165056e57885970596030c117843303760b0a0a9c5791cc62b0c6c4803d15c22b9c126842719f2122c64182191a9e073470d8039001e050c1b48f090b2e03620a4cae1049a060c014822d03860abc23a81b481b32b844248459147211e402b40d58c7e23944758efd0cc23c4c7968628813b2bac5618ae7014d014609280be807300e45618ae7007a2ba41a140419e6618aa01cc5c100a22b0c5738039017202dc2c24039958600f45708ae7049a2bac02881830dba113c137820b0a9e0104576835315c2095c01c8585081600ac22b845b035901462e0805080af28740d6403983e22bb41a98ae10a3a141c0f18465013a06dc1438345040a00e41ff82af0cd20ef2028cac315ce) (ReplayFast.packedGroup 6 0x2ea094cf0915d6033c7318d891d4604a43d042159cf200345728ae10de604145758d8915d2011c731820f042a3c241b780bb0f4108565708aeb008e398c0068ae50de604146c48ea302521e82108cae5154a2b8410783130a5d07e657581fd09ce094c2748adf009e02c420c83cf02220cc2067c43909d502ee7518e1115ca151c6ad8d0b19ee089457085690ba2351437e89330bca1a4c235866315d2042c24a8735122e002c148860703c623ac3098e270f6a2bac02589a904523a0447286250422177424480bb1e4e07e41678665019e0c32107c00d0eba139c129817d92e608fa094cae9021612547138aeb15c22b940678e11001a342c57285471ab6002c1488cf7044a2b842b485d10bca1a4c23586071cf2351437e89330cc6078c4758735122e26b431387b515d226ec74088e50f5208642ee8489042a3c9c30a8f1f1e420b3c4fc86650a5e0c34183817d1909033e34787a5151a1f12023c4f915e610dc572800d041e0f94069843909d6168410180b905ea033c278804682171a545704105902e0dda07fc4b90b4a131a07ecd5b0095011e2c98adf0832011c2a683cf0216022c07f404d957a01345798200809b2bac5768abd055203f4708804d15be3214195804d15be3214082812886573bd47518ac31b1200346858ae50a8e356c0058291043a188c349846b0c0e399473c8aed07c60bb44758abd15e62b144098d450156198c0ad8917030623947408273135231cc20842a989f22bc214fc18b0af20ba40d281a908fe0a841dd4129849a02c45768abd15e615e400684f906a600ec0c583bb002a0a84348839f071d00ee57283cb154a1bcc52e8ac5047e1e8437185390e3603ec2bd890b0cba284c2ea85cb007623ba082ce1101fa2b0c6c4800d1a162b942a38d5b00160a4410e86230d2611ac3038813157a2b147328aed062224cc3318cf7027a2b842b48ae50a8e356c77a8e111d460f8c26f8d4511d6279c4d48273021a245c0c1812918e609f2026cae5001a03f452e8aed157a2bcc2bc8ac31b122b147328e1115d23a8c1d0882506a60aa41918ae119f204140c58725069a389c0268af306a60eec34c8015053d01366418d450099041607e8ac515da00345748abd15e62b941d0832315c2095c1268cf90af20d4c15483e31cf238445618d891a16151c6ad800b0522399477a8ea31c4e3514134811708d6181c17688eb009a320c05884190eb20c94156810504e2198c3da815b122e060c4728e81137622fc37b404d9dea0f8c73c8d0b15ca151c6ad800b052209a408b846b0c0e0bb44758623027a0f8c73c8ae50a8e356c37e89330cc61ed40ad89170306239474089bb009a08a2191c353104a2974441870f011a10841c2865901fd03f607e8abd04022bca114c9bb045209ca07ecaeb157a03f2189c1430f4103f6579843715da2b9410785c5001a13e406984ad0872133410582090b42164c0ce83bb094a15ac2788a2d145203f4135882515be011c4fe43118c46342c5708cf70ad204f447f430b92f60f5c28b81110ee209ac3cb43079a1633dc09e8ae10ad22b942a38d5b135235144f34305816202d42148ade85e7320c67b813d0cee07066418adf13ce1b240e040db8cc619543da87351376036a16bc9e90b490b563d0814281b73a0448b88e501b50b4e7468e8f097e16d429d89311256296418842cd8372278201ecd45007a2b8a161c26b01f902762fe809d118100f6472803d044d0ac61348572851b17fc2b94147828e17fa10ec21d0bfd036e31287a901b50a261448602813b297404e4041922e0ea4020414d8e6a16547468e8f0f5e3a044988709051a26ea063c415018e0532151c82506a607cc32c829f81fe1a4214bcd45051109ee309862504f50a1e39a82858caa245c4d6827b83d608142448277958a081a139c2eb0d6d096e21e8365053d076e0ed88db03c903861c489ad01c2198413982cc844f39e4472828b1d1a3a3c1e686651256089c0e1424795be0224123835b04b5033677a80cd0306184c47281eb1d46081c1b08489018610b410240198f6a1cd448b8183135a23943138e8103d626ec103801909120f9c10240a984022b9455286f30f4209ac05485f884eb082410580be84db1cd4740891704d909ce7468e8f0f5e07ac498820704df25ec111426d91ca060e77a80e081d7321456f8e6315da26ec7408595056619540f58207091208144d680cd07120f342b1866506da03ac0c142618ff627d42d642598d9a106a12acae5104a1a9c3d040e18c4a189c0f5820709120814070836f1e121ea2129c4e916fa159a116c663045908a6010801b0451010627a8040849f1c0c0f486e70fc909264ca823c848b26541328735056619540f58207091208144d680cd1d022b0c4dd8d89142108f6132822e80831984020423983e2099439a891709ea27744dd8e8111ca0ea433081eb040e12241028012845f1954116c73503d608ae48b8207135a088e1028488809301240bf8e1d0479051e2bb8147001d0876311857d0c85086679684f681c33cb407042159e5a1462108cf2b09ed081679580e083f33bf433641f19c3a18220f5cf330a21075e0eb859a83cb18642cd41e3878e166a0f0c1d70c79077e30c863c83bb075c31f41db8c3218fa0e9c401050907464fb8284839f09ec30d41cd84f639ba0e5ca351cdd))) (q (ReplayFast.packedGroup 6 0x23ac713899515762ae455e8ac515d225447318e2715d62bcc7088ae90f42059c54687a504ca1cd448b818311ca3a044dd87b5001e02aa02bccf900ee398c03c80d905da32144758623027a1bf449987b50cc61cd448b818311ca3a044dd80570451036e5788f0b06de0b2c27c85971cc6036c22584c7046a01e206dc2ed11d619540f58207091208144d689170e6a198c13289331c7a1a3c07b86fd044212dc3118235190a2094329853c81b317f44b7842080f3289c57486e5092a05c43b288b3027e156203bccf915ca00343798d891a163514134811708d626542a38d5b00160a443038e7915e63bd412b83e309f2034c2568f090f42082415685a10b261ed40ef88eb00ee07ec3f5816113120c7c1358adf0116117c058841914120f5408a867b04360ca42a6831901b101de77a8d0b0d1e042439a8917030626b447286271d0207ac0e58207061a12244d48205119a1e8c3a389e7104a01e2033cae5001a1bcc1268af315d2220c2568323053e1e842d08adf016208fc3b381610e621ca202ecaeb15ca009455e8af315d2220c57082e900ba02344088a5d15e2019c2d284b90a69019e026800d1dea2b946ad8025158a2af45708af315d2220c1748d0b19ee08942b485d1158636242f2869308d638442a3800b0522181c02e808d1022297403388b914ae2bac55d8ab912a22bc45708a4102162bcc57284bd09f2059406e830110861604546852f0e060b9406186b30f420e8c1d3835704d60aea033caf106de3c2c7138aeb15e6151c7088ae91cf2019c29a84f91a8a12e407f8e630dfa169417680f7048901767138e11004a2b0c6c48cf7044a00346858ae10ad217442f2869308d6265457285471ab6002c1488607157a2bcc574888305d21c445758abb15722b140268ef51d46287c03b854500ba1b9c3b688a318e61d94212826b0376013c3508adf1266204c6a287b502ee09f40e781cd03b61d344758917030623943338e63075612b202ec04d004a2b1455e8ab915762b0c6c48a1f00ee3bd42a28e11001a342c57285471ab6002c6c4829119ee089457085690ba21794349846b0c0e2bcc7518d450dfa24cc05a8af11e160dbc27c8e630cc6137c475865503d601743a6822a816b2ba45708a4111061c4457289510de6111c5528105016a2ba45708a4109f21e840a1852f10861f8418186d5046102d606787a1028501de7138e1119ee08940068d0b15c215a42e885e50d2611ac4ca8ae50a8e356c00582910c0e2ba4520810b0e222bac77a8e791a8a1bf449987b500ee3a3474787af07c616d425f86e5092a24c40df87dd0dce1694466810918e60c7421281db13de3c2c075407795ca151c6ad800d1a1633dc1128ae10ad217446a286fd1266384400582910bca1a4c23586071dea3a8c0ef88eb016a3bd47518e11001a342c57285471ab6002c1488cf7044a2b842b485d10bca1a4c235860703be23ac6a286fd126601dc73186630e6a245c0c188e51d0203f411440b595e23c2c1b784f90caa398c116407795c22b940068ef51d46384468585471ab6002c1488cf7044a15a42e885e50d2611ac30381df11d62bcc5748d4506462b7c64280fd102631cc4d4827d039e07341364025809a17145618a23157a28b450c8a29004a01dc5758025031a2af45798437145228b45118ac30b8a2b940268ae9008e03b41078ae5157a2bcc00681c715762ae450c8a2d144617145748951088e033c05a81a10f8a1e8205acae5001a071c06d80b1016a2b7c1e284251312258454d837281db2bac5798af102be0bd417783be80ef2bac0c6824d15e62ba44418ae512a20034094818d049a2bcc574888315ca2544006821500ee096407680b115be17f4412896f106a07640db883d143903b627d818d049a10dc572823f0416082441a856b036e1764277407795ca2bcc0e38ae9110601dc3f582030162084456f4077831a09345798ae912a200340fc8151143a16c40f480ed02f606e403b820b02e508565798af102be0bd417783ba8423209435c420395ca1fac0e3818d049a08fc3d0820b04120e940b086a70ad6022c2d08adf0fee179a0fcc2af10860fdc0f4880104d61d1a0c0caf309f20f9421c82030b420b0c400412991720c1411f87a1088a08240b9850a81b72b940e3818d049a08fc3d0820b0412136435381610ad612444308ade819f2ba44418951019e210c0c081130175033e0f485370df502ee57481a7066d009650c8ae515862b8455e8af314522aec55c8a2d144617140268aeb01762bc401285a50972154a012c04d0b8a2b0c5118abd145a286455c8abb145202ec77a8ea31c2200346858ae50a8e356c0058d89052233dc1128ae10ad217442f2869308d6181c5758e27019e22e4574810b12a2009202ece271a1633dc1128ae10ad217446c48d5b1c2202ac6a287b5009608a2012caeb15e2147c5798437059613e42cb8067060216045bf86a50dc211141d181fb00ba009416040cf95e2147c1b78f0b15e610dc57285471ab638445748e790aa613e40338d45097203fc73186fd0b4a0bb449980f711d6036a05dcae115d2220c57289511dea003437980bb154a033c574884310b20b3411840cf842213b427281f915d22b94552852f02861e8205dc00d15ca2b84379810515d6362473c8215033e13b427280cf1cc607e4094836f0f42) (q (ReplayFast.packedGroup 6 0x1bcc1268abd15e615e427c83530076062c1dd8015087a0a843d082330d2213cc0a183ab0a2e2804027879b03d21d940aa814f02ae1562008ce2715d638440068d0b15ca151c6ad800b004a2b0c6c48291157a2bcc5628ef51d4639e400881270ea63514134811708d6181c4ca80211022297436f8af1097213e42d28e6319f208942e886fd12661ed433181e511d6014c14c89e68043389c7088025158636240068d0b158a2af40088d4504d2045c235899515ca151c6ad800b0522181c3a981271cf23bd4751806f1c4e38440128ac31b1200346858ac5157a01740088d4504d2045c235899515ca151c6ad800b0522181c3a981271cf23bd4751805b0022049c09088cd001a1d4c0fe8e7900ba389c5758e111a162b942a38d5b001600945618d8905222af45798ac515d2220c77a8ea307c613e478480210e22289c67c82251a8a174413486fd0d2602444998607132a1ed40ef88eb0caa07ac1038489040a26b448b815b0212073c2ef89a913ce04f4641841900fd016e731805b0e2233e411285d10dfa24cc3da866303ca23ac029829913cd016e7138e11132a003468585470016362414886071a8a1d4c0938aeb15e62ba44418ef51d4600c467c822500ae174402d406f95e213e4731806f0e2233e411285d10dfa24cc3da866303ca23ac029829913cd01be27c8e631c4e38444ca800d1a16151c00582910c0e1b9c3a981271dea3a8c0378cf9044a174437e89330f6a198c0f288eb00a60a644f3406f9c4e38444ca8d0b00160a443038753024e3bd43b68c73084a003c1e4805b8512279c3da866300a6079447540579a160a62029ce111c4e1ed45758ae9135208a47408595122e060c472828b0f5e06fc270403183fa003417485a5041e094c27484e713f606240d481a515be013c1358483016210641e7845f05360bc2010caf309f2003457286e703fa0084029844b087e10f4517845f091a09ac3d5820d0ece168404583b1046600c2029c1fd15e62b9400684ad0f4208242d082130f1e022c135882508be2b7c16280b108320ebc08a832080430a7c10740119cf2389c5758e11001a342c57285471ab6002c0128ac31b120a4455e8af3158a013477a8ae91d4600444088a5d0dbe2bc478584b7098e0dbc27c80f71a8a398c31c826905da045c475846b0491004673c805d1c4e2bac708800d1a162b942a38d5b001600945618d8905222af45798abb15722b145748883009a3bd47518057011a33e403c8ae9004a220c02b808d19f201747138ac3157a2b1402680110042285c00687230e3a044c3928e79049a38446858ae50a8e356c0058d8905222ba46a28269022e11ac303899500de19343f5807715be02c411f87a100e619440b18413042d0086008800d15d200944418057011a01747138ac31b122af455d8ab9158a01345178a3315ca1bcc0b88e6319f239e47088d0b0a8e356c00582911dea3a8c6a28269022e11ac303899505da23ac010812d00a63214311813d0dfa24cc3da86630e6a245c02d818280f32bc4785836f059613e46a28e6304d2045c2358607132a01e438e8723142e01bc083849505da23ac32a81eb040e122410289ad122e1cd433182ac80f33844685854700160a443038e6315e6165c1b7843115d2220c0468e791dea3a8c5178a3300f20bb4475865503d6081c2448205135a245c39a8663055901e6263823502e101de57288250d4e1e82037c1131cc6089457488830a8e254477a8e111d46342c34780bb04ca210c41e81d70d8a076447585d10bfa1bf46428933027a1ed44f3814d137626a448b8e81061a123c0c140679dea1a3c466823c80b7239474089bb00b608a2029cae5104a1a9c3d040219cc639e4708868f04ca1cd448b818311ca3a044dd87b51266003c37e401195ca00343798ae9004a220c02b808d19f239e402e824d1c4e2bac7088d0b0a8e356c0058ac31b120a4455e8af3158a3bd475183e309f23c24033843f087a117c13580530e4a0efc3d082ad1a8a00ac3da8269036e045c2358607132a077c47580111e3e19540f58207091208144d6891702b604240e78021003626a4351818f0335014e579845f04d612941a9825715ca00343798883011a09345178767091a014c0fd80db15be10641dd8271031600ac01881b700d21e840fb81e7057e03d2029c00d0de609ac3b38af309f2093405085a1077608cc0158031036e01a427f83b100a619c2033c025157a13e457286f315d2220c02b808d00ba09347138aeb15e62b0c562804d1c223a8c06984ad00ee1e842d085930e4a1c743918a170292173c03387eb00f1019e2bc8ae912a207a4001876302a213cc41e879b09ae133c0ec806f072e17f4411806715bd036e35387a080f3262426d406781621d6202bce791c4e2bac708800d1a162b942a38d5b001600945618d8905222af45798abb15722b14574804d12a23bd4751844b1a8a09a408b846b0c0e265406d8e11001a342c57285471ab6002c0128ac31b120a445628abd08963514134811708d6181c5138e7900ba389c5758abb15722ba402689511dea3a8c3798057004a261c572800d0de6342c6ad8ac31b122b1455e844b1a8a09a408b846b1426289c02e8ae9009a25440828067019e041c24a807903421f143d040799dea3a8c7088d0b0a8e002c5618d890522181c7318e7905da) (ReplayFast.packedGroup 6 0x3401340cf95ca0802013c81115c2061c578818d04b60eec5168026814b001c57985bd15d6033c57880a4819f2bcc0678aeb000e2bcc0068a5d0e22009c13a40cf95ca0802013c02711da1842043c08715d902ee3ba8766807b342c639803c814f2bcc2c080c306ca0eea039cae902a2037201dc03b15bd016e570860d0ee212d402d406f95be13f402181190201016e02d8ae080b30164074404d8b7a057c34d4047809e27f2010c1d103a6007c3a98392800f001c55e8af3040100465748aed109225445498a3911060564053871d0e4601ca003c04715c209340088ae915ca220c51c8ab9157601bc0108aed056e2a4c4a888490612013445c85cd143a088433980bb060a243c2ad86d70dce04e42d685a7102e0b7c3db8007023e1afc56f407f847e1c12010c01115d200843928a39008e2b840c6844d15e22af427c402195862af45798015008e2b845748011049a01bc01084f915e10086572800d14ba25dc37983a1067a2a9456f80b1004208fc3d0836280df2af45798ac315d20044572804715c2093400a800d00de033c0238011157a2ba451c8ae100fe1c940c6844d15e213e203fcabd01b62af427c801115d225dc0378ae5141a1dec52e80470dce049c0908abb15722af451c888315c2093400a841d153604e44a780e3024e04844bb8a5d083a28e441f807f0b420f9203fc44d042e07cc03f40e3943a06da06dcaf109f1033e57689510672029c06781890316034e16d80d2819f1b5c5798aed014e2bc4218859714722b844a88883109228741be86e70fd204cc09085f7036e033c3bd841f06ca16b44008a0b04d6114441a872304ba0c9c30b827f04bd029e4bb812a80df2b9400885f7157a2ba451c8883008e2b8400a806f15da0df4549895110920f8420f88c30226085c0f780a7031a113406940a780de2bb457489511106004451c8ae5109217dc54983e10226011c19c813706fa230c10b841f15c2287455e824d002a029c57880ce81a72bcc57880c30bea082c1648198819f2bcc2cb80c308b211e40d740a7801a02740be871880df2af457480111472011c570806f0e4a06342268af109f101be55e806f09f101e6641862280df01bc55e8abb15722ba40088883008e0054578815900f201bc574801111062bc40ac8ae50de62af40238015107e085c0f9807e80f32bcc5728079016202e456f83bb0546054a03ccaf306a62b94570824d047e1e84105807915ca2bc4379897714ba2ba451c88830b3a03ec2f589e30a4e054203fcaf306a62b84126899d0b3a01e62d084ad0d22116422e833280df28a45168abd1586011c570801515d609340068180808f2b0c55e8af30d020034023876d157a2bcc3888abb15722ba4441801114962b9437385a50bee28345058af100de011c3b6801115ca283455e8af109f101be576837d1526254418480f302260c9c21884a7047607242d381051022165c2a1404795d62af4579820100222ba40238abd11062b942fb8077010a13e4578404795ca288c0088ae9110617dc03b806f157a0054023407795d2292c5768a9312a22124168404795e6011c21c819c80e7044c1f0406f95ca00442fb8abd12ee2bc42258ae9110616ac5748a4b132e13e4576895105a10176099812702422094127405b8c1a0a9202bc9510b150136549895110920a0a012c043079d00460088abd15e6080200dc71114ba094a00ac5c1157a2bca008c025157a2bcc5618d89158a2ba457285471ab6013477a8e111d4600346858e27002222e42a2800f0bfe1a4c23580150dce006c5788f0b0862015c00d8af1157a13e202bce6300b60a6402b8cf910222e5450f85a504b231cc25c83c9052a0bfc2d0874f093d016e0938121119a00343a989951a16002c6c482910c0e23fc49987b50cc6076c475865503d6081c2448205135a245c3a686af0451015e685829919f21c44685876d18e610941e440319906038a00dc00d15ca00945618abd15e60174126801115d201344a8888311720c1400a86e7154a09441d08adf004229743a981fd1c4e38446c48d0b001e17fc349846b132a151c6ad800b0522181c2a28aeb158a3bd475184190062351467c805b00ae1ed44f389a9039e076c475801b1cc608a43a6891703062394333830d0bbe00ee08880a70a2d006e0068ae5154a29741268abd15e615e427c803b03160eec21e82a10f4213cc109890b05f10056708800d1a162b942a38d5b001600945618d8905220044026800f0bfe1a4c235860700ba006c52e8ae9009a2544441801111720c1402e824d15ca2b0c55e8af30de60e84552825115be008400a401b9c4e22e45758abd158636245628ae50a8e356c57489511dea3a8c578836f15e610c47858e11132a151457484f91a8a398c37e89330f6a198c0ed88eb0caa07ac1038489040a26b448b874d137611cc00d80f70d9e0c040a584b70389008639281a2802b00340128ac5158601740088ae9009a254444188b9060a00843478e271c22362468583a1190a0874311869308d6265457285471ab6002c14886070a8a2bac55e8ef51d460054731826503ba23ac0298cf9027a016c3da89bb0e9a245c0c188e50cce0c344d4806f1a8a279a037c7a302461b1202dcd891266351437e40538de62ba45208447019d00865728aa502861e8200ac00d07422b7c20c8ae5154a)))) (q (q (ReplayFast.packedGroup 6 0x5a40f8814102620f5c1328563011b078c39a80da81132bcc100408395e6031413a405780ae2bb2025c007001e2b7c57080cf15d5007e7848af11cf23bd47518499003e1e8c1f389ed050d00667848af11dea3a8c74085b7122e03b40c1400f804e0064576800f15be2bac0068007010a2bc41658af30b2e28ec36c8a930bfa10c402584b904ea07bc46084bb10d5012e51d88250e22114411a899105ee0d7200cc0190095019e75184df0e9a036a025caf3040100f657883cb00cd006600a800d001e356c64186230a8e362400c89331a8a1bf200cc00d004e003c00c8e271b12001c575854b1a8a320c2be86230b32342c10e811708d6175c5768adf18e622e42a2801315e20dbc57984311e16356c77a88250e22151c7318ea309ba137c475865503d6081c2448205135a245c3a689bb0f6a277470989a912a2037c01882f31936326446e868b02621af43ec8083054d0066006802715da003c56f801315e20dbc57984311e1636246858c83043a045c235857d0c4616646ad8ef515d6151c7318ea31cf20b2c2cb8d450dfa24cc2eb801905da23ac32a81eb040e122410289ad122e1cd471384dc80331c447468e8f01fe24c44958451046a1f3c21240138bfa209455c871114ba1bcc22380d912de2aec17e8067084a247c1bf81130f92064c0b687030c9a262432985d315361aca007caf3040200546c4800d1a16009c57680190112051c08b846b001e15dc2cc85fd1ab600f42fb8a93000e2bac2a3801315da003c0428f0b117215142a585691cc636247518d0b019e33dc6a2829900960a244d485d703e2099426f8e2713ba26ec3a6804111ca199c18784a70e1e23d419340899ab600346c48d0b190a15f4311821d0b32045c2358c85004e003401e80851e162bb400c85451026001c575854b0ad2151c7318d891d46342c00980cf19ee0c446a28c73126605fc02485d703e226ec132874d09be010447286671c4e070a01ec03d15e6080203ac00d0de604145528267117202c420c81350112091c31a82bb0ee21db403a87d705ca2164181831b1219019e52e87110bfa25bc47e403d802a003468585471ab6002c77a8aed00321514409800715d6152c01385691cc63624751803d06de3514134811708d6128c0678cf7044a0a64298828913ce175c04b89a91e1607c413284df11d619540f58207091208144d689170e9a26ec71389dc807b001c5798aeb007a031413a403d804e00646a2800d15da2bc401e85410a8e36245758d5b00ce24cc68585ff0c0211ac2eb83a1190a151440980070a9615a47318ea319ee31cc0bb804903e226ec132874d09be07d404640cf95e6031413a40979a16151c6ad800b04d2045c23584a30bae3bd457685450ad2398c7518cf70532279c4d481f104ca137c4758c73011b0e846428d5b15da15142b485471cc63a8c685804913761d3448b818311ca199c71381c28033151c6c4801912662bac579808d1ab6025a046c00d0ad2001c68580e280cf009c006803d1a8a1bf201ec6f314ba1c442b48d0b0c461744642822501b2109467b87331321006600c8af30401006600a806715da2bcc00c808d1c2610c4013800d010a3c2c51d859715d60b2c6ad8e271cf2204c003854b0e22151c7318d891d46342c009825b01ba351467b805b04d2089408b800f0096166423589a90c7213744ee81e31376035411c8e81008203fc24a803d08a208d43b684251909023673c8e63000e2bac2a58e270f6a26ec74083eb0c72009c0068067010a3c2c5798d5b0a8e36247518d0b0026096c06e8d4504d2045c025846b1352137418681e30b6e1994145804080cf2bcc00c859715d60b2c6ad8e271cf2204c003854b004e003438885471cc62bb46c48ea31a163bd4218825b06de03746a28cf704d2089408b85310b3211ac31c84dd07ba078c47580eb1c26290402d80cf190a20940468a5d08a221bc78584b901fe05942d28067013e1e82075caf30862165c38885690a8e398c5768d0b0f6a26ec74085b7122e060c472828b1d1a3a3c07f8665126224ac2288235061a1f3c4d484250335023641288830e223a8c04688a301b21254785822e819f351473c85691cc62bb4685813d13ce26a44ee89bb01aa3a0448b803d0305006600a8d45004e003457880851dea111c3798f091a16151c6ad800b1c4e2bac20c8e790162001c2a58e6315da36247518269022e11ac25184d109ba078c47580191106247c70985fd0f6a26ec0754019804e003457880851dea3a8c73c8e631b12342c2a3800b0946134471384dd03c623ac0038af315d6096c78480b10a962ae400c8c8518e6021477a871114ba1bcc0828e27102615a47318aed1b122bcc7518d0b082226a44ee89bb1d0216dc07089170cca060c0e188e519ee2aec067826b05a503b64d688e50cc23a3474787af03d624c4137827681d73bd452e8e810b6e245c0c189ad11ca19847468e8f03d624c4103830b044500663888af114ba1bcc08280851e122bb455c8e631d46209455d80d90e920b4c0468e130031038e579825b01ba351467b85af0df9037606283be81b723ac14240d59cf2398c57687350b2a03542b140199dea137400c40cf825e0eca013caf3004e10da052c03306821e12013caeb15e6009c00380a515e6067c5758274804f033c570818d000e0b842de850109de) (q (ReplayFast.packedGroup 6 0x106404484fd0232010c05283cf0175004e570801315d5005e5798aeb002715e41558016801f0004006800f15c2004c00c84f900790066000801909f22bc200cc013154a0034379802714ba001c575854b15be02c46c48d0b001e33dc1128ae10ad2174414685ff0532074423584a30a8a2aec55c87110a8e000427c807508320a5c7848d5b126635142eb89e7135207c47138c731ab6297456f8813190a15a477a8ea31a16012408481dd11d6070c0e5810d122e26b433081eb04ee122410282d50615004e0078ae100022bcc013800d09f22bc400c8013040100660068027001e2b84388800109f22bc43798a5d020a342c55c85471b12001c7518abb15d62b8438884f915e229743798adf0162106401d854b19ee08942b485d1051a17fc642813d03a211ac2518af3052e24cc2eb82011ab6204c78483e31cf23bd4639817703e2078447580190212056c48b89ad0cc207ac13b8489040a3c7c79084cb09fa0f7c26980330232010c0ff824b04e2090200cccf715c215a457982011ab63514024400f95e6001c28780010af20aac355800f00322baa00fc0c1094a143c01b824d05560ff4105827504660cfc01f802f062a16241b54019818212942878037049a0ff423e82d900a20cfc456802f0329003e00084f915e2001c013800d001e004c01b8adf049a02c4579857905560b645758017818206d2000caf300022b94100400f95e60802000c01915da005c00f85fd15e6003c5708031015a2304000800700421294092402195da005c007801f15e62b8400c8031049a001c01b85fd015a2304549802080632bb41268007006e22e457585fd016203140188001077500c632f8965104a17dc2e388050d0e23041ff813700b1008657688b9111219f442088f501cd007e575800f15c22b7c00380ce802f0054006801f001e33e42a38d891a16005c6418623027a00844998c7319f22b846c48d45051228ac1494021800e2bb400780190bee00845758af1059600c2010c067004e2aec55c800d1a16003c67c8017190604f410e8623000e2bac2a58e2700322bb400f85fd0356209473c8e631b123a8c52e8497013a14cc3a488c30cfa384c049869d18e60fac3da80210c7226ec23582ed1d0213742db88e500823c244e980790f421a12033c00f000e0064576801f0bfa06ac2fb8723042e044c33e823b00620034007801f00322bb42fe8217000e2b8401b8725049a06dc2fb8723022606ac33e8001172a2094379869d01661c0c03384a50249019e5ca892d0f4217ac353818f137e27ac360403180f200c200bcaeb15da007c00c8007001e2b8401b824d15e602c40628419002e0034003809d0002037200bcaf106ce037400b82dd032e01f408180f906aa0bec074404b94c6085a018caf315e2165c570824d024a10c401881ef149e11b423d80950a8500c60698af2803f2b7c003800f15c22bcc57580c504e900666a28d89001a342c0138aed0096007c0a3800f19f2089414c85a3082e11ac2898ae1000e02fc578836f15e63c2c575854b00321d4c3d184951a3a347c2fd8ef50a8e398c03c80cf1ab60ab401885d7135207c413280671376389c4ee401f8a8e362400f8933001e2b8400c8d1d0096347c2fd800719f22bac0418c831a8a31cc149401f9a8a007c578836f1e1639e4576800d00321d4c3d18495001e2b8400381251dea398c0138d8915e6342c1348aeb0a9606b46418623082e144c2358e2701133a8c31c84dd011901e65798200803f35140138aed001e2b840038019001a1d4c0928af315d6389c685801f035a320c10e86230a9612643d183e71cf2125477a85471cc6362475184170a2611ac2eb82ed11d6137439a891704f6239474089bb13ba26a40068d0b001e33e4641813d00321d4c0448d5b18e6070200fcd45000e003c579800d004e2bb457580190ea61e8c24a8e631b12342c13482b11c4e007c2358417012e01e200fce791dea3a8c25185d709ba0bb4475801e8033003c67c82251b12003468585d1053200646a2828880332bb400780070096006405f8af106de00340138aeb1e1636246858cf9044a174414685ff0532074423584a30bae152c2a28ef50a8e398c0448d451ab6279c4d481f104ca019c4dd8e2713b902fe1d0808880330034685800f19f200646a282250ba2362414c82888033005400c4097824a2b8406280bf0415006673c800d1a16003c67c82250ba217fc576804b000e049477a8ae10a8e398c0138d8915e63a8c00c836f1a8a105c289846b0bae2bac2a581ad190604f40448d5b13ce26a40f8826503c623ac04b8ef51d4639e47318d0b044a17442ff8513082e11ac2eb8547027a356c4f389a903e209940f188eb15da209452e86f318e6036464d8c99028204c42b18735122e060c4728e811376389c4ee40d99cf22bb42a38e631d46342c02489bb1d0216dc48b81831c4e089a04bcf0b0caa07ac13b8489040a26b448b87350b2a3a3474783cd1d0224ac4dd848718e6012200cc04b001a003c570800719f2151c0138d8915d6152c0418c830112356c6a28d0b044a174414685ff027a074423584a30bae2bc43798a5d1e1239e44128ef51cc62bb475189e7012e342c11285d1051a17fc09e81d108d6128c2eb8ef51cc62bb475189e7135207c413281e311d600644dd8c730091025e4d48c9b1932) (ReplayFast.packedGroup 6 0x1c37f80d107da0dd41a7820115ca082c1f9824d001a09ac11f8825171a0ecc051872503162b7c15c82c7055e2af40618571014e08dc23188311022146c2aa86f50a9a27f402780430eca079c27f80648043003c5788431000202f457583610dfe03441f68375069e2bb400383f304f22ba412688b9003a1c1455e80c30ae2160418080210e4a0c940118001017a2bac00783610dfe03441ba834f15da0804572827915d2220c003865f0bfa259410b804b107a2954057402395be1d643b5802280432bac007800104f22ba437f834f017a0d840688375001a2bc400e870515da22e455e80c30b020c0410582091106001c0108aeb001e000413c8ae90dfe0d3c05e836101a20dd40068af1003a1c1457688b9157a030c2c0830104022b9444180070cbe17f430f8965003e2954057871f0ade20f409d868680432b7c52a8a370042007a011c5550dbd00861578144803f2bc42cb843105960804572820b04120eec51b823708c62044528401d95d6003c00080bd04022b9455d86ff069e2bb445c843106c203441ba820b0f4209e45748883000e0934135823f102e2e341d9818b058e0abc19b891311ee23e42f487e9157a01cc0538a33147a0e1a00dce8101c100665728aa50002003c57586ff07de254445c87a1017a003419b890f12262444054801903fa0c5c10940199576220c0398087146628f43a4881715fd005e5768951150a2b9400987e3019607a2007cabd15e500260a581ec800f000405e800d1a162b8467b85690e22089429885ff051a001c09081fd00461db436980190fd21b9c2d2802704861f746c48c73101e203414c81d108d60ad457583710402356c47f89330bae002473c82791106103c1b08e1105d2181455e89c31a8a279c4d482eb039e07940078a5d0036139c10782d704c213a40168adf190a209c77a87a5009e2bb473180d510260acc06483cf137609f43d086ff063e0bc474086650806018c0ce80e0801f0d84373876d0e222bc425c85970b661b7c22885290a36228c212816f04d6011a004c00d000202f457080070032009c3888aeb06e208043b6801f0c161f7400b802115be10540048a5d09d2013c007400995d600040068ae1000e006401387dd0eda007c30580bd0b4a1c443ae83710402005c0108adf082a01fc3f481fd15e210c43d0870504660024570800700321694575837115e212e440886de801305bc02780c9079e0c7c178811d0236168400e80090a3626641b088fa8043203440786e70fd21db4388801b104a109414a8af106ae295c53085a1153a0d643ca87b90f6e2bfc57682e7121e20ca00bc37115d6001c00c86e70fd200043cc80171546080437f87050abe158456f85e900420ae406383ba804f2af45798ae9000209e457540218f321fa40fe8001017a0b7c00b8aa304d62b7c18f8415021d006657281750401001e575800115c20064010802704f238440068d0b19ee0894298828d0bfe2ba452e80bd110600b45768abd0f82045c31985471ab60ba46a286fd0122181c520810b092a398c1b08711088e15a455c807700a62b0c77a81fb04aa36246428933027a198c4f384df135209cc3a682b3000e00640008aeb15c20084013827915d2003452e8883005a2bb455e871100a60ba45208447005e06843e287a0805f2ba43e0825515be1fac1b086f3005e12443d08161063e08241058163018e0e0c19b4007957602d40178e790b0212443d08e81000e0332017cae115da1f143d0402d869e1bfa013cabd15e500865728abd0f810066575800115e2009c016802f06c2220c13c8597006200645768ae11482042c54288c500ae008200ccaed06c22b84520871112a2030c3d085810f8a250400c403180020d3c37f402f957a2bca016caeb00022ba413c8abd15e5009e5728abd0f81008640385c3019614ba00fcae114820a3a00ccae900b6281a00bcaa30f32197c02e401395da2a143cc87eb0b8605743f1831e801f1e8414e4001957a0002003cae50de62b7c20c830b00de09ac0b04001958600045728af3040100060038af30026000405c80b715d60142000caeb0002004c5708027001e005c009800715e60004570824d15d61c941928209003d005e27c8af114ba14cc2b640138002009c007808515e213e2007c00700022bcc0078aeb00262b842878037049a04942bc82ab07fa0d4c060806d115a0cfc0db80690089004e003800f0002009c00b8027001a1c440038aeb0a96004c412800f1cca0004579857905563bd41fe8d891d46342c73c835307c613e43d982bd1a8a0e545788f0900e209a41e18a5d0de618bc17e87671c4e013c3ba80190b820c8a00cce130ada0fac67b8639044a0bb429888eb082e11ac4ca826502b6245c4d6866103d609dc244820507ce25ec01983410fd6194c03085d28027003c0008af30af2001c15583fd15be02c40098ae1024a093401b850f01e22bac06281b100da0e5419f8585006a0202009c013001e00040038027002f1c441fe8af306a613e4036839515e20e7c52e84ad0d22112c016899115d60b8c24d401395be003c0008af3000e0d4c03680131b1200346858c85043a188c00780071a8a105c235800109f22bc4379802714ba144c1fe8af306a61ecc2bc86bb06da3c2403683e31cf22b7c0588e651dea1c4400b8cf7027a0a245758e270a96))) (q (q (ReplayFast.packedGroup 5 0xeec2c282c5030a0abc19b800b03d213040bc81bd076e16842ed400b841a1b0c04585a108c100261008ae50de62bb43d088b9154a09441ab801f0e362dfc4ed4003801e08045728aeb00021bfc1058361081e001c05e826b104a0ecc28b8adf087a0ae400b800115d6003c37f834f04f200341008ae5000e082c05e826b076610f41b082b915da2ba44128adf000a093411f8725030a0abc00c840f0a2e2af41628817104e1bcc52e80d106ea1e84441800b0b022a4454684910bda00441578ae900061d8c0a2821f03ce12343b2898b001100464a08ae9066e2bb45bf8a9115ca2ba4000840f017a00441ce811507a500461da808b0bd21c0c3df87e10d520a02005c00115d6003c37f834f1cc609e47088d89001a342c1008ae50a8e356c00582911a8a09a408b846b0c0e001c10580bd04d60ecc21e836105722bb4574882515be0014126823f0e4a061415780191cf2321431180ab0cc6078c3ed840f0a2e0db44098827003a3c240688375110625040088ef5055e2bb455e86f314ba398c2a38e111a161dfc009805318e63a3467c85c904fa1cd413986650566006a00ec00f04022b940008aeb0dfe0d3c57680bd000a2af400686f306c203441ba820b04121e8413c8ae9081e001c165859701861604010800f04022b940008aeb0dfe0d3c05e8005157a0d8406185810b2e10c400380d106ea082c13c8ae91106103c126800d04d608fc4128827003a0ecc28b872515be201c15c82c7055e005c57286f314ba25040094021803e201c1d6808b07320dec2f089d3093e25042608749042e192c2fe858315be0abc52a8a36803f2bb41008ae50f4222e455282510e0a1c6c180401783fa0bc401281e680272bb457484c107c20cdc0a28a33147a124c3b2400580022bac00783610dfe0d3c576827915d2103c003824d15e2013416584310b2e008402a8807075a022c011820d000a1c4439287230e3a044c55e80c30b02130400184a90dbe1bd403d806b03ce11bc02f4005801e0034578859700020d8457582cb004610c405e80070dfe03441f683f3003e003c0068af10b2e00041b08aeb081e0b2c01083ad0116008c106880700aa10c405e86ff01a20fb41ba834f15da0804572820b0f4209e45748883000e09340138013018615c42c0801703d20014421892b07b213141ed80710132023c07c810301de212c4c5401f95be29540d983bb157a030c2b8801f046e013c28d855504c627f200bcaed15ca027c3e2883102ca0abc01484bc80272bb457288c5150a004c00b80cb049d009e001861f09521144528402380022bc400783610b2e2bac0108807081e015421882cb017a) (ReplayFast.packedGroup 4 0xba4015818b0fea06dc02780388023004446388c311a22aec10b88ef009e191c2c2849102c217ac0508221084204dc1de401180060074007820115ca000457586ff069e02f4002800d0de629741b080d106ea09e457488830026004419b816b034e28544ec81e9028a1d840a780d68027002c0068001017a003c575840f04f22ba437f834f06c203441ba8005000600241008ae50de62bb410587a1000e1c643a4804f0c8e0eec2c282c5030a124415785e102c20cdc04581e912560eba005c0011282000c007820115ca00143798001017a2bac1b086ff01a20dd41a78aed0f4209e45748883081e136400587250e461c740098aed15d206443a2864b142a10aa009c011066e1274009800d00161c943888003001e080457280050de6297400080bd15d60d8437f80d106ea0d3c576827915d2220c003824d093a0514325876100961e0c3c640138c9607a410b804b08421b0c24f803f0b420392008c00115d6003c37f834f15da0804572820b04f22ba4003883d0026085c008858480270004575800f0dfe0d3c576820115ca082c104827915d2001c157883d030a085c0ea80118bfa026a005c00f04022b9400680050de6000c00080bd15d60d8437f80d106ea0d3c3d084d9081e09e45748009003a29741058209000e1c643a4804f0c8e)) (q (ReplayFast.packedGroup 2 0x2b740008ac315cd000600a8ac3001e2bac0038001017a003413c836115d21e84100820b0dfe2b941a780d115da0dd40028a5d0de60074001800b15220044005800d000202f40078aeb081e09e457486ff069e0d840688375000a000c004820114ba082c10487a11106001c126820d0d86022c2d0849108c2) (ReplayFast.packedGroup 0 0x15c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008004000000080001000000000000020008000000018000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008004000000080001000000000000020008000000018000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008004000000080001000000000000020008000000018000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [51, 52, 87, 101, 156, 175, 206, 219, 235, 251] 0x800080008004000000080001000000000000020008000000018000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ false
    have hv : Q7.OrbitH7.ext p d 25 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
