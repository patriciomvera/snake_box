import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62744d88b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3945686d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xdfdb836e)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21a433865) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc357f23c)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x4f01e)) (.fork (leaf 0x14624c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ca19431825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb255d2b8)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeb5cf252)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3ac7186b)) (.fork (leaf 0xe21b43284d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd259d338)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1422741081d)) (.fork (leaf 0x12e25449883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x106605262)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe619431823) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1288a0)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d21a432829) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xca58d240)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x130830)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xba56d236)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021f43d86d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12c828)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd9dac248)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xba15426845)) (.fork (leaf 0x13e2644b893) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10ce12266)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 23 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0xd619c32863) (leaf 0x114621440))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x14227c4e89b)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0xea1cc32835) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe24e)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21a433829) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc6d8623e)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2402803004003004)) (.fork (leaf 0x1922a444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xfe5f525e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xda19422825) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb6565234)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3545a875)) (.fork (leaf 0xf61cc3585b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc214426849) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21bc35867) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd5da4346)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x109e0c416)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1b432863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be36c6b8d3)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe7dc8250)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea39452865)) (.fork (leaf 0xe21b435865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xce595242)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e27c4788b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1035ff3fc)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee19c23827) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbf57723a)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x110a1f)) (.fork (leaf 0x2022043e841) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12d8aa)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdcdb2362)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1cc2a853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x134838)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c69893)) (.fork (leaf 0x10aa13) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17e2bc4f88f)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21d439865) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe0dba372)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21a433849) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc4d82302)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x6b056)) (.fork (leaf 0x15224444809) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xfc5f13e0)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1a432845) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xb4561234)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd45a1246)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x15a29416825)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x108e0a264)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 10 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 25 3 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee35c63897)) (.fork (leaf 0xe619c31843) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac668cb)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe6dc6250)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x121812)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2744680d) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1025fd3f8)) (leaf 0x1181c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746d89d)) (.fork (leaf 0xde19c31827) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbd5732e4)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdbdb035e)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10de14266)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe61ac32863) (leaf 0x115623444))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1622bc568ab)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d432835) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023846e8a1)) (.fork (leaf 0xe21a432849) (leaf 0x133e604be))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xc8589310)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xff5f73ec)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b634c6585b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb8569236)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e47b8d9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf0dda256)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1bc35867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd7da8248)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10ae0e41a)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea19431825) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f63cc758e3)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239464869)) (.fork (leaf 0xda1ac3282d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x122894)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a2540e815)) (.fork (leaf 0x16224447889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1318b2)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc157b2f4)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x85)) (.fork (leaf 0x20220430841) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xea15429845) (leaf 0xf8dea25a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61cc31853) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdedb624c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xee1cc33863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x110619430)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c69893)) (.fork (leaf 0xfe17c2781f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba3344e88d)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23bc758af)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe05b9370)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xd219c32829) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc3d802fe)) (leaf 0x1171a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0x18628c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xfbdf025c)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c64859)) (.fork (leaf 0xda1a432825) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1ec3585b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63b47586b)) (.fork (leaf 0xe21b42682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x123816)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x7a0d416825)) (.fork (leaf 0x16625c49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x107607262)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 18 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c63897)) (.fork (leaf 0xd619c31843) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ba354668c5)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe65c5250)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61b435863) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcb58f240)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x19a2b44888d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x101dfc260)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b846))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbc5712e0)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf3de0258)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdb5af24a)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1942a845)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10d613266)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 23 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xce19431843) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17a2d4568a5)) (leaf 0x1ba2744d88d))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63dc79873)) (.fork (leaf 0xea1cc2a835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf24e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1d21a433849) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc758730c)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19623445883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xfedf63ea)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ca1d432845) (leaf 0x13a844))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11b806)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x149862))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12b8a6)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63ac6586b)) (.fork (leaf 0xe21bc3384f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x124818)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1622b41882d)) (.fork (leaf 0x16a25449815) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10a60d418)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ca1b432863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da3ac728e3)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x129822)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1b435865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcf597242)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x12223c46889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x103e003fe)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc05792f0)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043c841) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf7de825a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61ec39863) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12681c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20238440861)) (.fork (leaf 0x13e2744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10fe18268)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 23 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021842c821) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba3544e895)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d439835) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12789e)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d21c434867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11f88e)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x2102202402803004)) (.fork (leaf 0x15226444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xfcdf23e2)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb5563234)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d5254)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f63bc7586b)) (.fork (leaf 0xda1942682d) (leaf 0x141852))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd55a3246)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2644a893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10960b414)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1c61cc33863) (leaf 0x1378be))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1b235c6a8d3)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe75c7250)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3b472865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcd593242)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2444788b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x102dfe3fa)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xce18c23827) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11d80a)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2022043f841) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf5de4258)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdc5b1360)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbe16c2784b)) (.fork (leaf 0x1b22644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10e615266)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 12 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd619431823) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac568ab)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc59873)) (.fork (leaf 0xfa1d432855) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe45c1380)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21a432849) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x120890)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x14620c11803)) (.fork (leaf 0x15a2744688b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xffdf83ee)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f636c6585b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf1ddc256)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd8daa248)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2744a815) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1338b6)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xca18c22825) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xb155b2b4)) (leaf 0x1be27c4d81f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e42c839) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea5cd252)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd159b244)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16224446889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x105e04262)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23746689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12d653278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11e88c)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x87)) (.fork (leaf 0x14622c41803) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12e82c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145683286))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xdf5b736c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023e440879)) (.fork (leaf 0x1b62744d893) (leaf 0x2bd))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x110e1a432)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1be17c2d81f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x17a2b44e88d)) (leaf 0x1b62ec4e89b))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe05b924c)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3746a89d)) (.fork (leaf 0xd219c32849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc357f2fc)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x5b036)) (.fork (leaf 0x18624c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xfb5ef3dc)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c23646b859)) (.fork (leaf 0xea1b434865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xb2d5e2ba)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12a824)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63b4758cb)) (.fork (leaf 0xe21b43282d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x14227c1081f)) (.fork (leaf 0x13625449883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x106e06262)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 5 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe61ac33863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc5d8b3)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe5dc4250)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x10210418821) (leaf 0xcad8e240)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x15a2744888d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1308b0)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbbd702de)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1021f43683d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12c8a8)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xde19c2782f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12581a)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xda19426845)) (.fork (leaf 0x1ae2644b893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10ce12422)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe619c32863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2ec4f89b)) (leaf 0x13a26c4a81d))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ea1d439865) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe2dbe37a)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc758723e)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x640a813024043084)) (.fork (leaf 0x11e23445883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfedf625e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ca1b432825) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb6d66234)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12b826)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d638c6586b)) (.fork (leaf 0xe21bc3584f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd65a5348)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10a60d264)) (leaf 0x1ba3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda19431825) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23d4798d5)) (.fork (leaf 0xee1cc33837) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe7dc838e)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca31452865)) (.fork (leaf 0xe21b43584d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xced96242)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde13c1780f)) (.fork (leaf 0x15e27c4780f) (leaf 0x151872))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x103e00260)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c848))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbfd782ee)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2022043c861) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf75e725a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x143856))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdd5b324a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xf61cc2d853)) (.fork (leaf 0x13e2744d893) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1348b8)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c69853)) (.fork (leaf 0x1021842f821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2d44e895)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1d439865) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12781e)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21a433829) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11f80e)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x79072)) (.fork (leaf 0x19224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xfcdf225c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646a899)) (.fork (leaf 0x1ca1d434865) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xb4d62234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f63bc758cb)) (.fork (leaf 0xfa1b43282d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd4da2246)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xea1941a825)) (.fork (leaf 0x16a2644a893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10960b264)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 21 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe619c31823) (leaf 0x13783e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63ac6d8cb)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe6dc638a)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x121892)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xba1340e80d)) (.fork (leaf 0x19a2744680d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x102dfe260)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee19c31847) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xbdd742e6)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2022043f879) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xee1d439853) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdc5b124a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba16c2684b)) (.fork (leaf 0x1422644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10de14426)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd619431843) (leaf 0x13683c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x17a2ec568ab)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21d42a835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe45c124e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21a432829) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x120810)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x15a2444688b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xffdf825e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb8d6a236)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf15db256)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd85a9248)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1aa2d44e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x133836)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ca1d432863) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb0d5a2b2)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43a869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe9dcc252)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239454869)) (.fork (leaf 0xfa1b43584d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xea1541a815)) (.fork (leaf 0x14224446889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x105603262)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746a89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11e80c)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x7)) (.fork (leaf 0x12622c41803) (leaf 0x14c868))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf95eb25a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61cc29833) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xdf5b724c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1762744d893) (leaf 0x2bb))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x110e1a268)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c698c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3345688d)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe0dba24c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a433865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc4581300)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x6a054)) (.fork (leaf 0x13224444809) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfbdf03de)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646b859)) (.fork (leaf 0x1ca1b434865) (leaf 0x139842))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11a804)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xecdd2254)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1da1c43684d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x123896)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xda19416825)) (.fork (leaf 0x16626c49883) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1328b4)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 21 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee3646b897)) (.fork (leaf 0xd619c31823) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3946a8c5)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x14c691520))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xe65c5388)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xcbd9031e)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x19222424809)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1025fd260)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1a433847) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbcd722e2)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1021fc2f83f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf45e1258)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdbdb024a)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde19c27847)) (.fork (leaf 0x1ae27c4b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10d613424)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xce19431823) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da394568a5)) (leaf 0x13a26c4681d))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf21d432855) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe35bf37c)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2023846e8d9)) (.fork (leaf 0x1d21a433829) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc7d8830e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1962ac45883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xff5f725e)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ca19422825) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb7d68236)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf05d9256)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3382f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124898)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa2744c895) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ae0e264)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea19431845) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea3cc728e3)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1298a2)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a4728c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x140850))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x122814)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xba1540e815)) (.fork (leaf 0x14224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x131832)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc0d7a2f2)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x5)) (.fork (leaf 0x20220438841) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf85e925a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1e61ec39853) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12689c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110619268)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c69893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1be35c4f897)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xea1cc32855) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe25bd24e)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21a433849) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc658523e)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x19226444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12f82e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ca1d436865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb5d64234)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee5d53a8)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1da1b43284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4246)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2744a893) (leaf 0x154878))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x109e0c264)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xd219431845) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39867) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe75c738c)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da39462865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xcdd94242)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xda1341680d)) (.fork (leaf 0x15e27c4888f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1035ff260)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde19c23827) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11d88a)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x2022043e879) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12d82a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61d439853) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb224a)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xba16c2a853)) (.fork (leaf 0x1b22644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10e615428)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe619431843) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac578ab)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e638c698b3)) (.fork (leaf 0xfa1d432835) (leaf 0x1458da))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x128820)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d21a432849) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc9d8c240)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x19a2744688b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1005f93f0)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x104a07) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf25dd256)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac2782f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd95ab248)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44a815) (leaf 0x185703604))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10c611266)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 22 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ca19431845) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xb1d5c2b6)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xeadce252)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac718cb)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd1d9c244)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13e25c0f817)) (.fork (leaf 0x340580a012223846010) (leaf 0x152874))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x105e04406)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe21a433865) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc2d7e23c)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x4e01c)) (.fork (leaf 0x18622c41803) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea15429815) (leaf 0xfadee25c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xdfdb824c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x1762744d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11161b268)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 9 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x222444789969f8314d44c14fb790723eda7dfc86d10ca265a7dec3e7079a3eee1b4836b1e093ee67d388191f6f20f47854fb58c6e25fa7d9c0e301ca3c227d8c951128214127d7c7f30fee3c1a7d6c983041a27341044f638bb63d8c7d5c3e712fd3ea604889829f4f261c40a8ef910313e967ce8fa386c20d747824fa192fe0fc403d80be9f3f14cc4c14f9d85ca3d827cdc36706ca3c127ccc33b06823c227cbcdf11c013d5e7ab8c529f2b3d5c6284f939eae313a7c8cf5718993e3e7ab8c4a9d773aec5b64f8d9d762daa7c5cebb16d13e2675d8b669f0f3aec5b24f319e622d7a7c2cf3116b93e0e7988b5a9f033cc45ac4f7f9e622d5a79acf3516813df679a8b3e9ef73cd459e4f799e6a2cea7bbcf3516713dd67a38b309e6f3cdc56f4f739e6e2b727b8cf3715b53dbe79b8ad89e873d0c55f4f3d9e7a2aba7b6cf3d15593cfe79f8aa09e673cfc54f4f2f95223cbc7998a829ed73cbc53f4f6992fa1e927b3c9790f3d3d964be86829ec7177c2ed8f5c9ec30f7c1e64f5f8c1a25ac3a84f5d92fe00f405f4f5b8dea19ec3614e559caa3c127acc0d913013d5e6238f1318913d564c080d51c46036a7a9c07b00e13d4645388a91e0d3d3e0be86c49e9b0c3c71683169e971b0c50186c09e532adc55c8f2b8bba022c4c34f398bd2262279acb351e222cda798cb5316aa3cb609a89829e772d0c4e48b449e832dbc34d8b709d772d8478c8b629e932c8458f8af513822bda7a3cae31e8e3d1479b8b1b1e922b3c56f8aef1e8e3cdc7a18b1b1e922c745818b0515ea2bdc5758add1d762b327a4cb0d16162b144df8ac69e8f3d1c7a48f3715c23d145698f4115863cf455a8f3b1e5a3cc479a8f391e563ca46ff8dfd14893ca67948a529e573cac5304f399e7229aa79acf3514f13cc67988a889e5b3cb454c4f3b9e762a9a7a4cae315e53d1e79b8f451e862c1c5848af515ee2b8c5778adf15a23aee55f8ab713722ae2797cf2f14da3c345374f2f9e5e29c279bcad51e2e2b5a7a2cf431e822b027a1cf431e8a3cdc7998f2f15262a545468a81150629f45388ebb14dd3d1679f8aa29e873cf45584f419e823cfc79d8aa49e833cf45594f3f95363c5454e4f3d95523c3c5554f3b9e5a3cdc54b4f2d9e623cb45434f319e6a3cc453b4f359e723cd45344f399e723cec6fe8dfb14853cee7948a509e733cac52f4f379e5a3ccc5424f2d9e623cb453a4f319e6a3cc45334f359e6a3cdc6fd8df914813cde7948a4e9e6b3cac52e4f339e5a3cbc5394f2d9e623cb45324f319e623ccc6fc8df7147d3cce7948a4c9e633cac52d4f2f9e5a298c7978f311bea37cc51d4f319e522922797cf2b14ad3cb67968f2f1bee37d451e4f2f9e52292a796ca591e5725ec52a4f2992ee291a793c0091402002a792c00913fe002a791c00913fa002a790c00913f6002a78fc00913ea002a78ec00913be002a78dc005134e001a78cc005134a001a78bc0051346001a78ac0051342001a789c001133e000a788c001133a000a787c0011336000a786c0011332000a785c97d12f2264a784c97b12ee2642783c97912fa263a782c97712f62632781c95900153c06484800a9dff22640054efd912e002a77dc7b3000d3be63d880069def1ebc0034ef58f5a001a779c7ab000d3bc63c680029ddf1e2c0014eed8f12000a775c78500153ba634880069dcf1a3c0034ee58d1a001a771c68b000d3b8634480069dbf1a1c0034edd8cda000a76dc66b00053b6633480029daf17bc0034ed58bda001a769c5eb000d3b462e380029d9f17140014ecd8b86000a765c5c100053b262de80069d8f16ec0034ec58b72001a761c5b7000d3b062da80069d7f165c0014ebd8b2a000a75dc59300053ae6003859100093ade003858f00093ad6003858d00093ace003858b00093ac6003858900093abe003858700093ab6001858500013aae001858300013aa6001858100013a9e001857f00013a96001857d00013a8e001857b00013a86004857900153a7e004857700153a76004857500153a6e004857300153a66004857100153a5e004856f00153a56004856d00153a4e004856b00153a462b380089d1f158c0044e8d8ac20022745c53d00113a2629d80089d0f10340044e8588160022741c2d700093a0616a80049cff0b4c0024e7d85a2001273dc2cf000939e616680049cef0b2c0024e7585560002739c2a9000139c615380009cdf0a8c0044e6d85420022735c29f001139a614e80089ccf051c0024e65828a0012731c143000939860a080049cbf04fc0024e5d827a001272dc13b0009396609c80049caf04dc0024e55821a0002729c10b0001394608480009c9f02ac0024e4d81520012725c0a70009392605280049c8f028c0024e4581420012721c09f0009390604e80049c7f026c0024e3d8132001271dc06f000138e603680009c6f01ac0004e3580d20002719c065000938c603180049c5f01840024e2d80be0012715c05d000938a602d80049c4f01640024e2580ae0012711c0550009388602980049c3f00a40004e1d804e000270dc025000138660028023000d385e0028021000d3856002801f000d384e002801d000d3846002801b000d383e0028019000d383600080170005382e00080150005382600080130005381e000801100053816000800f0005380e000800d0005) (ReplayFast.packedGroup 6 0x43d6787836121e94526684883f1a15451e04889891122260273ec30f1cfa0c428a2cfa307c60f4a8a1c77b0b5e1bca8a0cf1b1e1144fe6169113185544f66008bdd17c944ee4c588c9119a249289cc0bf12fd3d7618b89ab06253eae7d58f5ca26f3eec2835135857a261a899c983041643f423d8e41214d44c62aa825ea25f24ec49a8996a25b174c2ea85cf130e25fc1f180bea25725044a28987057a116a894c3d113d60f2a893c98505ba0ffc8655125857a148c22d5123907620dc4cb51218fea1fe47e2cfc51315447e15c848308bd44764bf80c71356030a88dc92922331fd44c351179306083c10551158d3e1a947835113851e260a888c26d04ad3cbe0aa82569e8f048c8454f75875220fc4c34f738b663cde19989849e6b1acc35a8f069e633c342cc4ebb8d5e1aa47834f3b996e0d3c65c510da21a3cec75d8f311efa2d4479a8f3715c63dcc5758f751e922bfa79bcf751e923cdc5818b191e8e2cca79dcf4116f544365c68b8b221a3cec5be510d9efa2d347c28f8d1e7f3d045bc4f7d9efa3cfc79e8b19221a3cdc5824f3f965e3cf458a8b0b161a2cb459089c3163d3cf68868b0115c6443e7b88ae6a21b3dc47b98aec9ee33dc4886910f1e7a3cfc8858f2ea21f3ca455e510da1f22b2a885d10b13022a342d98a8aa2172a2c8418a8ca21330e478e8c3aa20f31cc78d8c74a20b32041748c82a207440c4c08d3d080634fa881cd3d207234fa7a1cd95099e365a80dd01b1b82144c6df501ba036262a880cde11e4a378a7a2cde91e4e37aa79bcf7315e23cdc87c8f45159d3dce7b991011e523d0a880d0f915993ca655b8f2912fe021c55c50ff930a319c1648c64a1fb080c4c150fb97e208cc5f950f9958a3fbc56350f7963e2c8433186611e1543d603e8070a1e71e6c40e50f18b461b12877c87f10f2265a875cf1305c643aa876c95d11e62362875c2b3055943a644e88ef11b9439e2fa859d0b3143963ff85d10b91438e2f985f51e0d43866bd848d1af9437e4c390dd145e206a86ec813130d3b863758ee10dd9436e1ad83551e1143664c1812d2131435e4c58923145e24aa86ac20d1305434e46c8a1f11c14346281898aa19f260430690cd8ef6190a865c9851f323c24864c0451fed431e44f88a11e0d3b4e4c086471da643163288f0aa1870ffc1e750c1836e06e47824e83862e3d34231845b1d06398478450bf8ab20f3a85ec4b30976265285dc63512fd42e64dd81eaa16f084408d81eca16b1d7c06150b39f663c24858c037019142be28d821503d142b60988202a15706e403850a9842206dc08881eca14f120c2428f08a14b26141998337136240e44c050a38fd61fbc78550a1930e1e7443587fb127a426a84fc9871032289c40d4ed39302191c7698642a13b3e64188509b902a261a7fec989106a3ff441550998422082a84bc2030412396484ac2131e11424e47a88f7057a0c3a848c085017d423e3828996a11b23b43dc88d8a117079c4da81eaa11304747ff5087890a047422f5085890a0474230508380a22612840c6650cce265a83fc5d10c5d3fe64078ff8a0fb1edc783507b8bf2218a80dcdbf1b82406c4a18986a0f32f1c3948737124941de3788a090ddd41d642488451e1540f63bd903ca0e71ee445388d8a0e3148c1cc506f905e2622836c331130941ae5d38bbca0d32fc410b8bf2a0cf20d4507882ea0cb03744c05063903a261a830c6f50d2619c4360505f8a3207aa76cc6530e161e1a76dcedb1db1417633c866ea0b71b5436d86bea0a71fa482950599b523c846d550058ebe1dcc802905793ba095a82ac9810516037a7feced51ff9402e144900aa0a7195444d50518526037a827c0df1301413678587971039412e4c089bd01b141264938a231259411e1e789ef07953ce634c88dc9fdf3fbc79c8980a08b336c67750439a923c7c6a5503b9b9640ea820c9810522036281fc9f10a0940f63af85f712d21a8c8098750a03340646ea503ba032374a81cc895131140de36586d90d893fee2098ffaa06740cc324503584b2276c12a50339412192a818c75f0d4640be35f8ee50d7940b6351896911bd40ae4c284db066540a62f985c8a04f14542814ffb931614cc7fd502591ba28e446d50238d7e408637b86fb132d4076790901ca03f35ec2438d7ca03b12c423f84d109d1406e6df85251b8140666e78f231ba1405e4f983d2a02b20247a8500fa01e2602809c7210e3e3c1a804c809201140464b28974a01f190c5088644a00f401c4bf500d8bfa18ba805c1cb04a93b6676c86bca013201c78350078c5e284431650058ee63f42801c6bd14321aea800c95312aa265a7ffc45f13ca11827fdc98b03763fea7fecefb1e153fa64bf875f1fd13ee67dc89869ff714442824ff9901a3c1a7fbc9851fe6279c1984ff592de1eec46d4ff3866a26127f8cf230a7d3fbe04989829fdb0a4412e4feb8ebe1a8c7f34fe992fe21d4301862e9fcf169c47a86bc9fcb0b8416d8f049fc702242ef89869fc3116c2318e6109063c2277ac82b1dea20c27efcf110e3619dc3374fdd826611ca7edc98b0e363f664a089249faf1c2c3888fb69fab099c0e0825a9fa73c4433b869f0cdd3f460da825c9f9f257c49d890312e53f363b2876b132d3f2e4a0894507313f264bf808504ce030a7e3c63312fd3f1629984fc9f87)) (q (ReplayFast.packedGroup 6 0x3c7476c526f9e1e01ec0e48070a05320242e78f0f0e3a179c814526d8ed63c9443f8903129a25ca80dc7830d0944064b887a69e87102404b4f718abe08da7becf7d1ee143e67be8b1121f23d0c5934f879efa3e1c8808b12a0b3416480d5239a472406a91ed059247949ae91c923ca4d335e46c352679aee361a932cd791b09498e6bb8d84a4c3357c6b6525f9abe35aa92ecd2d1e65496e6838d1ca4b3341468e52579a0e346a92acd051a35494e66d8cf0a4a332cc664524f996a332a926cf79193d3d5e60b8f56a49730647ab524997da300a923cbef180949165e28bd6a21b44345da5243a21a2eca7b8cb111f0d3df67be8f7115d13df65728afc9f2f37647cb4f7b9bae3e5a7c2cdd91bb93e366eb8ddca48349045ce4f3fa4822e6a886d241221a2e7a7c4cf89170949069208f3f1f1a3e147bd8f7d169d49067c48b88a47f3e245c34f979bb63e5a80ccdcd2031406e6de901aa47b36ec80d51599b72456291dcdb722b141666c99058a473364482c510b9b1e442a881cd8d22153dae6c58f6a9e6734ec7994f6d9a723db2821cd372086440c6a15043a086353a91bcd0d246b33dc919cce124633344917ccbb227f329487fd10519213de66318f789f0331847c04f8398be3e0a883cc5b1f1544167c79105220e316487f8c68a20f441c63b5105a20a32127abcc291ead3e566138f949f2730947c9510998423e427c7d22d1f1e442460f913f185d44268848c3ca45b3024915cbf524532f7c913cbc9244b2eec911cba51eef2e447bfcf4116fd3e1e59290f89e833d0c7a08f871efe2d1c5918f769e833d045b94f43961e44065728af89edf29f47b74f4594f63dba7cbcf971e8a44046f34f459e8a37ba7cbcf971e8644046f24f439e8a37b282cd0591b4e3d0c6ce5059a0b236c2885d10b1b4a3d0c6cd510ba0b236ba7b5cf6b1b463d0c6cc4f6ba0b236b2799cf332206351a799d0431aa53db67b691031a893db68218d509e533ca48818d409e53410c6a64f799ef23ca487f8c709e53441c63f4f79a20a32327c0cf811ef243fc6374f79a20e31f27c0d10519153e0e7c18f8121fe31b27c0d10718f53e0e8828c889f173e2c7c190ff18d53e0e8838c789f1744146434f579eae3e2c89f8c369f1744246224f959f2a3e2c89f8c349f1744246214f939f263e2c89f8c329f1744246204f919f223e2c89f8c309f17442461f4f899f123e2c7bd8b4b1f053e267a08b76a1f343e47c48f811ef22d2287ccf4116e93dbe7b790f91e523db47998f6b221548862d4803d12fd487e69983e91a6140e681c8981080e2612847c83b106e423c7db511b8a22149c291911aa12f425c4c150ab9e1e0244855521d84ca04840f5521b9e1e17342e452199e1e01e40385135927e25144a0913508c5485e46f84e5130948567888417022e043a878c6f921e1484e787809100e144ae49f912aa1cb3c3c2f990e4a173084408d90b9216d48464c189572159439e78690e6a0bb3c4482e520f9e1e42aa844c485211142664c181292131483678982b3082a0ab2808cf1102b204bc0874f279e4e404283fc97f0bf641fa905cf0f20513f764ab8fdd130548268898298a40f099c7e8520589aa3c84244834709d1480e4c08e2f1c4a037a900c97f0c6228347da51ff84ae274412d51fd9e3212140958199023a05228fdc5d91e2e1cf442685f0a0cb262c28289f30a01412e8259064a0f341e44c54ef59dea26228fccf17015947de282898aa3eb13f44c551f39e3a1e1a8f8c399130d47be789878ea3db3c8c4ad51eb9e361ed28f4cf250ac9479e061897ea3cb18bc4bf51e38c5a25fa8f0c63112fd477e78b85f0a3bb206c4c351db906626228ecc82d1311475e41a8988a3ab205c4c351d39fde25ec04a51d19e260ab28e7c819130d473678a85bea3973c7c44d51c99e22043a8e3c397130d47161cd8986a3870e744c351c19e3e103a8dfcf0f00e146f6063897ea37702fc4bf51b9818225fa8dbc0c512fd46d6786802aa3673c6c16c51b19e3205228d7cf2109d146b678a80669ecb3cb47b251ab9e2219ba8d4c2071305469e1048982a34b08144c151a39e3a0a928d0c20b1305467e1978984a33b3c944b9519b866e26128ccc32d1309465e4188988a32b20ac4c45193924e262a8c8c92b1315463e491898aa31b24b44c5518b9252262a8c4c9251315461e06b8980a30b03544c0518389fe262a8c0c649130145fe78785c8a2fb19344c0517b8c8626028bcc64b130145de3228980a2eb191c4c051739e4e15a2887c489091e26528b8c69911ea1b0279ec6fb11f61b027bdcf7b1e7a2ca45958b21163e3d248b88f3d16523d2458f8b211656195c5868b1115f62b8c887517192fe03ac5858b1115f62b8c8874f3d9e7a45c48b98f3d15c6443c57e8ae51ede43e47948f6d1e66442c7b58a7b135a29f28b9cf3d15ee2bec571910ea2e32bd457d8ae3221d45be0da916d8516097a83acd0920ea342a8b5c3ed10d60f3a8b4c7131f6d459e5d086fd1745459620e8f04a2c73c9c2a68568a2c3036c4c0515f909621344cb515d9c623c228adc8df1452235a885d10b151d406e80d8dc4a2b3406c6e14f3d9e7a2c5a794cf29157543e687c8ac8a2af0b744c25155837e43d28a9cd9f09ca36828a8c1e9139607b28a7c4e109aa26528a6c79d1039452e65b83431971) (q (ReplayFast.packedGroup 6 0xd0401b8314a80715744b491fea8030b8c1738f04a7ff261c0428523238d4ff613391fea7f7053c88853f99642195c58f4f9d8ab23e729fbc77b0de54fd69418f070f2a22d29f9c59d27e31da435e53ef8516096a9f6cf6f1e8a3dfc8b3906aa7d722744b3918ca7d30cf419f8994a7cf3e64162919aa7cb0214043909aa7c725fc8dc89b5236d4d1e9a38988a7c316b42cd8f30a7bf01fc10981eca7b704849ed53dd92fe00ec1f89090a7b700ec2668184a7b31c644c181cd051209729ebc985229633129ead14b19814f2e80c923b20764f2a9e9c5110382422a886c8f526114f262ae855521ad4f46133855523fd490e7a2924327a22e3c9a893c922194f4679f910ca6a34d445be53cf9aaa4ad46ab4f459686048c5a25153a2a626127b7cf6f24423d129e6d37f12fd4f2e6ef8f96a7933e2492052e7a5ce261a9e3ce3f1c7a479a9e2c15327414f0e0aa93c189b612ba9dfc60b277b16c495c53bb92fe09b401791baa773136c23953b782a64e729dac38306ee46ea9d9c043005a46d29d8c8bb11723c2a9d7c15d02be23629d6cf071d764eae30585b11e614ea659080eb163d4e9e1f183d6a74b181c3058f06a7471be4983c699260d4e86025939ca73f3be477991d6a73b00bc8da4ec3a3023b0c8bd52f39dee4bca9cdca0b23c14e663298655132d4e5e4c382bf272b176c84d5393941a418a9c8c02d008246d29c7c4dd095d4e360ae938b852240d29c4c8ff0cfe400a9c3c4cf222a40929c2c2b527014e0e34c9372a63b3c1c75d868126394e0616391d0a6ff0fcc4428986a6fb00cc8da537b8a12141a9bcc3491e114dde2998506a6eb024493753738dea19ec7ad8a070d894c5e0469316a6e301ec909536f89622652988c28926214db637a8f0aa6d71bdc3765369a03e36029b3c2e705c64cca9b2cd711afd4d8e26490f8a6c34bf428b8ff0a1f314748f44f4999fa344a7becf7d1e9243e29afc44d08f54d7601e85a723754d6e7a2803d1edd4d666609357992e32aa9aacba10e1e2e8a9a9d1e71c5246ea9a8cba103422e8a9a7d30b0d7d4d3684791cb132d4c767a8931ca0cf419c4c4534b8a7214cc992534988ee279c23d5347907a17948cb53459ac635c29a1c911121a2362982d3050d814d067c68f7a9d8b3b14375533f8242079299ec5110a0d4ce64539338a67723d446c4ed7a0c63b5c84d53398f2647ba99bc27304da23d47ad533585e20bac7825333838e07247825331837a06fc782532f99be339a996cc55057e315a97ec48125f93b568eb8ed523294cae3ce88b4a65309c41318994a64f19c48d55325a31628e48c94ec59d8a1bc27f1cfe30bb646ea991cb21163e03f40818f08a64346ac783531ba636260298fc1a9235d4c76783867323554c6e1489184a633340468b531780e646fa98acd171a514c4e1ff8980a623057412a529b809a4a6a987cec71d8245da986c3e307993b2635e8ec90d854c2e47488f3132d4c2688a88d8a60f45c4982ca150d7d4c0e6b38d731b014c061ff83caa5ff3dd478452fd88fe265297dc28b13014be61e889ed07994bde5e78be4a5eb174c8bf52f39df6476a978c5d9103d4bbe2d08f06a5db11fc26b847aa5d7173c8bf52e984aa273c12d5175a2fa283c8ba504d930e3ee47db85d920994b9e7db8f0b0f2e4772972c9810c9e17948c052e38a2a460a970c9870f3a253c84d52df8bce45fa96ec4d3095d4b6e4bf88810b4e4b664bf85db0ed2479296bc2630502096a964c75f25914b564c0828b23094b4e7258e47236d4b4678392c11e614b3e4538f511e6a3cc2966c1cb25114b2e3ac92c98d2a1d42963c97f006a040c8dc52bb8e424aec95c9012a58b041c0828994a587167c79852c18d561a9c78352bf82a23c1295ec28904bd4aee350869d1e0d4ae62d08f30a56f105c20a8f04a56b22ac216898aa5670c444f18314a56324047a652af8d3a4172956c9870f3a3f3a955c97f0bae193c7e352a98eb21a8c3a852a78a4a143c8c552a58bc2486a951c93f23113cae795897ea54314542929188a53f1a8c47788e2a2cb106c8b2509192fe09dc848529d8242133415e912513ee116294dc02f029a46d294cc1cb13054a5e4bf827700f246ea94ac03325194a4e21584291e094a460cc819d1e114a3e04291f0a51b0af4266830ea517143c2835289851209b40a5825ea41f01e49075287931624f444e9188a50b18148bf528391462294783528190e20fcc4c34fcf930e21ac84d4f2590e63c943b58fcea4ff25fc8de89b7237149f604091e69e53356469a8f28a4f7343c6905279a1fe33fa93bcce319fd49d66718cf8a4e732f46694f53a20a329a912cc93194d441e6498caca2134424883522d97ee302a7c7cbf71821488e9118be09f172f2c5f04f9197962f9a7bbcf7717793d067a08b98a27f2e045cc522f9e822e4a918cb81172548de91a92371a4548d691992351a2148ce87f923319f543fe87f923119c943fe87f922f19a943fe87f913f197d43fe88290ff195144168828f911f163e3c62e5105a20a32527c8d22b1f2248b4611522ba45248ac6065229a44e48a45fc5227a446489c5f15223a44648945e652239eee488c5df4f779efe3ddc5d44f7f9e823dfc5ca4f9b9e1e38247cd8f529e833e1c7a08b82a4e338147018f0d00963f94015505390fa3c7c8294ed98ece) (ReplayFast.packedGroup 6 0x25048c955218b4e4884187551f87fa153c1ea551d8fea262aa8dc59d28b1544e16e8984aa33250499254298b6250a2a16c5b12859545e789898306e60e34a8b898906e639347218e4f1c920ebc1c6838507560e8c1c495031e26482c7d6911313060a2c4c0898505020a348df87f52a3215542ae85590a9208ec4ca914f29d6479c4a0871b2a26229c8c690d30a7246a409893352a362604a278829201e0cfc7b9551ba672133ca8a551986e639347218e4f1c920e341c2950325f22612a8bc98b0a664beaa8ad3e9062d544e78385b12955482e4c189890fee3b342f391971f5a14e4905898525f61c740f4823b25f1482e4c487f72416260c1458faca41726042f3920b1f914bee4c5855521a13b364c1898105163eb2905c5d124154a2e992898a9e2706d44c15503aa063c4c2aa8983039614cc209928a9e27260c0da898313121fc47898ed11d9a51aca8889809e27260c4c58f131ea2182c97d8fac9e27260c4c5896713121fc478989830bf226041458fac9e2725fca84926f236e25047ed803d231a14e40188f12aa230a2c7d6550f929a4672a86c681264d542e22e84630246133c35e537783964ddaa84c26703d1540ea81886f2811540e4c487f110c6259c4c5855d0382540aa83c41f08423c12789c983234e46a41458981275a3c4c0988f04aa0b0ffc1eb55039316460c4fc90d0aa03260414583ff22c153fe13281e8a9fb488435e54fba18e434a90fd21f24bd53e684a9480a9c353844c49149130d5356a6a89b120a953de4c091611362413aa7ace3d1c8207a2a79c97f00fe4472a78cd1329df511c6929042a9db03bc32b8980a08326040279040a9d7392472781e8a9d339cc78254e79c8a392c0f454e59c2e383c4c1828b212d538e4bf8fc7140642ea9b6c6f926d945a63e2831727d226129aacba117464d548b454e19a120ebc68554df9c2e38545908b1f264603bc4bf93f9130153764a5919ca62b340498a8f6ca4f749ec9e7507d8f7a41f2a6dc86f10c54e2ea1a938aa9b30f7c4c354d7890a04b49a454d593020a2c8b054d3829e054c7825419a83225fa97acfaf25e9534697e80fb0202429aa67c5a70ee61af2740ce811e1153360f28e4703d5532e5f28bfaa7e3169c9f854c98a4602140f7544d92fe2bdca265303a206511498154c79c4646e2a62c19d03094e564a093949e4f1e04793509584224252a61c35f0a2a141a73dc4731cf611eaa60c905120e448aa5fc98b0a6606ec83254bd9002201478354bb86ca52e615882db270152de018830ea21f039c074910f1f654dbe25a936ea96b06d48575033a0662602a59d1b51e0952c634b859d1e6152be2498994a95b25fc43a85a723c152ae34b90e6a83f2fc4a0f8bf2a9530c4c4f08310a917522c7f854a7896e4272a52c1b103662652a51d4451acd428604290a0a9434ec4a4fc131269152762eb8f0aa93718443078f06a93302147958fcea92f3fbc8ca5495930e0fc404291c4a927011482554918eb6176c8f24f2b810e3caaa47d3b11e2a3c22a46c719128224baa45c83f1311427616f909ca91300dc9f1548782320792a42c9870f2a24f48315483857a3a0aa40c983234226f48d4547f84ee0792a3ec34d132951ee3e09012a8f309f40f25477806e0c42a3ac03d200551ce01b8f08a8e3039c8d14fe992fe169c7f4546f9eb238fc8c2546d87c60d8c97c546b8c0e4b7aa34c98b0a722624401918aa8cf46ec72291b8a6d71de49b552dd89624b72862c64f21893f2e15e8fcaa8cb0af425b830ea8c7079472f81e8a8c30adc18b545f81ce03a44ca545d8222516e09391c8a8b319fc47786bca8af1dec9655455a2260a2c8c054538ab6154c8c454519c9639140f1544f85922612a26cf7d1f0e4ea4585544b8a224dda794cfa3261949762aa9286a47321f44438996a45f261c4a09396a727261c9c991d4a6b73d145c7897f26b62bdc917916720d5454e8a99238a43f487c92e53cfa79e487c7944f6ba2a63daa821d21f208548fe7a2923ea2134cb488451059e8a4cb47b7910519593e0e9968f829f034cb47c0524da65a493279fcf451e7d3e267a28f889e833dbc7a28f40a4833d1492050ff9ede4cb47a290ff19f13d4e7b78f45265a3d4a911cf451ede488a913cf451ede489a919cf6f265a3d1491954499ede3d14917522b9e8a3dbc91552299ede3d149148c0a9eef3d147b78f769eff3d147b78f7e9f0f3d147b78f869efb3d147b78f7ca48b490c92252799e8a4cb47b79278a4d7454c9355059a2a6416291ed1532479442e8a9910aa207454c8815261a79e498292fd3cf24bd3db690f8f6c9e67487c6978f32a88f4f3c6ad5445a79e3572a21c8872339510629b84d908020a542a59172a87f17ec2ff8f50a87b04c48e4543b8516481aa1cc75b283550de78490a705761172a1ac15902b63c12a19c97f07ce4d4aa18cf09214e0ae422e542f82664682a16c5f50d5e3cc2a15c9871e0e50543c9909aa85317d435792c2a84f05840b18f04a84b41a45ff542391ca23ac4cb542193023acc2d78ed2a82343c42d186f92821507e39f873b1e1550760258f04a8371dec3568750a83346dc4d491e6a82f475451291cea82b1ff43ff8f06a8271b14a08ca170d7d503e4bf83e7281b00c48dd539590de4e52a05c031256550264bf82672239501e16491d6a80b)))) (q (q (ReplayFast.packedGroup 6 0x572e9b6867f1e9557264b595c78e32515aa47c495291d5716a7394f2ab8701fc06455c1907e46ca8d3c9830516469c72c90fcab7f08440f555bd83d6079ca9c8f2b23c956ee7308462ab73179c8bd549da93a3ee2aaec98710725572adbc6f50d8156d672591a6a9cb023ca7255b3842a083c4ca55b19c1a381c7dd55af82461d9437b8f4eab5b023ca7b55ab8bc6486aad4c983042204b4a4055a789b6485aad2c985233626c479b55a38e361c7478350a3996e428c65c55a1930a138c0279198ab3f25fc133959d92fe038ca79559baa76128c46f52ab9316557c8c7555592fe555450192aaab3326041ff804b236a02c47ac5241983a54e460d5261a4c24904acb8b96a48349045d7559797422e8c4eb8b8eab2b17fc9615593a5064c82ac8c26502aa45baac7c6590cb63c2a735c1e51cd6079aac6c1b7084e50f2ac5c08504ee56260f2958793b2078aac2c97f04ce519aac1c2c323a156060ab93a0aaff18143048f06aafb261402783ff233155ee0cf819b132955e644e9013125d55de4c49195145a4762abac85d05d20f328fccf09212a020ca75d4e729d653d48fc557391c2287446b557187be0af47a6556f84da415e82b8258aadb0fa48e7556b87fe4cd482352bd836a4af2ab4c5f70ea1559e6898d15229233d493a55658dea19f43615563912240e41e74e6383d653347318f98a10716cc8418980aac302140f2555f90162622aaec79b272555467539550aab70f944ca555984ce095aaabc11f08b155564bf85d70c9e42eaaa9c1eb137607b2aa8d11521cd553e03c9426a61323bc9845247a48e2f745f4554d90d61fec431554b8f862362aa4c2672a8f070412f554583964fbaaa1c527127a52fa7c1c6050c123d42808c119202151165858ae31ef945a63dd91689e673ccca22525f9e66497a7c9cf931f053cfe79f8baea4c349045d85445a88a4982aa0d4451ad13de68218d0f1a4d48de9e7932d1ede3d1491b4f819f024cb47bc8ca0aa7f3e0464e54479f02326a821d043288d3db66958f6c9e9f48847a7553d8a72260aa9dc4e5130954e613e877312fd4fd649e93f4aa2f382ca8b52f59d524bd2a1cc5f728714e1e25b9386aa6f1564133815d257951ae3f885d328d54e16175835d270952363fd948ca51f261c291928e9e4f241c79354958a4e525292ec55d24b951a62999468a85f260c29c942ea77f1a5c9df53eba7d6262aa10ceb128414f6e13b93daaa6b10549c253398f724ce2966c555259954ce38b85d3250952be4bf83e31f913e6e7018f9aaa4b0bb4a9254298f7e50a2a5dc429297552ae2d894aaa1c335ec6be90e1295d505ea0b8986a6c70fbc9b151ab8e2a19dc34e91aa9ecf0afc7b3513fa47e44fa93ed27d12fd4c96992898aa41726040479160a9ab0dcc7268e43070a2624a6a9039241654cc1249161112226141e982eb05e24cc2a99d4d5207226241c28e4f1c860dcca8889811122261416e83d2aa631e5440f552f8f764bec8b45511aa22260a905d4d513120e147218e4d06e6482aa96c28b130554ae38e871b27e71f0c3e08f06a417482c44889852a02260a905d2f913094bee26484c1132954a64a0918aa79310942138f04a9fb1c648c44ecda3a23c12a46c96b2919540e49e898aaa4b10949c054d5930606d47268e49070a5354a9291e72a060ba44c1898907120e341d783a30756393c7218373237e3b34a758fad051a0a04a7e898b0fea40a49e4855d0a92092c4ca94b1130a54a44c28f0d1e0e1ee49f484c1062d54a6a94898b128226243fa898302624bec8d492b51d1d4bee4c4898b0fea52c44a08983287a04c409191a90a72463497d88bf11a2227490593f2aa533c1495b9380a7930ba41e655239a523db2747c539231952c64c588a91fb553f62aa83ccaa4b540ca6a82e9070a393c72183732a4a3eb411f83ccaa4b08ec1e652fb93123ebc7838eef23ad53564c1950313120e241c2838d075e0e8c1d58e491c9e390c72683730fe228ac3e287c30f822614a6a92fb039614cc7d6828d05025494a7e94b10476179c2e9946b21a2246c8cb54fda9fa150c9b154fd8f7626542609168a9631f0c3e08f070f7626143e294b10eda445433b94fd0eda09c4747897f10de176ca909006a96309bca58519382b653fe02691b4a9631eec4ca84c522d154661348261132953f64ca93e922d20c5426394fca5f726244c187f107120e141c6898b25f6262c4c4898329aa1fc4a8c85392962260c2f39500a96352c40e1871d29fe469aa58d0e5281154664c491970bce540297dcf071ea23f6c0da8fad2a4b06d4a7fc28d29fd5356a6a8980aa3f25fc01891b6aa273d448c75517a5264e02905c4c308fe118a789c89d127a4632a81c3731c9a390c7278e4907560e8c1d7838d070a0e24a8189891e26482ca8b95131d9a2614a8f9525071a16c497d8373070a260ca8c85b10bea52c2a8cc97f23ce4c342aa823b1316469c3fa85392a314beea8494ab12fd5496a9294ffaa1225fc0f481e729fe09a413582610246265434c8fe727d20c5418b9221098e400aa92c983131254944c189890fe64bec29c89890fe6475c77885332326262a97dd2fb1ea2250497c85550aba4622a92cf072a4a548c29c93c925f1549697d87f51ea254947ed855d25f1549e95b93851e0954962aa92f8aa4722a4299898aa327) (q (ReplayFast.packedGroup 6 0x5c260da8519042a4872b83c2dd2ab64fa418a551585ba5452b82d3592d655c0e18b89af06294cf6a83933ca45748ac8845701893e128478453b19af64ec46be56ff8dea19f436056fd8c0a4a92b7dc03124e15be601891b4adef099c8b756f59f6653dab79c86b0f76218ab78c94d1292265a939cf072a67179ca994f539ea6452c93956ef87d647a2b76d22524e55bae41e9416add30f9c18756e792ce3f62a7ec98b128253f2a96c1c32a5a0952ae3c9692b8d5b960478f08a69f40849a756e385160952b70c5a30ca24802b6fc1b513055b762d388f5205d5b6e34c88ef2ac95b6626d8984adaf0f7ca4156d58dea19ec36256d3a18a4802a5bc3e7296d5b4637c85a30d7d5b1e5c796c69d8f3b1c7e3535999462614647914b26b15b3e9bf886f07995b1ea2496c6ad9b3edc2eb909ead974dfc43783cead930a0412f52e18bb64b82b35d66b1e114d0682c915926815b1e8b3906aa7ab328c4c28c9919564f52b62c20f21a95b0e3ce909aad835574a4e56bf8e061c24785558d822a5632b5ec79527255aee29c8533231959a65f8966917e545f686294210b5e283c8be56b9a7e65ade4488862ad6b3fbc86a52e393160d7c9715019825a46c2b50c8d311aa4622b36d66d2d423f1a91ac88128553d1638d871d28553dbe295937aa65b3d4c9395341acee40ec9a0523ba47640ea9e7c98b0a1214ac8fb50438a12142c4ca56658a4e24f422d544d95c65132b3ad6752cca2b8c8215237acea2b8cb329236a48359d4571966524824f3c9968f6f1e8a48d4690535b95c659949ad53edacca2b8c9f65273acea49ca882d66515c649048825253acea494a822d67520893d065718f40a1ff59d45719665248243fa7a9cae32cca3d4a911cae32cca488a913cae32cca489a919d6752cca2b8c9209232a8932b8ca24522b95c65994915522995c659949144f7795c659947bb4f7f95c63dfa7becae31ef941aeb32906aa48b59949225243acca490c5e28bd8a4f359d4b328ae3248249e2b3bd677203140eeb3b903aad6759d466b56b1acca2f0ab57d66517815ab6b3a8cd8ac8f149c2889188ad575aacb238316ad5722042d591e4a5c3220497056a98646412ab23d37f2c8d5a9e1ff83caaa2b556ca8a56a59e0a5a8e0199270a30f023c8c356a1a6fe0c3ab4fc28701da482a8e4c12523915a764b686030ea13a2622d8e8908bd4f2eb3b923d27955a6e9999288ad3341a45ed53b1aba23c5c9d856979e3a2652b4acf1b26d9574eb4895d2ad2723bc35188d8ad2324f40428986ad1f262c3fd92869f1f3e3c7c9568d899e2362b45c98b127e53f2b44c9e906195a1e08c95d4ad0b4a4c283568391da227446c4e819c9a38c474056819f324acab3fc5a51e1559f6266830cacf7262c3fd9528acf30484aea56779b8e54f46e45675999a59d466689890ff2333ab3ac98706c6333a89ecbeb227948464c083ff05164b540258f0526664842778d44f1de23da2b39cf2d2a7a4d22b38c8f5205959be960877b0ea159b67e38a051f694c4e2fb9313208d59ae1118982acd308c41168f08accf261c3f8886f239d59965db81c3177150964c18bdd17d25092b31c98b0a1e0d7c8c1566187ce0f32b2fc4631396117ab2ed09522a1596e1f3962cacb301fc8a8565780720d04a54565580724272b29c55d0aaa4632981cd1726055946a518d72ac9f4884187564d87e252dab21c3f12c854afe0ab92beac9742e4b205649a45a4422a53cf09006e529ab23c03f23c9591615e8316ac8700dc18c5641a12a3c2404181ecac7f0af422c563d829609b49ec563b85164ba2b1cc51103d558de3fa8988ac6b1564988563382b2056c7dd563196422c7c32f865d132d58be1ff83ceac5b0ffc1e9562b95c6260458693a91efd47664c4906f14624762b14cf07297a47bab13c36d07955366aaf88030fea53641e95415a82a261ab12cae313022c2c9fc8f7eac47425486a4f8795c63e1ca26562197a22f949bc561fa88e32ba86ec9871102176c86e5303aa464c0ab0ec7b90f7e3c1ab0dcf99044e4fa2b0cc11f03cd3e1e7c38f7d27f22c32b0bcf0f1e0d4efe3de93beac2b3cac04291d4ac273edc41088271d85584646f8a2b11b9583e2aa9558ac1b0fe41ee83cea72b0afc15e9394ac1738a47188312ac13389c7108312ac0f0ae488f89cb08c5556e1ed955aac0b3c2415d8fe0a587180496150db996e436c65c56039f262fec6075601a9de358a7e8c2651fa157d6afa918eabf721bcafd55ff851657f60da825ca38704742428458a72b4e544c34e49a3e239248e155fb8bb6207aafcc9870bb657da90ac1312429410e92090431e8a4cb47b792351a4d3e4e9208f92a46f490491b5109a48244227cad2411f29492e920924a9eaf49047ab4f53a4823d4aafbc9871282426aafaca21231957ce4989398abe317e443a8862abdf3c1408b95eda56e429c7ff55eba2ca12dc25755e990c20f32af3c28904a9579602491b4abc707ec0fb9150abc3099495e4fd993161fec7ec531b9302013c98d55df82420994998807d03c957764c5896b1006463aaedc75b0ea1576608f848508c1575e8a48cf4abab148c0f255d38a4e24fc0f255d1892a125c7845379a0d22feaa47c497291d3cee65b8cb91e764de2ae7c6c5140e1b0a973ceb31d6e4b9aae6c7550ec2265aa4ed49d130d) (ReplayFast.packedGroup 6 0x60c65fd8f94b05f4ad446b57d592d2229c45497d4afef511cbfb582d844a46c2813c97f0bfe409ac15c0f31e1160967c39824b05300ec1f391b8a39740e48e5562b92fe2bdcb1550dd945a4372c13ccc52d59609689f9746b0471e743f350a39e763c5c851582187ba4bf2c0ed81d29395d764c28ca322965d72c0fcfb70e0e448ac0ec7972725606e47090250d5e3d427cbc8812bf15bbe28f96eeacef59dc7cb58198f7625b446d58178eb65a72c0ac96d0c1a5ea2c09c1c30e3247d2bbbd777164160467ca924aaf1f00ecbc756eb8bb25baa8beceb122f9603e6898f6cae3b5c747b6580d851257f2c05c1552add6026a9f8caea64334547b65771aee2428a978c83d25e14b069609320af43175cbd058079642420458f58058bae20f440f558d82a25632c01c60d2b3a26027bdc527127a460a7c6cf8d1ef56006590958f163d5ffe37f8701132d409e4bf88810b3e5242b99d733237d4b8e97189f9204d5ff64fc9182aff70b74a8257f99efa48c2bfbccaf2feb3314b584ecd9f763b32bf9ccf324e95fc61b4836b2ed95fbe7dd8fc4afdb02448df502786be409abf5c03b07ce46eabf4c515010a07a2962cb21258a2c7abf3cfbb07ad445e1409116ad530c7cb5457e5a7ca0792bf1cd031a2d5a662098511297d489e5e392272c925a64914569fad3e4bf2bf0c83d23b55cdead983572e6d5f7e2939392ac37586c11293e8afbb385c84bc08f212d5f6e75a8eaf2939494e7cc8ff6ae83053cba0548f9af6523c6be53cba9763e8478256bf97425afc5d15269aa8235cc80f8d8124d24f2a7c0c5af0dd9405e4379016ab330bc4acc55df9c16380caef560f8382583a808c417037a4042925d24b1f013d5e7ab8f80a49b492c9264f859eae4932b3bd6771f093e36b3b8f8cad5b5ab492957d9ad5a33b2b58d6ad19d53cfe79f96b0a4c34984b584f95982a3e52b57cbad2d5d55e64b49578aa175dfca854f4594423d129d6d3f327594c76ad1931ca16b54e485a5741836e5d02b61d6c3130d5b86b70897eaa5b1c64a9653138c064c4a973ceb925cd57a62ae95e8ab231564ac855c98c1a5722aa8cea32aa14bd675192f4aa2f381ca8b5537836a54da884c2e90f8d461e3b79186aef71504bbd52e1a5c2261a961c7bd25855436349950cab37133cacd4f4f82463d3a9c2c41527094ce63fe93389ed3513c7b4560bac16260ab10d62113055a8e0a996a2a45b48b488453039a024c0abebc1cb2f215f5679a961d11b545864c0945f22c1524e4c080e529255f4e1369790a42701e4909576f96422c7cbb79322a62b33cc98a57d186be0f8c97c57cf808a03cc7ac57cd8a22460abe5cd1719e63402be4c2c123a142ae03e90aaa9bb220ca6e55e182965782914d22922115f1e16e83e72cb627ccb1756abad5625fab80d7011af5461e441950ea9db2604a769186af8b260c0dd81d323415f0e87e8e412341405e1f490172d955aaeb558312af832fec7c7569fad3e2602bdfc35f2f19582e5ee9620ac135824b05904aaf7b22bc4569392ae6f5cdc84a57bba12a5caabdcccf319f95ede78c8fb6a2fb2604759917caf6b0d7c7b057b390f6265abd8c1cb051644c2a48d49112fd57f613295fcaf5f33a46798cfcaf5b17f43008f06af570f8c7d192f8af532244b7957a78fca1f6481251df8bca477abd2c1b52c754cfe288933eaf470c9c1949184af4320f48ee506ba0d63e42bcfc2dd21855e7614581cb25d148b6911906924595e6e41f9416a0f7259c3dd889120f54d068818f6b26815ae643785f92d715e662f390329e933d247b656b399865acabcbc98b1ea25dd2bcad0a726915e4e95a84132ee95e46a69916caf1f0f9c18c578d87be0f4abc5cf05266650f2a21c95d11e21dbca215789a1063cc2bc3c4cd07ce00ec16e90872f0b3e6418c5719a8024df29acd3592e315e0e8438f08af032c840798b1eae732c8458f973926455dfe23189c708b95df62938462aef7132c28583eb04fe47a2bbcc03b099a0f9ca008318aeef2c7cb86c0f52e195dd64c5896929f95dce2ae8555231225044c557719e323ceabb1d76322115dbe78d958eaedb534c12b566b97e22fcc10f966aaed70a4c8c25379a6f2260aa0fcbf117e6507c111821f22815da65f88bf30446087c7cc5767aa8235cabb2d22123c95d8eb91922ca1d7541c8755761991e2614651914b2dd93b1e76391e4aebf0b744c2575d99565cf2badcb21020e2c7abacc28b1fa14e862679024a88b51147c393a115e95d5e07f94d0aeab0bc49e25753899e597aba8cf512e9f3aec8ad574d98263e52ae8cd7b2ba235f2ba5d293297d58e60909638ae9300ecb74544da89a48c2ba3cbab2d5d5d1646d8a3511ad5d0e0a79214a8c30ceca305741822a50f2b9fc1ad27d15cf666096b2ae77262c4a0871d23115ce678c958eae6f0d44ad95735a46241aab99c1f303d95cc66738cfcae5f0cec8d9572d93b24692b80d7011af95cae0f389c503d15ca68358bd0ae4f22bc456909aae4b06d490e5723a0d63e2a81dcf6b22b3456481d5423a846237ab90cc9919555c7ea778c972e3b344c6558cfd2e373304b8cd6b319cd4f569ea96b2ad8724f4b61571799fa53c2b8ac93d125d3e4e6078f92ae273c247cc91b2ae2341ac5e88be4a797440c9e5570f9316568c7ec570d81ee2652b85c51f1329))) (q (ReplayFast.packedGroup 6 0xe4cb85097ab5262e44c19097224d3db67b68d131a2a452466f9274b24f1d7cc93597791fa24dc8ce5975857e4f927e0c1c31f82246c8fa5973a73e3c2aab3d5671ed965c61a092b2b2df3c6483a55f3926e57cacb6c67d1e9565ae4a3894b132d65a6a9d88deb117622c4c54ff3930a3fcc4d9919ab2cf048c08a9002a33b1dc48ce5965ab46462273fc987057a41c28e2c987010a47c48e294631cfe53aacb1c97f26a66292cb0d5390ebe096a829c841111a414acafc9692871657634086752581549e7a88f0d2a4d656e23e89cd08f1602e2ac980aa06323d42d39030b27f445447a993eb2b3391c71e91a4b2af0f841ec92fcb2ab0aecbbf51fd842247f2ca9c1210a46561cb3c52ff9a16538497f59519302431478585e522f143364c085b10c124332ca7d36d0d8165362ac930cb297200c6c487f5130e557c7ce59498ebe548435e5947930e0af494759458102429cb2f5943a66645b2babc3870716118aa68d4d12eae03e485359418ed25162c9fc67727e164f64c083ff009e51bac9dc17b02f246eac9cc54523d164de071927cb17710442ac82ef317564d64c383e300f647c2acac08303cd3cd63df8f352b2964ce145933304a960563f89814b2630ffc1e9592f9f660874a2f592d87c658b2c7cc98509c6013cc7c95a0b257503c7825693913a5a4ac94c75f0d2a5042c93c6952ac9588eb118982a56323fc95859259e0a50d40268196b247513c8cc5645896e5912c90cfef1f5949a66d99268a41b0b1c906572b81065caa99dc6a32675647e681925b243e498c93596772476440c6c08d732946548cbdc8d18b23b06d413290b8b16f62dc4c4591b91da434ab9acb8f16fa459cb9a556184ce14540e09560b233342c68487650ed66452c8bc1c10a2a518a852d197214a41bac8ac843108e265aa4fc533293d49063b496d4a1ff43fc93d92412292337ac57d8af1e11395e4c190951e12422c72b9480b2273c2415c8fe0b22325fc01b80e52371413ec718f92a92f525c827590f9a2a53bac86c2932b59642ead490caad573d74b5557378422084cb9b835306b23c22c84c9852b52641e7848f99058a5692b2ac4bf1c1e3844b2a5905868a56cac81cf2b28c564060409418b1ff39ec7845765a3e20c3c79597649d07392474158fd8eea1df489158fb84ee4254a75811b211563e64f4919eb1ef25fc1f89466b1eb3c147f298f3a86a53fa7e3c97f0bb621bc7e358f19e0e4e9495c58ef85d21eec82358ed8bb6220440f58eba07222441e858e9857a0e7ac73d0a720333c2484a9018b1cb38e41e54e45afd63914c1458e39f0e48fc5cb97472c15638634a9372b1bf169c47f86c6b1bb1c5c8bf58db91de23628c1c98b0a22104c8c1531b93020ffc98d58d995ee48b2c02c8813009635eb7b8982a4532f74914576b93020244bb558d580f251fac69c981161a4ea4a24507f92fe220483f58d1869a46ba9e6c3ed2799633e7f7863f230963364c18f05218204c48d0546587be519283dc875100641eac65d3332bcd43e626590f8b19315242a78994a5570d7c95558c785164ccc974531385de4c4ac62c7f51311630e13381b527dd63065e3898317ba41a487f58bf95ee25fc4c08b0d2752489a934cd6f24d162f625f93c2b17712e49e158b99c1e38447099126b16f40e41ff92e4b16b509cb7b58b3a6ca442ac51c2ef314562c6ad48f08b15f429c162847cb15b25fc44085a723c562ae08f848508b9626e4c5893d313562a609181210d81629e83e95f0b14b60eca7558a389be104425b986cb1431dec96456ef896a151413d96eea8ff0484a3f589f823e078ac4ec5273075610e2d386beb0f761ecc21589ba5064622b5bc7f12d6d397672d845d1cba395c0cb55bbab76116a72dce651cb6065ac4cc3a7073d625e7218ff0b12b41b473b9198b12704cc4c15891a31246340e1942eb11f4314a71588d9f5243f2c45d013231162264bf82772fd5621e29691a0b10b0b1c7ee5883a08a4952a6ec8fd29b96206259987f867e3d72c3ec3e71f765412c2ac33b06826152c3dc0791e0961e6162833b067161de1628474ac3742541a595b2a8fb4a440cb50fb97e22fcc87d966904520d2ca3e58638ec2618ac2ad8552c354296a2790a4b0eb0c241859138a8f354e4a3c58739642197458f58718df21b02b69c941209940be4bf85f70ebe40bcb69545da8ba60ae1628f08ac03344cb009364ada725fc3af96d29fb3262c38c896b1fb153ae84a94eb1e1153b64c094ed305545de8bc8a1322ed61be97e8478aad31d7cab4586d82ba156425758678422619ac35d09503a250cac34c04720d9619e10994a6ad8b0a14b62586390fe618ac32c60d112241f4aa6552993161c64a945479ab0e51e2c31c96112724672789cf13131561864ca95b304ea07a2c2fc07903d961763f69122b0b708649f453659ade407c9b25859889211f2939cfaf24e5615e71c8f04b0ab08bc1158f08b0a7126c8d751c181d24702c28c12b032d613e0e29218a6030bbc980584d92da4fcc43154eb80fe53aac25c1a3236161269f08f06b08f179c8ca5845a106013c8bd5843aa721d7c8dd54cb979e532c7c95841a27e459cba3583fa89e4652ad6c98101c656b2c1ec12b090a4d22c1dc211023e422ac1cc1a3034e3c22c1bc7f5131160d62ab8969131560ce4c080e32415) (q (ReplayFast.packedGroup 6 0x536e3f894dab44f2e5cba3595d9efa3e1c58685f915ed55463e19550ac6f58dcb5d4ea59d4a3aa4756871f32b96896291983ab363105ca2d5063a0c60fa4cd8515d80f646fa73ed1b91cfa4572850cf2b2141688e2099376b44356444c15a1f85020a344ca582187d66082d0ec1b504ce096ad0dc28722c16866b039094b42f261c3f89062b42b0b7ccf15a138b461b1ab14c7a30f2258a2d08c6f92399683e5f48bfeb08723d4c2156558ef21e044cb591b8f76646acf9c677200553be1818c8ead2725a4b494f6b978e41a49155477a8ee42528f8c5272d2247c28acc8ef2059673e3a999cea0b3011c0ce8196a7af328ca9f8caf249e4f5c82296b11a02496c90f92631a2e548ca518d731b02440c82c8f8d22b23dac6bf8d711ac653bc68999f319f942e685c84bf2caa518478456979a12342c1d2969732295396a728982b41b261416395a0ad7b5af47835a0b8ebe681ad04c9691315681e351969ca65f45249975847900a611a81fc98b0a6640fad02cfa329715fbebf7898ab1bf19f4c6f568da56a1294b465869930a3e64271986927cd680e7cc82c51e6d477e2eb91deb08b40e4c225a01ac3a2362cffc4e722e5671619d99c4b3fb587472a59fb920a2394b084f3b930a328c79d9250b3e7325ccf959f98cfe1b1a7c7d22320d23e3a8bad175130167de15b9702b3eb66e44c559f3aeba339acf8d9151a1567be19d834123f167b621d844103c956fe08f95beb3d71a8cab459e9926a254c94559e791fe19fc9f859e5a616241481659e3896e4f02cf0cf4f061d677e7a895dca8b7044ca2d538f896e4e3aceec4cf096e237a96fc80925bd676e4548f5120124b7acecc5270a1e6622cebc3f100764a32ceac4b709be12bab36c9870a2e0eac8e34fb59f6a59b2ce9c83b2ccd5b6625b96d9095d674615797c8a3bf193c41e91deaf9b1fd43fc97cca98b00e4a6259cf8eee3d7ace6c5333397260c0999132a4e752c493951c982264722ce4c7c31e613b9e08c943ca21f443c245849128bd3b967728ee70e71671e096847ab38b0adc18a59c394361aeace0c4d108fe656aca2ce171c32261416f8f99058a136cad259018246048480151199d6e3abc75a85270a22148ca4e911913155a0e2ac855d2d054ed69da8e1b20ad57be1f1935cb33b25fc96d87690bb62844c5653898b4e4e22b3fd67f262551b63fa946d130d66fe17487bb21862612c79c03131e5469671f8e4b23494f460e093d0a82b3cac042941522fd5c3e3e087c32e1d4576a33915d256547a613891e89e73133c79c529fa18e4a7acaac1532add66e644e99b8a6271a649b69304a98741d478a92feb37b66f44c159bb8576120cb2f59bdb37a1834ac88980b37b66f425c8411337625fc13694c313162624989874d0e9e6554cdd94c3131666fc44e835d06c225fc1f19313333a57bca618f83131557be4c095ef32026512cdfd9bb12fe09b42ac94c313160554ca682f505ee4ccc8b68f8313016556cc48527127e655404097eab37b66ec4bf826d010a654acddc5f72b222602a61c5531306072c29994c2a12312fc16f93c0afa74cccbe9590185760dd4c8055ef92fe4eeca0c80e32bdd645e0429916a6274c4c4bf803507c64242989c55926262612cdcc93f331165568449954b36f3d444c5586d85ca61b2cdac2e52cc1530e21194c2b367066408e8184a323149c2769190adeb260414596f4b36347549c98f2b237566be4bf826723cd66b67f791a8b35714cc20994d6a7cf4f9c7845111a9a64442805d435201566a6a179194b34f0a244c1572dae5a43f2cd2c26726620972cd1d4ef2fe63452868d8c313a650eabfec98b2ffa4342b8ac7f5113a5c52caacf09214e6552c11c8810b4e23fcc11554784ca551acd0c9691ea24ceaccfc293009e065accec4b9211164064bf8fb332023c22a32c2e528c93ed69108fb4b337085424e8ff0b3334e44782588f92fe21bc2e8988eb32f172c2f0917eab2b148caca5995abb2278cc555993aa76136cab957cdaf9a262acc8d56d057e0c3acc7c9871d5e3ad47db87f523a9663675b8eb5275260044c0521d8a22070490e58e3930217e44489032a237144488d898aa5a33c1c2d892d0ac9f0b7cb274f3f9e7e2e849308f8916fa27545d158f18d360592b99c1c92e6541f683e98f0b0fb0b74c3e54ed8cae53b2c35c1d530d560764c3888130395ae63f896b8acdb59b44bf544b8376512a7bbcf7731c563ce70398f2b317260c09694811cce4d22827cf77209d5fc64f997f0af531fc4bd4595f8e32657ac9fcead327d3cd67518f34b21b64344c0588185be6202b62d6c5130562862fb98a0b05360a44bf57ebafd625fa971d2e31315600e3019802af435e844c356ebadd6261a7cbcf97130d5f6e75b97daa3eb10ac0e7943ca07f262c81f91f4b313262c8c88a3323114126824898ab2470ba4c91520d85b64832c67d113319d618e4819862a2ef45dc4c0529b85e24a6aa6ec77129b9484e0dc9212ab030bccac054439276510ab4cd699131554ce3fb9532a5ff4bfc684598787be4a52cc2c9832182588acc1cf2d03221bbab1fc80f25d544ae29389412256261c4fb963eb303181c7a8597f807a46ea897d12f231565f617582f126660bac99a94d3242965ee47a86992049395644e991a9ceb39d470f8e54b2f3466c7139198b2e3) (ReplayFast.packedGroup 6 0x568cb238f9723124a7439b86bca23f4ad444e911eb54f2f54a12524993062f748349248abcb00c40ad82e72bc93fe67be923eb4a7261c7d19946a3eb2f545e8913ca51348fcc209a4125122df28bcd1791f12498492191f522f22614d298ff9354e262c89898411f124984873924d17aa50928facbc717a6491ca12924cb41f260c5ee9069341d44c67be8f87161a657c57b5aa785ba3e249309aa72f8e15545858fbd1efa61048738bd5249a44f44c18bd104ce44c4b9a814f022a47d2898c15925793fe68bc8f8924c23fe44c29a5322f23e249309aa704ce260c5ee8e5b051606d4834924d17fe2fa45e98bd5178e6104898898b0e323e1c57b875b1efa2c344c29a41340e18fc320955105ba262c38c8f8715ee3df4586995d345e68c44c4953d25d6677a7fccb0b1efa61048738bd5284a493281ec0e330fb020406451318aaa44c4c3e815934814f7615c8f5cb4a745e47c49261180e396c7c25179930a0b748bc923f24c2490cd299a4117aa491ca12924c9cb72f744c1924320d24922a22cfef0cae638a873d24317aa491ad29c98322f248fc930924334a6439c5be814b04da2614a228e5b007657244c09a7f07fe66ccc345a53978e2f4c9239425249966ce26699b29cb72df44c19179288a439c91f92611cb62df483492cd2486694c4b48b7d029609b49ec945732be3e0c9ee8987128266244c45a53978e2f4c923924d17fe2f745f44e5b93020f9c0a5898504da00ec148804f07fe69242a4854f1fee570c72d50e79316260c9668b7ca88b45e491f926124862df46038f851306491c5ea9a41029660328bcd179130a51147be8b0b16fa09b4bd88982a2f31a648bc90e71316259ccae8985288a3e1c57b8f7d16162c345be826d34a6571ca1d8982b4a72f1c9229a533142699c81e81c30e42260c5ee8ff927e6229c83483ff332649249268bff17d22f4c79f8b8f009e68bc0998ff72d76667c2938e62a2f326147be8b0b34925f1c1ff94451f0e2bdc5868b7d22f22f1c9229aa904a2093c4c18bdd20d249249268bff17d22f4c79f8b8f2b4204ccd1798b9058a588c04784e3009e0ffcabe8e7708e251f2d54d43b130545e64c5995f34a7260c1459206a88b2df4d53814b171e3cfc921944516fa053c34d8f7d16163e1c57b8b0d0ef61d7c12983e730fa5414d248fa313165a744b689870e421c7cd295445980e3e144c1906917ba4922873cf8715ee3df458685b10f86439ad53c2e1354e3e2491f8b7d02a65112d53ce0305c26a9cc79924d22f269045ea9424b54f45e492182e11c06491c5ea9aa731e66902d53ce071c063e2491f8b7d29a651128bcd2611e7e3e248bc8b8eb54b261c1af9946b5471044d195aa1b4f63c22824c5270a224122d4fd3f311c56a763fa8988b53709b4bf55a999642197c58f5a97aa7612a48125a9586c242aabb5c98107fe5daad49c5a72a155efe16e97beb52306ecc1d5a8fa096260aa4bcf592072525acffc297080a67fad46d61d26756a2e1e984f7079d6a2627a84f907995dae4c0804f2ed56a1e174992d13094506a6f9781228243da733ce67211547ce3b291f2b50b01dc0468361039246fa8b9c53722e56a0e70b8e0f04ce425403f81b522a16a06ad1946ab4ff260414595acb4df234cb8755bbab76047cd378e6708c969f601e803b0d7940fe81f898ab4f7047c84a94c8a3a326042d8877b22e96166c2c91d0b4f3262c7a896e6b4ef06d44c155d5810a5752912c985068e466a713ce271c62412a82ac9811f6641527b0ce091c063e8c7b056b3ad66328c9125a7587ce5412d39c40509c245caca3c98707e2651a75ed36d1d7945e694d8b7c9d83261c3fa922ea73725fc9cd8ec122f169c61639426b4df149c49f969103c569b64bf8079311141c64c3807d20e1670ece186c0b273148413c83e1327150364bf808507e2099ca0659d585be0574cea4e6382ee398ad35c277216d5e66bcc8980a92325fc3019490b4d34ccc90a8f04b4cf1c7c3bd9568a1771564aac50af810a42ba9cdd39b21756996a9c875904b5698e7c6855b2ced698615e84b7082256ec7f08f992c85697e17790c2a2c70a2c26d84050a6e458abf6d3332fd969764c587f52a51396e2718f9930aa046c0cc812b1cb646c2d2dc8ef1e95696635694c111bd40fe211903eb4af328c4c2914b24a15c7664b971ca15b260c29990acb4ab0d1cc82585fb0aa617ad29d6b9131169460728035019148669989218b49f16bc8e658c7b2aa631ad26c2bf213539deabe8e7720d96236a9e988ca6e30a2c9b8815304b94dc6145825d029e534c7d19370b4973c1478780791ea2591ca3f5a4987ce0b74b174fed82963fb2d06c98507fe6832942c7212509570e07195c2b48f1ae435b88d8a7571abc3e193aab48b055482b5a438a4e473ad20cb8f22ce689a80ad4252e9946462939191202a4c92c58d53d29ca62c2d1fd53d09e2463ab73d6e71315678ea1399e2aedb0994bb64ebfa86a579a75ecebd1d7e1b02d1ed3cd25f168ee26884d91329665e4079996b473404cc5056c7ad8e3e2ad1bc7570ec6265ad1ac38307020792cb7d96f25fd67c6cf88d08b4670b14241995ab463200c4c45a2f930604cc14981b529ca56a487e80d330d168b61f183ccb457144420991f6a49f493c6518caea4633e1c9185a29858a59a29bcd3791f25))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8435e50e78cae0322be3d36d33f1398e7d8904cb2cb4db433d86c69cb7149c9a5528993064a2472d9179191e65947318b0b1efa260473b95c92f8d4a2672d9179191e65942ac8e76a42b3f8cafb5015a48e405272dce6316163df472d898507ce48fc93092150aaa072c97c92892b620dac87391912e6a46447318b0b1efa45e46479965130260448985735980e3afc7ab973533bd46467318b0b1efa396c90a8555130a5f444c38941247e49840e5928921ce0f9c97c836b2b620b744c49a8922f2323ccb2919111ea260401d826d259a582ca698fe312d250e4c31941717ba6a9c92590911f2a6964b10987326b5396e91f92610e32396c6038f572e9a6a9cc209a412c7a2df290ad21522f2323ccb289852322398c5858f7d247e26044c497851f96261cc0599bd2b8d3f2ecb2898522f2323c8c88e6316163df491f89812f0a133447a91911f9600ec34c82dd07ce261c1b0835d057a534c18c949505ba00ec1f384cd130e0af418c826d0aba66e4cec91c31f32020472680c8a92b55bc1e789692b8e0c8483994952afd48567318b0b1efa48fc9308b7d3082439c8bc8c8f32ca26148c892151cc62c2c7be923f24c22df4c2090e722f2323ccb289811f3a398c5858f7d247e49845be984121ce45e46479965130a0b744c0836106ba678c8988c071eae5d348fa9735051263cca1a99a49f3b3e748988c072ef948564c39775180e5df67ab9aa72e9944c647a875912d2571c99d86050fb267ccb0e59e385ba156420899e2af0b4984bba9773180e396cab78f5702965d34d209aa6a92b3c44a594e4d9c9a471a7e5c03b05ba0f9c97c89890aba5dcc8c499b9130e149c7e5949501020e1c26691c32f09464647a869905ba0f9caaf92f907a626242ac85550aba20243fa8807146623648ad89870fb21efcb0e95a323223c4433b8fd32a6a0af4c9a86cd1e0a45c40a9939d06425de2b05c26d2fe2155497c581197ba48fc9308b7d3082439ca9b9810af8f5f1cd22c26d34895f1e603923f24c22df4c2090e71eae5d348fa97350512057490359659cc62604b418c0732ca2c2c7be923f24c2396c7ab974d354e69040a5980cb2cb398c5858f7d247e49844c08b7d3082439cb418c071eae6a9cba656839f06571a731d179191e398c95a9683147222744c2996507ce5f1cb16955f2c161c64129824704a2093c898923f24c2260c5ee8e5b2efa2614b7d871907ce58b4aaf83ff007648548a2898712824d2ca6b978734fe6284a335787930a0ffcbc382b921955df65be977d30826042bbed8b9130a0ffc02784e32afa3fdcce5830305f64d2c233977cac17260ccb28e632c1645e4647938f130a0f9ccb297c72c5a557c73198b92d06155447a8a39256a3a8c2d087bf303654ecd199a31007609b4aff812126e168c6a9d9a31259606d44c29a33317262c2965d28b0e664b2ab05cf511e1e582c7be8f87161a2bdc8148988ac17301c91f92612c1662e41f3803b04da1334aff81212b8605b488f98e6ac172df4c2090e71eae5d348fa9735341a099ca1a95fea6e3570c0b698e6a5971cdc8015a318e521c9480157c79cc64e3c8bc8c8f31725a0c2aa889d130a23d445388a914721a6495a8ff5078e54ecbe38983346668c496596a3099a09b401d920d07ce0a2cd18933304ba4dc40b894d3130e44ac98b8fe31f9e0afcbc352cb836a651cc58894125161ca4ad187250b42400abe3d53b0e325724be3949b161a133496586e72c15659616e8984a71f1564b41560b971e3cfc7be923f3482439cb055683ad0669244c25683ad1645e46478e632d064ad434a871912d622a445388f529364b2c373981902ba0b949c756839cc64ad48bc8c8f2d0665940aa98d6b2cb28e445488a70f762614cbd84cd2a765f1cb455683971e3cfc5be8f893482439cb4595c9161a3df4b0557c78e325724a4d92cb07fe444c4c19833292668c4d198f09214e66aca6b91352a7a462ab05d73523ea492cb058f949cc7398cbe3968bb186260abe3d7c72b922c347be923f24c245e46478e7713062f7472d968b02aa0574d209810ad17398cb7b5811ae6a2f54a1296213021398e8bc8c8f2f8e39dc731968b10062622b45c55313a6156cb45943b13055f1e731893f22f2323c1f38699130a5f1cd2482dd2c5a5a0c2ae955f0f7265927ecd74d1ead405680a8f569cef1a64d545a2f93060d741b08fa3256e4ccc09891329cc745e464782671cc61a5438c9a2f12d66aa425b8e7704a2154c7ec8987328e0fc40428523057a557ca299a3f08225394add99ba9cef45e46478e630d2a68bcd5495c9130a0b7c73b898512d61c64c6294fd291a591c20c81c12a7a141cad89a071c72260c8d399452de939de4c38523130669fcd3059bbb37642cad54c8f532b9681e16f99e2b45f68bc3ac87190d2a0944c1a855922ae4cec8ad89852cb61f5c3ec87bf2a76557cd0398b9347e567cc845a2fb4922612731ce632876260a731d179191e1a6c731869b22f2323cd1790d11305398e73190d11305398e47a898532ba5f1c1f382dd2c5a398cd24855d2abe133409088d920e644accb24e63a47e49846038b7d3082439c7ab9aa72e9965963df9964b3bf47d4ba65a2f9f0e2bdc3b485a71efa2c34a1488f5130a681ccaec9670f762362d03d7c734920f9c16e855d2c5a2364839955f0fa2) (ReplayFast.packedGroup 6 0x4cccc46578d85ba5e32cfbc3df33ed6d2617582f135fd52464bf886f29216d1e26198d0b68b12d428e83f523d161b625b986ca493490c9245b438eba265ada0caf731a539fe0ee8e7eb0b7616c7cc5b3fac924f52d9ec44f086a4192becd3e92565423644f908cadeb5bd4bec5b3b9642198c58f59a185c66682d9cc5112bb2644acd0c03b099a0accb7453778aaa4dda9afc44126bd3a9e75399a0b3334cd4ccc5b3799325d72d9accdd2fe96cce2889994abb31444aec59b384da00eccd95b31b5725bb2d97c97f00760f9c08e8e7cb39f1c64ce75b2d9c32385c86d5b2b9c1e384486d5b299ce63f72d93c9871f6e6c6ad84c98b0e326c22d92cf4305356c8e3cd9062b643519c7cc5b1f961648b2cebc03b07e20af4ceb89e92cf96c7636e86e911bd525ea2f9496b637174c3fb9416b6335c64949547daf8651f2d8bc96d2d716c567f792f4b6273eeca25537788264ddad88c9410fea207ad87c21b23456c368359ad4b617023c07056b3ad66339aa4acb9729296c264b499f4b60f145c22c5b058e32262ad6bcbdd35ae260ad81c2dd0682678ad80d72928716bfebb58f04a1bb261c44082bf21ba4e5a9bbc35f26ed6bf666f97f4a6ef143c9bb5afbae7a5f62b69c9870fea5b4ad7cc6a311ea25a446d54bd8f7652f2d7bc36134d16bd6c1e98aea9db53b47ac5ae7b5ce41d2d79d80935b16bc668483ad1a156bbe64b96b0b5db5e1c7de560199fa5802b14d6291e156b5eb949ad6b5d75ca48355ae9a20e5acad73c70d33e15ac689896b0afef452cbfb574bae96262ad72c983212a50babeec9831c1e5f72d71c4b7099e1a8c46c5ae18a4663a2a98c7fd127a54c2d64d53b09b66b22d6fc0b9017a4542acbd0a72b2d57fe5c7960b289257fad6dd60b35b56b76d4e892eb5b72e3c585897f15ea4fe4a2495fea2871be48a1576393062f748349762b5b3452cbfa54cba0d2532ad6bcbe535ab41a4b015ad38b4a4e8ad68c7f1209956d64c08983011e56d2d67c52f0a522652d66c2bd06316a8e26d9aa2a4b7326465193d51956339cbec8d0324b6497c68b8d193597452467a8cfcac0b5764b0256d3ada6261a9b8c523010a689408f821126e16b2635688d6b023325cc085ac791ea5b42adad5b529ed4a3e9478986b1c31d64c705ac590f6473ad61d16724596b069e683df21356afe64c9106b5376a6c4bf52a3a546262ac29c1af30a56af612e89d304b561e6271804f07fe61e2ac1cf051f46560ab72c9832dca588a769c9810bee3b4ad5dc8812d856ae68a58984b56f5bd4b565ab59e123e64cf1591f890a647acf1c3e733c5647e0968474ac9b0af4173964ca24b3c1495b811922495efe6478c971a3e2614651970507fe32acbec8ce72f7e36ccc8f5ab3a2ce5fe4b915ab19e126abe1629712b55b342497f83712c330844b0c572b84265caac8fcd6f323d6aaeb5d94d6ad635ac4b7acca31955467e79b89ed233d681eb0e99a0a91b26041ff9492b18b4254b118fef335141464c08091009e3ecc82859bbb1e63c129eec33b27b956ee0aa826504bd514e19d82b90625635e02580e0b16354e43ac8256a597058c9d953718482078aaffd1672e5153e6162846d08d653e2d06c9851c1a382c99a9a0cb433084c8539a18ae171464b8555978822597ab57c2b92e053e1e7c397472d5e565c9185a31852209529c7c1df03c246ea95ed43504ce4af2842d08532255e1e2aa82e71f76512abbec0371c4e0c32cd2c52b0a624fa28facf9933c700dc9594f9d806e6292af7c0852bdd393683596031f26470e8349a58a51f0f8c9474fed9f123fe491f8b7d16162bd413b8fecb373260458593f928915256ba393511ef966f6445980b90ce218a7e5d72326a23e2abc2c5fb23c958f60a5980cab17148cac553b9884a0b1c9dc584189b6656abf0c9890bca5f82995c8ff2655586e4c3894f23a9607e41d97ff303d42b60e790acb20b64141a69094b20b6414b0d515fa2be4db29adcf8f28494e263b49388ac4348c4b915a5997b65c8a82fc9952b66417a7f8c21d1fe1424615c972eb54f11844f1845ca873260c5ee906917ca60c291ad235130d3df67be97472d5e565cbfc560b9ff2690280ad015130d60965be91673049677e8b39728a02b1e744a790dd25c1491692290149fb33e447c79247284a3f627a0cff91e815ac666396b0afb3331cbec56ad998e5ab2927ccc52fb154fea9f924ea26354fc6585447a88e493ac08d44719613e565fe8f949f272ff47c94f3f9e7e2f4ab9acf3f17a9490e79f9242a4c349845e94f8fa4c22f527c8d26124854fb69f68f909f174fb47c5513fa7da2f427c3cf87227d48fe7c3923e9efb3df489f59659d6a6592d30c2df34c158a6b148f069eef3ddc7c754159d4650529f3d3e7130961964b59864b4cf1a74d335a69a9a669a2bf6ce032fd968167069a04b11f181cc4752d1aafe4b4279ac6950eea1d543a85a878f766a1ad37ca2b34dd69d616e9a74a8b710740b0945ab32f181cccb5a2bb456262a8f8c93d23e13b9e0db8ee6b26f64dc4bf5159913a4562ccdc51933355c3e515970ea8db200ca3658f385c263ca79cc4b71e71512e209944ab52f0ba4d4b55ab8fee56aaafad5f513153a964528ea4a33b23cc4b188772339611e4c48891308d3a9e7538f34b27f3aa4c9f54bd912252f443151918fc6)) (q (ReplayFast.packedGroup 6 0x548cdb45b5da4d66d72bb9d23b2ced55d6ba69808ade35bc44c287b93146262c3df95a305d226240ad89d12aea25043fa928b130654f4271988502663f7487e92ed08f60b1c24094351e1e58747a894b12ee6500cb0698e507fa4ca2abac9850f72628c4c587bf2b460ba40ad815902be05744c38fa307c655d4a9a94351e1e58747a88fd30dc6456ac42c98b03864cccc42928aa6cf54f48eb56f187ce628c4c588f52cc6057c0ae90252a7626240ad89d102b2099cb7889410fea260c9b3854f0a9215749d79b29130a6bfc98283bd361e628c4c58f0f1c6e3d440c994ab1fee0c148dd5b0fa86a39cc8cd995b233265e419e94d125fa429c0c49b0ea60b23d40af98a313164834a1a8f0f1ea21684982515d81ce4fa2d7fc98513026834d7f5a0582660f9c0ad81591f464514d029039286a4c5c8ae807b1fde60fca6890b1214d6ca616e8984a6cf262c8ff81c326ce4ccc9459b2907995bc60ad815934a54c1636b9304a8e7142c8f452cd88ae4b32a87c9632a1d53ce9f194f328e56d466c49102ad370874c2d5849a7e66122b97c2c52e5d61661639858a58b4b147909630b0934e94c2459b3835646ba966c4531eb9543e436876b2a1d54ce41d8996ac0358049a05309a7e64c22daad72f2bcb0e841d38994acdb261c15e83f12cd96cc6d989274b21b49d47bc58a3a7a2598eb3198a313096dee90f9b7aacc7598cc8689892bca6054daa99a1007613344c183e72a6625b43f8826d259a66cca5897972d723c3473e83c92d356d56b31990d13125794c0a89853606260c3f8979302666d54da8898509c6598cc8689890fe25e4caf298153606260ca9982892de21f0cbcb929933995bc63518759321a25b4af2860d13060a24b31898513126054d8187f12f266d54271813305ba0f9c44896b729b65bc447488db1e021afc01e946736b24acc13882630a6e14b49f45b55b6aa14ccd7a5b5183861c644c5853305125f0ab78c8650c1a25b495487770efe3efcb788fe528d24a64da84fe59316254cd2e55e5930a2604af2829132796146a6a98e8abcb598caf28983130a5234daa5085899a4212af2c98313021444c8681cb0a66598c4c487f12f261554af2913702b23b9a948d29130a23c22b31d663321a57247f2512fa00244ba7f2c9810522598c38c990d1312260c0998fe5256a104caee9b4b31e626127f2c98313020a444c38fe5057a0fc4b318719321a2624401896b130a56b489a84e3346638448285135b5ea429ca34913509821324ad684e31302013cd7a90a72a7a14b429b949732b546b64c082912b5a52349ba93851e124ccca1a99b135fd6db6673926319fa49acc079b6ca0a341448d64fe5930226147f284df321a2624b3184111006261c4c1828902660574da29163333e6e0ca4981a7240640e41fd8fef25fa60fadc1d5ad346626040279af5214e3c24a9e852d32b60694a4bd44f292d6e066799b72b6e3495cbf1925f36e16dfe9319b6eb6d749acdb55b5db6ba59dadbed2572fc66d92c37d25924ea497c9909b629fcb598c38c990d12d61a8c47a9aa9303241cc454949b0dce4aa28d6c981009e138c1a08037280a03948d6830d1fca41040d384c9025e10141fd832530dd3d0667e9ab92e354d467be93511e81598e4c58555130e262c20981c12cc56d869339b60b6bf358caa0966f26d249acdaf5b69aca26da2dbdd31936e14c0e981923ab6f348ec7c65b77a03e528adbacd632cdd6dce92c8cfd243e491cdb8d2632a466dbe9359b6daca26daeb3b9b699b026d72db3d25526326d9690f952336c7498cb289b61a4d63604dafcf8d36bb440c91d5675a4663454b3a52659a2659d27bccd131ef15506aa09264b6b755046ba54a3a9464992b37d4a31ae94af66818d18a4b3340492c52479a0234627c8cf91248d490e9219246a4d736cc935523d9b6648f291dcdb324755d1e6da926ab20b36d491d53619e5645fa749ce9326c153e6a7c8982b4f73844d3d57199c065c62c0fc837303d50567048f28b2cb3ae4cb24ea99d52505271dce3b130566ce0a599b2b6376c6c4c3563f8bfa58fad5ddabb130d6956d2a9904b0f30b74c3c5a059c0e6812d0ac411342944ae49f912ab68b151cda25adbb5b62602965c2f325955cb6b968982b0a7130cc2950ada15a260a9f6d13f27d964e625e9938b32f1c74ccb4ee7882e3b9ac79ce0331e555d62ae9574b5e76bcc4c2513f9f0e44fac86d90d2e8e262c4b4871913121d6495e87f529fa54cc7c188a72cdd6d6623d99cb214e0904a3352bdb21a5d1c4c5995f130e503495e583fb07e11eacacd95901914aae4c392b5256e67641b09934b21b260cba38985291a6434daa89812e8e262c38c8969130a0ffc82089832ed604cc149898707c64e14a1a92aab6ab262c4c487f536a94aae16e979f2bca66ecc3c8251255647247d95b5784ce57ba9bac36126e9560ea009582a5574ad4da592b725564dd272dc47b1cb66a9adaac98b12d22624d2e97932a7a6bd2da9c41109ba61b295ed01134a56cfe7e59b3ea3db40048f657478aaa5d1c1b4836b257a260aba3d44b13056bd62719af4a30707048c15a4d9fc669327a0cf412e8d6d4688997c2b69f411492b5acd899a6b32d73d0750e166b9a71dc0911c763eb2c1fd53d307e656ab36cf9927d20204b365b4d811a588ada5c415256e) (q (ReplayFast.packedGroup 6 0x2f746c48cf32e0a339c67e92bd2de261bcbb09b9107be148cc5c9aad2ff56ac64c2897f178e262457a9b7f179e48fc930942528723e44925953f373e407c3af86991ac24524d5888f50b4e67ac83f8ca3130235bcc0483ff340e33cc92a9ba30c0639dc3dd981920b64b3add1cd891a3e6d9498c9af319ba0b748235ab1931245244bf8bc7130a2bd4dbf8bcf247e4984a1294391f22492ca9f8d89191e325c8989a0735626c5cb8296f537456ac64c28bc715ea6dfc5e7923f24c25094a1c8f91249654fc6478c972262681c4c1897f373e2e3c5be901f22ce2f746c48d1f05ba5c14b7a9ab119ba411c1ff9b5f13022c2c67493f937416ac65e38af536fe2f3c91f9261284a50e46478c97226226147c8924b2a7e681cb8296f51a3e407c6c48ce736bd6e8e4c08983036a62e4bca90a73746337429182bd07be5fec1b983832c326ac2dd1cce72fc65bc46798cfcb7433dacbb05b9fb73e25fc3af8bc715ea6dfc5e7923f24c25094a1c8f91249654fc4c189891b1226148a49ba10c06328cc049a07362e26041ff81b504ca0a2cdd18e770b4e1eec7f494ad20fe65ec75392b51e5654ec84190b7346653b2dd1cc8f2e0a4a7464b96f519ba339cbf196f119e633f2dd0c9892292407c5e38af536fe2f3c91f9261284a50e47c8924b2a7e260c6c48d61130a347c6518d6f3012681cdce8cdd35b2495cdb28cf326316e7e94e8986b62f25a4d3398a10e426c5abcac983051606d470a8e1729ca2734b72554784ca06d4bf8944ab73b09940da9b9cb70b09940da81210a22104cdc2921d0a66533417881532a8e4ecc0f89794b73b0484ca99a3507224be2dcdcce736bd6e66a9c9552b3732bd4cdc897ea53b148c94e5b978d5a239c4829818b40f452cc13564ba08a609c66e9b2d3656592acf5c77b12d267ac3909a672852681adcad42926723c1adc9d6db2d9b5b34785579184ca5e42dc8c98116164fe47b54f9593022c2c9fc96c6a38760c48e18f94b6fb6df4c1a9b70b71f4524a789268ac432df48b39620b71b180c4b592c8b66f6cdc6735117930606d488b5b8b896e260c2089a191f596e2644e990ea06b15640b19034b70f058477350519ac64142dc2c4132e826c4ab78cd612de158066b0901f294635bcb288d8119e65802901cce72ca26e0e67e94f1340960767db981cad0b1454299835f2d096d7e6b0898919e6452492a931919fa487ca9194f136bd56561099594a907020cd7058b39aca62cad02cd61203e6812b6cc3df05ca156429184b708220af4b6c948302c60584a6a80831f460e7ac59cd6f24ce35c46c1923d2cee62cc91d548fa9be523accfd1672e45458ea789767203e6d82d73d07535ce19f4d2d5497af026ceccb752b1a0ea65bc9589564a0a36d6cdb5d54136d544d64c191673619643e477869911bd698e91e8d7f34c559be68f8cdf19e6496467e921f257a548ca51926b2cee48ec8818d812cde358cd98990e9e5f0994797586f9ac2337c6b7986eb6b30d7ca255071930e0d848384f019a3e6d92c37ccf330dd5bc692b925f301e6d8a955c55523056036679925919fa4af4db25b7fa47e6902870cd6f21c26dfac51d7352849598eb3189833146052cc06593d93020a44c9e51ad9b124c64a919b62b39b40a4a148f50b6c735bc6b0901f36c56db6b829b6cb147628cce691ad256a4aac4c58985130626243fa95f5026610444fb84e3128258dc23a944f29625cecb789989058a070c4c1828936066b92b78d3392de14aae4c284e313060a248b989890266261c1f191ad13ee105420b8411339a4ad4c51898b31e60b74cdd82bd1f463c3cd4292ab326a1c6c21884390a3a145cce59461062e616cd5a517387fa153c8b9585ba7d2616cc2559cdacc6260c144855d3439590e1a09642b2632274c6d5a059ac636049b2923d34c7442c91d9a62a6cf3624db057b78ed2610adb4d2572e7a487c9318ce724d65f8cdb45299a532262a858da851e1146b6b3191ad13060a2490358498c02536a793c9551e4d672e47a961d21a55bc6b0e910cb10b3bd4b3f529992ce200cafa5b7bafea6dea8d6d8a302b626244c591ad12824a644c284e30fea260cc42813312ce52c4b7889d102b2057c1f382dd3606672c29b96370a5a51a4453871d35fe2244c2490b107820f1c9069435262e429c9f397b726cd42c6c51898b0fea259ca5889832cc64b5c8ff827127d24acc01e93aca533628c4c491ad130645244c587f5128233ccb789289191e598c0ae8d8902b627445be8f89180e347c1f3898522960b74d818ca324a24a6444e8a391ade358480f84e3310a672cd1985372162090c2a49a0519ba411492a921f24c649acb3b923b22063604b28952326325fd4b0f974d26b63df45859a0d3262425471d9434a5335bc44c29b03314626248d6898313161fd44a0815b13a2138cc4299cb2a7a594c858d66313a268744c1536788f211eca279366aa572274cfa952b31b56c3e6739ab92e7946b60ac815b34a55bc647a815f2de20574c51898b12ce6aa4454907302b605644c491ad130641f4d7f51ad930a5bc44c391ad13054c161638478a0fb4e94bd451ad91ea057c3dd815d3146262c4b390252a7668ccd5488a920e61ba48d65b7ba4aa6dea8d6c15b02be4e148d694351e1e41f2d94ccfd2fc6603c92f9b62a75f49ac98c9b69acee) (ReplayFast.packedGroup 6 0x35bc80f8d6113062614dcf8cf3130e26248a48cdd178e2bd4dbf8bcf247e4984a1294391f22492c8348bdd17ca62ecb1097c12a7e411492a921f24c6323cd7793192a465944d0294f119fa5c1467356ed930e45246b7901f19ba3584647914b35de6c5c98c8c0719465c1492f96492dda339c931927724ea603c7bc965134096b1e4c29b9f082223d46b7901f1ac2260c67989871312452466e8bc715ea6dfc5e7923f24c25094a1c8f91249641a45ee8be512fe62ecb1097c12a7e411492a8d1f243e498c5be93f922ce2e3cd638b0b24563264b5893192a465944d0294f119fa5d746735ac78d3212dc2d381b5130e1fd41459a5f32c20c1cc8096dd358e5994c0e52cf93062614dcf9aa312fe2604c5d81b50516658496785a711ea64044c181b50516658434c984331721bf4bca98e6a59f260c4c29b9f19e6261c4c4914919ba2f1c57a9b7f179e48fc930942528723e44925906917ba2f94c5d96212f8254fc822925513020a2c0da87f5354635bc208901f1ac2323cd778c972632497c9319341180e5924bae8ce719fa603cb289a051ef25d8493a53419306425cc5c953d139a4124cca96e4a6cb3c6cc73520b930203bc9055b5bb00e5122d58c0910566509add1c7f5131147960f391512a72640283fc26927d16e7e4c19b9f1ff73fec4c559d39266674aa29c6990ece1bdcc215b63ab364f9abc8ce1b22496e4664b91312dea407c68f9b90b73f2f1c57a9b7f179e2f745f2898320d26e7cbe08f952f225884132916f029e054cd89579195ea2f1c5ee898320d26dfc5e78be5373e5f04b108f95036a2614bc88983178e2bd4dbf8bcf17ba2f948349b9f2c0606d460397c1131226145c7897f36c6514c83d87bb13022c34b63978122ce39dc7f4997b2e464ad4795953b246268cc5be82652cb96d8e5e38af536fe2f3c5ee8be5130641a4dcf9603180e25a435697c1171e25fcdb191670ebe23d42d399eb2e4641fcc808981161a48c4b638b7d16422c7ca6f978104ca19848b7817502da639c78d936d21ee1b1c338911f33956d8e68f89892292260c5e38af536fe2f3c5ee8be520d26e7c4c297c1247e4984a128f912872492c6c48d61171e323c8a582dd288e459cb9199b92d4e430c4f78cdd208a33cc92a921f36c6548c98c97f51946587abc8c9870a46577c9c29790ac432e3cb104f9595ea3e544bf545392fe2f1c57a9b7f179e2f745f2898320d26e7cb018c0713122614be08b8f22ce6c5cb918981161a48c4b638b7d29be5e040908265099a45bc0b6817331ce514c15c833b07720c32dcfc983131226144bf9b9f037647944b39ba31cee41ec3dd92b5122224844c0997b07fe51a4a72944b2a760f14d19990ab747260cdcf9ba336b2261add1c97f130a36244c48bc715ea6dfc5e7923f24c25094a1c8f9124966e7c8f29ba3180e260c80f8c8f192e44c4b8296f5229254fcd0391671ac22e3cd589b592ec633cc66e976124b64c64673927724ea603c7bc94a31ac66d6c9b4936526816e8e4c1944b0ebe6c5c4c08511082666544c181bb0a6653947cc82dd37460edcc5c84cf256650c49109900a3cb6e7c4c191e5130a2f1c57a9b7f179e48fc930942528723e44925953f19466024d038d1f13066e7c8b389891b1235845c7914936b233cc66e925535b2487c98c9523259e6e7c68f9819131245244c18cf336b233746518985178e2bd4dbf8bcf247e4984a12943930126b6498c95231ac23e44925953f340e495490f87f511ea1a648b38bdd1b122e3c4bf875f30c667ac5869b852c022df48189ac73086339cc0e86fb27aa24444998f6b2de240b2967cc0735625d8c9ea8ce72c014796dac8986ade3241cc03581993066e7cc0c8bc715ea6dfc5e7923f24c25094a1c8c8f373e260cdac8cdd19e6407c4c491491f22492c68f8d891ac235bc9eb5819b6b2261add1c9830a66104c0dd94e531726ce2dcfc69922ce2f1c57a9b7f179e48fc930942528723e44925953f130626246c48985171e25fcdcf8c07036a6e8c47a85a719466024d0398191cee41ec43a87bb130265ecbd2828b35626584bb19ac72dba416c64c93d520ea4b0c67996f526325bc47a88cfd0bfa339c8f285d119bd60664c28bc715ea6dfc5e7923f24c25094a1c8f91249654fc6519809340e6e7c6039167130636246b08b8f1a3e6ac4bb18c9927aa5bd4c0c9167178e328c4bf898320d22f744c28b8f15ea4b3c6738ce919ba6e745be82dd07be430c4c08b0b27f23d4a967d01f1a3e3624daf581999be339c80f8d6f301961be01c9accb7476e7c6039167178e2bd4dbf8bcf247e4984a1294391f22492ca9f8985171e323c8a58c972262681cdd1898719be6bbc94e8b7d24625d8c883973d19ce61ba828d25729e2487c828586fa03e337c6c4976124ee4af4c375ba3930a2f1c57a9b7f179e48fc930942528723e44925953f191e325c8989a07373e26248a489852296323c6039167130636245e38b8f35625d8c883973d2dea5d8467497e319e633f4b785b9199d26d7ad58caf5246266e4bd28b7cb73f1a644c2897f12d21d7cdcf9ab1130e6e4447a85a733d6610c839898107fe63bccbd933b20b61b44a1f92bb25916e464c48bc715ea6dfc5e7923f24c25094a1c9ab119be323cd778f91249654fc8228987130625fc4c29b9f171e2df40da901f22ce)))) (q (q (ReplayFast.packedGroup 6 0x59be68f966f19e6489c67e94973469592ea0e8ff6b61b5fe45e39762a0a3452c91f8bc724c26dfca12974d191e328cb0f898320d22f3c5ee8be52c065c149279853249a511cc13901f1ac24a74b1096492ec233a4bf1952320a233cc67e5853a4c23e42bc0c4b705be0ae419d8316b6bb420c37950c98ab26e7a713c98107fe105c95b93350096389ca7c91989c4f260471390c8a1c733f498c90e2a6d3358491f926136fe5094ba69245179e2f94b01953f208a328cd799259243e4c64a91965126d161be1a0986ea6d3499c9b49b5cb2af11d44fb8472a3076e7c4bf89852306655cbc089831b122f1c57a9b7f179e48fc9309425171e459ccf58c071ade4914ba69a5730a66c344c482650242301c6518555036a41a44bf97810aba407c6b0907b2292347c5ee8be52c066024b259b712bbe3374d799257243e498c93596772476440c6c096512a4633cc98c5b71980e407c6b08bc72eb266e4bb18c9927aa5bd4db88ce7253a3372d86cb7d1312261457a923f178e4984dbf897f23066e7ccab978133d6301c92294252e9a695c5e7898322ce2e3c9189b0d19466024d0398530aba23d46b785a70a9e15242aa81b520d24fe46c4901f1ac241ec8a48d1f17ba5d8c64c93d52dea6dc46738ce919ba3d4c8f28b0ab0a7261c94e8989373e460c6518af5247e2f1c9309b7f284a25fccab978133d6301cba68cdf179e260c8b38b8f16fa48c4d869af3248a695c822855d1ade15546c4901f1ac241ec68f9b8119ce5d8c9ea57818aaa262aaefc523270a577ca695731992e4c6465595232e7a5cc48284fe98d621ab4bac5a35afc6438ec079050b2af6e7ccab85551315655e4c4898532ae26044c190e32e1241a48c183ff373e153c2a485550aba35bc6518b0d1b12407c6b08bc715ea6dfc5e7923f24c250947c89149346a26040da83ff0d3223d41328121079239dc7fa92b52a7668ccbc897952cba639c795816d1fd25d62d1acd1f346a33746798bdd28722f949259a57208a495490f926324d659dc91d91031b025944a91931935e65f04b6394df2f025ddc26a82dd067e614c9f35205a40a639ad1ac1b507fe09940909a9532a668d4cbe839107a5438edcf90e3131225fc4c29b9f2306655c4c1972513026e8c14581b507fe1a6447a9453079239dc7fa8989256a54ec48289072f2268cc84a97952a22429c7848fef32b6047c09690d923621bf4c1f944f2a7a610c444953323b15c9668f906915ea48fc5e3926136fe50947c89167179e2e3c5be923120d6470c9259a572e4a337482285550d3215746b78ca311ea169c58689811b12407c6b0914917ba5884be0980935b26dc467393d52ec648ac60394df2f021d7c8189843320243dc37e9364a1c715544c555338ee254cab92db9f12fe460ccab854f0a9223d42d38981130a5c944c181b523cb148c1ff98b9057a5e341c1837323ca084cb9b9095214e39ae16291b2a60749acb3b8cf326055c964c083ff0d3223d41e48e771fea4ad4a9d8983036a5e44d1998192f2a3c22cabc9870a46655caef9b9f130226149c285490a9e0ffc4c1972534d265f47355957b73e655c66f8af5247e2f1c9309b7f284a3e448b38bcf171e2df4918906b2386492cdcf918334ae41144c388f512fe169c4c08d89203e35844c2855d0aaa4e142a4854f07fe438c4c181b513126a54dc28c070ebe091c12999011dce554c99a8e6b1e096e1668f8d6f15ea48c466f8ca3161a26045e3897f361a6024d6c9b8119ce4f549138b21163e525c07b80f524ae487c870952319e64c62cabc555131539aed2a804b1fed438e1ff88f50d320f241dd83c71cee3fd495a953b3563261c291999531720af472493e6a3071564dcf58198a4662ac1c99618af2326040228e2720d96e7e4c29b9f259e5e449679819373e261426d92cf0822460c17788f531764e144bf85a73562148c34c9453130606d4dc39047200a40e41fc83fd1312610cc808f270df6438c0b184a7284e3e8c7ff807d25f239accab58199316070497150e3b20206d4291897f25ba12bc25a95b323ca554c79590e32a31460e967897f3562460c83d8988a307262c1af9182af230af4b6c97912ccb0f7c8385ab1930a6e7c967898113064e14d4a9427342969c68b3906b2f822f74b915ac787fe411aa5ed6191f314cbe64c9131356e5d7499757cfa4165f3c7845005836a148c80256ed8bca40ca802d00532c2509c03e915503e64792871cf232472401a997d6f530195e469c29465342a12dcbc8580da4b26d94c06932f26314b3e9678ffb13053d561fc83cea59f2614dcf92cf342a05840b19b1313055f7e4c38f19332a3edcbef52cf99ba2f1c57a9b7f179e48fc930942528723e44925898320d22f745f28985373e4b3cc5d96212f8254fc822898712fe452cd0a89891472229c45488d322921fd467992551eaa438ca558f510bce17449428c072c925bb444094bd358d5bb66b7901f1ac2261c8a48cdd19325ac498c925f24c6323cb7691071a3e5cf4901d52324053d56177898309b626041ff828b37163d540228341012269c419c5b8b93060a2c25b81b52f2a6e2cd589596a59f2bd491f8bc724c26dfca128f91179e50e49258bdd17ca260c8348cdd130e6e7c4c2897f131233cc8a492cf31765884be0953f208a4954b32907b2dd959969678d1f358e) (q (ReplayFast.packedGroup 6 0x49acb3b923b22063604b28952319e64c62981cd1f2296493c92b921f24c64c0adb9d221256543264c48d6f203e6e7cc1a85591b1215542ae89852306323c57a923f178e614c9309b7f284a49348a58ca324a225fc8648bcf1ac26c5c8a4898317ba50e4603906917ca587cb0198272e0a493c92b9b73253a337467397e324be498c93596772476440c6c09651301e33cc67e5b73a296323c91f8bc730a64984dbf9425249a328c9288bcf2872587cc138bdd17ca260c83496032e0a493c92b901f1ac25884b24976119d25f8c92f926324d659dc91d91031b025944c078cf319f960d6dcf85591b1215542ae9183191e2bd491f8bc730a64984dbf9425249a26148a58ca324a22f3c5c78d61130e337c82298351a3e33cc80f929d16fa459c918906b2386587cbfa8d6f36e6339cb82952793062f7483496212f8160d68c18987057a0f7c8388c8f15ea48fc5e3985324c26dfca12924d130a452c651925119be41142919b9f0ab236242aa855d05ba25fc8648bcf171e0f1c6b7929d16fa459c918906b2386587cbfa9835180e091c128825334ce62844c187212b7e3b9c9f999ef2a4e6b8c18b5835930e4a745be9231203e337c6b08bc71c9a5c146738cf324b233f495e925f24c649acb3b923b22063604b28932124ea5d8cbb057bf8ca21be4d2750c9a1922622b86d4a336df35bcdb750c99302460c4c29b9f21925c34bdf98b907fe0b748a487f522ce323c57a923f178e614c9309b7f284a49348a58ca324a260d480f8d89161a2f3c6b0897f049e091c12882530a9e15242aa898317ba50e4bca90691dce2f94b0f90a7304e6d8c4c09183130a6e7c864970d2f7e62e44bf87f50aaa5e54853825313063b9c2a4854f04a2091c1ff82dd2292459c3af98351b122bd430183c710de555c95a90ab19ba3924b2f9a192c0e0afc8a891271e563b1cbef5557a1922614dcf91832e1a5efc2aa8d6f078e0eec8a58c8f15ea48fc5e3985324c26dfca12924d194649445e787f52872587cc13898131725e548538bdd17ca260c83485490a9e094412782dd22921ab4c1a901f1b122c345c78d612aae3374bfa9257268253e4679931924be498c93596772476440c6c09651301e33f4673970534e25f04a24962116422c7cb8480f501ee4fa48a795a4a683260c9a09a332b36581adb1cd1f36c64ad46b79b7d057a148cc0c99ef215647e41b98e6ab6fb3374bfa8e4936fa597cb038ce7057e449cb829b3b2fbd6d8e68f914b191e48fc5e3985324c26dfca12924d194649445e794392c3e609c4c1898131725e541ff82dd0d5a407c6b09b632eb252f46798cdd24aa5fd490f93192a46528c93596772476440c6c08d6f2ca16ceebe09b3b2d8d6d8ec5c90a726823864db196069c93452c647923f178e614c9309b7f284a49346519251179e50e4b0f98272fea495c6b78bdd17ca260c8348b0d13022e3c6b084cd16fa5884be0970519ce3924bf1976124be3dac5908b1f01ea03dc8708cf31e9142ae906852321566064cf7964aaeb3566c21895bf27cd5efeb868981373e26144c382bd0a460b741ff98b907be4e14838824704a2094c4c197952b7e3b9c7cc964aae1b26148c1914b191e2bd491f8bc730a64984dbf9425249a301cba694471946587cc13898121925c3495a9b9f0aaa15746c48b0d179e2e3c8b397bf2292452c647923f178e614c9309b7f284a4934603974d288e328cb0f9827130262e46b78bcf13062f74bca906917ca429cb019705249e495c72497612c92588409084cd2eb2447c0b690189c93407c6b08ce92fc6497c931926b2cee48ec8818d812ca2603c6798cfcaf7f62e41ff82dd203e35845e3898719be0af494e852307be2df4c5590712ff23934bdf83c71c92449c7cc94311fee04640259582a97b260c0da83ff05ba0af429183df2f1a55c418b83832f2a52f2b86d70d1a3e26148c1914b191e2bd491f8bc730a64984dbf9425249a301cba694471946587cc1390c9373e1574b3791490aaa407c6c48bcf1ac2260c5ee906917ca33cc828960319ba5c14bfa8ce721c55c36dcf83c7077626148c1914b191e2bd491f8bc730a64984dbf9425249a301cba694471946587cc138981317243242ae966f229215542a4854f1b122c345e78b8f1ac2459c34c955719ba5fd492b970d130a460c8a58af5247e2f1c9309b7f284a301cba68c8f1946587c8649b9f0aba15544c082dd2cde0eec1e386992aae3374bfa916730a64934a239827317245242a4854f1b122c345e78b8f1ac21334260959b16fa5fe4d868e4d13062f74bca976127aa496c83481b5321233a493b852d2fc6603c679977724ca49a2b86c98317ba5e548348be519e6429cb0193192e0a497c6738cfd301e49a47bc92752ec25d8cb2494492c422c8458f97092eb203d407b970d229e05b49f491aeaaaf0b744c082bd0a46555c29182bd130262e41ff82dd2b36260cbca81b5352a4f9c71398aaaaaf5184aab808330a1555ec5c90a72aae449ab37caf5247e2f1c9309b7f284a5d3466f9183191e2f3c4c3929d22ce2c345c78b7d2ff23934d779853249a511c8229b9f0aaa26044c2901f1b1235844bf8ca32e0a339cb3789813172261c1ef8523057a0ffc16e83c71c92429ca4b89870d320af41ef907113020ffc16e959b3562260c0da8e26a92f1164a30811f2195) (ReplayFast.packedGroup 6 0x65e48cd833b2cd225fc9a08e43271a60f49fc98f916164fb4c18924b34ae328cc729809304e33ccc368d892292407c6b097df130a0b749a0897f2d966e7c271919b067665e47ee8e43307a1fd42fc88912aaa669c4c18133036a45cc84a962332c246847f796e10a5a3bd483f8f0b2cba3c6471e9868b6c73e8cbc6539186020c0c17d83d32cbe38dc240907f22a14e2e2a4854f30aa0cec80883c7334e260c9068133036a3c14b1191a1369a023429684853097047cc2d57df9a3e0f3c823830119ba5f7ac72cb7d15ea25fc9fc93ed2f822f747c5583d930a138c3fa82dd12fe260498d993d2082013cc5c9a0d052256847f793e7214e3fdca278f190256047ccca833f067a146428f9a77307a54f4abb906f22363edc2d1866331ca153cc649855309563964bf996124021d3442b98e527154e364c2901105ba138c288841303821554cca938d0aaa2614808804d3626260a9c6c983271a6c4c9c89a02a71b260c09982890a665f0a721d34122922614dcf82dd15ea48fc5e39261284a452c80f8ca31ac225fc2ae896712d2347c60392452e9a4944721938d13022c2c9fc8e4d3012609c679925536c610542088d891ade260cdb281b51d7e4c647b09b34b6c72614dcf9b6307fa452c6518af5247e2f1c9308b7d12d2301c9229251284a5d344bf93412292390c9c6898127f22c2c7269809304e58944b38d1f0aba0b74271901f30da36247e59b9f130a138cc368d8920224d048a48af5247e2f1c930942512d2301cba6914b194649149288e43271a259c2ae82dd009a44a4d388cdc9f973f2c4c284e330da36248a58ca3247e2f1c9308969180e491492894252e9a6024c1389671a3e157416e901f06820cecb349b91130a0d0419d966909c661b46c48969180e259c68f855d20220b7480f8bc706020c1418182fb25f2464cb2f8fa30902337483f9ad928066d7c0da8ce717b66cfadc8cc8f2e0a325cdc896f52ec26d7cb248ce71f1633745ed9385359d3f2e79b898317ba41a40da8ebf1f963d84b248cdd27aa6b64dcd5acf9ec206d475f5a71a70a3d84782512993024d048a489852296328c57a923f178e49844b48c07248a4944a12974d12fe4fe45858e4d3012609c6799255203e3584d6c93191ade3c02db1c9852296328c57a923f178e49844b48c07248a4944a12974d12fe6e7c9a091491c864e344c093f916163934c04982712ce157416e901f1ac26d8c2088d89208e33cc66e925535b24c646b78f00b6c726148a58ca315ea48fc5e3926116fa25a4603924524a25094ba6897f373e4d048a48e43271a26049fc8b0b1c9a6024c1393ed12ce347c2ae82dd09c6407cc368d8936c66e7c4c284e330da3624808855d12ce44a48a58ca315ea48fc5e3926112d2301c9229251284a5d344bf93412292390c9c6898127f22c2c7269809304e407c6b0804d1f4633cc66e925535b24c646b78f00b6c73fdc1a083cf208e0c0417e8cdd2e0a6d8cdcd538d930a25a44b3855d05ba452c80f8ca31ac2013c1ff979f271a6b1c7fb8cf31b1233741809045191e4954b0f97f5263235bc7804e43930a25a42ae93410fea6e7c80882dd09c6144420981c1122a6654721903907f20ff4d3891ff04c209a497e9acf130a6e7c8088e4307fa0fe44b4855d05ba259cbda8cdd346226049a08af5247e2f1c9308c07248a5094ba68b0b12fe4fe47268cf333aa362468f9149203e3584a66812327ae26143fa855d12d268c48088e4320720ff4d388981122a070427188f5299e070420982fb0606597c24095a4a99f467ca2791ff26724654a6785e722294f5e6478d6f27ad6b3ed538f993406074498f919f2a326b3ca459406ab4b41fc8ff5a71a0220134d8989829c8726144b3855d05ba44a47dd804d23263fdc17f9a8aa0ff098483f54cd8382104c2889aa7299a11fc2409518a0e338f4b115b4d93066d347845b49930a40442718981327a013c1ff829125226254da48982a63f11fc260931ea6836e7c4c284e32682011c1a08f37130e0af41ef9071286a666680899989e6f261416382db1e6d4aae955898a9c9f0bbc2ac9046a683261c15e8523373e0f7c83893410106471c7278e4313060a240da8faca683261416e82bd0a46138c8538983051204cc0da9341256e0134d01811f21b2116429b852d08d61324c2d919ea683261416e82bd0a46138ccca94311e12680c08c804d2b055f7e64797309e0315744b38f00b4072614d018f089d8f347ca785731b5e65cc2724ce190dfa4062acbc4b72b2d641ec838984a15726144c0804f31f251bcc15555782463f9a9bec14b05ba01349be5b63930a0b748a597f5249e3374b8283df2c065184b34583592724672726cbc716fa3e1c5e78f7f1c994e460ad93909c9b2f1c8b38e4ca01756c41b5900ab14f224440198a6b2e3385c70a8e0f0a4656548fc8123299d38a671492b2a0d72f1c83591c2b3ab154ccea5183848e6b1ab19c3ff2f1953a64c283ff2d4e6394a74957cb3ab1064cea5a3192d2259c0e082dd346258ccb535b9fb73e460c2aa898ab5836b04cb850c9a29235bc9815183931226148c1914b191e2bd491f8bc730a64984dbf9425249a328c9288bcf2872587cc138bdd17ca260c834901f2192347cc1a9b9f0ab236242aa855d1ac245246b793032e0a5f04b10929d19ba5fd492b921f24c6))) (q (ReplayFast.packedGroup 6 0x119c2968537011e047ccca851f30b54d064c4898526826e7c3fa8e43271a60f495a919329d2153c2a4931b30aa260c099828921aa62448d085270a5a41fcadf94f51f314c6ea7485490a9e4d044c28e43373e4e34c1e931b23261fd457a923f178e49845be8f87284a2f3c8a584e319463584c29938b1a3e3fcc81c83ff07f22c2c4c1943920d204cc144924b34ae6394c04982721c2513c162846b318a468498f95b2a1c3260c099841113ee105495a91490fea261416e84e31946467c0268047256e438441f9091212a6614da698911c6a149cb0c50e1a1c2337487a8fef232e54f423a50e199e6495490f8d8935e64c64a91847521c254f485296c49fe76e7c9a089851c864e3498d983d232653a427182dd271633cc80884112292407c6b08bc7233241b47f99a2936dd4e2e3fa898505ba22441e0898323323fcc0998289289e0b14c6254e9930a6e7cc1e841529d2138c4c1938b051245caa74d341130a6e7cc1e84152636464c3fa82dd09c653a4a2782c508da11acb34903907f20ff44c1911705121a6487e91a1318a085498f99992ab6480471c92f8acd360f4a748d6f130a0b14a27897f373e138c9a082dd19e64c6c9fc84111b1240449c6914915ea48fc5e3926116fa50948a5901f19463584c29919920da59a4bef804f009a347cd388b0b19ba4fb4c72983130126bcc9259a57304e6d9aa74db9f130a138c9a082dd1c864e34c1e84152636464c2088d89202227dc57a923f178e49845be8f87284a2f3cabe919f1616013495b94e9130a138c8cf9083233625fc3fa886f20f60ecc1df9551334e260ccb0813331f254f423a54e99a3e3d8466e8983287253a298ddb9f2682390cc1e89f7256a4e343fa898505ba138c4c0931b327a013cc5c83ff052256847f793e71fee513c236846b023e0cfc19e99ff0a9e1524c2a98912362149c0d198c9291641bcb6f942eb3ff261416e898107fe6e7cc1e84152b4211ac0278ff733fe4e2ac1edb9f26821fd44c284e3307a40e41fc83fd1fba513c162831b2326260c0998289318a4c7cc3685492b666484cd4586db73e26147ee82c726821fd4162983d07fe260481c944f271a464c4c1828902666314ccc84e306364c7c5e38af516fa3e1c5e7923f24c25094a1c8b0b07fa0fe4c368d8905ba1a649008d1f1ec23374a745999a86a6662a74d34122922f1c83498e529d148064bf9961207260d42fc907b07664acc9109201362e3c9c32a865323fe4d3c79195189fbb2df457a8bc712fe2614c1e83ff13024fe458593ed07fa0fe46799b9f2682390c9c69149247e4984a12914b1946614c7ee8d1f309615241de83b1241a464c9c8833b21f66394c1898092496695cc13973119ba148ccca8f9929aa520ab98cd6124aa487c2a498550682138cc368d892022452c80f9af32e624c6464794ef2a460c1417d965f31ea4384853826100ea45429c8c985373e60f4c2583bd241a464c2719011233e01340238f05130604cc1449390a14b3fbc8525391930668cccad84853699612e5be8af5178e25fc4c2983d07fe26049fc8b0b27da48fc930942530960d0419d9669306263947ee8d1f373e138c1fe986d1b124d049c6914927164e1466e94e8b0972614dcf90111fba138c8cf804d34e2337468f983d07fe2c2c4c0986d1b124d049c6914915ea48fc5e3926116fa3e1ca128bcf130650e483498e529d169c616e9a70a9d333cc4c2914b15ea48fc5e39261284a614c9259a5719466024c139255203e3584d7993191ade6d927eedb9f130a138c7ee983d07fe26041fe897f2682390c9c687f520220b7443785f920f60eccb5b83bf0782260c3e1920d036a0a24cb098f927170d0419d8983051206d409990952c464684296907f22a2097c71a9434b1f326148cf92b3009a488478290071e1e3cac7a891bf231a3fbc40890a4b07b33ccdcf898509c661b46c4897f2682390c9c6914920220b7457a923f178e49845be94252296407c6518d6130a660f49fc98f9289e0b1c16291992cd25f7c9c5854f0a926dbc7fb9855232653a4dcf938b0a9e15244c282dd178e358480f901126824524721938d09c661b4679983d31f20b148cc9669289e5f7cdb78ff70522261416e919909c6260cbca909702664f9c853852d309553a658593ed31ca60c4c04924b34ae609ca749011060a4e44c7a54e9ae0a43228c9c1b513056dbe68f897f27f2362457a923f24c22df4a1289852296328cc29804f009a2c2cdb193ed31ca3374c18980935e6492cd2b982724ae4c6490f952329466dba9c5db9f26822614721938d307a63e4a2782c505ba4664bef8d1f2cd233cc271986d1b12452480883cf208e0f6c1f28cdd27162c2c02782911fee0bf417f82f92326597ca7490a708ce0384cff80ed25f94e2e4bf93f915ea48fc5e3926116fa50944c2914b203e328c6b0985327da6394c18980935e6492cd2b982724ae4c646b79b64afbf1fd44488983026606d414498c4a333383c7089868b18b63144c158f992fe6e7c9a08e43271a60f49fc8cf3130a138cc368d892292404416e8af5247e2f1c9308b7d284a452c80f8ca31ac2614cc7c997923364664585833b009a4fb4b3498312496695cc729809304e4954bef938b1a3e487cdb18cdd35e64c64a91970cafbf26148a58af5247e2f1c9308b7d284a614cdcf84e305ba) (q (ReplayFast.packedGroup 6 0x3c12919d64916fa5d848b3927724664c847998cf32cea53a2dccc981112258f434c88ef321e636cd8e86d70dce696c80786790bce4fca913d37d130a6e7c4c19069036a337c8a58ca315ea2c2c4bf898127f24d4491f8f8f180e2f1c9229251208a261ca12974d1316262483d8c8f2c3e5fd4c928bcf1ade33cc9138559036a0574af35227971e66e489a970519ce5ee467e99fd16fa459c34c92272ec249d49908f3317ba59d4bb398b3246e34246858849108a4db4d2d81230cfa530c83a821137325042a92c2b12a494df64c5898112fe26248148ca3130a2bd491f8b0b27f24d447c78f9119be261c6038d6f057a459c9be8b8f2bfe44f4ba6924b34ae41144c196451306261c4c582bd130a0b744c083df131225fc9588cdf15ea48fc585897f13024fe49a88f8f26fa57fc89e8f91180e5d349259a57208a261c6518b8f33724e2cd79992513160af44c4898505ba0f7c6b793c3131667d438d88ef113a24fc34c897f0ed240a4401907b112217e49f99299233a3c9c43190d312a621a425f964f1cfd4f0e68f8cf327863624bc297032e0a0d041a18ce72f7233f4a7a94f1099a65bca9097bea5634e14c3784cd31765e14b819987251a0cf419f933334d205cc0be817f350a097482b90a70502116428b98c8ac8b2df48279af3324a591457a916716fa413c34c898713160af44bf8769130a0b741ef8cdf131235bc44e99f52712546cca094112b465c1491092b117ba339c18a922d2f720d04bb093b124ee603c79994651b12636cdb087c11d8d59166b0901f2c8a3624bc2970519ce5ee492f926324d62f74b3b922d24765d84bf99102ac8b261c9c282dd07be25fc2ac84b708226854a90816102c6509c7d19a851ec2200c83d93ab2c8a3a0c7a88f990a4e6aaa9e1c2dd0ab24f0a73fd02133f14df64c2914b19462bd4585897f13024fe49a8898707be337c60389891ade262c91f8983051204cc9ad8fd92e9a4944822937d0d32262c15e897f13120b741ef889d33ea19fc73f898b0e36138c4bf898920520b741ef814b27b205e40bf8181032e0c641878321271a629c7274e7fb282696ca9086d733b94df66b0901f36a64e146c49785191e4df45be962527166c3c68f9665036a3afca1a825d078e39fabc2c69911ea50a483995a32f094df614482dd07be052c9be928d266605fc12e50e192fe1f747cb52d98b3a4b628afc6f70df6457ac72d4f129e93fce3ff973aa6a34d44dbf58bd85be62f29c5d16735ad67f60da8f2ea26b2f1c89a52c18df2168ccfc52e58d4a546ad1bcce72e2e53d2bf9cd8124ee5fccb2855a191025682d31c41108b56dae80f9b6aaa835504d31541da9a64ecaba8c5a70ed223d434c9964af0b23d434c90730ed240a4ce68f072f0a5d429e1c4b908224f0aa1ec98b12ce67d2897c89d1de53e2e57a897f13022c2c9fc8f8aa637262c98d918ead3b1eec30188751316510c38c875b12d2200c431888f11126e5c356969d0eea44bac67c04b319d3fae356871912d21d6ca1f8751256a657c4c08feb2f6e23d409186d135f25f54c778f0f10124bac12998cf287a5072bc2c5a711ea3f4c33b86cd0d8d48e6356915b120e24144bf875b28a63facd0085a724721cd4bc2502793161c644b4897f130e25042ed902734ba1fd4cc494171ea250fc41392eaa83724c444e89690d5a456c483890511da5abc72a87b9202626042fb877b283657cc8be9a3722ea223482986e125ca5e649608f0b0cea67f2a7ad01f36d562464c0907b13156ca692a9b28b01b33cc4c4924f3019621e1349886a63728dc8c5552586ba5492a74d01f36c1632e4439976a29b261c49e914ca06b05742ac903531956846328834334216daea918f3336c35d9cdb0855d36d5464e2259348b07b452466e8ce72fc633cca918cfd1e666e3a797c5591e5d3b0643a907b13020ffc786859f0d5e672484192d50122419c78292b71d824e02d88c7bb12fe1a64cbd900d0dd24b0a806c97f10ea1da42d38e77201a3d42ad0d5a11e156e0644095a0abfb0a2cafe9a9529a56c3e66f8c9735de32acd879b809fb750a44c590290bb622044a087f5331257d47ed95a3372a1e4c4119b10b40b35bc80f926334094e364c5893f33121c6ccfe5067a70a69a2779c96732356da6bfa9b68b6cf6bbcdb355a18bb63edcad04ef99df23bcc8334e63930e104c29991211cc543e61f0826f21f1390ea558f06adcb261c44096d2afe75fcc99055a18f2e6c42da6c5f7262140364bf85cf20196806c9f88f534015abe35a87bf11b1668e93b99a2af735ee495e592599e64962d98db31264155ee4c39a9d3575637e37a98deabc325fc4c093f916162bd45e7935135b541c64c0889125c96d2683a87ed33e16076c0e8986a98b1554d89500b8a2215548059a22a06b0a2481a4fd79fae448a9a0cfa307be0f5ab32c987057a5992a8cc7211012463ac43d5b3310e5462dcfdb9f2d32260adcfdb9f268225fc09084cd04ca052ca629b49130a69dcc5d82dd2022138c83883f907fa260cb1e813323fa0a24b8495e10a920ef41d8957b241a67ac0cb992506425abcda65071930a4d0409084cd373e09940a594c534ee0b744c1813323fa0a24c348e1720e25972da4c1210296133413294c5369141b64c18133130a0b74271804f07fe41b4ad098b930f253e484b96232dca) (ReplayFast.packedGroup 6 0x3f7ccc4893b1fa2548435e91e111d24e62800c89112fe17e44a98955256a1a643b490ed2d1a434c431952111d221a49cc900120423ed43bc91f30e5e1b127e8c4cf33ba1b343615b0b9312261ccfe97fb13166e7c4c197ed22ce261434c97b716fa0ffc9e08d8905ba53648a598b9051635846038af512fe6c2c45388a92f5a39747e88f0f01224fcc78392d50b3a5e227e8caf51312301ccfe97fb1ac2262cdcf8983051662e44c2914b05ba0ffca6c898727823624bf68b7d2f6e459cd85869919be328c647938512fe2c347e88cf32e9a587cbfa90ab171e546c84484cf2249422657a8b7d1f0e459c9188cdf194626148a58c8f247e3e3c7c88f8524a24114c929b9f12fe1da480f8d61131235bc7ad96d120ea4c6492f926324d659dc91d91031b025944c078cfd19ce6b5cb824e5d9152229c81493f31c85546e45383ff1e1a012c7a895a32a364b52855c985270a0ffc16e98b905160af409984e3009e50d48559041032e45cc7fb94d71cba39bc296851d27d1390e8148e42b617337c6518c8f247e3e1c7c78f911f0a4944822898507fe407c6b795f52a7a4d6ca6b974d25fe587cbfa9925234a2e3c9189ad72e0a339cbdc925f24c649acb3b923b22063604b28980f19e633f28d2c133009e6bd48d29b0aafdb261416e898b07fe53649c298b905165a8c833933301220d84bf69a8521124ad4afa953d3696469c2349906a113429c2668985057a4224bab9aaf21955ede4c399fd2ff626141ff93c11b12262416e898b29b262e44c1828b373e337c6038d6f15ea25fc3b488f50b4e5edc16e897f31765a8cd7b900d20ce180470483611d815ede9618d1f19e61a6480193a327065edc83a941f2f0a4ad446f90790dae2f749b4578592fe262cdcf86992f6e2624bc28b0d0b4e23d49d18769270641d48b38af5247e2df47c38f8f1f2264fc6c48ca3130e0af480f8d6119be35bc7e8974d2496695c8229255243e498c93596772476440c6c096512a464c64d798e291f0e1b5c5c7923135ad38a6cbd961d0faa173c8f1920b214e148ca8552c391ea1eec34c92c2a783104416e8559096e4f040b18e28a58725fc2d38769201a65ec82d92c2a52b0a2c1ef82dd2d4642c4d7b9295266604b4c469298b5ef4e14b519af72c6542c626683df05ba4e14a30986f21624a5694a9a689fa32bd491f98251f1e2df434c897f0ed244f489f94df0a466654b029141099e3d6aa8dcfef2c7d38a616e8559342a05849a0593d890a0b741ff993d1f32410471490a6aff767f466f8987180e26246b7898b15ea48fc4bf97fb1b122274a8d8bc724c2260c14581b5352a41a47e88b7d11de3e1c9229425179e5d3434c990f22ce434c8ab9217120a241c4c28ca33172695c8a583ff208a53645ee979517ca641cc8495d12c063864096953d2d766bccb118cf30a4e24c449b9925300e588429698b9320e04b44c283ff051645cc34c897f0dae55f4d06804f34b6119c75f8ff702461524c2d5621971e5884b2493d519ce5ee467e95fd1fde33cc1ff8d89131644bc42a8c8f232a6cc4c918f3336c203445869674abfb347cbc694f5355a53c27e8d9fd13060a2ca8d97fb130e0f7c4c5991d1fa257f40a9814f05c60ac44c283ff36c644bcb8198b92f2a3e62a8dc98b2ff62274cfe898707be26244bf893f33ea070c38e871b13060a2ca8d8985130667f44c383ff2d4640244c589892ff6227449f99f5130667f40e182dd07fe5364b5d871d271a0a2c38d898707be4fcc86984cf28c2425a804db631c1a57f2a8dc8ef0ed219fc9c68699200626148ab951b24424024ce296bb212d51f64c1813305ba0ffc027987909c65364b5d947caff767f44c3855907be2614bfd952506c2509cd0a552d85ca15641ef898b12fe67d4d10952d0d36129c15e9521328167f6cfe8d89130a489c6798d1f19be452c6518af5161625fc4c093f926a248fc7c78c0726fa2f1c9229251208a5094ba6898b373e22744c48d6f22ce643c48289071c9a459ccfe8d89130626144c3922719e6347c66f914b19462bd4585897f13024fe49a8923f1f1e301c9be8bc7248a494482294252e9a2f3c16e83df131235bcc8e963d171e66e489a9af3324a5d8c81a4e4d96fa3934b129af3324a5d8c9ea8ce72f7233f4a7a99a329e25d846848d0b3196514cc8a5035a7aa339cbdc8cfd29ea53c4c3792feb3fb26144c3922733fa40e472759fd99be328c6038af5247e2c2c4bf898127f24d447c7937d178e5094ba68983130e2614a9299fd1c9a6bcc5be962522ce2624dcf92272ec64f5467397b9229649149289045324a347ca918f3317ba23bc34c906919e635bc4c58f27206a2e3c7a999a324ea5d9cc5990ff24f6323c6848d0b0b4e632ca2988471092211442196ff20423c2c8629b49349d68462d79a10a44f337c4c2914b19462bd4585897f13024fe49a8923f1f1e301c9be8bc7248a494482294252e9a262cdcf889d179e26246b7907b191e587cbfa9925130641a49138d8937322e3ccdc91352e0a339cbdc8bdd1f2a48cc9be8265130e2614dcf8983323a25fc4c0898b131241ec44e9227036a224479385f910060b741ef869931b667ec3e088512be625fc4c59b9f32ee26042fc89532732538c7959952abe74fac29395f32e5667bcbcc98e32e0667dc9848fef05623c247889155283a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d6cba68981333a323ca23898312fe58945ee99df17ca6b5464b9131340e262c81487f529625ae468f991b203e35848a48d6f19e6495490f92633706262c4c48cf312fe40a43fa94b12d72347c80f91491ade6d4c6c4926b2cee48ec8818d812ca2548c98c975d2de96e0e6b7991b203e35844bf898b1312260481499fd0fea52c4b5c8d1f2292301c57a923f330e2df47c38fd926b65d34cce8c8f288e260cb128bdd27f22c2ccef8be535aa325c8989a0719e6495490f9263171e459c9169ae92dea4c64a9196511b0248f4b3b923b22065b646c45b6999ba6bbc92b921f24c64ebc5c79167245a6ba48838ce736d25f8c6c495232ca233ccdc153afa03e35846b79b531b1233cc9d75987b30e2612cc8d99123a9661ecfe89891306646c80f8d61131625044bf85db0fea45246038d6f15ea48fc8a598bb1b12661cb8192b519465fb466e9291171e6dfcc518fd92e9a49448228ebb20521c74586928b269633cca6b92551fb6347c90f926324d659dc91d91031b025944a9193192fea6bccb0f8c8f11025bac7d396bf2e9e6b5a75dc989330e646ccfe89832fda33748a58ca3180e2bd491f898b0fea2504b8192b525226dfc7ec9251208a2e3cc51974d114e62ec6c494b1203e35844bf85db229235bc75d9443131262ec6c4914b13161fd4a58901f12fe45246b796b9339a347c6479b7aa8872c34a21970313163d444c49987323667f44c197ed114e4ad4b5182dd099a1fd4a58894112fe176c9ca93f32f5a6124b339087104259ec0e197432c760eec1e3920d1d8269a418b8091237e391c7cc54439a3e33cc92a921f24c649acb3b923b22063604b28952326325fd4d79961f191e510c44090e12c3a5baca0b8fa711b65afc41d8905120e6d6cd6b574fa8925d448a04fdb8e3a58fc41396669c8f391ca88529187fe61e44c1828b0266138c0a5804f20b24a448d2808f269603840e18e4b2a215c0ecfe89891306661c145991b3176362416e914b13161fd4a58901f1ac225044bf9149180e35bc57a923f33125cecb5d81c32c7651f45c79b7f31463f64ba68ca32fda695cc5c8cdd208a5c0c66e898b0fea5ceca5891491fb65ae46478d1f36f55c0eada970313065a8cc5d82dd099a25fc9ca93f307760f1c869920d21c269a418b8091234e3e62b81cd1f19e6495490f926324d659dc91d91031b025944a9193192fea587cb818c8f2a763e5c3c9974eb6f7587c6799b7ab30f646cc5d8d89229667f44c4898b0fea52c480f8d612292301c6b78af5247e25fc4c08b0b27f240a49a896b926b63f64ba69987339a323ca238ca32c3e609c98a963d13054c565c799b927165c149815987980e67f44c48af5247e25fc4c093f916164d449ad974d13161fd4a5890292d72347c7ec991b317636248a58983203e35844a091491ade6624b5d8fdb0386323cba19447330e33748228ca32c3e5fd492b921f24c649acb3b923b2206360498a9650b23767f4c8d897f0bb626244c587f50ed219fca6e92871e2623bc4aa895325ca568c34c90f12db61b0c7db902110f654c2972c76925c9646e4c2898b131267f43fa894113062274b5d928705ba646cd1098b92e0654ecc87591b9312262ccfe87f512824a1c44e914b13065aec0e1991b1a3e25fc8a48c0715ea48fc4c08b0b27f23f6c9a88c8f26b63f64ba694471946587cc1397433176661c66e97f524ae262c4bf8cdd1b122bd4585898127f24d4444e8fdb2292301c8b397b72c7a260abdbcb8f33726b5cb828ce72fc6548c7999b8f19e633f2b81c1c32ff551f64c1828b029651f2cc3c3df05ba42c415e99872e063e8c1e9831f0636647ac8dc97f32361da4cfe886f131625044c487f529624a1c44e97b711de1c74b5c89810d325b6c86994112a5a5b02c8dd9fd12fe21bc4c4898b0fea260c2ed94b1250e22740da97b70e3a2614b5c82dd31762604c8d90d32c765c9c1e3953525295ede4c5889d2e1d5feea729908b3fb337c4c38c07131235bc57a923f33fa5fec6b09b9f203e260c14589851946452c1ff93c11b125fb45be97b71f0e323c7c78f911f0a494482291673616347c9ad974d361e6b5c9188b8f200306d48365b0baff626144c4898733fa262cdcf89832fda1a64bdb897f0ed20ffc9e082dd29b20af41ef9b0b256a27dc20b95f512aa254c800976910a21f0c42f87c12b466764bb2898b2ff66e7cd8592b513122614bb487c30f82568ccc4893b130e0f7c15e99fd05ba0ffca6c93c113065fb48008b0d19be328c8a58c072f6e323c57a923f16fa3e1c7c78f911f0a4944822935b2e9a587cbfa99252bea254c4aa91670d3225fc3b48d89203e35846b784cf33ba3d6cb68890520ea33ccc0393191efe497cd6b9b6caecb5484187976508b247847d181232b5e012c801930b0cce412abb4c98707be5fec4c59b9f057a2614cfe898905ba0ffca6c93c113065fb4d859001161a337c651914b180e5edc6478af5247e2df47c38f8f1f223e149289045256a4d6cba6961f2fea64945ee95f512a625548b3869912fe1da46c498b9203e35846b790ed2d1a434c18b88e92ed233ccc038f7f35ae5c1467397b919fa497c931926b2cee48ec8818d812ca2603cd98996f2c9243c483c9722a003262c4c492b52bea254c4aa869912fe1da44c282dd205217e480088510f861f049f995a30cee) (ReplayFast.packedGroup 6 0x4414b9e8ce719465ee499699a336d543869c281b51d7d519634c8cf31316259c68f855d131235bc4bf876927126504b6d9411191e488483a8c9735de495498c95231e6651946c4916319fa5d746734e05b3fa262c4b3898713061574833c2dd1ec20f7c8338e0502a600ccb8c904706426b32d3bd9612821661ea789b6ab3fb2614cfe898b330e6e7c49e89890fea2274d3b89832d764384ad4828b2fba6e62870d98715ea48fc5e3926133fa6e7c4c4898b0fea683cc298c072e9a492c4c1906917ba24f48a48d6f12fe260458593f926a22f3c5f296032a7e43845be8f8b2c9232648989ab726223624dc78cdd2d62495cc478ef31a3e5d84bae8ce924ee6392dccc2dd11de1a64ad398b9320d6396bf198e4b71f4c446c48c07330e2bd491f8bc724c267f4dcf898913161fd4d07974d130641a45ee8b0b12fe26049fc9351179e2f94b0190e116fa3e2cb248c992262614c925953f356e23bca6e8f1312a6255449e889d2d7669dc16e914b2292459c34c990f21a62414651975d27325bd492b9b8f131267f48a48c07330e2bd491f8bc724c26e7c4c59a0f2e9a260c8348bdd161625fc4c093f926a22f3c5f296031f16592464c913130a6492ca9f9ab72eba5bd492b8ca31b12227483d9b99191e5d845c78ce919e65f8c93c98c124d16e3e68f8cf32632548c7999b8f19fa33a49969761171e2204cb894530f9e0a2484c98692982472c4cb5311980e661c57a923f178e4984cfe9b9f1312262c3fa9a0f2e9a260c8348bdd161625fc4c093f926a22f3c5f2960321c22df47c59649193244c4c29924b2a7e6adc49e9a77229645246b7855922ce4c44cc399fd373e26244c1855921c223bc4c082dd12fe0f7ca9282bd096e6e1cd0a9521200a058ca13900334e23c3c33c96b8a6233374b58925726222e3cbae8ce72fc6623c68f95231e6633cc67e94f12ece62cc93d927519464cb2c47c97f2aba1a6443797db26da696c33e8679311e5ae2934cf79301e3ccc9344ef3aeba3bca870d987131267f4dcf9a771e5e36246038af5247e2f1c9309a0f2e9a260c8348bdd161625fc4c093f926a22f3c5f296032c7a3e54b248c992262614c925953f356e4524870998733fa260c1329a7705ba0f7cc8e81212cf20af4c3795952c820e3cb9750e199ba5ac492b975d19ce5f8c779976124ee603c79990e124d13bce6c4898b113a3bcc68f983ca1c33de46799274ae5f429cb97537392fe1da44a087f511024dcc82690e12da1661e4c28c0733fa262457a923f330e2df47c3935b2e9a3f645ee898313161fd4c8d901f1ac225044bf85db229235bccef8fa7191e511c8008cdd208a43245869167275e2e3c9189ad7192e44c4d94973b0e3a4ad4945934b12aa254c7ed94d7228248b4d74930337163622d94c98933fa45246038af5247e661c5be8f871fb24d6cba6898b3236260ccef8fa7191e511c8008cdd208a459c9d78b8f24626b5c64b9131203e35846b79b292e0a4c0c8d28d88a2831a643b48b21163e4504333866526163d6adc5c98907fe0b744c1898b12fe1fd42ac84b7342a5b2c917960937156ca64c499fd2292301c57a923f330e2df47c38fd926b65d344c5991b1306677c7d38c8f288e400466e90450fea43248b393af171e48c4d6b9aef05160ffc16e901f1ac225fc6b7939531725c1467391a51b1260d41dd8cf336514696c5c8559371668529d7d0c913162624cfe991b1306661ccef8fa705160ffc4a087f50266138c8209173275e5cec38e92b5269646949a492ed01e21204aad993ca75f2624cfe9149180e2bd491f998716fa3e1c7ec935b2e9a262cc8d898333be3e9c6479447200233748228cf324aa452c80f8d611ade4ebc86499fd1312260ccef976b32366d4c027998713161fd47d3828b07fe0b744bf9395317268347fb9835286a0bfc1dd927132654ebe68f921f24c64ebcbfa8ca32c3d43266038af5247e67f44c4998716fa3e1c7ec935b2e9a262cc8d898333be3e9c64794472002337482283ff05ba25fc3b487f52962407c6b085db229240a4b5c8d1f22ce43248a5901f1ac235bc6798ca324aa587c90f97f524c64eba864cb8f24626b5c64b91312192156425b9a152d96401c917922106260d04dc55001980e2bd491f99fd1312661c5be8f871fb24d6cba6898b3236260ccef8fa7191e511c14583ff05ba407c6b089410fea45246b7897f07be0af49c293c11b1240045c7916724626b5c64b9131356e4324c5c9705260660d4787871d2c7e4a2cbd6cfef242160d64bf886f1312262c3fa94b127e660d445397ad1ea160d64bf898b306a21bc3b48989130625042ed87f52bea5aec8699993036a25544a984cf11d256d418b952127ce478cc8f908131595eb6bd692d8b15b0c7482550c99b12262c3fa94b112fe40a4b5c970521914006cef898332360a2c8004fa792fe25042ed87f5110223d42d38fa7051666741ff897f0ed2176cc56920b0b4e23d44a087f5057a4f04961869927464e0c801978d370259fcc5c812307026014853845908ba1f44b464fa7add63e9c98959dfa296301ccfe898915ea48fccc38b7d1f0e4d6cba68fd917ba260c4c587f52962646c80f8d61229235bc4bf8981161658949fc90292d726674cef8d1f191e2f94a239ad5192e44c4d039b69180e2bd491f99fd1312661c5be8f871fb2)) (q (ReplayFast.packedGroup 6 0x667464794472db233748229ae91b124e2c57a8c07131667f42ae898317ba51946b09b9f12ce347c4c4966522922c2c4bf898127f248fc9a8935b2e9a667464796d919ba3f64a23904535d236240da901f1ade668cd6d8be519e64de4db3538b96fa58949c59aef24ae6d946799318b5d3301c57a923f161625fc4c093f926a23f649ad974d288e4114cfe898b28ca259c68f901f1ac22f744c18d6f31766d4c6798b7d171e49548b38f773586487c64b9aef35d2498c98c9202adb3301c57a923f161625fc4c093f926a23f649ad974d2cca262ca329b9f333a323ca2399fd12ce0b7468f901f1ac22f744c1914b0aba35bcb6c8f6120ce36248708b7d171e459c7bb9ac3192e6ba488391312d5a6032b32d9fd131651944b382dd1a3e407c6b08bdd1306157460389891ade2bd491f897f130e59948339385358e60948708b7d25b626045858cf326b63f645c791671b124fe47bb922d2e9a54fc9975a779c1e5e52daac2b736a951964c1898b33fa15744c4897f12ce0b74a32979f2d4e6b1c145937f2abe261c49e955d2fb669dccfe855d28ca5e944c15465931667f42ae896712fe3d5468f8bdd1306452c60389891ade2bd491f898116164fe49a8935b1fb25d34a3291492bd22df48b39625271654fc7648bc720d25d8c64c9131356e493c66e96b124ae458c80f898928ca45246038af5247e2c2c4bf898127f24d449ad974d2bd22df4b12938b22ce3b245e39763193244c47ec953f356e493c66e96b124ae260c83481b513163814cfe89671a3e2f748a5855d1ade6d346798b8f26324414a91973d1e66339c67e94f12ece3604aa08d711aca49ec93a8ca32659458e6c495e7171e4414b9e8ce72fc6548c799916324ee328c99655e7930606d427182890266579c8ff9173310e0634260847f067e46ba927cc0715ea2c2c4bf898127f24d44af48b7d2c4a4e2c92794649d932bd44bf898127f22c2caf48b7d180e4d44b12938b1316519470285f51312493c76455e9931251948a48c0715ea48fc585897f13024fe49a8935b2e9a3f64cfe898b12ce347c5ee89830aba35bcaf48cdd2bc226244c5946512fe57a44c08e050be617d4cfe82dd12ca25744c1855d202957865e381b520d258f479795e11f2a36245f28f932c9254fcbd78c99208a495c67993192a463ccc8b18cfd2eba339a7aac2dd07b63d5280ac7f5127a557447786990ed206d480a87952bf24e4c30a915f33f140563b4867f0d3223bc80a85db0fea24f4aae931d04ca095c0ba81733322457cd098fb6abd33814cfe898b12ce0b744c1855d07be3d84af4835d29a6099482b571985ba12fcc5e93c9084e00ccb8c832106313b2647787f5127a55742ed87690cfe1a64ca086c31d921854afc949d0f2a568c7725465980e2bd491f8b0b12fe26049fc935126b65d347ec8e0533fa262c4b382dd1a3e25944ae8bdd1306452c2ae89891ade261c66f83df1ec257a4679835d28ca67f44c58967130e0b7470283df2bd20d742ae8f611306534c1329056a8cb2df4b1291670d324e2ca9f904528ca2f1c0da90692ec63afc64c8b8f2d624414c92973d19ce5ee467e95231e664b6c2918d8922c66ab478a9ae69c0b67f44c5896705ba260c2ae898912fe3814bcf96a7358e0a2c9bf955f130e24f4aae97db34ee67f42ae8e052f4a260ad3bc69926da696c33e96c1036a69da702d9fd1316259c68f8bdd1306301c4c48d6f15ea48fc4bf898116164fe49a8935b1fb25d3470291492fba2df48b39625271654fc9278cdd208a4e245c7922d19325ac492b9b6b131238148a48c0715ea48fc585897f13024fe49a8935b2e9a3f64bee8b7d2c4a4e2ca9f924f19ba41145ee898322ce4e245c7922d19325ac492b898b0fea407c34c88ef33fa259c68f896512ba35bc46a8cf32632548c79993d519ce33f4a7897671b0255046b88d6524f649d4bb0888128a6169c8a698232dfe61747db5b6b9b124f5467397e336d653c46798cfca713301c57a923f161625fc4c093f926a24d6cba68fd92fba2df4b12938b2a7e38149278cdd208a26244c59167229267f44b38d1f1ade6d4c6798d8924aa5ebc98c9b6b29e233f467393d52e0a4e245e39762af5f328cd79524f980e2bd491f897f27f24d449ad974d1fb254fc8b38b7d13124524cfe898b12ce0b745ee89830aba35bc7b0938519e643845c7922d193244c4d5b925525b636249278af522ce2df44bf93f9245a452cbb08ca327122f1c834932ca49f5d7468f914b249e5ebc98c9986a5b7509cd0a53c9a79262f2beec9891c0a45246038af5247e2c2c4bf898127f24d449ad974d1fb267f44c589671a3e2f744c1855d1ade62ec8338d8919ba5f744c4898b1c0a25fccfe855d1306259c8338cdd317636248a48c0715ea48fc585898127f24d449ad974d1fb2347c6b792db036a323ca23904533462e3ccdc938b35de495cb828ce72fc6548c799916319e633f2beecbc720d258f45e78f9517ca3e4cb248cf32a7e326482296b124aa4c64a918f3322c633f4bae8ce6b347052caf34e05931667f42ae896705ba261c7b08cdf180e2bd491f8b0b12fe26049fc935126b65d347ec8d1f17ba260c8a58d6f22ce38145be9625271654fc8229465178e41a4bb18c992d626494cd1898733fa262c4b3855d05ba3d84a9294273429668e6c490e1171e) (q (ReplayFast.packedGroup 6 0xffc4c196bb2b5225544bf874934ee5feca3e8f992a76485c7fb88eb11ca420c77086ed211e5ef2a0dd9290ebe23bcb6d8f0b130a62e478b83ff2b4e4f9aac8d5911305595eb329b9f131667f4b2b8989113a455c4c2941b07fe260cc5c91592a765a4cbca81b529b24f9cc8496bb2a7a149ca8c931b0e3e4fcc8c195bea837262cb329b9f2cae22746c48af5247e2f1cc29926133fa26246b7897f13022c2c9fc85f70ef64d448be9425179e2614651914b2836323c926897f131267f4b329b9f2cae2614a0d8983323a42c2926d24d16fa49443af916722b26284d33962527da5b6c8358905120e1c844c18bdd333e41d4a55961f20d25f0468f982719e65c1464b92552dea4c64ca594f529e233f46738ce919be5d8478994dd1ed6254c5c793990dd245d2a0dc9810d5a262c44e908d283650a48099988acaf595c4c2594b93161fd4ca58cdf346d595eb2b898113066a54a2083ff09b654941728559036a0a2cd3b942704be62e4a2e852d20fe53e2a2ec983036a136cbfd54f9a3363fdca7c804b28ba3c12b2bc97f33fa260ca9282e53142070c2ac965707fe5104d4a828b284e097cc5c9a771306136cca29909212a14b4a88907f01a23fdab2bc5592a4a0b94b2b9665373e25fccfe958d325226244c598a10e42699c3bd85f70ebe2274b6d94aaacaf3d8496d558d93065494ac69657352a5a92b2bc9811306595c7d281c305ca0f7cb32898912fe15640aa95bb051a0a04c9c98911c9e3d841e6971906f60adc1bc97bab27364741328559327212fc17283df28c242e48fc9a850a364f249f494a89f4b67f4c50897ead4b4afcb5254a9806652a2b2bc4bf05ca595c4bf89832b1a26242ac92cb31223e92b52da952d4952ae9f99071295658a2b32c98933fa599494e898b0aba261cd2e89552a7a1fd4a7e8fe5204e0944127898512fe1d6c38c943f0d5a1d443ba995f256a260c4c389410bb61fd416e94d72b6a3e649bf8f9905ba25fca1f84cd02425aac88f82bf35823c229bfd37f11e623a498598fd35894dfe4c39465230e4dfc43d9b73269d4a764c28af5247e4a74c128f8f1f224d6c8b38b7d2bba36244c499fd3612407cb32898b0e3225fc3ad86ad32be2c344c08d6117ba260c2ae8d6f22960b741ff938529b267a491c92b5287e1d4479a82510efa3fac647924d356e22fc47988e9261667c4c03913f2872511c651961f304e44acb19930306c25c1485591a0b56f2bd491f929d304a4d6c7c78f9112fe48e44c499fd36124e144c595dd1306657c4c083ff2cca09447f58c8f249a1d6c38c86ad0aba50fc3a8877d256a0b74a6c99e92296459c5be8d89203e35846b78f5b2da241d46519251356e452c57a923f253a60949ad8f8f1f2225fc91c898933fa6c249c2898b2bba260ccaf898107fe59941288feb191e493438c855d0eb61ab4a1f875105163d6cb688ca324a262e483a877d256a33cc16e94d933d2459c5be8d8907be0af480f8d611ade45041ef897f33fa262c38c9b8d1312260cd8482bd0eb625a4356995f0dce1b4cda99b1133c24ad44c2976b215545065c792313602587cc13925522825c1464b96f52632497c931926b2cee48ec8818d812ca2603c67e8ce719be6974c1a8f0f2f5a4baad5bd63306c242ac5c7923122826c04b828c9730126adc98151a1971e3dda895cfc310d2218a8a0d16716fa0af4586898117ba260c57a897f1eee148cc559140a47326244c599fd0e3259944bf86ad05ba657c4c083ff29b267a494e95dd0aba6624afa92390e32157416e898107fe5364d1f83df1306094412785490a9e56d489583ff05ba260cacd98b927ce04b4cc591a13696086410e804b1fb544ae89594612ae23c240968e5f23413f6e9f48ff6a53b2624cfe9b09253957762ac9665acca25fccfe898b131225a4aee89870fea52c4d2e9775287e3f6c4bf8719287e261c3fa898312824d2cbc985db32be26144c3979f2f9e55b419d82c509060ae4ae057cf851625fcbcf83ff29ae4dfcbe794e29fb7261c4a085db0fea21bcb338fdb10426132aeed6652bba0f7cbcf8984abbb67f44bf898b0e326e344b486031312200cb32898305166c2415e875b0d5a657c1ef95dd256a2614bf698b905ba0ffca8293852a364f041b092c31f464ccc09899c92c7e3fbc90894f71f5a43f49538e4b1cda14dc29690a72dae542c26084c924425c1ace4c8a9114e25fc7a893f30b3a672484186cf0dca51bc3629387024657b2aeec3df33fa25fc4c58719371a1df44b486031e6a2624401898336120af43ad86ad32be5994cc491572bba24ec49a89852fda0ffca82938527820d8496192111fde58fccce912b2a420c3c9a78f4f111221a436491ab309967a6cf4898ab33b1ab4cee9ae30dbe46ac9f959e1931666248ab99dd33c244aab32c97f33fa2604caf898ab3fb67f44c252c18ed24b02a32c9870bb63d6cb688fb8b3fb67f44c5946512ce0b7480f9b9f1ac2260c2ae8c07131235bc57a923f12fe06d4b3291490fea176c4a0999d05165e7cd6397a52dc60f6c9bf956d04b633745be869b245e4d540ed81df1f0e4d6c7ec8cf32e9a579c9b98b8f191e48c4a239ad7208a6bbc92a93191e02362425b9a62b33b301c57a923f161625fc4c093f926a24d6cba68fd9131259948a499fd131651944b38d1f203e6e7c6b0855d1ade) (ReplayFast.packedGroup 6 0x3584dba5b77a4c65d9cbb9d26b30ce5dcadbcd31924c6548c935965136f1461e4ae88eb230d6de6c339b78b6eb6dd4dbb97471f1a641480f9866ab97261c4a7955d2b953ec62098fb0ab971a644c389810ed219fcae599412d46696c2f2864f23be220c43d86151dd61bec8fd97b520655996b3299fd130615444c29b873626058cd0a566593121a644c1969912fe67f4b32898113066e34caf85552a8e2bd44bf966513024fe45859351247e6e34caf8c071fb23e3ca12974d34ae67f42aa89832cce4ddc4c38941353a3c9c2ed914919ba26148a58ca3203e35846b78b7d26e6459c3b48f7f191e6b5cd779357369e5c6cbf192c124be603c931965130ce506c6bf934529e2347c2fc886f1f8e674ca3286550ca64c2a80bcd1f2a4633cc80b503ba2261dec9745667acce40eabdac893132d572e47786992b95599edc6897f130a599cbda8987353a59944c0909732be67f42aa954713054b066798cfca12f24fcaae89871e4e23bc34c87690cfe425c96086c32aca65b4b5186f70df643142f291fb2f655ed6cfe855505ba5ed2b33c89d371a24fcb32898112fe40a42fc889112ce200cb33898326ee67f2b33c9870bb621bcb5c96672fb61c6cafd9add0ca2209c9cd55fb9006259c49f94db0f861f0498e8fb71e161e6cafd5b51aca24d146bf9b50b71b67f42aa89831ff667f42aa9b8d130a25fcb328981373e402c8ab877b0bee45f4cfe97b5130e6a7449e96cb2aba3c2c7528987127a55744b486ad0bee1dec79388ef22b21d7ca6e92c926da19f448287210d8e1674d1c93f50f2a3ba49c98ed92245508e41d88372982508aa3dc8ef32d96e36dcf900b12fe59944c0877b12d21ab444e88ef371a5a4caa5947aa0172bd491f897f2cca26049fc8b0b26a23e3ca128f9117ba2f1c97b898320d260c49258c072c0654fccfe81bb373e35bc4c28ca322960b74c04900b171e5b1cb24972135f65f1468f97b5130e33748a49a9d127a5c6c92b97e32aba548c799901f24c633cc67e94f12ece504493d92752ec255ec3ce98051e565afc7a98b7d04ca4cfabe2c9832cca2604cfe81bb373e259c40197c5127a14449bb9a23311e0dacad8976caf8b260ccfe9b59130d402e4c1900b33f940eeb4c8982b6a3499cda8903aaff733f4dc9ccdf2e3540ee81d91532ced504692c9b5122a63e3481d901f1afd65864c388391df24e4acb6d36d32da3c2a80bd65119fa619ca789153268a3e346bf903aa837454c81d8f8ca12f2574a6e50eb99e65ab2749d76730cd470ed7591c2ad97261c75a8eb7316e5b2cb665b2f88a26cba724ce111c2a392274bce9b1d2e3a4ad08c5a33421382e7038e0b21d545ce270828d22e550567019414a92b582c7fc9494a47b360c91e5b519b066d42885cd832215619e6c09b50a4b335946b85131993244c281dcd8920755d1e6c49746a4d7362493551539b12454ac13d82724b15ab6b569258a08b411492c5255b04e495289ed6ad24a9495eb569256ae535ca489e573dae7a33a2cbfd97f12fd6d76889819536b93d4e7a98984b63310acd8c568583765a12ac1c2b72b055a5ed789696af035e04c335991a82e6642aded08b2b795e46bc88984b4f73864d3d54a7af02529ace9d9d3130d43e62a490f8ae87071cba14f2791263c9a8cfd19f1309543e479950eb47f1574d1f5665b3fa260c9bb96649d173a2ca97563b9262254c49756278fe2589aa72c4cf2cbd5b36b668986a63f135c1ac931eaccb2624cfe8555130667f4b3281cb29ca261434c9b9f051614cc4c3897f2c76425c1ff82dd1e36506c80b996128226e4aa72d9fd0aaa67f4b3289830a66072cad494e5130a3e6414598b907fe0b7412d97fb1fee077cbe28469009604c489b52cf8ed221bca32541b8fe2589ab32c9892cca2612b51c98711de253ca325665930667f40e599fd05ba0ffc4c19665026614cccd582932f8661a2b32c3ff05ba59944bf875f130e67f44c185330d2a5a8ca0d92cf0826176c14581cb202e3ec48909465239e4e5c26788f311d223d4c7e96a712fe682ca489813076e5482b53d6a72d32104c4c1853332be13bcada96091fc1506ecfe897f13065a8cb32992903960b741ff8987202e1d7cb6d8413130e550c89096c0b24f649cb6056a38aaa67f2b32d66533fa260cb5181cb2e866c4ab32c55533fb262ccfe89692cc9595e4c5893112a64632b32c98b2cca6e7cb2b8987127a2624cfe87f512fe5574a0d89810ef617dc35692871e261c7c390902f12fe262c4c49665373e595ca0d8981130e1fd478999fd250e1c7c3909439130e1fd4440914d10466e52a1cc93d19e65ae468f81c313062274b5d915717ba2f1c57a8b0b27f24d445e78be50bee1dec834914919ba2614a1c94f119fa339cb8297c11f2a138c09982890296416484c97c32e5a4f9cd018fef308950e64bf898933fa5994dcf96571316261c3fa941b250e1c7c3908cf32292337457a923f178e4984d078b0b13024fe49a88bcf2872614c9259a57208a49544c2914b19465ae468f8d6f191e53d4c5d8984a9eb587c6c497f5263253d2817c75f11de5b6c81796130b3a5af2a0dc98b2cca6e7cb2b8987127a2624cfe87f5130625fcaae889d0d5a4a1c8ab96bb038656a4a0d898b131267f4b329b9f2cae261c49e87f50d5a22748ab928703863c4cc5c89852b22)))) (q (q (ReplayFast.packedGroup 6 0x628c5ee8cf322ce5384a6f9a7f2b9239746038af72e9a48c4b0f9ad724aa4d5cd7d931924be4d9cc078f6d19fa5d847cd9b1eb36b2614cda8983131259ac0e5853308463b64be2903f20ca149c805566b930626244c5966b310a06d44c1898513126a8c4c5946d270a3ba4a9e92992726509cccb898134fe0a2c8b695991e0a5234a2d8f089dd3260c7748984acd7328c4c2914b13164a249288c8f12ce2624a368d6f2cc62df47c49a41171e628c5ee898319e61a648b39a39130e33748a4894131066a8cd81966b3596260c4c2898936061044d1c898713162504a3684db0d3223bc33f90f1287a4faca9e90c507ce1c94d3e9584b5973584d65953d2d7651a4d2e88c1180e491c967974d2c062bdc9ab8f412e36497c67e980f2ca268147bc92752ec25924dc6922310723be439591d4b36b586ccda836b06d25112b0dc983036a2624b31961b11ea6b4c83a8985131651b4177960d1a3e328c4c1917316fa3e24d208b8f314633ccb51869922ce65344c38cdd2da65b944a08fb7279a21fc43c916b15ee5baca0b9a5f207248c4d5c967f13022c2cd808f1b1e4e515c9259a57180e4b5cc4192bd30126b6498c95231e661044da28d6f17ba260c242848125fa4c8c9b791e9245a112cb908d6125816d16c20940712a659cc8109077120a44ec7e687270d856536177960d22e66534a0a835d284e1044da292dd2d922654296917325fa104474b9349305604c49658fa2ad93098cb644e97932a08841d58e96ac37347c4c29a4913022c2c7b08c8f1946598c5be8f8934822e3cc5191672ff26c04b0f898b251226148a59251131251b46b78bdd130633cc34c898719ba45244a0945731065fd46039319257a548c9ab8f332e3633f4a7897671dd6681493d88ef0cfe425c93a8af72ec248b4c0082670f3620e4b0d90630e6269f27b0c2ef1ec2549496d57c5a6ee621276cc983130a56c61f381cb09b60bbcad891f5288a68541b5920d262e509aa35d46b34f162164c389412015665e47a898911224efc7a899970bce62129c9cf0f26ea3d449df89809dd34e1420884db05de0af425b92db2c866a148625acb9ac2260cd819aa32cd610444c48987229233cc651914b13164a249288cdd3106323c4b384db1ade598c5be8f8934822e3cc518bdd22ce535c862932334fe2244ae48c07248e5d34b0193571e825c6c92f8cfd301e5944d028f7924ea5d84d658af729b717e4a6d5a3987ce262ca3684db05de0af4a92940508224b6c1b0926f350a3fbc8a394a7214e04b4c1f579b84e24d8abbed5390eb209629b3cd6f1ac2407c9b356edb03a2bdab33ccfd2e36599c9ab5367aca24d9ab33d6672579515ea2b898aa79748ec80f9866abdb3944af6598d96162f744c1916716fa2e3ccc6922d15ee4f2cb765833ac9a0f9c4c0828b26ea60cc7828e512efa57b2a2bc71912d2515c7c19774b38f1214ce35a3d9f6e418ad68dad1347a5b4ab0bc1230cee585cbc550f1930e1fc44a7867f0ed243c2dc9dab9372559f67cc9911237662bc8538f0913ce0ae4848967d071e5e6a887d10f269151162a992daa0ab420c82a4ef18f4244047784f9bae366b7466e51f58a66104ca6b91f52189545ed0f97c2ab6356c41599516a8eb620cd7996b3a43e4c64b59538fb2224e3c84256b3aa465dce6b7901f2ee55596bfa9564a1d76bec8759b932d6554ae4b3952ab0574d24c20812d305549f6040927d236e54e4a3a53cb8ed2185c80152c79e561894cbf5b0791f21bec3605acd80760fc47329acd1c2a0204b3680f90191399615e9acd1f3204740c281ad1cca6c1c9f45acb96fa301c5c79acab5036a04783544995ee6dfc5c79ad7257a512401d8b2129be4b1c9c79084abb32c2c57b922d2bb25dba878c98710de43c4b605ab396fa6acaa39c3f70992150ca3954bba976260401d826d07e2053c0a994d3279601ec7cd944501913e0637c8f80a593099cd3d54dd85d24f72805c8f535a66b42d6ac4cf27b94af65ee8983257a6b52d68dad1130d6e7e97b8af736fd6e36603964924466004dc65acbb59648b2967c9870fe24b3a923cbdd248e260a911c981161a4ea49115247b5964af2adbc67b2b6d5ece34c88f508265ecc46d4f4199ba6bbc9ab8cdd1e82491a9cdd7f934b16b7613381b51f9269ec7d955fb8246400abd9d53b21895596875971b2ac94316a6b98aeaacb5ee4b5952c1ae364b027bfdb7f171e51247bf546599464d5ace9c1311e093f1ed1d995aa58333f4b2894f134093dfe8b39710a6e71b34ae75667b1862c2a9fcc44732b561c62d29870b5a321acd685b8da1a26c7a95ed60b171e2df48b397f92e216b2e8688b0aafc75f8cd6592bcb3fb4bf4cad5a9f8e3a6a7abdad44722ce6c0295fd165257e47228fdd42720ad442ea9e95f4a47b4ccc8e4519d9276467292cd25924ce48f488596769dd7499c92c923d1f1a442e91d910b203e35fa921cf3f24855a8eb9a92429f275254b9a4e49823e385470890a71c916966d759ad534b23e4adc9d3192f724524dc94f6dae7a5ee467e8f6ca51b412c7408ff6ad130af426696892519633e1ff98ceb2e74c64b594ed59daa65cadbcd21f36f15d1e34c9a112da2133c18b56b3a43e548cbb956ed9302193cb764ff39fe6262ad5fdabf2d65495e92b95d72d595dceb2894a32ee5696e33f9a5ab6eb) (q (ReplayFast.packedGroup 6 0x4c8cd018435087e590ad01cd6131b2487c9b3952326325fd466f97e10682680ad95c983036a260c4c292d73656598c47a9ad3180e2614aac8f1729be6362a47c983036a599c4c299b51dd6262ccbd953b1306523ca468f39180e4b5c16e8f3aa91f261416e948ea447261c66e96d32dca250457b96eb20d248c4b3f9b012e22492cd2b9883244621e44c589410d3219fc44e9190a447358490f93672a464c64d799ad72f82301c79c9222a3234cac8c888b71f99680ea27919eaab3260c133955934f63874d015b2b87c6260c8b9843b086a10fc8f4803106320cec19f831b27d214b4c8f8e971e113cee707898b2cc638445be8f8934823f6479d8b8f31465d344c1898534664c8ca469b2b1946262447a9ad320ea347ca36917319e65834d639047161640e495e980924aa49f44c2960d130645cc34c99e7057a590c22392fb0a5a4d24098940d2f5549f66b098d9243e4d9ca91931935b2337cbf0944f2f3667f2a47d9b52cce3bac4c59663194665eca9d88f535a6347c4c4898528da2df47c49a41171e628c4c196a322ce6b1c823898116165fe4d80924b34ae3ce460392bd291e260ccda898b1dd62614b339ac713023ce496b9047207258341f1997b2a7623d4d69898928da45cc33f893f113a49f4a9e987d289e656c22392fd089647a293ed9b52cce3bac4c5997b2a76260c4c290c511ea3c5cb3f904720722614d63898107c66b4c4c4946d13061a6433f993133ce24fc44e879924fa22d471f8e4b1dee4bcca5091a923de3ff42f397ab1e5a244c7869592a91f523ca9e998d1ac2602481c898920ea33cc18d9407196e3edc92a8cdf23596636cad8485331a429a8d6d21f35e646b2a47c98329ae4314cc6d0a32ede3c5cc6c587d9ffa3b5445a4f39ad0625a499d58d99ac22df47c49a41171e628cb5191672ff26c04925898b34ae328c4c4907517ba260c67992bd3012495490f93672a464c64d6c9afb19be5c84ad098d8b2bb53c467e971b2e4248b4d248b0a9dd7599c68f8989130a262ca3699b5130645ccb318b7d1f1269045c798a319e61a648b38c8f07ce452c16e9a4925120f3c4c08b0b20723c9cbfc9b01288e3baca0a82bd2f3661fccae92b7256a593479c90ed086a5a344828ca31ac225a4b4b961f180e495495e921f26ae4d9cd7d9b932a456576cda8989130a262ca3696671a3e452cd2482dd07ce0f3c81c8eeb057a5014bcd92f906ba260c8b9995d2666502c018831f06360c84cad96f929a2429c11e987cb2bb262cb338985349226041f392f91eaa0b744c4946d336a260c8b98699282a0af41ae979b30fe6574a9e852d132a4b5c38c968312d2463a775cc8f13164a24b318b7d1f1269045c798a322ce2c2cbfc9b01288e26046b78bdd130633cc4c4898719ba4524a2b9883180e4af4d7793192a463ccc9b388ef0cfe425c57b8ca326ae5c6c67e94f12ece3bac933927b24d649d47c6976124766634916948f30cd6576bcd898322e64e8470b80812a2e3a5c098826325ae657cc95587f898261fab33c989130a262ca3699b50d32259cb3388f532ba65ec83988a9120a241cccb8f2523e62602b33c98b0d3266d44b38983130a45ccd8183e705ba599c9c2979b1e3a4ccc4ee8f0d281600c4b26833b067e424cb4688db21a654ec7a894e1214e4314cad953d03fa14b4a27831b308e458278ec2dd1312262c34c9b0312ce260c9c282bd1e3a4ad420b968d2532664cb268f5d2a7a3c149a0831b0642647cd429a029e3b26244c5979b05ba6c0ca36898322e63c747018e0906c24dd49379a85268226047f79147214e0fe4ae492d7363e14b44e6914f307d3c764c1898b13121a64a9582bd2f364e1416e9b0322e63c74267964d27ba3d74782833f067a04c4a8b953d0a5a4a649f494e12bda5b2278ec9831316262434c952b057a5e6c9c282dd07ce6c0c4b3946d22e6236c869953b120a229c4549a3329c26ad485390c5025a54f42968f1d27d24724bcd938505ba0f9ca36917327d2502c7ae83151e0a4bec01e8e5107f2396cd5393a70e3a0dbc9d691c113014726a0591c8accf262c944898522962624b318699336a54ac6478d6128da2df47c49a41171e628c4c18cf3130e33748a496671316261c4a089892292337494489852296323cb318699336a54ac6b0896728da2df47c49a41171e628c4c18cf322ce54f4b5d9a5d180e5d34a2398831946587cbfa931924be4d9cc078cfd2e364d5c95e9ad7161a48c472e8af6accf599cbc98c0719465d34928961f31065fd498c925f26ce603c67e971b26ae4af4c618b0aaccf26244c2898b130e452466e92892296323cb318699336a54ac6b08b7d1f1269045c798a3130633cc651925131064e84d3f95c9180e5d34b0f97f52632497c9b39667301d3c964c58f2512ce1c64a4d99e91e6a3f0cc058996a3e7630c4c15997931262141f188a91e4a23d44b38699277e41ec9d299972b4666f4ced8953132e4084b2a8fcd1e561b0c35f872f007a47cc32e91b6a743535c16e9b03218a6ad4a9d93a127b96c7ed8190a705ba535c9a490c5356a11bc26a9b54aa2f0b744c194d726926ad42409516a39347247824f1d930604b44c58f1d05024b5c10c8fad0e323fbccf4928b307e24ec7e154e1930626244c596630d3254ac944914b194649441f38c8f1ac22df47c49a41171e) (ReplayFast.packedGroup 6 0x3c9c8239039261a0f8c6b7961b203e1ee43df95a328da67a468f88f535a641d45ee898319e61a6433f99e733ea2bdc8a587d90f9e1f544ae925528b26c1c36087651f9a58c4916972135f66e4ca918f3324c649ac7c6923b30ce5d9ca788cfd2e36337c1c1934d0cbe66bab50c9831ff6323c8bc898522960f9c77582e91ade598c5be8f8934822e3cc518bdd130633cc4c49167203e5a84ad8937733563374a6192f51a3e430c4c08b0b2ede5fe4d8094473106488c4c48983130a5a84cd594c319e64ddc66e8c8f22f2598c5be8f8934822e3cc5191671dd60ba41f392f521862c2cbfc9b01288e620c4c0976f1a3e56c480f946d229635bc5ee869911de19fcae58af719463ddc9ab8f412e36548c67e8f3329e2498cbb3941124f649d4bb09ac3180e1d648ac9a7d2a7656148fa52239ac2519490f871912d262849319222a5eb260c9bb8987128251cc20999ab0a66072ca3682e922e6259c3e187c12b464bd44548fd32fce24bc79696731d3e3a842419516afcf51cc20983e71e2222a47e9892f2ce6120497e93e907f2502cbf352f58f861f04ad1885f13064ddc4c383e705d24fccd4092f5130269fc7f7828b34ea3e64856940b1f755a864c4898528da323c8bc83e71dd60ba4b318b7d1f1269045c798a319e6459cb508d6133ca26244c2946d1dd6259c3e187c110a2217cad191cf130606d44c2898913063bac17493850f821f0cad1885f12ce5a84a3696ad2b9226049ba928d12ce59ecd3c9b1524214a3694692a9256a4adcb2696fb0062633ccce8245225a45fa946db03130669fc853898126ea0ffcd3f82bd07ce099c29196f727fe69ecd53928d219639440259582ad5b260c60392d731863bac6518c8f2cc62df47c49a41171e628cba6961f130a26244c19a3905d20af4c3f979b28da1f043e195a333d245e48a592512d4235841f3917319e626045858f27257a4d5cd7d9b932d5a497c9b38f6d2ec254bc74d8f1f099e45a278fcbdd1306598c34c916716fa2e3c74d8f1f2eb65c1c916803d15ee1da48ce9022a39f261c4a0967b34f2174c97a8827239d679668f90c313022c2cbfc9b01288e67941f390c3161626041e7960d1a3e35844c4946d130650549c292db363e323c8bc966316fa3e24d208b8f3146459cbfc9b01288e2624793901f229635bc5ee898319e61c644b498a12d0667a4cc48af71276328cb0f90eb26ae3ddcc399a98b63f06d44c19173057a61fcbcd9b0307ce4b5cd8f8995256e14b4a058e97063e5562cf2c98719ba4524a2b9883180e487c95e9aef2632548cb0d9366b5336a64cf29630aa5f0ba415e987f22960f9c8b9952f363e6bc495a980f2e1e5feab50c985203e2624647917922960f9c77582e91ade598c5be8f8934822e3cc51898319e61a64d8496a1180e54acba68d1f2186511c58592bd30225ebc1f383cf2cc258348b982bd2f3650541ae987f353e6c7c96b93332816593418f831b27f15ebe4c38cdd22925ebc92a93192a463ccc931926b1f1a48ecc33976729e233f4b8d8ca326ad6c7e4ca852d1d2e6c7ad4fc4352c9a4ada989c03d26255a8649f889d11de26244c2946d1dd61a64b5088d5119e586c38d9a9e9dd7260c7fd89892cc63bac47a9ad320ea260cb338533039666d46b78b7d1f1269045c798a317ba33cc4c296a30d32459ca36997b268654ec482890719464ddc80f99ab1cc6104cd19898719ba6214b7296eb21464c8c68f8af72cfe41a49189b012e22492cd2b98832c0621e433f889d2321580e6b0921f24c6580c60389691e725234d3f97b2ac07347c5ee89832c066bcc98c95232ca2619ca0d8d7f32ba4d12775c9831dd63fea832c533082641949e782dd07ce4fa4a0597ef293e11fc22184492a293baeb3389830a66072c77589871312452466e8c8f22f2261416e914b07ce66d48b98d6f2cc62df47c49a41171e628c5ee8cf30d32459c80f947308264e84a6f9a7f291e598c4c48983130a1a64cda96670a663bac0e5898708264e84d3f8f2728e6407ca36914919ba0b741f3917319e6259cae492d729b6576445388a933fa4e94d40953b2d6e4eac2d8902526d600f44748fbf25663c8c9f459fd9122104ca3982dd07ce45cc34c88a7115224649d29a8127564f8401e8fb72566501c19e99fcabb3598c5be8f893482459cae48c07171e2bdc9189ad7191e45e4c51974d288e620c34c8967326235844c2914b1ade2f744c188d9099e328cb0f97f52632497c93193572e3633f4c07965130ce506c6bf93451ef249d4bb098c32bb1523e68f9a491eaa4be41e78b0b2ff26c04a239883291e104c16e83e721d25a4ca9d92d725fa527ccad8fbb0636502aa47cd61243e498ca32995f2447328c57b8f771e824d5cb8d9016a8cb407c6b78d1f191e45e4b318b7d1f1269045c798a322ce692458597f93602511cc41921f24c6452c60392bd35de4c6480b94652e35536e44894da9dd7260c9bb9667b36a598c5be8f8934822e3cc518bdd130633cc4c489852d46459c4c5946d2cce347c77588f535a665ec83a8905120e328c91199b52cce3bac4c59663194665eca9d898911ea6b4c83a8d1f130a51b45be8f8934822e3cc518cf30d320f8c97c8361291e4ad420b92b711b24cd4ab589692c1a411c4c08b0b180e40e47ec974d257a695cc049ab924aa6cac7088e130086))) (q (ReplayFast.packedGroup 6 0x4accd8190a7130e0c6c18f979332b56a6e15f8fb73536426c30d9420b2875e6cab7814f32aa647c7d1898932866684c6359439316259c4c3826d1302536cbf599a11c6e69a2c8fd79b130a0b7401d83e7131609b4d3a92f907ae26044c48967278a261c4a094db28ce4acc2669b03214e39f418d831f32b6647c95a9636a78b2614ceb979aa5d3261416e979b00760f9c4c5826d25d21ab44b4877b130269fc9e29a752abe5a24cd08987328653f4a948155256a54f49d052e9a2265e6ccaa92e933424cca775c7410de1576e27d97f0a87f25a438c943f2bb56de6c419b78af37260c7fd979b13063bacad886f5260e1a6499b8985131251b41f387e30fbe4b1c9bb95f6ab634a24647979b1ade598c5be8f8934822e3cc518bdd13063bac37a8f190d32459c4c48cf32b624ddc4c38cdd12826a748a4898522960b74d32828b16165fe46519b012f6a587cc4197f52632407ca9c84cf11de4f746b09ab52646497ca45803d2daa49043ac8af7180e51947bb922d12ce5d84d5f927724ea603c7bc9b50a9170b749ee94730826260c1409173130e0f9c29981cb061e4acc15f833f067a4fa4821951725fa3dbc1108f2d0262522c7dd9b5d20c608e4b7c5a65930a0b744c489832f3656c49bb89872292337467983e70a66072c7758f190d326994b6d8f5b2daa3584267803d082651cc95993dd067e0cf47cc951734fe04c4d458983130a3bac78c83e70d325e6c0e59a652daa00f416e92b31f3269fc19e833f1eb6133c187947322e64ddc4c39a9d0a664e54ae48e7d25a64b5c9948fad20864bf4c4b5a8ba8ca6a2c7de995f064239f412296f8ab63260cbcd95b1130968e681496b8af375e6c77586f50d322624d1c933727064c1c3b5876522621fd44a097a70fc61f7c7b194c1103d44c6b318b7d1f1269047759a3931c2301c7ec8b8f31465d348b3975115ee48c4d6b953f0dea4c1c2d089830d324cdc82b93832f3626248a487f519e625046b78bdd1e322614d5193232262058c0e19333269644ec9dc8f2d03f6660c83b9054a2634fbc4c08b0b245a328c8989721227a69e468f994d19ba6b6498c95231e6644946b096512d426812892c9410f3a1f8c7b1909ab4f31fd44a087bb10d6259c44888632962181c9d29a791ea24ce43c987232532208c40f5a39af3626248a487f519e6598c5be8f8934822e3cc518eeb22ce323c9448985229668e48928d1f3492260458594572ff2301cd809ad7288e604492a8ca326ae6bec98c95231e664d9c4779538a24b68e44c282dd22964a24647979b131245243fa8cf32cc62df47c49a41171e628c4c18eeb1e321a64a958d612a72133c9ee9ab534fe515c603974d288e630c58592bd3022328c92a935735f64c6492f9367301e33f4b8d8cdd270a5934d429124aa730b741f3867b0dea3c6434c95b71eb63d2c01e953936424acad1cc98522964a241f38c8f2f3626248a487f519e635bcb318b7d1f1269045c798a313063bac78c8eb91d6a3ac434c916734723374d2f8983130a262416e83e72f36598c775867b0dea3c6434c896734de44cc889828b130212dcd0a94a729b63d8411c88bd1182519c37886ed2dce00f43929036b4bf347cd2f89811616515cbfc8c0736026b5ca239aef31064c64a918f332efa277465193572e3633f4a789767340a23bca3d96db04ce56dcc58803d364d5df61f389411306598c77586f51e321a64bbe88bd118a230483b99892c6e3cb40e197c3294d44ce4b384db07ce25044c196631dd61bd478c86992efa22f446081b52c6e6c0c20894a7226669fc7969076aefb0f9c775867b0dea3c6434c95b71eb63d2c01e95392efa6c9ea3384a7213944867828e71061d3d861f3867b0dea3c6434c95b71eb63d2c01e95391cf95e6e4c38eeb0dea1a64bcd93372bde4c1abcdc98713060af44c282dd22e6261c1f18eeb1e321a649c2979b31ee133c849964d1eba00f4999966d2daa0a04d3258f785ba0f8c33d86f51e321a64adb8f5b1e9600f4a9c99c531ee6ad2d1cda391ec13ec64c58967113a5c3cc985313a9ae647c95a9968a60f23d498356978d3241d4b4b89051f01398e0e58e629d5f3acc75782dd07ce4f7419d84cf26264acab50d4f119fa452cb8d55eba84e57aa775c9831312261477596a111ea6b4c3dd8fb11dd65a843df87b90f7623d4d6982e9130626244c2869928da568c89085332fa2261cb6989411f6e4f343e9887f10f26c9ca0b99bf35123d44b0e89811fa619dc7938f2d1db61b0479e93490eca1cb4810848723d9448677596a10f721efcad18989130a51b447a9ad30d3267a48908eeb2d421eecb0d87b90f7e568c17489850d326b1c4c099e7180e1d64ae396832afe59c47e9867726e5679ecf38d611dd65a84651966316fa3e24d208b8f3146459c3dd898505d26b1c58597f936024af4c0496a32496695c4c0961b131251b468f88f535a641d44c18cf322961f443ea9255243e4d9ca9193192fea337c4a092f131b25164bb75121930e5b4c4a087d310fe21e49459b2712aa587481086770d813ec64c581cb0a665f444c38fb11f6e6c9cb0e8f110cee104c89097ef209a28943e990032a7262c470d9062a8b3099c0da9a7ab3cf3bacb508ca32cc62df47c49a41171e628c8b387bb130a0ba4d638b0b2ff26c0495e98092d46492cd2b89891302) (q (ReplayFast.packedGroup 6 0x62bc7848f6f09aa458404897d732fa6742aedd2e90382576c974979b04da5fc495555db9312576ca5d9043130552ee4c492e9130a5e6c4c394bb1305576e4c18989130a4ba4bcd826d2bb6072cbce9955348a096c96b8981051a52ec4c3894128da6b4478a96f326f64be2a36d79b130a4ba4a5d8987128209b40e5825b051a4b5ca3695db07ce00ec16e8fe32ef66684d8192b3099a4fa4888833b334a5d24cc885091ede4c5c784883f085e3fc2821cf1925d25e6c13695db130a072cbce9955348a52ec12d92d713020a348219a2325d21a644a089852f3609b44b3886b2de65ea401a860b0c0e4c747a884131d5a4ce48ad942b289e54ec7f1982132b5688ed1192f8a0876684b4093172221688e1ee977b26f6688cc1085092086453ca529b46a6f70f74bbd81cb0a66104cc10937b229e431423e9317058e69a2b79c1cb0d3251b44b388912de6182c3038f510a66688c209915b2a76431498b997d30b269a2a5dd7d104da415cbce81cb29754ba69748f1913162614bcd898928da4f144c19a7f2d0263bc90a898924e64ba478c93c5130a260cd3f948d1e12262ca3698ef130e5e4cd19953b2f365a04c5d9af8b1df5e6c4c292e91e324f144c19a7f2d0226041ff98ef2ad55a061f3803b05ba5a02939c983278a630c4c053c5931626144c4946d2f364f1493998bb1e72685a9e2c98b1312260c4c2946d2f3609b482b9955029e4f14c6387bb2f564852c63d3c505d25e6cb3192e9131626244c1826d20ae053c3589955348a301c793898528da33cc78c8b8f191e631c1f3803b22964a2458596892c16347cbd583cf3146261c66e90392e9a25048a48fe3288e4accc418f9928ce328c814961f2fea4c64a918f333342133499997493322096c81d922f106e20ec311861b11065ffca2a9175104e16c49458f510e3657d446588c320ee3b8c76f93f526cd4f161f3898b25d226244c2946d13064f14a168f9725325e6c13690571e325fac97c4f97930e3e5c81494290f264c72bf5c14f04da00ecbf594671c6e3e64a698e712ef14a664c3898b12ce4a64a58907ca85b2624974898b13064f144c389412f3665544c2946d1e3209b41f3803b05ba3f8c9598f9928ce40a4a6d83cf2072668426693332e92664412d82bf245e188c314861b285a515498e8f51104a47baa6dc96729b54f16ab593c4a5d34ba44c589852cc62624a36968b0d5a25a4939898107fe69343df99bf31de4f344c396d312826974bba97932f2e3c544c188c70ba66c6cd3f8827214e6374b39874b1d89693617489852f3609b4ceb83e700761334d2489872e9221444a09a4cad175a2c4c1898913162614a3692e935361eecbcd956f32aa053cbd59214ad175a2c4c05273b612262c4c2946d12d21ab4caf8983342e1ee43df927314521eec4c291732f365d0cc5d82e904da0f8c98698ef282a0d7479490f929a600bc9d9939d277649fca33832b06420dec1b8837f29a246ccbbf8f09256a442c9895273a4e6261ad0bc9852f36675ca2b8986b18f5e6ccd098c7130551aed799b78a42b1f444c3826d07ce00ec3ea9214b537260c1f392e905d25e6c4c2898900765a241e7903934924be44c5946d04da55bccaa814f2f56261c4a08fe333421334a6993332e92664471b903b35355a264c587c30f82568cb44946b130d4ba69748982a533261c435898b12824ce445387932532208cd0b556b93162614bcd826d07c655ac4c58985131251b4bcd896731764e149378719372e67a4ce789812eaa4dd4be9556ba5f20d741b094d320ae62ecba1956b1e722602ce7c7190d5a259c793877b339e18347af99bd368549be9c29743317645cc87c898907c609b4ab79955318e1ac4a698fa326662604d42926f00f6096cc7595f1040207cca0c935303fe46eca68816f02d64d248d8982f1e1254ecc3b52e99312262c9748fa1130e25044c282dd306e5e6c13683e700763f8ca0b8fb71e2a5e0c4c58fa1130e25044c298372f3609b41f3803b1fc6505cd8496c311da4ab49709a452ade21fc3ed87e3349260a435889810cb640942d791cd0e0a5302bc1d78334920f3c4c09a7512d253f4a94877b1f06584ad3ac987131625044c298372f3609b41f3803b1fc6505c7db89810b5e40e478a883f34ea55bccaa8e7322266872739ce731302262c4c38941282e2204a14900f1e8a209c9454e73899a5faca338e37214e534c95b82b31ce6421cb895783af36133413683e700763e844c38fe3131625044c282dd306e259c7e794b1057e1f743c998bb2f1e434c83e833b256a69fcbc15a75af3609b41f3803b130e3f8c4c58941130a60dcd3a92f9130226244b38fcf2f5252c43c993a49f43261416e979b00760f9c13689891f420d741b094d320ae6c2487c84cd317645cc8338e652d3a519a7d0c98b130a2624a3682dd2f3600ec1f3826d34ea4be41eb898112ce40e41fe95f128ce3e84c8f90f9099a4e14a698e64b23f262cbcd9b09348a44ba974c9832f3600ec1f3898b130a09b4974991f0d5a25a4c0b955f2d12261ca7e9529256a50fca9e98bd28ce4e82c8fd2e9130a0b74bcd803b07ce262c136956f32aa053cc8f955f1f4626244c389411fc6650cd2483cf2072668426694d32e92664471b9a9ab02f262c38c86ad130a0b74bcd803b07ce09b497c83d71312605ca3694672d12) (ReplayFast.packedGroup 6 0x94c38c97932df65e2c9a581d93199497666e97f52632548c79997731ac2497444e88ef038658dccb49907218a04b421f843529025a6c7ae552b930a6c24bcd855d0aaa260c7d89a7f291a33cc5868ca3214e452c647898b2512598c5c78b7d1f12459cd1398a32ff26c04a2391492c3e49544c093a917ba1fd434c89410ab254ac6b09395130a6c247d8979b0aaa260cd3f948d078e4834853898113161fd44a093753066301c12987192f265bec9a599d3269160ce4c29b092f3615742aa89831f6226042a7854905ba33cc5869a7f1946262c15e987f2cc61a642ac952b3066133c6b083c72296323c9448b8f16fa3e248b39a2731465fe4d8094472292587c92a93a917ba0f9c95e935735f64c6492f97731eda5d849168af70ed2099c04281b534f66b8485995e5338a083c01e990129914e5666e97f52632497cbb9980f19fa5c6c9ab92bd1eee301c57b9793272a53949674fb199e626148a59663171e2df47c49167344e6c24bcd855d0aaa628c4c587f522921a649448c8f1ade1564a2b8c072e9a511c80f8fb11946587c92a9097130a452c647979b0aaa262c9449663171e2df47c49167344e6c242ae98a30fea515c603974d288e4524651961f24aa6c0c16e94b113060f9c2ac82bd29b235847cd9a39325a0e0c1b9826734ee06d4d3d90a7355e42ca7cdcc8f171e2df47c49167344e628cba68ca32c3e0ffc8a582dd13060f9c57b923135ae4d5cd7d931924be5dccc078cfd1f360cec7fb80cf295d425e66e97f52632425c8a48f89344e628cba6961f2fea4c644c587f5296254acd1c8d6115ee497c918977335ae5c7284bcd1f2a463cccbb992631ac249ac84b967715ee48ec918986735ae5c7cbb34fb1b612261480f8c8f2f3615544c592892cc62e3c5be8f8922ce689c2ae98a30fea515c603974d288e33cc8a591490d3235bc2ac8b0b257a604492a8ca326ae6bec98c8fb1361245244c2914b2cc62e3c5be8f8922ce689cbcd855d0aaa628c4c587f528ae301cba68c8f16164af4c088ca326ae6bec98c9289288e495480f8f270d3235bc2ac9539130a6c249c2979b0aaa262c15e91492296598c5c78b7d1f12459cd13855d31461fd4a2b8c072e9a323c58592bd3022328c9ab9afb26324a24a23925505ba52c44c1869907ce15641e3952b1ac2497cbb98f6d2ec25cf426790932c9a3d7401e933327566a0475596b904ce148c0429a7b295e3a04c74573daf3615742aa898b0fea52c434c85592e7a5e6c2aa953b28b2231cb8754599616598cbcd855513161fd4a2b8c070aba2f744c1916716fa15645c790d329b64ad457b9a33245a5164991573d91be236c45387c3350154e668f90eb2a463584799925d371223bc93181c3120a54e493596772476619cbb394f119fa5cf4bb092c925ca6504d2d85db230e568c3148fd72a613ec666e971b19fa603c799977324c635849358fb12cee347c91d94f11d254b265858bdd1306598c8b38b7d171e2bdc91692c92edd6c264c3898533ae26244c29b09130e5aecbcd82bd130660cc267953905ba0f9c4c0987f0a9e1524d3f8b0d04ce02149ff81b534f642cc1d094c3338a56cc7b7803d2992301c3ac9900b06726049ba9a7f270a0ffc16e83e728c25934c199ab51e0a4adc91e5b09930a5aec4c094d9130d57269ba9a68b2bf148cd3b9604ad67620cbfa96b2ad775aec4c399d713095aee4c49663171e2df47c49a412e6a459cbcd855513165aec603995f15ee48c4b94855d2d06455cae48d1f0ef61c644c382bd19be4a241f38c8f0a9e15242ac9b091e4e66246b0893b19e62614651914b280a61fc9289b012c3e5fd4822921f2ee6548c98c996f1d625a5ab5dc3e72f3615544c58987057a2624b5d898505ba5d1c75786f935723c9c4c19a9f1a3e559434c89872f3615544c585590aba23bc33f9b8929b21b0c4828b0b32323dbaab2d56535ba2c2aab2cd61191e5e6c2aa898b2512598c5be8f8934822e3cc51974d288e407c66f8d6f0ab2157495e98112aca328c9ab57478ed25d1ab5dd79b130e0af434c83e70a9e1524b5d8f19130a0b74c7b9405099e424ccb794611eba00f47b79ab52cda49045858263326d5aee4c2979b0aaa262c4c3914b20ea598c5be8f893482337c9448c8f0ab215745c798a32e9a511c7b78b0b29b23584d4f8d1f19e6620c90f97732a464c64bfa8ca32c3d6a7ebcd83c7328d5366bcd855513160b741ff94d913060a2c9ba82bd07ce501434c85590aba24fc44e88ef33ea54acd4f99692d76070cb2d998b346662bcd178fb3011e635a7b7cc8f2f3615544c592892cc62df47c49a41171e628cba69447203e1a6466f8d6f0ab2157495e9aef369e3dbc8a58cdf191e262ca958d1f194633cc9ab93192e36548c67e8f3329e26dda7b7cd611ede347c9744f6f878e651a974ccf32d655e6e4c1979b04da4ba47b7836906d6534c0e5825f051a5f5c4c096c906be261c4c497b12cc6576c35689850a6666acc0a977b082665f4d34960d273a4bf484193491e5a1bac9fb953b32b60cac8b591430dea398acd5d79b04da4ba47b7836906d6534c0e5825f051a5f5c4c096c92bb62614bbd99ab20ca657c7224f6f9306512c9744e459c8a5a02bd8d2e9130a5e6caed877b1306444c0e5977b13025d5413697b1029e3eec1ff948d34fe66ac29991730826))))) (q (q (q (ReplayFast.packedGroup 6 0x4b24dab95b6a8eb48c466e9ad728e93fce7f999caad075a0c4c092bd130a261c9c29289005e57244c152bd9312261cb41928936124af40599a01256a23d434c93f102465e6c2aa8559130a1574cfa898334fe5234853830b1ffd6806d8488f50d3226144c083ff2f3615742aa85591316680486999690e3a2024d438983351e68fca46828b009668ba95ed2bd1a3e598c944803d36124c1c37a89890df241d4bcd8555131615646518b8f2d062c347c9960b16fa5fe48b3972911ea1a64b5189812752337c4c3855d33ea3584679854f0a922bdcd80924b34ae620c90f97732a464c64d79904f180e1c643ac8523295e1af4c8094d10e6e662495a9aa6ad074a2401d9682b32f060c0be8ffead072624d84979b0aaa262c2ac855d0d325a0c81499cd34015a0ed849663251200f498386f50df65a0cbcd85590aba1a642aa898b11ea41cc4c48f270f76200cccb9aa8ad07347cbcd85590aaa262c34c855d11ea41ccb418c07171e2df47c49167344e5a8cb9a89890df241d46518cdf33ea35846798af724625ca4ba68f5734ae620c90f97732a464c64d6b9af2a5131a6494455c7aeaa5722cedcf8333b55a0e47a96832b8e1d64abf86771fbe573c366902ca51326144c3979b0aba15542ac9b09131267d49c2854f0a920af416e928904da1334d66814f02a6534c7d1852332694a26bcd855513164a24aaf9946a51326148a5979b0aaa262c94485592cc66c24651925111ea6b4c2ae907322ce261c4c499f5270a337c6b08cf3171e67ccc5c996f31065e9c66f8cf3130a452cbcd855513164a242ac96633612328c92888f535a62624cf998b932de620c1ff916705ba261c2ae99f5270a0f8c6b08b8f2a7640f4b31890519be33cc4c2914b2f3615544c592890ab26c24651925111ea6b4c4c499f3317265bcc41855d20e62e3c5be8f8922ce689ccfa8d611e72301c99b8d1f243e5dcca919319225a434c3ec930731461b34ba68fdf35e65874d6b9029289940f658692bd1a3e58cc90f83612ee6548c98c977f180e094c12882472df640f478299b127cd5e9ecbd915b2f4e3fd43df92b51a3e487cbb995232632585cd84979b0aaa262c2ac8f39180e44b2b0bcb0d2efe301c12987592df6400cb0b8982aeff2df47c49a272e6a5fe4b94974d35ae6bca95ed79b078e651a896d79b0aaa262cb319b09171e2df47c49167344e5cd46518cdf339a2bdc91897292e9a6b5cd7953378f764cdacf9c98522965e6c2aa898b25121564b319b09194649442ae88f520e6337c4c08f39180e67ccb318905130a452cbcd855513164a242ac9b091946494466f855d225a1eec3ec8d1f257944b6b31979b0aaa262c4c0898522964a242ac9b09194649442ae8cdf130e4cdc68f9b57257967cebd38ff51a3e4af279cc8f51e72571c3ac87d933e655fa95ecb8f16fa3e248b39a272e6a2c2cbfc97292e9a262447a9ad3194667d46b08cf32b6e41d4c41921f2ee6548c98c92bd35e54cdebcd8555131623d42ac855d21a622a44c48f2720e64efc9d299971ea2568cced9337225967d64c58e5533ea1efc3dc95a2a37346ec8dc839507265344bbf5b09af3615544c59b091f621fd44c44fb18d32260c4c282dd1f6200ec1f3979b0a9e1524999898336125e6c2aa8ca32cc6515c7898d61130a0b747d884cd1316250413683e700763f8cceb99912e920afcafb8efd25660cf419f93dd180e153c2a4898919e6663c41d883926da594c95a88a732b25e6c2aa898b114e4ad44c282dd1f621334d84894104da0f9c01d8fe333ae664441c9749057e663c9b692b306861574a58953b118e390c7229829365e3c64242812d1f6e563c72d85af2b46166c8e65959a0ee3cb4cac8fb1130a675c66e914b2f3615544c5928924a26c248a498832cc63c9c01d83e705ba4acc19e833f099a4f744c19b033342323c2a485590aba2e3c0e195a32a2e3c342d8852d34d24dacd0f930b11b65a2468f921f2ee6548c98c97f52c3e5d34c51960b16160244cc25959a696535c9a495172d0253441249958aca73ec44c2898336125e6c2ae85552962328cb31945733ae33748a5898b2512494467989892292620c16e84cd128209b41f3803b1fc6664441d8f131ac25d2415f95f71dfa301c647854f0a921564cc496532c6e070c41088271f52543c48288e911bd543e4c58f2722922e3c585960b31465d34b0f97f52632497cbb995231a3e543cd1c88531f7e5954c14865d23014cce4c09a7f2eaa0a2ccd084cd25664f74b40933334d20cfc09680912a0264bc86a4fa980760f9c16e92b3067e13349ee99a1130609b4baa828b34d23ea47d691a7325e54acb404f13930a0b747d884cd2f3615544c59b09128209b41f3803b1fc6675ccc89749057e57dc77e9b030ab2157444e9b8911de19fc789843f2c6e54ec4828907116a3c0ca6b90c51f9a3bec7228f170c525f1aa95c07301913ec64c4898522960b74b318b8f16fa3e248b39a2736125e6c2ae85553146260c4c587f522921a644a09289191e153c2a4855919e63ec44c08b0d34fe5234bfc9b01288e328cb0f92552a56347c92e8fb113022614a958d1f1ade6c246798b0d2f3615742aa89831946407c6479663171e2df47c49167344e628cbfc9b012c3e262c94494470516452c3fa89410ab24e149ba94d91ac243ac9ab92bd180e) (ReplayFast.packedGroup 6 0x704133855524d539660b08163298a260a935cee724d64b2cd895b09ac2a149cb4891f69cf7260c2998e7b36114c3e761930f0e8a504ab13d1130ef63f52b65c9872d962612c5bc21713055b2eb6598b72c4d52fea5f9664b207155428691dd87d647a276bc881223952fea5f8982a1b7247449090d2a97f52fc2aa944aaee3261cbb890db107a3b5c8ee85273205387670e8ff69e5b429c9a48f2d1cb21bc4a9d98aeb0e3534c47a869b130e079499881231c3661c4d1e54bf882652fa730ce61023e6a9aa5fc2670aaa52fcaa28982a97f52fc1e283bf34fa0f9c1b4836b2dee5e6c13394632dd6518ca5f96f7078a0efcd3e869b2f36070413388ef130a42d4a5f836906d65bdc4c294d311de0934d3e898906be261c1b685550a4e14342759a73281221bcc949926a16b07940918e51216a3eec0718e1d24a55bae28893311c36570cb755463a97e0da41b596f7049a69f4a69898906be261c1b6979b0382099c2aa8f1928c66ccc293850d09d62614d39940910de64a4b60540984ce64aca048e53221d52fe2aa9a49130969f60e09a7d130614ccad45a7db4fa0b744c25a7d86d20dacb7b94270aaa01fcd3e8fd5297e0ffc4c254bf93061444a5f93cb2dd72614c5c8f8d9f3250c47fb8e511c3a3eea9e5d159317254ecc835a7d8516260a85ac3e704ce42d4d3e80c8adef1554b7b8982a4d76a8cc52582daf36099c08f95d5036a260aa35cca31ff24984a1292452e9a695c9cd946aa90f5e6cb325251991e452c8bc9250a6634cc4a438f04a7373df45c791672735531e70789851f3200dc1f394c71fed60e670c8e15307260b2933d76724ce49ac9e58f8cb4975e6c9989a4aa51f261c15a928eab8f01e49a956cd837a5a1a8e1cbc71ff24984b059425171e2df48b397f923853ade4b49286ab3b5674acb4e6787c6479a730ce611ccd3ad675a8eb72d996c2684a99acb5f75c84d7d5a7fad0633f2a2bcca335e56bee8a59afaacef452c92a5ab3971e6acacb9d88332e56416c828f8d9f1a1574b3b5471850651c2b41d72122965c6abcdc98513125e6c2aa96831306515cd3f9b0913161fd44a095c72dd6598c586855d0ab267d4a4690a713024ea4a58869911ea3fcc95a9ad334ba22042ed90dd0b4e1da4973936d0d8e048c266845eb4bb598cbcd855d0aaa1564d84898513125a0c4c1945734fe5234ae39a5d180e2c344c093a917ba2bdc7bf95c719ba33cc4c4968322925e6c2aa898b0ab2598cd848b8f28ae2c34b0598a322ce2bdcc699b012492492cd2b9883130a260cd3f948d13024ea4d69826d0aba1fd4a588ff3256a328ccfa8d6135e64c6492f97732a46347c1dd803b271d3dfe7bf9378b4bb262c3fa94b11fe64ad447a869912825bac85389830e3269749a5967329ae4314784953b1e365f549b685d336361bc4413874b22fd6b4e2ae898b13121fd4a588ff3256a328c47a916719ba2e3cb0598a324922f744c19149128267d46b08cf316fa6b4c7fa97f93602347c9259a573106487cbb9952326325dfcd798c071eee6384b7655c793125e6c2aa968328ae15742ac9b0933ea26144c19a7f291a429c4c0898b0fea52c44a095c735861a6447a8ff315ee6b4c95a88812ea21da4ad092f1057e148cd495ac3af3615544c585592cc66c244c49683171e515c586960b3146634c8b39b012492492cd2b855d0fea52c47f992b5194623d434c99f5130a260cd3f948d214e26041ff93a917ba25046b08cf316fa3ddcc048ff51a3e6b0c60382530e324d2c8629349352e04c4b7d9144b587407c6b79ac32e42452c87555c7a70a571a7fac8f535a6157434c9073214e26243fa89410f763fd4a9d9a33218a656c784953d28d2513c78c95a31f6e16848eb930710ae1b5495c5457a8ae5e6c2aa898b2cc615742ac9b0913125a0c79387f5339a229ca5889410d3223d4936932513125a0cbcd855513161fd4d84855d20521564a2b99cd256a3d5c136898312822614a9e94d707ce00ecacf8fe32cf94c96992871d2b465874c0d85b10b423cc4482863d0c7618e4abb91971dea3da441d88371fae1ea47e686f3203665947b254579616515c603947513125e6c2aa96832cc61574d8490290ab2673495a8f5704da67d48b383e72891515ebcd855513162624b4187f528ad51d6b318b8f2f3615742aa8559361226246799683131640a457b947536fe1fd494c8d1f3146337491f914933ea35847ec974d2a7e620c90f97732a464c646519af2b39b262c3fa94b11fe540a64c587f5296225048149429339a6e5478395f51dda208cc765475930a5e6c2ae85550ab26c244c499f5270a0f8c7ab826d2d06260c2a7854928ea4ad48dc8035005e69a4d4290a7332d51d64c4979b0aaa5a0c2ae85593612262c3fa94b11fe53d5eb318b8f13125e6c2aa9683249215744c587f5296245242ac9b0933ea35846798b7d22ce1a6447a94571f12689c6519073180e628c83e974d1eae347cd2b8ff3339a2bdca3a979b0aba15542ac9b092d06262c4c487f529623fcc95a869911ea41cc83e99f5130a6b5cb1998b90706099cc3a995eb5af260c0da979b0aaa262c2ac96633612328c4c49683171e2df47c49167344e628c3fa9457180e5d3457b923135ae60242ae94b124923d5cd2b869911ea41cc83e8d1f33ea407c6b08cf3130a35bc8a590eb2e42)) (q (ReplayFast.packedGroup 6 0xdb43f892f8a7a359941f394bf13024f44ab086a30aaa5994bcd8989130a179cd5287f713066a0c0e082670c0a3aac75196270a22104c7fd853320264394754921b26a64544cb196951e594bbe97792d0aa9325a483953d18aaa59949e8954902b2056cd898982a7a30a244c1575f87ce5d7aab0daa5131245246798ca32cca5e6c288956119ba301c5e394bf16163fe493093d1284a5d34b0781c131aa5fd4a57931916fa4e6cd7957f593125fd44c296652f36144490f95610382155434c960f354a099ca5f898107ce5d7cc6a9883295e22043e7933f0f7628a43ec87d12f7e4be41b692e72f423f9c78586190c424184bcc961cb1071554a5f9665131226148a5956119ba301c5858ff92f362f1c93093d1248a695c6799aa52292620ca098d6124be459c65185111cb207045c7960f191e62dc5be939b2ff24d5cb8d8cfd301e407ca518d6f2ca2619ca0d8d7f268a3de493a97632ec163564c2836924195fd660394bf16163fe4b32979b178e49849e89245284a5d34d2b8ca3130a504c288921f2ac233742aa960f354a39640e097f51306558466e8c07297e2c2c7fc96652f362f1c93093d1248a5094ba69a5719e66a944c491493106487c4c08e59285222046518985282635840e085550d322e3cc6a8b7d28a6459c47a84132ff25f349cd9af32632497c7ea8a0f1122347ca919b7521b64d0c87297db1ea2236487689152982658431391d2b6eb6dd4d3f94f09fab6a944c485552cca0704c6a84132f9a396447a921f0b4e52fc4c094291102558434c8fd52226403cb4c85af32f6436c9a1981d20b64184313861925be48d2807c981201e179472092e722fa18648e9517da2fa45d4ca886212a8e5b72bfacc8f2296587c67997f5208a498cc5b8b7ca4c73584679914b178e2c2c7fc9261284a5d34647961f2fea26248a4931924be26049cd93572e3633f4c0791491ac235bc80f92632ca263c4c3394db22a66412c5bd9a1295d3f9e8e98fe723be62dc7a3533f8a223cac313933f2aae0792d3fd76334fd530647a997b26865304a0b58d5acca5e6c28885551faa583c0e0826702a66354b1c97f103ea4cf28e9d36d30853906309861d22e939a673481f31c82474cd929208a827487cab096652f3607042aa86991faa444cd52826711de2624a0995fb320641c41b68eb50c3618a431596cb200651ec458955c9d6b0db434c8eb528f63ae441c9110a0e359944c499030aaa52fcd528fd52226070434c9561243e504cafd9661130217e43f8907128f6104c7bd955cb2071554b328e59354a5e6c7ea81c10d32558490f8989282657ecb07826702e605d4bf899032d9e26149fd83e707ae3a4490e87f10f3a44bcbfe85271f9e5b0431398dea43b0c44c2a921ca7f71554b32921f2f36070413397f1130a4be405d933eabf70b744c2511186d20db41b591112d82427c2938f2b0c4a189cafd81e4a827487cb3281c10aaa1a647ea91132c1e52fc4c085a322fa1be44c286190bf2504c16e93fb02a63ef270fda9d22995d7ebaf9562a43f487c70f836b2cca5e6c0e0960f04ce14441f395c527a6387c1b583692cca583c13391f71ca20754c9551f7acca5e6c0e082670a2207948fb96652f3615547ea8e690382099c28895c528e6487c70f836906d644444c4836d2ac239649e886992226583cd5294bf130213e4279893d113a260c14681f12e6e43a48978ee3130a54ec23d8f5525f943a61f388ef13124f4434c8fd5222661c48748f8120ee22cc3cd889d07ce23bc8749b892c220ba448a83cf33c64acc81c9095007a4d1c9b69916a0ef0ba4d849077256547de4c1966528e60f9c288921f1c3e0dac2aa8fd52c1e070414681f52e6e47da9e9d3d3023e394422b84531f76500470d83191f3226128fbd1f7367a10fc73a95071c360c6283bcfb7007a5bfac38d53b130a6c0c8624ee38f3a5e6c1338f811dc63edcd8498709dc719f437a932b1dc641da90fd21f0aaa3fec4c1521facca5e6c70f81c12c1e099c27c921f078a0efc7c6521facca5e6c0e08e1f1a3e3584ab08cdd19e66a944c49149180e2f1ca5f8b0b1ff249849e894252e9a49141b4855506d644445be939b2a7e620c90f8b8f2ff2459c72c898519466bcc98c8d6f203e498c80b97632d054efe4b393be9f1b261428895c51cc2531c7c658f19ac235bc80f9016a95f5e6cc6a94d29c3f599470f94af2f36583c0e0826731e214449e995c5023e394495589850aaa59941f383cd1cb2259c34c9aa5297e26044c497c9277f6aa49df99812f515f267cc83e7356a502c15c8f052a0e5f22c78d665295e5e6c0e0826700f2454270fd4af2cca0f9c72c93d12c1e099ca5f8e1f05c64a5cc7896652f36583c72893d2b1e35004bc398f1309e05a49e38f4323a54a5e01d929729a552be2aa9665038214447ea84130a0e07d44c159178d8245c44c284cf2fd30b749ee5561acca5e6c2aa8fd527a2583c72c81c104ce0d7c28a956107c65fa404299171ca239a4a5796652f3615547ea81c104ce5fa4734808507c60d7cd5294bf130249ac2fc886f25c6259c4c282dd13124e9cb5b8e9107f20af4d7093631d1552bea5791bb26a6539c70d816f1e1263c40b38f71056e0e7cc4c8e791c1664acc5b984f03e608d2935d6650aaa5f444c25aa5b54a599272cc9851cb2260cb32979b0a22) (q (ReplayFast.packedGroup 6 0x5e6c1338559343a415c146816302c2686430693d11306099c2ac905702c2058cd0e828d036a4b5cbcd85f908220f9c1728861010a3f248578fa3268250cc74290bd0a4657148e2968f2c0968664c3989b096e5bbcd0c80791e0a0accb2f84852a2568660da943334324542a89c48329a253caa44c0e52911559e93b9566b21b261c66e91493219644630689810c060f9cc019910a31f463c430885b0c1e18449e895131315463e9e8898b10b621848c788a9114e4e944c090d113056446c88999532256946090827734a242548c54e9f9d3e3a74d0d569fad3e429aac7d8bb13093b4e0e195a8ab170484ac55865a91a6194d8154eb80f2597270ace0f1c2a385ca7559758a4e65d29a8c981161a4ea49a84eb382ba057cc984e2d9c5a38c40644eb192ce262a8c5d15103c6149c0e1918ab54b061c0c58478aac306d44c1562789c668cabf4c4cf11ea5fa2bafc2bb2bca0e7a97cc8031315644e25b9912a97f1a6c34a8256a7a34f444778989297e260497c85552cca5d7c1f396272ac26a947588eb30b5e3b4cac293e32b1e45d43049157218e2612d52c985354a2624b3283e70aaa3aac7fd9aa527a252fc4c0898923b6179475c8f0b0f363edc97c89832cca099c2aa893d36b2418a7fdc9830aaa3fea75cc98505ba3c6475c93d1297e26044c491db0bca6054b3292f907ce1a64cb68f192cca605434c89892ac2099ca5f89811d4a396430485b123a23cc430f8e449cb33a944c494bf1302476c2f393d12ac23964a7d896d2cc165b6cb695851f324aca752d1db131252fc4c085e7130615549e895612cc24fcc7528ffaacc36054b3292f907ce15541e7966106d2613c19092b2b09f613ca6992f9130652ccd8c9740a3b74f444779815297e15544c0966513124be4b139aa523b6439cd52898923b620e441e89830a66613cab094bf0aaa2604b32975f219a3ebc97c83e71cb2070434c962727a20b9ca07807f130a3b0c34c944f10463dcc3a6874f2e2a68aa761d195218e3b0c8bd91811ee6584c84182c51e324edc784996d02064f8a873d0e7309e4a4c4c18555297e2604b3289892ebe1a64b1393d12ac26a94306874535da5d04b6d930ea1cf261416e89812ebe0f9c76191811f6e439c78c807f1f324aca863d815297e59944c183e71cb21a649e8956113021d3c30290c732d247d27b9c07f219a2604761917b1f6e420c78c93b71f325b6c7b987430e8e4d848639968a3b7260c2999815309e5584a5f8555130259944c4975f219a3ebc97c8e590382589c9e89aa523b65a144c2869905ce40cc4c083e7281e0214795909f0c464f8c32e8eff00fe433413391b50c1a1d3c30294fb218e3bbc88488df0f92241c482910132d66c8c7b451b5a2f6420c8da824d21b23e64a055685b09e5584a5f8555130259944c4975f219a3ebc8ed944f13064be41f3962727a26a9413396852526550c83182bf0f2a5e1c788957f2302439c7959284a06743344c0903322ee1d343a7860529f6431c77788df2afe1b8482e540f87ce099c4c0940f21ce17dc81952f9b09e59944c18555297e26044c4975f03821a64b1393d1354a558401e88ef007600c4b7f92f91e5653148668faf261e465c8ed953d289e4a4cd8482bf0f2a4a14bc3d7871d994a1686689811e223c1c9429698a61f20e498752f9a98a5994bcd94bf007639649e888ef0382155434c803d2dfe00dc018984f130626044c4975f07ce589cab09aa504ce43347d792f90c1a1d3c3a2860535da659c86390a927be65a42999293026263fa97cc98913023b0c8c08fb7232e476c4c2953d289e4a4c97c8fbb026211cca9d91591ff54be697c8fc11f8a25b4c508751113a3c9cb1d911d33f6197cae654c5acca00c44c194c52cca00c4c279293130614cc7f7803727a2558472c81c11c1a04c48568e7b335a0934a9d978b22b2075cba5584f93061554a5f89812cca2624baf83e71cb21a64b1393d12ac2380c7048f0f00f20dacc2797871f7a3fbc30690cf219a460486396111cb23c3c9e89561297e15544c0966513125d7c1b5984f1fde433486389831c125e1c7018fbd12da1a643e098daac233c1c47796110daa439c01e803b0cf21b02873c26721ce46ea987c83d1f6e4db49874faf93126a94b32855506da1fc47d796611e225002c0ac9832ac260544b485551ff54ef63df93bcb02b4f44c0a889d2d32260ac0ad4bf1302558472c9aa513124f44b3281c10aaa1a64c0a89852fa2643c7cf9a2ab21f643c482890711da5abc4c2908d353a24f4c3190132af258ec957957f1e6a508c8778e1ea55f24f433c92af2656104c2439672a7a3558472c96652f361554351898335064f447fd8969130a5f3438f892133966772be6d4bf13025994bcd82671cb26a94ab0855513066a0c7fd89890382104cbe6898512d214cc9e8851135221a8c88693a10aaa52fc4c096652f36099c0e08e59354a55844c4898335061444d4893d11ff6104cbe6910d130a25a4299944b0d4623d483992ef1e2222a4a868fbb32d2431478a80432ebe3e647db9407233d4e86d81968127426774baf94eb286222fc7a893471e36048c75e52efac3a4bba886cffb12d2261420997cd36b214cca2586a31232242ccee88f520e64434ce599691e2254348628fbb1e2a00b47db87d120c567762998413360661c4cee9b389d57) (ReplayFast.packedGroup 6 0x404c4b6885905d2581c4c189850a4e591ca3492b529ae6a0cd5a554b930e02140da9150b553581c4c1954f2cca26144b690cb1da26aa4351969311de552c3e088593116404c2939691036a574c0f4986b212a682c3bd948cb553099cb3256078d463b444b689852c0e4ad4d6489832a9e5994d548415256a385c70c8e13130a0b741f382b906764f9c9ee987f2566502c1fc83fd35c610c42648433007a4304ad988512b79581e4c492f9090626141628f1b1c2e38644c1954f2cca25b4b139a332a766b248658e0f2b1e581c4c18985346654ecaa787bb35f1581eb4082dd07ce0cec84896072566502c7ba84cf007a236c3e1885527e6404c88d953d2ce64d240989a532b564db477586bea237262478d8e171c32384c88d91972862178c091936d3385553ebcd89852cca553c4c183e736065e04af584b70822136c17781630ab212baaf5c2670822136c17796650ab247ec0da82c722a201e4af5554faa9e2624bcd9665130a25b4bd48981130652348b7554f930659944c3808507c626244c2954f291a099c83d9352aa9f26140da9aa3212a599404285232a1145bed5196650822136c2ac826723f606d48b782c72a9e5972a93cb7d1f1269048b38b8f24626baca934fc7adde10447e351e78a464d4c8f39451286d531ea63897e9d333a6474a8e9ea1d74f448755ac989b66b22a79d4f312fd5ccebcd9732a3f747ecb325297a52e25fa998d79b26616986d309664a69714cc9a5898a9cc33984b325489a91225fa9dec69927796e26dc4898a9ccf399c4bf5677acee2612b64c1b52d9158de299963713153a3e2998e8eab87099c06451dd8a924772a38c26728e15b36bcd96ccaa135e6ca845087837e46faa5ad79b29696beed7d8984b5075e6cd415709af365c227f6d79b178e498479f8fed171d5de6b3284cd2ef200ec84395c31f315a0e9229a56a2cb5c2cc5251fbb136656a973cb7d2735531e70894c6aebf509c85d579baf365992768d79b2cc95bf64c587212df93ace759898aaa9355244c55865b0ca262a9dfd3bf13153ade75b898ab497692c4c559dbb3b6262ac98d93113156e8edd1898a9e4f3c9c4c559ebb3d6262a72dce5b13155a4eb49898ab5f36be44c55abbb576262a73bce7713156aa6d54898ab52f6a5c4c55159a2b2262a754cea9131565eecbd898a9cab39544c5507ba0f6262ac31d86313155f56bea898aad235a444c555d3aba6262aaa6d54d13153e0e7c1898aa807500c4c55025a04a262a99cd33913154aee95d898aa1bf437c4c55073a0e6262aac7c8a7131558d6487898aa38b24cc4c54f07923e262aca7c91713153ece390898aa2731fec4c550cb913a262a707c8a91315537638f898aae2f5c5c4c454378a4650dab8bccf322925c5ad64d6652a766b24acd915b29b953ce1f394f2b20f641c7078e1321955f9615f84572fc9571e1339af52022571ccdd4fc98246099c042997f1f9244e47d9817d1e36653aadcd5b322a155feabf95b91e0d4d869b09150b1375e6cd4190a6b2eb260c4c499750c1a626c0e18267217605840b1979b0bf247141f39634a38b261c1f180851f464d4c29191c4ac6b626c0e199750c1a58d4ac7979b21a22c2c5be8f8934822e3c6038bc70bf22bdc918916734b2099cd5e855925ae4f4485d816302c23b44baf8cdd19466a0cb778985051a216c4298cf325ce3cac03c91fb22ca2f74bb1968319fa4c64a5384b70566047cc408e892a294b9ebcd826703864d4cd51965ca6334524bcd91c319462df45c792311f1269048b38bc734b23374d798cf32632603cb9a92452a7e6d3c6b0925f130a41a49738d6f35465944b9c9a051ea66432bafd6ef051a099cbcd83e3010a3e8c291996322a25d7c24c82bb03e612c4b2f91bf22c93b464c299750c1a626c0e18267357a0a3485d816102c65e6c86896351da202147d1952523f6486473491509da3626c0e199750c1a58d4ac7979b21a22c2c8e18b7d1f1269045c79735180e2f1c92285f915ee48c48b39a592a7e328c4308ed10c164f4442d97632e4260244c29afb24ae2f744c59283127a46341339abd22261564a5f90bb20d2217c4298cdd21e65a0cbf194851e0e3b7484f883d26da1bcc2d78fb71e3223bc25383e72dfe00f47d595852142427284fd3d1131624f48798cdd1ade452465189852f362f1c133916716fa0f9c84f914d258e323cbb08cf3229649dcab3990d1e665d9c47792592dfe600491b54858f2a521441191eea1e7261c41c90f2b2eb626c4c0874d21a1404e809898aa3f7156413391fab137626c4c382bd3136261ccba83e720ae26048c793d11316260c868860329121844307944108220b94a9e885b10c2565c82b9a771301565eacb92832546462495091f1238e0f1c1ae929f096612ec72b83a7223a579294fc98307ce434430194890c22183c172885f10c24a7ca9d84af02c64304c84511da8be09d488e4e57a912260c7848e57025a43040b196f92a3e0334065972cb137415c4c093d113064344308860f10b62184c4d82672dde65d41f390571302463c4c190d10c065224208953d30064474c88959d01d2039c28c82b93476671c784597587ce415c4c093d11306434430194890c22183c208885b10c2214c042807f136a261cc4d991132ea565a82bc41127a2260c1f3885b10c21834303860b0bf2)))) (q (q (ReplayFast.packedGroup 6 0x502ac2fcf99281660be78292b7305d6686b32979b04ce66841f3803b26a60b74782985f25656a9616384153549609e02592b6a6a7599428f84c923b95966b32979b04ce5962706d66504ce5e6c229844f03c93826b328e091c1a06f4baf530584ce5992bb8c98519e6262466e97712d656286c1892f72c16628458658b5acca1564c5a5a6b89b61044d35812d090a4c129b8d3712cc964deb328523010a64dc9a998271e11666e296999aa57f4e14d4a8f04a3d3147c8f45827a12a627a798d6651e6265d4c135a6bacca4304d358079257e3c1272dd3d11cb63ecccdb8f0d1306138c95a9a33219604cc0e1982705ba59941f3947f329e384408f848530720844a6b99952032656c29685370a3e0694163970b27d20fe47fb83d30312063c77398571f59653ea3f8e5b1306138c95a9a331f6666dc78690cb329e2624a84951d0266070c16e96650d460f9c7cc9869356a3c2481c83fd07f223d42d08037263e011c79b919f289e46547f796c52e166a9c0918121023261ec35e5aa7b54e120497e92fb23b94c9e9e88e5ab2e74f44cb956fda7a25bf2812d3d1204965ee9e8997aa2b34f448ac4f31a7a23cc2abad3d12ae95a4e9e89692b4134f44d044eb1a7a23ac2707d3d11c1d563e9e8958eb7134f44dc44eb3a7a23aca9dfd3d1277d462e9e8918ab4a34f44d28546ba7a251aa933d3d124cd3ade9e88eb6b4974f44d2556b3a7a25acacedd3d133b56de69e89b78aee74f44bb95367a7a24d9ac98d3d13261595e9e89656b7474f44dd14f27a7a23c9acf5d3d133d56aee9e89aba9cef4f4473b5a97a7a26a5a754d3d11d51622e9e8988a9cab4f4472a5863a7a2618abead3d12fa955369e8954c9f074f447c15403a7a2500a943d3d1250d435e9e890d6a0e74f448395013a7a2404aabfd3d1336d47169e891c4a5f34f4497c5b1da7a23eca99cd3d12a3944e69e89138a4ab4f448655503a7a2540a8c6d3d1231953769e894dcb60b4f44d825811a88e604492a533b930e3374d7797caaea72f1c4c18bdd20d25d4ada0db4112fd5fde4c28ca3191e5fdac5cc34b008a0fec7fb5493a9264252be5d7cb131153fe4c0804b2309624e25b93dc9cb7260c16e84e3290e6824a3f95092cca04cc4c4951d1cb6435cb23953d32ae0b14163989313ee53fc27181332a12682472d90d72a7a655cb32944f13120b7435183e71e2a6c0cc5c9199291a23d48ad933b33d64ce4b5790390ef66c7437187d10faa099cabf932726a63edc795808521bd53fe7849095023e60eca7f91b0b127138c09995093412396c86b953d32ae0b14a2789892a3a591c75b82dd2cca51fcc49999535ea121cc349ab52ad23c54a46903926765434bf087d10f9e3c2c7db91ea9cb754244c4951d1d6e04cc271947f256a383cd198e5b1c2255a272dd0a71e12047c72d54ffa182063401894feaad351fc4c28f9909c6260cd198f09008e467ca278f372cca1a8c16e9ab511ea5524893898130d240e4d0495092a3a0f9cab485e725dd55a68ca953d0ef655a4ae35893aa7a624c23d5973aa122624679914932e5609eb3293d11e62609c4c0949b12da180cab086a328fe0f9c42f948911b23c24bf48984aac33b44b32896d2a124f44798949b22721d34b2389832ac260eaa3fd6653506260abe5d1492f956d3ed779b4ea4ab26246799254ab0f048413b958728fd5dc665c87cd2ee1609e3068f30ac87021415e96432cb93d369ee8f4d1eba61fcc52833d2e155dc665c87cb2ee1575e0ca819304b959667cc98552cb14d86302826726c1411682295d7369d66ee80899baaaff55fc4c05255a4aa609c8a49afca997260c5ee94caae47260c5ee91672e4641a4be05753a5ee5d4aa84d5091309651e13381b534665234c525509aa12651cb325509930e0d844c19665130e021429181b52a12083cbcd9a2504ce52d494793311c464cd41f182bd006267bc9ff95c306323a1c8b992fa9c47099cb665575ad065094aba96b2a51f59944c3835d251d5a4eb4994dd1f665872716c2671c5a3fdc7118e212b85553e81c88912925526eac78e0f29363cc2b48cb8f22ce689aba9d7c122ce5c8ad6adad511b55a36b4682c532b560be08c9aa6ae8b236cba2982f2ea53cc6b3282671e625a44aa79af92a7625b499d8e0f256a23d435195492f366aa4b0389832cca261416e907d03863ecc783963520264aec84189891c2a59944c285231396147c28c898727be21acc328f09218a597478c85371e564f847dc4e15b32a3854c528f9930ca3fdc1df9946a0fb261416e8f312d22553cd7c953b12da4cec95a979b2c0e260cb32907d0a4e148c4e59469130e671caa6954b20724f7cc858f09130267aca63507dacca0f9c79896912a9e25b499d8e0f11ea1a8caa4979b2c0e260c4c2954b314a52344c4907d20f6261c0429962aa9706d44c14f31ac0e260cb3289851da26c0c7988983036a272c4c2966513063b44b039b03212a552c16e915127be01e478490a71e3204b4a5b8f2b3552146428f85230a4e44e4b3286a32d22260c4b6953d0a6e3a3ca3489892b1e404c9f08fb71f725854427939f1daa3bc47b354b7a6924adc21b8431296d3cc60da98a4a7c3261416e93e10b36260479883ff2106412c8ae8ff6ad235a443dd8ed1130a59944c196073606099c0da98a4ad2359943dd87c30f82) (q (ReplayFast.packedGroup 6 0x260ab18d631245156e6adc89829e63347c758ceb12cca260c79891571fda0a24903815b02b226244489afe9fdb59944c18f31180e5e6c5e381b51fda50148ab99ef21a2603c133954d04b60eec2a783c70792451c5be94252e9a5a0c6518b8f1ac233744c39167131245244488b0d27365fe4679980935e659dcbb197cb366e497a8a3d665130626148a39039130e44e4bcd81b502425d0c0a994d3256e66849c099d1057e38b4a4c852731f6553c4c44e2dacca260c0da82672f3638b4b2e5147acca260c0da8079228e46faaa6c98322ae0a2c4c088911311603eb32898322ae3cc4a1d898111222622759d6651d66260a8abd9ef22ad3ace1448eb3240d67be86899ef0d3264c292fccfd24be603c9b35157a2ae260cb32954d1e624344cf781b504ce55cc1d983c127fa4fbc4c08b0b0c0e182cabf90d3130a133c90993dd2acd55ceb32898321a2553479881b504ce55cc1e393ef343a260414685f90c0e182c9ae9512aae74344aa699ef2ae665ecaa6957321a25e44303860b26b95e46b32898321a22614a9d9a83280a261c89c81b513025e4414590a71cee4ad4d1990c5212a2734b5a983ea42743449ae5573acca260c8689405130e44e4cf783e707ae153ca8985fd0c0217e4abf89812ae6484c4c2953b231a4d2aa89c9832cca3cc4868869926a60f9c4299a83280a261c89c99ef15ee544c29389cb2e8a59941338e111c26678c71894f2ae8b429ca6397452a764f9cb328983350606d413382892bae481cc4a818d31cd4f9edbf966513062e3c868869907ce6a0ca028987227267bc0da90a72e8a54ec4c293e7208a3864108812d2ace181c3058b0b2afe3a3ca4054c7acca260cbcd81b504ce0afc15c93e52cb9544e4c1966535065e6c0da82673076544ca6389832cca5e6c0da983b04ce278c15c8f9d1cf9531eba2953b298e4f9aaa6d9ef280a261caa6913910c621bc94089852cca260c79890d10d322bdc91f8c8f22f235840da8fed280a261c66e979b178e459c6039435171e5a44a12974d288e6b5458598c328760f1c4c4920d22924a5c5be923134b26bbcda793592f72497c9b3980f19e633f2d6ad66513060b74d819a8321a267bca1a90a72ace4f74d6a953b2d194116b328983191e45e47988c072f362f1c0da8fed284a5d34a2390d11ac2501466e898722ce2604da098c3287669641e39aef131248348229149252e2df4c5f9abf2f72497c9b3980f19e633f2ab3c9832cca323c8bc8f31180e5e6c0da8fed284a5d34a23917305ba6c0c9a99a83280a33744c38267356a629408f851931ce5fdc8229567007606b4bec5567a1a22e3c6b09405130e3374798979b178e459c6038b7d25ce5fe49ac97b924be4d9cab397632ec150d6b3289831e620a2490381b527fa0f1c16e9b03350667bc271920d214e50d403c97732d1a4f72868c9832cca3cc40da8267280a261c89c90d1130226244489abd051a0a04cf7979b217665d425684a710c655344c2928136063d34c4982b300f25d7aa02d40513094d76abf8e76a80b59944c18989280a0fc4bcd808533de06d4133935d2cca260c4c4940505ba3cc41f892f9010a67bc0da826724aa3954b2b90d1357a3cbc85d8e090ab265d44c081630956558c4318f271f4645c4a5c81232e66509a9aeda830a46575434c88f526ba6404c549a61348e54249df997b256a54ecca3540585ba5186b3289832f3606d4042826722a2083cd129a831f320af4aea83f130fe5184a028433088a1324b2e9b55346545c6b32826726ba219c439902122e167becf792f9131167be4c4966513063cc4cf78cdd1eba1eec4c2901909c2138c5c782e9130e6e2426a9a832f3606d4133914910a20f9c9a99b03313653acb328983130a328c9288c072f362f1c79f9a0f2e9a5fdc8228d6122ce5d0c5be8f89344e33ccbe594cb24be4d647a49366a9d753ac7018e070062502cc2f8323063e596419d833d34aa149c4e585191e3204b48d8965d343e5c2c7958e6f1f723d64d0893e2a9d7260cb32898519464944603979b178e3cfcd07974d2fee41146b081b522ce33ccbe5925f26ce603c67e93592996689c7c48b7d28ef0484cd05b89aa766e227aed01909b62612cf7d66513065e6c042901905d206d413387bb130a0fc429195d5344a454415e99ef041e61fca028f5d2cba13242229b5593ce1384daa5893acca260c0da82672f36624cb2e5461930659941f8946128ed4066b3289830f864064abf87bb130a0ba4bcd81b504ce4634a7583e72cc953ae9a594eb00f24f74d19843108660792bf2c4552fc953aeb3289832f3606d413392b3269600dca755019acca0f9c80c89851d9e4636b328983067a0cec19f83412f3606d41339a83314a3e64293851f0a324634d0f953d21b13b3e80c87bb05d23c3c4c2934bacca260c0da82672f366a0ca0592b3256e00dcd1998a5218a149c7475019acca261495a901907ce59944c19a83130a68cc3dd82e9036a099cbcd92b3006e6294c4d90c50a4e27349a58ecf10aa60fa80cc9832cca6a0cd19979b036a099c1a0833f067a3e64c52989b23f6431408f851f2032513c18d831d2a7a14dc82f8e6f308e412abb9c9832cca5e6c0da82672cba00dc1a083e725654d9e6b093670aba5dcab66d66504ce0214b668fa2b0bf5994c2f9665023e398484592b730aa) (ReplayFast.packedGroup 6 0xa240da82671312542499c94873606396cc529ae52091429e4c19665036a099c1448133290e0974853966531e6099c27182dd290e6c72853da833606429c784965d212a047c03c91b1354b6a94cdd5b1d930659949ee9a3308624adc21980792b1158f64c1963d363a4c9c8fe5b1d930654dcb325327b4124c9cd8e94dd1cb66a328fec9832cca51fc8fe9680acef33ccb3b50bfaa12262485f9287217e6924ce552879306682499c928724aa540c7478ed328fe0ffc8ac82dd2a76641ad24c98305264c9c0e1906cb3973ac44c196651e6242fc80f8d612f3641a45e38d6f34122e3c79f99cb191e692416e917917ba683c8b9946104a6337477396fb28ee2df4d1392f73062511cbfb9972a8ef260c0da9476b39759944c18989267242fca20979b33966dfcd0486a304ce435c7c18e0f2b1e2f1c5c792432a7a628492581b5203e67ac47a93bd25de2bdcced96fd1d963aa49b08211311259941f18fc923cd622666e99693112549aa9ecb8f1e7e683ac50c98320d22f1cd048bdd3141435e4c1947f21ae6b24a9e94d7224d6286c509b9f30616dfeb3289832882262485f979b3396099c5e38b8f24863cfc80f86a320d24ce4d0483ff256a105420b915b17ba683ca9d99eb05ba23d457b96af36fe4bdcc18924b326e5994a939755349564decb48cdd07c64afcc9b804b3129672ea2090bf34126c74a6e94933395689e7c49167344d524ea6e9b1d2b1e4bba85fd6651d620bbc1ff83e7217d5106dd184112cca3ac44c19ba305de26041ff948d28825bbcd51949326021564dd15301ac1a4c04b4f9841058e0a2c71d98b4b74759944c1947f291a5424dd190a713021a8cd048ed104ce6c1466e93850a46021473380e701d26a54b0284cf325a0ba41789a972d1a4304d50592dacca3ac44c1948d2c0a26041ff992d208e0dcc1be8e8d31563c24d19999b229d6a564c1966519ba3b444c08085352a4e1420b992ab60b6c149a89327171d4d46b3289831da22bdc9a88b0d1ff23e3cbcd8bc7284a459c834947f291a5424dd197011f226d04d75983124965d4ccb45b05acca260ca3f948d2a126e8cb808b0d1ff23b4457b93511f1e3e44d828bc717ba4d6c982906925ee60c492593a9130659943a19b0503863b444c083e3010a5754cbf99372fd264029d4ccdd32d259944c18ed115ee4d445ee8bc725ee41a44c093a9161a5d4cbe0962b2d8e2df4808929b35fd65a67988d611ade6824a9f997319466bcac84cf3128ae65ca768c98313020a2c7685ba393066e8ca819a09250e4954b1b81c305ba260cb329255341252344c086ad321223bccb44ed1acca260c76895ad313e59944c18981131202441ff948d1c92260cb32869513022624048948d214e1d7cb808b0d1c323c6c16298793546260ac3cd79b2fd261e4b3289831e622c345be8f7d1ff23e3cbcd942513025424dd197e9341252344c48e1925fe1a547c883ff010a26d405c80af0176412c820804b171e470c95b97f9249668ccd64953b2d526a5c92a90252566328cd2b81b51ac25d4cc049770b0f361e4b32979b2a12169c8e988813202099c88c9588b0f361e47cc909123860b7475896651e62323c8bc944707ce35bcd0495091302596ca058373256e3374d6492552fee3584cb94e49a9263c2475889832cca392434a875f13025424bcd984337460f9cd2482dd2c5a3c6426781b504a66b7c77396fb2241627e4c18eb12cca627ca7f92b5130253dc07480b5015e02dc1ff8e992f3668cc0da84e109aa5e8cadc970b2c5e3a348ee56d1acca260c13381b522a13c66b3289832f363c6434a875f2da21afc314862526e206d4c4e8fb8a337260c8cd9225068a6954b8581e6b13f59944c194f7016a02bca46979b036a5972a7fd66513063b444c094f7016a02bc05b80b307fe53fcad6948d313e260cb32898129ee03a41ff94ff1d3256b4a4690a70a46147c28c8987229e6e8c824953d2e5a04b478482c51f8e656c95b843708626824bf48f0f05ba591c86996e929ba5872c4fd89f1306599434a841521825e6cc5281e505ba5fa4091843d08666522c4fc6952f366824d64989eab1356244c1589f930659944c083ff291a524cc4f8f08b593260cd649a329da359944c189812b5a3b44a849a0937465e6c8429a512cca260c84289892a122604dd1979b0d5a682413b95ad07fe523404895870a4e591cb1b8ed31e120b14d649957218a609c8c25587930659944c0809137465e6cac586ad291a429cd04812107fe561c79580af2096012c95b960b0996566c7f7560b88c2540c75b9abb2c6e3b4cb405a51a9ee02bcac385272c8e58dcd8e94dd1da6672cb40508593065994ad6948d256a495484289831e62599476892551ac24ad4a848989161a3fe44c09ba32f362f1c9308f912b163374ad6948d1ade6824834970107fe149c28f851917ba683cd288fef09c2138c26a960b28be4bdc82596a930620ca49259a5732e65fdc44084cd298e5e3a7f7c9832cca3fbca4690a713026e8c090827707fe4314cad9a332a7a14dc0fc81fd289e3c24c73918b20de06bc0d680af017620fc82f904b063a4702d28d66513062604ad683ff291a3a64a7b80b7015e03a48a790c5346654f4d284ed19da2260cb3289812b0256b4a468983354669ac7845185acca260c8259185015e578aac5d6652b16))) (q (ReplayFast.packedGroup 6 0x456ca2f92552d52358465b8ca3299655d2c4dd66513065234c4d91732e1206d4bcd815313020ffcb68965d058a458416284d5244945868b095e303f2024495b8476b2fb59944c1997d078601e404890869f130b7479889832cca54dc5c78b7d1f126904b9a96ef0d32459c4c4950922924ce46b792e70aba5a8c603979b04ce06d45e39425248a5d348348d612a0649544778e8f2b4e532c6519a57301259dcbfc89832cca6a0c0da83ff2b52641abfccb0b2ff25d8cd7d97cb2a463ccc9339717366e337404299ed1c1a68ccb2150699e6259944c196a3180e54dc5be8f8934822e3cb9a979b178e5094ba69245350606d413392e70aba5bbc8348cf31312407c6b78ca334ae51fcc049909229633740429a252d0e43ac7cc97212c922f74d598b0b28760ffc70e92bea8ff2df47c49a4129955a8eb3292e70aba54dc5c78b7d1f126904b5197352dde2624a849149267233cca3f90bf2f362c2cbfc91c3284a492ca208c8f288e6ad4798914b191e328cb0f8eb71ac25acca308cdcb56b6ad49ee953f28c23374ba999689d6f59944c195091d6e45640e1843b30755106a9b96ef28825e6c85f8b0b33d661c479889832cca5bbca9b944133d62bdc5c78b7d1f126904b51973513125e6c5e39425217e2c2c8e1924b34ae328ca8493392d26358447a869930c64f44aa45863b0c63c9c8b3906919e6407c6b79b2d35d665a4c048cdd21d60214bf49721256a5abc5ee935304ce45cca5a988b245647149625871b0e259941f180850a466a8ac38ccdd30e16bae5be9537171e5fe47c49a412ea54b9ea9b8b8f16fa3e24d2096a32e6a5bbc4c4950926725e6ca1292e7217e2c2cbfc91c324966bacb498f1b1d625994a84933b09060b1470b8e191c260aecd1683732e253c6e66e975332d15fa64c196650576148c4c496ef2a124ce4b499a0928825fa42418f1b0d3268cc22e9ac92a76524c7c197d504ce4a94af7936d31516baeb328eb12a6e2624b77979b25ce42fc58591c32676120c5e3950926724f741f3833b281654fcd758cdd0a464e14a0a982eb5d72e3c5be8f8934825a8cb9a94252496459c58597f935d65c8ccb4553f886a4562973ceb113063cc4b32933b2a6e2df47c49a41171e5cd44c496ef2f362f1ca129509229233cc80f8d6f180e630c13381b522e64914ba68b0b2c1a4b5cbfc92e72a7e515c7989665180e5bbcbf48f1b13125e6c5e3869922ce54248a48d6f19466024b3b9af31d6259944c198c3130206d41338085261a5b34aea9b572da24ed4c54821723be4db2d79ccdd35e65f2ca918f3324ce5c5cbb19b36a8af4f7419d935328c2130466e905f28ae6de49668d60a6773ac44c196652a6e2df47c49a41171e5cd44c496ef2f362f1ca1286992a124ce46b7933b2cca260ca9b8b7d1f1269045c7973513125bbcbcd94252d46542499c90bf16165fe48e1924b04ce06d4d8189832cca06d4133944128fe0f8c0428523305a658ccf59ab4b6073374c389b03314a5d4ccb4843b22b14cee60398c304ce06d4922974d13022c2c12d960d25ae3c9c973933b11ea5c2cc528f1530220f8c04295d536ae658cb68990131522204a2982170ee2189c37a981f23be3c2c82987972042471440f58119e624b9c5be8f8934822e3cb9a94252e9a4914a9f89892a12452465198092cee5fe48b38cdd35e65f2ca918f3324ce5c5cbb19b36a677260c798966522e66a0c0da82672dde323cd819ab522964d4ca30933b314a047cc08905f2a4661fc799845526cd5c2e4c196651e622624b77979b178e54dc9738b7d1f1269045c79735284a5d34922953f2a12452465198092cee3c9c8b99167267233cc80f8d6f0a4e148c28f970b19ba4bf4790946b35e63584be5843b0f3a548cb0a898303e207d49a456159e665b449338f2b2c2a4f94b8b9abb107621fcd9b8af72c6161c65c78b7d1f126904b519735178e50948e1924b22ce5fe4d7589892a124ce4b49972332d3407ccb45159acca260cd04947f2a12540c8ac92552d263a3cc3856efadde261cb328eb105de1564a0a995ab5475e6cb32898304ce06d4cb156ef93123ac44c1966526725bbcd5182ef2f36099c0da98bb0ab245ccb0694bf32b6505403c91512b725974d2a8f21291a6c0c80e8f2711ea38bc71586fd1dae46f4a298f4b30861dc4891812328f2189cd21595b9d6259944c1995b058e0bbc2ac960d22e66e1c0da82672f361044d518f05284e4b2c96e96c922c9656e75896651306156413382ef2c1a45ccb7784db0822656c8fd99c109024bf4a6895b3343e468c7198e25205554deb3289832a6e59944c19b1d264e099c0da828904ba4ff4b1e92b52c4e61a4b3289830a9e4d4c0da8267290e0fe41de920d337601e4b2e931f2b7161a64c1966535060b741f398691c5a466408f848500f26a94c73563d9e623ac4b3289832c7a260cb329b1d264e521c4c49509267206d4133940309c604cc92a95030f3a3accb1b87d526be4f94cf691932b1158f66b09b1d2c7a4c9ca4389892a124ce40da82672806138c9fe854f051209740ac869911ea4d4cc798c07229645246798bc716fa3e2493088d919461f64836918d16163df4a65957519ba0214db194b50a465754b6883f930c262a410792fd25f666cab49d5092d263adad8ed66509c60b74a43826731e66c74b328983214e) (q (ReplayFast.packedGroup 4 0x417c97e84c331a24812a9bcf8919e65bbc4c4950922923cc42ae85492d0254dc603825327b554de4c196652f362f1ca9b8b8f1e7e5254b32898322e61524bcd8f052da269541078f892e865d54a3b96ef1fd20ffc2ae81b519e62624a8491491e62048413b8ff7019e011406892b72cba483c78782c523360ed4a9d941922b650a4abf549596165254a12974d0aba3e24ac58cdd036a5bbc4c4950904ee4ce480f8d6f2d061a64a6599091ac2540c92a9931099a46343ea97e52f1d4f6eb3289830d5a5a048b99709036a5e6c13b950926720f9c26693db11ea67acc9d907334da60a47958e2f1cde4fa4bc782b905666294d3485271e1a404cced988aad03260cb3291732e866a0cb8481b502425a04cd083e70422121409691b12e7e502a782c9832cca3e24ba191732eaa0ffc2a4970900f23c1416392b732f262e426a94a5319256cca3852b7acca260c7c497432eaa3c1416392b722e651dcb778fe90aba09dc8fd953b22b64954b1683b51ce25de2b16ceb12cca260cba197551e0a0b1c95b91fb09aa6a0cb8481212c5a67441ee8f0931ce06b4c644f3193063cc4b3282772a6e2e3c4c08b0d291a6e8ca1d98c3292a3e4c6038fe902a6092c0a7855d0a925e6cb84917328ee4afc5e38cdd32fa626c03c92b71e0a0b1c8fd953b09aa) (ReplayFast.packedGroup 2 0x98505ba3ac44c196651f1206d4a9b960d23d25a04ab78eb12cca5bbcd048f892a6e47a467989892a12452479883e727b60f3ccf596651306133420a82c705665e3c1a0831f23f567aecf59296aadf55bc96b816d22e547a6b3283eb099647a28b9d665130645ccd419709036a5e6c0908277229e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000040000040a00000000000000000a0084020000820000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000040000040a00000000000000000a0084020000820000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000040000040a00000000000000000a0084020000820000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 59, 77, 86, 91, 101, 103, 173, 175, 182, 206, 230, 235] 0x840000040000040a00000000000000000a0084020000820000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
