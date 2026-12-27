import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb6565234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17a2744d895) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xed5d33a4)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e27c4780f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd55a3246)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x106e0640a)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xc6d8623e)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfbdf03de)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe0dba372)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x111e1c268)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 17 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 24 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021e434839) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbf57723a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x5702e)) (.fork (leaf 0x14227c4781f) (leaf 0x148860))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x12e25449883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdbdb035e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e440879)) (.fork (leaf 0x1722c454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12422)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xce595242)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14e29451883) (leaf 0x160eba572))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1025fd260)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe6dc6250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11762744c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33857) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba56d236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023fc70881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf0dda256)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd85a9248)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x109e0c416)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844f891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfedf63ea)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe3dc037e)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x114e2226a)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d239c64869)) (.fork (leaf 0x12622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc357f23c)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x640a813024043084)) (.fork (leaf 0x13e25c4781f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf8dea25a)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2644a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdedb624c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1da3345686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd1d9c336)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17e2bc1f82f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x131832)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x2023e4748d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe9dcc252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xb255d2b8)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11b62f26e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [23, 31, 87, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb8569236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xeedd63aa)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de39c6786f)) (.fork (leaf 0x11518f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd65a5348)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x108e0a264)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1d638c6586b)) (.fork (leaf 0x11e23445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc8589310)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844f89d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12f82e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4c897) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe2dbe37a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1622b45588d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x113e2026a)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 14 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x79072)) (.fork (leaf 0x1be27c4d88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0x12d8aa)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a625c49883) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762bc568ab) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x10de14426)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x122894)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7e0dc17827)) (.fork (leaf 0x15629c51883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x1035ff260)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe7dc838e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc758e3)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13783e)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xee19c2b837) (leaf 0x125643274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbd5732e4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x85)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x12c828)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16228448889) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12581a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22a453889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x10ae0e41a)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x121812)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1005f93f0)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1288a0)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1a233c668cb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x13683c)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc4d82302)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfadee25c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744c895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdfdb836e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62b45588b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x123896)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xee1cc1b833)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x105e04406)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762744d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12a824)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xb4561234)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1388c0)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d42a835) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11b806)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x10ea1b)) (.fork (leaf 0x17a2844e895) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeddd43a6)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de3ac6786f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd5da4246)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10760740c)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc758730c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e891) (leaf 0x14a864))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfc5f13e0)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2644b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe25bd24e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1358ba)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 17 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f42e83d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xc05792f0)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b88f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1a625449883) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdc5b1360)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22e454889) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x10d613424)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcf597242)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x14227c1081f)) (.fork (leaf 0x16629451883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x102dfe260)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe75c738c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1de2fc588af) (leaf 0x15787e))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11862926c)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce38c638a7)) (.fork (leaf 0xee1cc2b837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023f470881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf1ddc256)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd95ab248)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10a60d418)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe45c1380)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1de39c678c7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11562326a)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de3b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc3d802fe)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12e82c)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdf5b736c)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x110619268)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105603262)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2744d81b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xeadce252)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xb355f2bc)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x11c63126e)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1dc39857) (leaf 0x12263d272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb956b236)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12b8a6)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x124898)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10960b414)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f899) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe35bf37c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622b45288d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11462126a)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11e88c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2444788b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd159b244)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x103e00260)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1298a2)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xb155b2b4)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf21d439835) (leaf 0x11a62d26e)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 9 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 3 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e43b859) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11d80a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x87)) (.fork (leaf 0x1be2844f897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf3de0258)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a22c448889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xee1cc33863)) (.fork (leaf 0x1722a452889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10c611266)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xcd593242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1308b0)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe65c5250)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x116e2626c)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11f88e)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x18620c21803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfb5ef3dc)) (leaf 0x1be33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe05b9370)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11161b268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd4da2246)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x20230440841)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x106605408)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xecdd2254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xb5563234)) (.fork (leaf 0x1622bc56891) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x11e635270)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(finish h)⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d639c71863)) (.fork (leaf 0x1ea1d432835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xb6d66234)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeddd4254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4780f) (leaf 0x140850))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd55a3344)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x107607262)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc758723e)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e899) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfc5f125c)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2644b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12781e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153876))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x111e1c436)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 10 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126645488))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbfd782ee)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x6704e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf55e3258)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16625449883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10d613266)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xced96242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1422741081d)) (.fork (leaf 0x15629451883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1025fd3f8)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe75c7250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x117e2826c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0xee1cc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbbd702de)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023fc60881)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf15db256)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224446889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd8daa248)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe16c2b853)) (.fork (leaf 0x15229c52889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x10a60d264)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcad8e240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xff5f725e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe45c124e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15587a))) (.fork (.fork (leaf 0x108a0f) (leaf 0x114e22442)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c54869)) (.fork (leaf 0x14622c41803) (leaf 0x12964b494))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc357f2fc)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf95eb25a)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2744a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xdf5b724c)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62b4558a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10fe18268)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e27c4888f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd259d338)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1318b2)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023e4748b9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xea5cd252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb2d5e2ba)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x11be3026e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb8d6a236)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12b826)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1de39c5786f)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x124818)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10960b264)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d638c5586b)) (.fork (leaf 0x13623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x120810)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12f8ae)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe35bf24e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2c4568a5) (leaf 0x154878))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x113e2043e)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e80c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2102202402803004)) (.fork (leaf 0x13e26c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdd5b324a)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10e615266)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd0d9a244)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xde19c17827)) (.fork (leaf 0x1662ac51883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1035ff3fc)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x129822)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1378be)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ee1dc33857) (leaf 0x125643484))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbdd742e6)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x7)) (.fork (leaf 0x14227c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10815d) (leaf 0x12c8a8)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63d479873)) (.fork (leaf 0x1a228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12589a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x133836)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x121892)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x130830)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe5dc4250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x185703604))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1368bc)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x18628c41803) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11f80e)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xfb5ef25c)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe05b924c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x152874))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x110e1a432)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd45a1246)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1722dc1c837)) (.fork (leaf 0x10e1a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x106605262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12a8a4)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xb4d62234)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x11de34270)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb7d68236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xee5d53a8)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de39c678af)) (.fork (leaf 0x10d18f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd5da4346)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xba16c2684b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1328b4)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1922a444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844f89d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfcdf225c)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2644b893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe2dbe24e)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2c4568ab) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x11361f26a)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x72064)) (.fork (leaf 0x1be27c4d897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12d82a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f63dc79873)) (.fork (leaf 0x13625c49883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xdcdb224a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x122814)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xea1941a825)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x102dfe3fa)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe7dc8250)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1622bc4782f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x118e2a26c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de39c53867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbcd722e2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf25dd256)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1a224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x20238440861)) (.fork (leaf 0x1722a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x10ae0e264)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2444688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x128820)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x115623444)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f63b47586b)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xc4581300)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12e8ac)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xdfdb824c)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x110619430)) (leaf 0x1be35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x123816)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2a452825) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x105e04262)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762744d893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xeb5cf252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x11a804)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x138840)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1dc39837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb9d6c236)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf05d9256)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4748d1)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd7da8248)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x109e0c264)) (leaf 0x1e634c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19626c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc9d8c240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfedf625e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe3dc024e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x114621440)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f23a473869)) (.fork (leaf 0x102181) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2402803004003004)) (.fork (leaf 0x1be27c4b88f) (leaf 0x149862))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf85e925a)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63cc71873)) (.fork (leaf 0x13a2644a893) (leaf 0x142854))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12681c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15e2b45582b) (leaf 0x151872))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x134838)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e2444788b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd1d9c244)) (leaf 0x1161b9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x103e003fe)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13e2744d893) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xe95cb252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xb1d5c2b6)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x11ae2e26e)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 63 0 0 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e43a869) (leaf 0x125e44486))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11d88a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x5602c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf45e1258)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c440871)) (.fork (leaf 0x1d22a452889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10ce12266)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744888d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcdd94242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x160eba296))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x101dfc260)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe65c5388)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11762726c)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xc658523e)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12222408809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfbdf025c)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe0dba24c)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x11161b434)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd4da2342)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xba15426845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x106e06262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1422744d895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xed5d3254)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xb5d64234)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x11ee36270)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c3a7a5cf4b15ed3f067a58af49f7f3d2c5794fbd9e962bc27ddcf4b15dd3ee67b68ae69f6f3d5c54a4fb59eae2a4a7d9cf5715213ec67ab8a8e9f5f3d945434fad9ec629c27d5cf6314dd3d767ae8a5e9f533d7452e4f5f9ebe29427a9cf5f149d3d9e5208f671ea628ca7d3cf67145d3e9648c85789f4724742424fa1923603ba7cfc91b01113e7648b80729f37245c01e4f9991c23e5e37488189f2b1e1c19382f29f270c1c17a4e5592460c8c17982451caa3e4613f8f249f1f16142f94f8d92460eec7c5c20504893e262fc85750bb93e1e2a88553126938fe71f8f249f0b30a46158f838dd6081c4914f81980a3ccc6034f7f8ca6195432b86591e563df63b8877512693dee09089209ef3246c2c880ee9eef20244058f269eeb247c2ee89a70bb53dce43d88229ee3299c5348f4f898201c44924f4994ee135c53c4f4b95d63cc45764f59961616445864f55966a2d1a7a8cb2716523d36084891f0b5e24827adcb191e722c6a7b5cad915ae258c5574f6f818e2b0a7b6cf6d15a62b0c7b08f6d1eca3d5c5698f6f150a2a545538f6d1eae3d8c5698f6f15aa2aec55e8aaf15462a4c7b58a809ec32a644b08a9a9edf2b0c53b895314f13db67b68f6f1eae2a5c7b28a891ec229d47ae8a651eb63d347a88f551eb23d2c7a48dfb1bf227d27a4cf4914053d2e7a58a109eb33d6450d4f559eaa28a27a8cf5114713d367a68a489eb73d6c52b4f6f9eae3d947b18f5d1ebe2aac5568a9b152a2a145438a7914e2297c5288f6f1ea63d3c5188a33145a28847468a1e9edf29042928a3c9edb3d5c7b28f63157e2b045578f69154e2a545438f6b94de299c4a68a689ed32abc54c895b15353d9e7b38a1d1e5a287a7b3cf4f14413d5e5458f3715193d967b18f6114e53d8e7b18f651eae3d4c7a78a43148a28f45188a33145a28847458a1e9ecb3d7c5294f639eba29827b0cf611ebe3d6c52a4f619eba298a7afca4b1e6a29327aeca591e5e296a7adcf4d1eae291a7a6cf511e9a28da7a8cf551ea2289a7aacf591eaa28627accf591eb637e46fb89f29eb73d245004f599e96283a7abcf4d1ea628d27a6cf511e9a28927a8cf551ea2285a7aacf551eae37dc6fa89f09eaf3d244ff4f559e9628327a9cf4d1e9e288a7a6cf511e9a28527a8cf511ea637d46f989ee9ea73d244fe4f519e96282a7a7cf4d14263d3c7a88df11bde27aa7a8cf4913f13d3e7a58a069e9b3d347a78df31be227b27a7cf4913f53d365048f4b923628127a4c91713ed3d1e00489a500153d1600489a300153d0e00489a100153d06004899f00153cfe004899700153cf6004897d00153cee0028945000d3ce60028943000d3cde0028941000d3cd6002893f000d3cce000893d00053cc6000893b00053cbe000893900053cb6000893700053cae48e891912613ca648d8917125d3c9e48c891d12593c9648b891b12553c8e005891500113c86005891300113c7e005891100113c76486800a9e3724240054f19920e002a78bc8f300153c56478800a9e2723bc0054f1191da002a787c89100153c36447800a9e171bfc0034f098dfa001a783c6fb000d3c1637c80069e071bdc0034f018dea001a77fc6f3000d3bf637880069df71bbc0034ef98dda001a77bc6c700053bd636280029de71b0c0014ef18d82000a777c6bf00053bb635e80029dd71aec0014ee98d6e002a773c6b500153b962d280069dc7168c0034ee18b42001a76fc59f000d3b762ce80069db7166c0034ed98b32001a76bc597000d3b562ca80069da7164c0034ed18ad6000a767c56900053b362b380029d9715940014ec98ac6000a763c56100053b1627580069d8713a40034ec189ce001a75fc4e5000d3af627180069d7713840034eb989be001a75bc4dd000d3ad626d80069d6713640034eb18956000a757c4a900053ab625380029d5712940014ea98946000a753c4a100053a9624e80069d47126c0034ea18932001a74fc497000d3a7624a80069d37124c0034e998922001a74bc48f000d3a5624680069d27122c0034e91889e000a747c44d00053a3622580029d1711240014e89800e111c0024e87800e11140024e85800e110c0024e83800e11040024e81800e10fc0024e7f800e10f40024e7d800610ec0004e7b800610e40004e79800610dc0004e77800610d40004e75800610cc0004e73800610c40004e71885a0022737c429001139b621280089cd710840044e69883e0022733c41d001139961eb80089cc70f540044e618676002272fc3390011397619b80089cb7082c0024e5983c6000272bc1e1000139560ef80009ca707740004e5183b60002727c1d9001139360eb80089c9703f40024e4981f60012723c0f90009391607b80049c8703d40024e4181a6000271fc0d1000138f604e80049c77026c0024e398132001271bc097000938d604a80049c67024c0024e3181220012717c08f000938b602e80009c57016c0024e2980b20012713c0570009389602a80049c47014c0024e2180a2001270fc0310001387601780009c3700b40004e198056000270bc029000138560028027000d384e0028025000d38460028023000d383e0028021000d3836002801f000d382e002801d000d382600080170005381e00080150005381600080130005380e000801100053806000800f000537fe000800d0005) (ReplayFast.packedGroup 6 0x24d283ccdcb1e863732738c9210bda171c2f5508b9e5a37fc4048f7720f613bc8418513095a150c454908aa0eb3b5c3254f9d8b1e2062839c91f006a00e470d8e1d1c32408a7a4c6a721093d5619189229da73b4c76a85d4a0fb18d43198f26a10f2364407905f126a21b430388929f433e841918922a10b238c2c78644a0d31e2c834505191fa243a7d0cfa10fee135c48f80350072386c70e8e1920a211fc84290870d664222828c4d7006a3d3c48f803700723cd470d8e1d1c322484828907d1c4e2d6c70d8b271c4a2b5c7dc8f4b1c322a6470b8a3b1ece3d7c7ae8fad1f5e3edc5538035155e2aec7b88a6d15063ed45518ab715a22b8c7e08b091eb23d6c5998039145a3e9c51f8f531f5229ac53f8fb3153e2acc5668ae11f7e2c1c7aa8b351f923f445988b4316b22db47d08ac3158e2b747de8b051f8e3f3c5978b3f16ae2da45c28f4914f63ec454e8ab1158a2b6c7dd8b011f8a3f345968b3b16aa2d945c08b9916962d3c5b08b7d172a2eb46ff8e1d1c1600dc48f90511cde248426b8f4f20ee31647148c831c1e30f46259073178a07240e581d517ee2e6c7cf8beb174e022c5e1801917aa01d42178f9d129e41d46dd8d0520aa1a34349869120c62e1c5ec81b51bbe24a46d78b8f17ce058c0a4815d17462fd457c8b73175e2efc6018afd16ee2ee45e88f811f862e2c5e68be51f962e7c5f18bf316562ed45f88c0116722f245ff8fd9169a2f7c7eb8c2716be2fbc6118b7517fa30ec5c48fd518922e7460f8c57176630dc6348bc7188e2f7462a8bed18ca2fec6408fd3192a306c6198c4518a6318463e8c91195a37944908cef0fee34546e984d718963e144718c2f1b8a1914621859118a2049462e83bd04860f1c1da8c791ab631b46ce8da5191a31cc15582c5063a264c6548c8919b233146908c9905ea330c6528c9f06120a5c14a8cd5197e32ec7388cb1182633ac6688ccd1e8632d460b8cff19ce338c6e68cc9185a344467d8cf719be310468f8d0f1a1a33cc6278d2d1a3a41e283ec8690e0641f483590550e4a1a2c349869120c6072c0ea81b51252052483f508d8eba21b4392508b8c963b5c79550898a6a26ec29b50879e9e06dc34990550fd60ad417a50858d4213cc29a5083a0ca1914788908191be24d283fc7590e06238c43d87fd0c8a192c42e858711fa3cac333905ea0fb387470c87eb056a0bd283dc62f0c5a3c9a81fcdc91b7e40fa83ccd1b1a12316c6958d291a3231c46a18d3f1a4e321c6ac8d3b193a35ac6aa8cb31ace331c6c08cdd19e2341c68b8d251a6e35446b18d7d1b1e36646d18dad1b6e37046e48dd11bb2378c6f58fdb1bd237846eb8dcf1b8e36fc6d98dab1b42365c6c58d790736357c6978d331a9941de6c888711b2541d63f582b505e941ce83587eb056a0bd2828cf4f20a240f4835c68509e6143281ec7eb20af264c17a4fa19f4238a470e8e1712a240c470e8e1905720bca7d0c9511f421c0c48f8869006a3d3c01c8e1b1c3a3864829905703a224842d6888310ae21644f4903d12513ac67588f269f433e8483581d10b1e2482838c153036541be2d6885ea0db3b1c2eb506b806a3d3c48f80391c36387470c89512047414c82bd0570d0a408a834c7891e4d419e09489209f4338744a88e191c3600d401c891f1e9e3e8482980c920ad419632789cf0c8d418e3498147036941862f589c50bd9417e3ad875d1269417638086cf10d21c8a82dc8e3110e191431790598c5a3ff479386e51031415e0db869320ab14344dd850aa0a71fac17b50518366057c0db504f8d26401a826c91f0bae27142ea4fa19f42021c70e8e19010a1a6c193903d207624a2825cec31ff63cac7818720a0930dc44c08372a08f1f943f5892504e20bd2822cf031e55410e491874d13b21d2a7d0c92103a2248401a8f4f1c4e38347058e1b1c3a385c70c8e011bfe04a480083bd010a3e84078801900ea3e74133832705e5410648f85d50e4a3b847fd4ff59fea249281fcdd11b8e37646e78de31bae37ac6f08de91fb540f613e82f2a07718ac4718644a07321a42d68883206f1c0c42b5035924640c44c28248a067248c4458248a0630934491502f8c5624a2816cf43084540ae1968922a05303744935027868a0d2c7cc8928a04b247c34285b72039408e17b84f30fd61432810c701203f1b3c391501d923e119443485d6a03708541078f24a033248c7958ffb0dba1d4a724c92706da0dd472483811e51405e49080ed077a3dea80ac91f08c617f42ef501391ca1912808cf310c4615cc2b6500f8b1a3c9a806c1c3028e06e2805c9210b1617aa804cf310ae616cc2b65007827606f2802c2df05b63ca27f8c5a71fe1400e44388892003048c4904fff8e9e27543a94ffd900a201c7934ffb8ebe1d647954ff9867e0fa27f9c7bd1fe53fde14382891e493fd67f287ad1fe71f047954ff18b16201c2b64fef924217d44e085ee9fdb10541ee4feb8ef61dfc7934fe9850a0a0c7924fe78ea2248a7f2c9250f523c0c3d64fe384e609bc7924fe184323e4a7efc27904ee3c927eec25304aa3ca27edcded1bf93e067c08c109fb33e046074fd79f0230327eacf8118153f4e7c08c089eb73d6c5924fd19eb62c8a7e7cf5b16413f367ad8b1e9f973d6c58e4f599eb22c5a7e4cf5916293f1e7ac8b129f8b3d645884fc39eb2)) (q (ReplayFast.packedGroup 6 0xa044928f5521ff3cb447186450b1a417479350f590d243d287ec267124943ce8488ed321e63caa864d091212a430c86090b71e55421e7bc8547210e12d486490211e4d43ee70c8e171c36389c26b80c920ce1644042903ba076238c0d986310c8943e649183c3049143de7fd8f2b0dbe1d5438082f31e4e099c25a8924a1eb424431588e32076192c7698ebd1e5643ce369892521e3099c17950ef8f1a0bca876d0cf214a207a83cd0791ba1435e83c8dcea19321bc43687e5096a3de47fe85492192435a851d0a3124941060e59040a1d71fdc19a8922a1d3169c2c59010a1cf237446c8934a07f35bc81f4fa19f42386c70c90e70d421acc86d50e79f42135c065907f0646248a872c3f107cd438e1f3897507b942967828f090e41436e0db897303653de634284f30a1d433e77c8efb0e4139be353907e9f430ca47968f351c32385c70d80391c4e00dc7d08e6f1c3a0ad485790cf1ef20ad415580cb21b6247c434892109ae1c0c392875921663cac85a81cb03aa42c47699040a1b70c8c4914f7992520b040a383e307ba266c49350cd923e1a148664f9f897624941fb829d21c307cc4935041a0ca3b7482050dd8ffa238c2c386471dca2092863c7fd21b3238c2c38818a16b248448f906720021644442896b0ffa217448181b70d2642dc4718820a16721a43818725124212bc7bb90b31e4e16cc42c88850e7240040ea9088a19f0ad416090cf125242d41a883dd12ea0f9a85acf35006e3e8415582b5219e24a401c8e171c3a38a415f8921216a38648578e1b123e21a484890d91cde0b048638f2b0196135c7138e0d1c1638046ff90dd21c2418c0e581d51da642dc7cf9089011a425400d80f31ef204941e390db103d437679a80371f420aac15a90cf125200e470b8e1d1c520afc49090b51c3242bc70d891f10d2424486c8e6f0582431c79580cb09ae389c7068e0b1c0237fc833900321ba4292870c91f0d0a1a9476990b72112425486d881f21bf1d0c39c8724a14b41c485250dd8b22135c48f8685216e436c40f90950d3a422286dc92906b60f744ba83e6a18f24a425d892507ee431c1f350d98daa1b4c493892507e20a72867c91f10d2433c70b8e1d1c520afc49090b51c3200dc15a90af055639bc06584d71f42247c71380391c36382c6ff81cb03aa3e7c844808d212a006c07990d9077a04942c890651d7a434476e8ee12162175286cc921006e389c01c8e1b1c2e38347968e011ef2238c09283c721aa161c8328ee51035435e34284f3210e143c75d85470a923cac49a86df11b220ac41150b18a02141429d50d5a1223cd486a84b5095e249479586d5216143564718ffd103216348598f26a1a742f4868cffb0e061c92867ce171c3a38a415f8921216a0ad47138e1b006a386401c80cb1cde135c01b8e0d1c1638046ff906720020ef41e390cf215e247c34284f30a1e3aec434891f0d0a16448578f352122430c8668f2aa19f06cc0c390a5a14a3e7a865d0cb21923caa866c5b71db5421e47f88dd0d46243a864d0c9126a421c4168820a193430440c882d2191432e36f90c1103220ac864c8dd1269431e1a289269db7247c2ec8edb0bad43166dd84051b7942de85b891ea1871b7c78290c19036279c40f50bf923e16cc2b785d6a08b3afc82250bd9dc23b742ea50bb8b6e240c42d5045a08a3caa769ced3123d42e619189229cdf39bc06584d7123e00d401c8e1b1c3a386415a90ad215e415434981b70d6641fc1918922a0ff1fdc23f90889eab13bc2564e6f856a39bc26b891f006e00d401c8e1b1c3a386479a90ad215e415434981b5036e06147aa90ad124242bc82a8693036e07540da814920c624a4348868b10d21c0c83f8724a16f3b8c76f85d49cdf385c70e8e2912420afc85a82b50556032c26b8fa1123e00d401c8e1b1c32382c6ff90ad215e41543499063036a06dc0c28f9f011a006c07989291c3600d470c8039123e38748579055215a1a4c0db8e6f063a247c4348e191c3a0bd401a8039006e247c85689211c3642bc82a8693036e07540e481b502921a443458e271c2e424485990b7077a04942c890650c8a3c4446f905f0e061c9285bc035007224847138e1b1c2e3cd47068f2d1c0237fc7bc88e3024a192c32283b51dae163479384ef095a144c3c28543124a3cac18486d512660a741fc8926a16b248c1e1824aa07f2ed481f50b3a122408436889252163249c1ff829ca15f1fac17a50ada0d61fac17a50aba08e41ac8319054a1530fdc0a083e2a08b41147838720a14f0fdc1f150a59ef202341e980f2a1470a7c4c082a0a07f41e45ea8bd117ce2f945fa8bf3180630047c08fd9184a308461c8c351892311c62b8bcd18aa31a45f18c65179231fc5f88c7b17be32545ff8c9117de3f5c6568bfd183a33047ea8c3119aa30646228ceb185e314c67f8c4318c234446288c771a3e31746468d2d18e632a46a08c89197a355c6528cd11ad632e46738d7f199a33ec6c68ce31a1e366467b8d1d1b4634346958dad1a3634f46948d531a72359c6a78d7b1ac636246bb8d971b0a36846ca8dab1b3e36e46d48dc11b6a40fa822cebf208942862fd85f2a13f24841e19000a13b21644f48856a13717ec2ff8934a13335bc1c28d70a12f36ec2008dbca12b1cc439f8724a12705041f450918e462764390508f8f96) (ReplayFast.packedGroup 6 0x3f345968b3b169e2d845be8b95174e2f0c84a8eb31d4e3cac7fe90cf214a1b2c88b50959cde417479a90eb132642bc8228cdb1e9e424468283251bca0c8c636831d064e238c6e28f851ab62fac68a89211736374c62c8e0f187a312c844909521be367482c90d50b2216341569067024a33140e48bf7222a12ec75e84b9095e24946588bb10c962e1c7fe8f27218a0b745de8631171e34c441186d119de0bd45b88ba3124e351c609830916ee2ee46ee893317160ed41c58b9f1b0640fa894c64d0cc644743818881223544961e790512249449e47185870c8a19342678ee5224144961de83cf0e063ddc392885d11ee417a891c92120ce25ac800512191c63ff488fc81d13aa208288ec70320a2446e82f8724a233236c46f905f0e061c9288bd00f103944567fd87030e49430e1e6824aa1673acc25d89251d7a3d3c49090650b2204941de83b912660b7485951139ff61c0c39250bda17a247a836cecf20d942b601a8e19007200dc70e8323219a247c856869d21d613cc49183271326444c8578ffb0e061c92856c9932159444688883231245413e28d85250a1d441e3b59106a07b23847fe881ca2273acc75d853a9cdf36947a08da6a223386470d891f2006440401b80391c3a3cb4888891f1e6a39bc48f8869123e43ac23f86a109e6444c2d48edb132642bc8684e6f90d23d3c48f904d132642bc84389251cde15d42bb892721b604ec1ff818102e139be4c990af1cde4342888c91f1c363864888903d0d2642a4827503d9c3200d401c8e1d20aa264c85750038d0a1a4c854904e9cdf3acc73780cf21b5444e7598ebb0a8142a64bb81b4a223247c01a80391c3a38644c990aca20300dc01a8e270072386c70e8e171c323cb48809111123e3cd485489212226248479a81cb123e440c83390030b2240f47bc8ebb10d2424486190cd1e55444e0e590daa15324a443490471242072c4949071207624941388415215144461918922a203386470d8035123e248488080391c3a41544c990aea21f072c83850bb9242072c4909001213e0f4485d510d868a0f9a854d03b124a42a4494510b99b20b8466d51099ade35c441888331e55441e2a487faa20b0c2417a5103924203b40e59066a2031a140e5904e9f4338747d08e291c2e44048188e1905720bca831c68520c5434e79586d30f6144068808e190072434c7d0891f006e3cd470e8f2d10d2414c843908b1249432613583e0a1ef09ac1f150b591b639c646f905ea10f424448f84bb096a408436990871e563c9c2fc85a70bb5421e84884bb096a40843698f270ade3caa845c2f713220bca880ce191c3a3e847148e172202247c43490d31c32387470d8035007200dc48f8fa12046414c84586ab1e5a37fc84384d720aa11fc34981b502920bdc179828113223d5449290211e4e16244418e70a203440481850418b5a216282dc58f20b543ce6558cc0a1f716b44418703213941766908f3f1a45435e6e390d6a10f414c48f902312e2072c84384d720aa24a434981b502924212845ce191c3a00d401c891f1f42414c83550d3a1a624a47d08e1d1c32422a880c2b905e5422e13e82f2a1eb09f41795073868a0f7a777c6e51dde207a81dc91f0d0a424481086d3097612d481d5087a156247a869cf2d1e6a386470b8e1d1c3600d401c8e271c5200dc7d08921123e434c0ea9023210e24840ea891f2006436c83990baa10f40c415c82f2a1a7386470b8e1d1c3600d401c8e271c5200dc7d0891f21a6421c8698e191c3a00d401b8fa120a63cd470b8e1b0072389c714892109ae247c87c87ef0fea0bcc133892521ea422c88084b520b9440670c8e171c36389c79a8e1d006a00e401b8fa11c52248487c90d30fde1fd41798267124a43d484584d72201421e843886920a6135c79687ef0e06423439282f30e6a099c1408925204243ec84590f3096a3ddc8658f26a1e73cb483d8dff20aa3d5434586911eee3c9c8418ecf10b1421e81882b905e542ee43487fd217541ce49081d520020ed41e0909f20ce25ac801859120a6247c3428f791d76148c28f90430dbe3cac83990531ef2148c2d89087124a099c179507390d23b6a865c5b310b143ee34284f3120616dc83e867ea0bb3cb487f905d20f543d682984d7123e1a148358f7921e212d42a390f512423cb40e58921123e419c80090170b220ed41e38ffd21f621b443790caa1f7247c81090ed20773c9c79585b11db5434e70e8fa11c2e38a4869891f006e40ec4348f351c32385c70e8e1b0072389c7d0892109ae43ec84490530e061c9439c9073216243c48798ffb208242d2869d0311c3238747d082b905e5422e49081cb20ce061c0d95073806e247c4348e191c3a00d482980390e061c943ac875b211a386c79a906b20aa42ac839868b0d261a440e581b52116052442e88fd05e6417c133828111b6249446588c0a07700d47968f351c32385c70e8e1b0072389c71480371f42248426b90fb20a643e481d90d303962482869d0d320a6247c34290f520d5434e88090b121e2434c2c8812507860f1c2c3858d21ed434e48f80370072419443490d2a077135c84490531242247c8119067200242c42c8896b078e40ec0c381b31ef23aec43490c8a1ef43dc878c4bb21e2249282cc8e30c8a3aa482c5101a0a6247c6ff90550d2606d40a482f304ce))) (q (q (ReplayFast.packedGroup 6 0x3e0c44590f11e56429476683b30ffa208c88185ad0bb217ec8118f4511ee242c4679112a0772d845bb4f11975e06545d850b1a14a247c2d687fd0bb2216c41185fb0bfe23dc811c8d911ba439c49a850f0ed613bc39287091e4d440e2ff876d112543c687890549c4f00d401c8e192222387401b90531c36247c80190551e6a3cb443490872116249285fc5a7201542ee48f88692175439e2a3854921cd42ee49091111c52387470b90bb217e389c70d8e191c2e00d401c8f2d1c3a3cd47148037222242ec881891f204642c475389b51e221a1434586930d2206d43189053207639c48458924a04700e401b8e191c3a00d488890531c4e386c70b8f2d1e6a38a485d9103123e408c82a906b0d5e1a2c3498691036a18c484684cf207639c48458924a11b3cb470c8e171c3a386c79a80350072389c7148037222242ec881891f20a641ac82a8693036a18c4348868b20461abc3818725211a1d6c8409075210542fe4919031206a09241e88f83218d3c468298f11204242fc7934f11a1162492889d08b124942c6490891f21623b4c85e911320ca075489150b18d0a1a4c0db81d10d5e42c2889c8e30b0e42f485b86490c5e448287fc20504a139c648f90211e4e15bc2bf864d1dc216cc2ed503b91b6237c82f87030e49441628e85270a25440e490891f2006440c76990b7220a414c490891f2006415481d908b12494416491903104920f447c190c0a07740ec0e590daa177248470c8e172222387401a803720a6247c7148e2700723cd470d90bb220a1a1434981b5036e18c40e886af1ce243fc8588eb3222543fe4919031206a09241e8820711c61ff441190a51e563af48234e719c32385c70e8e1b1e6a00d401c8e271c5200dc48f91112176248488286850d2606d431881b70d5e414c7968e711c32385c70e8e1b1e6a00d401c8e271c5200dc48f91112176248488286850d2606dc35781b50c621a4434590531e5a43fc88985430992144c277908b124a40847938f11077a0f3c3818f77219543fe01c80371c323874888905321223cd479690ff099e132479590a50d96403c89050ff9c32385c70e8e1b1e6a00d401c8e271c5200dc48f91112176248488286850d2606d431881b70d5e43fa738c923206240d412483d1040e238c3fe8819104616348528f2b0a861324289864b09de3b14179908b1e4e0a047388924a08f132432550b38b1a4482858c5050a0242c4894c9af0a7d39c636787ae9e23248409285910e06419432287251e2239c287fce192222387401b9053123e00e46ff82f321160a044928f5521fd441682990552202248c81890350492081c1e888e30ffa208c85290f11e5542ee49090032202248c85d81cb21b5440682990552122422c87889250da63caa888c91f006e00d401c8e1b1c3a3864888892910d2418c88091050b5a3b6a882c91f125221a485591050646248a880ce191c3600d48888e1d006e389c01c8e171e5a440489490b3123e24a44349063217a3b4c490904721563e8489186af217e446479384cf1d52193a7d0cfa120ee075486d5077923e24a443490631da642dc823909120ee42f476d8ed1099e42fc7934ed1a1d6424432781471da23aa40d98f27019e3bbc86f9088a1670c8c49150c38f622492766c58b1d9a21f48764fad9d523b2c793511d8dd2221c8215119925210448108925124e09ac19f90e4a0ef21ec7774fa1923e21a48665129923e24a443490ab220a0c8c49151059e9e24a4823909113260bd488284bb1f3e2494154828f225144167fd87030e4944a60a383e2a1a33bb477a8722a0974114825850aa223247c01b80391c3a3864796911121a221a4894910510d21a9c875847f06460c9c4c9907f215e133c8488f271dd6220c82151058646248a892c6a7099e18bc8425129923e17e42d3856f0bb540f6373903ca1a3444448f80370072387470c90d10646248a868c6a7064e264c83f90af099221a4868508191b64202827cec11d7a142a712c3f902e9444648f8869222142b61c68932a22344447138e1b1c32385c01a8039124200dc70e8f2d215a0c8c712904f03aa436a827d0eb1246264c857831d064a248448f904f0d161a4c34881b5036e05240e49127225242bc46d88df20be1c0c3925129a252164476b857f024a192c1dc84cf1e4e44948108f43124a4414499504f924643ac4c990af21223b4c85e9065209e238c326907b1dd621ec8214e259c32386c85689211c4a075486d4e25a222389c59a8e1b1c4a2b5c70c8a991c2e28ec01a8aaf1ee200e45168fa7147e3d4c7d48a6b1f4229dc53d8fb1153a2ac47968037215a43ac70e8e290646248c1938325132642bc48f90770d161a4c34881b5029244648898543099214dc32590df0cce447283bc32312462f1483b8c831f5a248486190eb12420c9c4c98325063a42bc82a91130976249486d82f503920c2485950c39246260c8614fad91c62f6c5cd8b5b164e3ee47a58a9914763d9c7af8f5d1f5a3ebc7db8aa7155e2aec7b88a6d15063ed45518ab715a22b8c7e08b091eb23d6c5998b47145a3e9c51f8f531f5229ac53f8fb3153e2acc5668ae11f7e2c1c7e48fd116622d0c5ac8b6d15922b747de8b051f8e3f3c5978b3f16ae2da45c28b4b16a62d945c08b9917563cd41938993158642bc562905521222b6c7dd8b011f8a) (ReplayFast.packedGroup 6 0x3d761c38389126546fe235891e9f7f3efc8df8ae115ae152c56c51bfa37e3d745618f611eba2b0c8df91df22fa2ad454e8fb122d63dc47d48f5322f23e9c515894714593d865578ab31ec245f28efca99014a2a6a8eec13b039a06fa880ccd92202336a8edc21f044e3c928ecc92911c618ac89651d7816a02cc79251d58d0612fc28851d386260bda7bcc4651ef147465ad860116b9473e1a48f24a39b3d1c21551cb9e5a1c1423e84509f1f24842fc8f8ea39324847f791350bfa3caa8e3c7d10fae24d28e2c87d2387216c4ed8852a2f345e451f4f5d9eba2b2a84bd0971b81470684b8dbea37f3d745664f719ee229aa8b5d16b14f546f6439885aa37717b449051b9817205148d751b782e6259c0bb51b587920edc49951b39b3621fc6ce51b19906095c64251af9e5e09cc8b351ad975e196c5d851ab99b21f0c66d51a9975e19845d851a797d61abc5f451a5977a2ebc4bd8bb0a347320c3b08c84a3431f4c49a519f85e6256417e519d878a2224491519b924a099c18382a2a2bf3fec8af8f2aa333049c49051978d3624828cac8d1119a24d28c9c26705f1464617c898705e543164918211065a43128c7c92703e20ffc1b6518d8f7e1eec49a518b8efa24928c4c301063e0bf28c3c4d520254616385845d0e45460e2d985b91e4d46060ad81591e4945fe196832f1f73135429a50e3a1c624a27b7c9210b1e408a805c92110fa402a7b4d02922253d5e17687c312493d9623f84811ec7092c4914f6d8b8617147934fb59e5a11427dbc5bf0b763c9a7a5c2c9198939067208e571e493d662c386550c913d6e16e82d912653d9e6418265190945ee8bd8f671eb63d647e08b091e963edc7da8f6d1ec63d947ab8ae715ae2ba454c8f691ede2a6c56c84ff14d13dbe5378a871ede2a6c56c851914f13dbe54a8a8115262aa455d8f6f159d3ed67da8aa31f723dac55b4fb79f723dac7db8abb15a23db45744f679ea22cca8bdcb35168d3d7e7a88b309f833f047af8f5d15a245ec7db8abc9ebf2b947ae8acb15862b8c56c896515ad3d768bd8ab9156e3da48becfb3153d45ee7d98fb515493ece7d9917b22fa3d747af91791ecd45f67b88a6ca2f745ac53e5179a2f228ec2418a3ca2f3248c8bc8a3d090228ea8bcc921147a013c51d517797ee3cf45fc5175987a3cec61f5173989645cc6258225189945ce4918707189945c668990eb1a2944ae6c8886b1b25425e49390971b7a44ac6dd5097a12e24a27d5cddd1e8a377a8b7cde51e8e379a7dbcfb515523edc8b58f6515093ed67da916f1ee23eaa8b7d16b15013926493833d1c9145b65d781a1176145ae53b84d714f145a656b8ad90abe1564795516780d2017a8b2cf371e51458e0fe821f03c945862c285f0a2bf1b4c395515d8fc61f7449a515b8cae19547fd51539e66085c8a951598ed224d28abc9230e961d54239914b1e561d9449a515583d60a6a8a5c7632295454e0f481e4a2a3216c4ee8854a29f20c4411514d9ade0e2c6b8514b8ece3caa8a4c859115e215a8a3c4f108b211428a2c785096a12b28a1c4ef09e23c9a8a0c4c90a6e3b04325513f9dd63c9a89ed00b1e4d44ee49085ef226a3a947955139924a44dc4f087aea26f1e9c49251359242408c76a85eea26724843538589204544c603e8f28a25f336466d910b0fb22492896c929117a27844624f9184f63e42895c3f5124d40fe1f18928a18b248c7ee8f29008a40d288ac92911c21ff445e50d58bb2247a865c539219641662a28f2aa22f02dc19682f6a12b04f409f8f249f5f0eac1d889329ddf04fc02f4ed18e1e1c44793507787020e0c7944ea9814e02ac792511986b20d5c7924fa18ede1de479550cb8a723ad429a50838f52249283ac3f1068a0fa2846c1911e5139c63ea87db1e55444e0b8894b02e9408e2f58920a12710548495103896a1432858c60f0c1624d2766c60d0c2624d2721c921124643e41e1909f048a048472d8e431e513fc6892858f11c63ff440c50979b7636f484b88d5124943fe1dd90fea06717cc4d685f0a2031f343e48f2aa10f0ffc14d4e1b92d20492829c667126938a6413882b1269444682790651d663ad42854e199c3238748888e29125209f41794e278976422c49250bb90021ffc7934e299c2e444470e8e292176389c81a88831c2e387471491111c4e40d448f90bb08fe1a9c82985f90b0616b42fb50539c32385c88890bb1c3a38a47139035006e247c434905300723cd47968e1b210e422c4924e1b9c3600d448f8e191c2e387479a80391c5200dc8888e27206a21a488086850d2606d43189053217611fc3538f2d1c0237fc8198f77211624948108f270b4e16242fb85cb0ad9416e7fd8724a06713bc26784ad0f1e0bca713d0bb222238a470e8e171c4e221c8194e279e5a389c85d8e17222244947fe858f11c61a9c48f8e291e6a3874700881910423e0c77f903120b61b942648f2720f63cac2b78ff0a1e309244914e27a176386470b91111c3a386c01c891f1c52400c7138923206240d4124888b1f0643c42c290c110d242da878c91f10d238748888e291c2e42ec7139031206a3e0c4918249111600d401c8e19006e414c70d891f20063cd4796904d21e23cac76690b11c36386470b80350072387479a8037222242ec71389231c5240d41248f2d123e400c829904d2062)) (q (ReplayFast.packedGroup 6 0x4b266738ce9221633346578cb8a58f35cc7d352c59a963592961cd4b1abd3dc669a8d091ee14b0666f8cf2a12f49ec6675107996a333a7e1ccb5199149c66448c9ea2e745cc639527998ba31ca8bacc5d18f145de8bb91749fab2ed45e44fd3976a2f3a7e7d159173d49de5c58b9ea4fb2e2c5d24fbb9f762dda942cb3b16a94a1e59d8b4ea5134a0c6ba92891ab94a0e8b892891ac145c68b89283250e34da8b8d1711a994a0e9418f71250a342a941d281250633d2940d27f2502338293fd27b24fe332a93dd27b24fa32da93dd1a724f632828d3cf85234e322a7c2d1731f0a31d28b9d17324ee3f3c7e98c1aa2e745cc62f5277a4ee3f5493c8be0a4ef49d493b8bcaa4eb49cc93a8bb6a4e745649398ba0a2b345649388b8ca2b33eec8ac8b789f773d447dd8b629ea33d447e18b509ea33f2c7a88b3c9e7f1f8479f91069eab1e2c2598f2f0c4a13447aa50b39cf239d48594fab8ff21222895c9050af53ece1e9803e9f7f3efc7d9516b9f7e2b1c8b5912b15bd3f2e7df8fcb1f562b22737ce6f212d4a4e7379292a51f4a3c94952bf9ada360295ecd6b1b014aee6b68d7ea57335ac6bf52b79a82356295acd411aad4ace67f8f52a563335c67652af99aa33b2956ccd719d54aae66a8ceaa55332ac66152a798fe3252952cc8119294a8e6408c96a5433ef46344f8197aa3e0294fcbd71f014a765d68bc0a5372eac5e05299975a2f0a7e0cb83172d45ee8bd8b6e9f672b1c7e54fbf9f7e3ecc5504fbf953a2ad27edcdd51fb53f266e98fda9fa337546ec4f5f9ba6376294bd29716ad45ee94b917b16b13f367e68b3ea52f4a5c7af8fd11f923efc7e08b06a52f3f345a252959f9a2d027edcdd71fb541e66e49078a12f36e484b52939b6e425a8e0cdb523814a466d991c09cdf363c737528f9b1a39ba8bccd8b22f14a366c491789f4f361c7d3528b9b0a3e9a944cd4922e34a1c6994f539a223d4a7d4cd0f1f514176686905d22e2346a82ed05d1a514a1e94292871a0e45c468b5287a0ba3492942ccf125073374940ccc724ff32cc93ecc9d24f7321c8d3cc711f0b45cc62d4fbd984a3ef27e2cc211f893f1e60e8fc6a2eb30647e751739fa645cc8ba8c171f0a30b28bad175188145ce8b98c4e9f032f9c7c04fd997ca3f627ebcbe31fad45de5ef8fd49fa749e47e9917717ba469c5f65177a2ee2fea93ccbc724ef2ecc93acb9d24e72e24938cb7522b32d7c7ddcb4d1f873d4459c4fcb95ba45aa7a8d12b1ea23f2c7e18afd15b63eea7a8cf51165544ae5628fab953a2ac27d8ca2d1f6145be5158fb09fb73f6c8b78fab1bc545be8b78dea9fb73f6c8958fab1bc144ae8b78de89cdf39bc6d1912b1b3139be7378daca2f345e46d0912b1b2d45e67378daa9f4f3e9c6cf912b1b293e9e7378da89ea73d4c8b88d1e9ea741746964fa99f5245c468e4fa9a0ba34aa7b8cf7122e234627b8d05d1a4d3ef67de8f711f0a30e27b8d17518913ef68b98c569f8b3f147de8f8518693ef68ba8c469f8b45cc62a4fc79f8e3f147c28c309f8b45d46224fc7a2e6314a7e7cfcf1f8e3e146174fc7a2ea310a7e7d17318a13e067c08fcf234e2fd27e7d17718053f667ec8fcf234e2fca7e7d17718013f5e7eb8fcf234e2fc27e7d17717fd3f567ea8fcf234e2fba7e7d17717f93f367e68fcf1f7e2c0c7e34fcd9ea22cba8b5d16b1f9a3f147de8afea2d73d445964fb19f6245ac7b88fa91ea63e9c8bc514b8696249a8abc6531246195c32c865522ae1b7c79584730e9e452c8ac4e279c4e41528a3d1831da23c9c23c9146a0571c34381902b05e53e7e7a78f9ea4df3cc408180e701a9468666c8cdb225e46828a7c6df229d458649085f922c149b6797806700bd40de4349036a4d743ac17c51639e66458a934cf2f014201fc02f51459e5e4512886c92907e24432933c92904d60fc41f352659e5a451a931cf2f0106017a777cf2f1ddd498679981e90682079292fcf3f0fa21fea828cf31020203a406a4f479e8e4142881c4f72205447688e8922a17f42fc490525da1d643d292dcf2f1ea9409e19e9026a4b3218c43988589ee708040fe82031ee6248a7c4cf89123d401e0e19006a2cf02c4797808104da05148b352578a1e26cc28a5255836a25b40dc4f45861a3d141d88426a4a71ac47a3888d0fea243a928c3e5125141b6836891ea093412449350e9900e43a2927cf37013d49362f78920a49717d4490524987ca24a2923c3dd125149161f389289e7b3cf435c52438be22482920c5f3124148fe2ef891ea47b0a6c492523b9e661b2291ccf41112548de7a188f4a46b1d2c49152339e6e13b2918c7af124948be3d58924a45b3ccc0f2522b8f5a2492914cf35093d489e79f87fa9fff3ffc49152258eaa248a911c74d124548863a78922a43f0db4493521d9e62035290dc2991249486614e8924a42f0a7c492521585462492909c2a112494846797805ea41f3cb4019520d824a2482905cf3b041948261ba8926a40f0dc4493520586de249a901c373124d480679c80fea3ff3cc42b651fd848e248a8fdc5db123d47e62ea891ea3ef177448f51f58bae247a8f9cf45121547c61278922a3df091449151ed918224a28f5c8c5125147a67a3890ea3cf22f449451e5918e24a28f1c8c31251478645f8928a2fb0f7c49451df9e5e12b27b0cf470855) (q (ReplayFast.packedGroup 6 0x45267af8fc8a72f24847b7858f272d4b3605792cd03864954490887d259a02bc0e1925512424c849ca938b11c64e6c19182f304424524434891ea687106c208939aa5a72e1c5c752cda72a02bc19182f3044608749d75395a72a0c2c492830f12461d7c9a6891ea72b4e549c5830b124a070c46588cf12464b3405792d324aa06d449085c111064d0c9d28ef71246220c87593891e8e1d747fd93d1262d3bde17983a521f6247a9ced39d10ad4e9649085830c9a3b849205343912a225c9a1885ea72b248c43d8923061e0c2c492939503864e94491938b015e4b4c92a892712423bdc471938a9def4e6c9e284110ffa42142c788190c9a1b7c9e6ceb71e554f161f983e8a7931d7c9a653a592464e2c0578e8125a64e944418921038649529d2c0af038649540da89210b82160c9208ee111c61932969c30f259a0c2c4928923271602bc96990eb05e64e949e48143028a4b2c9e293cd06162494491887b1196233c74289230fea1fbc2c3864d0cba3b847728ef7273d4f368af887b0616249446588cf061e4b3449189af0fea1fbc264864b0c8a197c49a905f0e4a4f347f353c9a74a4f22733c1d1036d4e7e91c8934a74b238c9c553d3a3064e8a9dfc80927694b4e18792cd06162494188830525a6248c9c580af277e0bcc9e988e327154f4e9e48143028a4f1496593d3124621ec0e188cb119e248c9dd92cd274a4ef426b8e851196233c49193bb273e06dc0e981c91cce4ef42678e8512464eec72993af1e5a449c7bb8209244a3bdc326857f2771399e16582d31cce24cc7a085870c9a197477b893524421f4c9e553a592424e943ad847f24414f4e8af887b0616249446588cf12464eec18792cd0992192c3228ec10cbe417c912872524be4f3449a53d19d82197c82f925f12694f3e5d7866917614f363fe881310b248e42e4891ea797146c91353c9a716051c9cd53c7a0be497a9e2c869123d4f0e66c8e7119b54f067628ebd24554efe491938b064e4efc471938aa77f4efc9e093bd099e3a149c5830b124a232c467892327761ff443d85870c9a3b747728ef7104a488437284791e4e47fc8c1891ea7834f04491887b12464f0c26492f6a787248c187939f0616249446588cf27760bbc19392cd015e192c97b8ec122823b1475e865f090648c482f86d7244a497c7c18935245a21849d78725237e483a9e0c921110611fc9c491411ff54efe0a3939aa77b192c76b8644a77722047a353b9a76a3c9a9dbc86910a94ed6367923aa5a74e2c47292d32716248c3f888e512464e8426a8ff30dd21ee2969c92526720c2c156814727364b4c0379216a767088c10e8f24a763053c0a88f24a75f050c0a28f24a75b248c91089d31fcd4eae2399220a1f721a487d53a99826438460a53a798261b5c60a53a591063a142c1864d0cba3b84772930d126a218491c535d86fe4d729d1c56f23fd4e8647284d5230e3b5c325539f820e042448f903710d24e7644c8858a737478c4f491eca733163c43e8f6f272f3a5c92053959d0239fc7fd934d123d4e4e49190eb08e63ffa9c0c65327014e2e494938b22fa0fcc493539190fa21629c7cf2b22be1b4c9c6c9ab0e514e2e0a38928a713248c875847f24414e1e32a9314a70b074c1e58f60a7073cac7f986dd0f714e0632c8934a6ff3344673537d9d4a3a64925537b80c248429bcc1d126ef041c0d953759d363a4c29b5373815e0c3c17a821b042e4602838c1cd20e1398e7318932a6e3248c7fd8f2b0dba48929b7c30b05e94db68fa8e9d23ed4dae431886712694da68c18854a6cf21f47b753659ace35ea9b1c10712414d86374887b24493d5e7ab8f28a6bf4a3c946907925223d7c86b8fc8a6bb0df4499535b8cae3caa9acc65724654d5e0e98932a6ab088c10e9180a6a70be44c482f4a6a3169c2d58f26a69f2e3c5d1534d88c64d229a5c8690e494d2643493478e4a27443935345896e477a9a1c869123d447623f911ca683195c325533f8cae1334325533d8fe2135423f8534a6771184392931b1d4626c42895339815e0c2c17c533788c61c9499acea521a94cce22b8fb4a663160c32a864ca65f3b9476c864ca1a724947fa8ff3097a434a996c4610a8a144a995c543099614ea994c929028e0fdc8be532787660e9a992c7e508ca4c8e25f868d0a194c862d6891ea63f163c26a88e90c894c4e3429312a63b100c493531b9d463a7c2875319815202b479253178c9a192c2c184c91ff54c562c3864ca62716a433f5311924a07bc16d9214a61f04340878f90a61b3fec3318ef6a61724844438f6ea613116c7da530788be495a982c92110ee17fc9265303839606fa89dd23524423bec89d53018b6a16c479352ff88ba3ed297ec34306823c9297dc0e924393bbe13f80a91ddd4be625d85430a214bde7958ffb0dbe489297ac68125e716dc33f52f18992195c977c64f1386192a976c12b02624012975c14f24dd4ba60e180af027606fa70dc9211c364002968c219015a4b428e7c347239d4b9e100922ca5cb24a420a924702ae055479252e383d648b2970c0e724394b7e492840325bb01bc91e52db8b6e21a48a852d9869e4b5e1f883e8a5ab0fcc8494eef8106019c77752d38802249a968c03b0216483a967c4fb23bd4b3618b87e712494b2e114822b1e493bde82f865d1ff53bc67788ef71031) (ReplayFast.packedGroup 6 0x4a0ea1e93a91f624e9c8b79282a56750f49594f71a75250f47b852c7a3664b1a945d1b3251545c68b793a9287a3ec49d391711ac94176a1e905ca52b45bc94a5177a74e45da7e3d3a71f8d49d68b78fb124ea2f3a7e2d3a71f894a869d392a09f9b45bc7e65297a2de4a5a93dcfb1274e45bc93d8cc89f0b45bc9d38fb11f0945ce7d8916f274e45ca7e7d16f1f623f3a939d16f1f6249ca93fcfb1274e45bc93f51a79f6245bc9d391a7193d52867d8916f24ea2f227ddd16f1f623eea7a8d16f1f623d427e5d16f1f623f2a7dfd16f1f623efa8acd16f1f6245645d24fc1a8723f0284bd16f274e3ec484b528fa3664a3a737d1b31cdd4a4e8d99292a2f346cc8bc528da3664a3295bd3a9256d4ad69d492b49f5350f47d44f53a87a34047a9549fa75234e2a4ed3a91a79526e27b84f91e4d52663f491f2a1c31b5c8708924a92f13dc27c8f76a92b03ac90e54938d065202a48c101020a3c92a47c92503e20c1c133923ca91b02ec8e7548b924a3c9ca3e86cf2105522627885bf2611521e086810f1e49521622c891ea9070c8c17954818d4216f433f53b58dca4ed2a3fd22f13a248aaa3ec7830f0a3c9aa3dc3bd01d23deaa3cc92504ce40148515477924611fc4439234a8eb2ebc0cf8bb0a8e7240c92a5471842e086c792546f924a01bc1ff921aa8db24a431588e523cd464e1859192a8d7070c92a546991c6163c3265467924a0c2c851546595b2152c56b5463953213d454d539f924a32c4885939ea8c3041c0e581baa8bf247c22c945d8d1a47d2a2dc1cd014606e2a2ccfb122de3d4481d8fbb23a22d2aa2bc46d08aa3ed2a2ac0ed2331514e8d88c7728a33164630544f96b6183448f544d991a323c8d88c5924f150ee83c929121ae50eaa25c64713961912a24cf6d10a5511e38087051e4d4da64349368a88b195ca21c4c90c91510605781c324a950fe3818858a2f708641879057a0ae0bdaa1cd16f166a50e48bd53a99a5e200c698516f95f240a457d4fb19f6211a48b753a7a74e4ea4492543d9a0a1fac681543b9bb63f6aa1ccfcd252d3c0622e91851e021c92a1bc3bb074d50d67fd8fa1206950ce057936e9c33010c70c920ea86331bc63b51238bce04dc0249122a85f041c0848854a01f13248a0864508f2403aa16c8e30ffa2322a15c6cb0db648ea9f2d3e5104150a618582fea84f081419182d4a6cf4d9c49054259e4e42ec2c69008a847247c79391830ae64db2a10ce971d4214da746ce8d1d1614d2a0fc92911ca4e6aa0ec5451d3e144aa0dc54508c24cb4a0cc9b10a1d4d062649340a82f151c2a48934a82b1db4430872aa827150c264853ea823249436b84bf2105430e4d990c2a81f248c3fe887b11c61b7c4118f09244950367a784bf2145502e7958473219544ee4918921110611fc7db913aa813150c264853aa80f3864020920ea80b0c8c49190eb1ff64e4c97b5403877a0e9a70ec7fd11c621ec2c38e1d10415006434846520aa1c94345905ea7ff133c92d53fd8d1a119482a53bb91be4eea9c4c3231246220c9c4506f90d241ba9fdc8511096479a9fcc10727ef074486d4f0d90e63c3441153f5923e119443491831db54fce0f593e8a7e3248c441847f24694fbe3928f010e454fb6232891ea7d7247c2d692dea7d307fc91651bb88e64222751cea31d3e142a844c4d52111418683089209daf3b5c8dd53e78fea3e1c3f790b124514dee03d937aa7cb3bfc40c53e3880e4f861f583e8a7bf153c2a68934a7bb08849edc323233d492e49085f90b06492a9c7cffb271d4f664719386a71b4e3439553d589aa194279ec25d1e5148e620983e8a5bf247c2fc85751f1226ac91f53cb875224ca9bbc1cb26ed3876772864ca72b070c9ca539d8bf23caa9dcc5fb24994e2e6bd8d7d2132356c6b14e538d9a48ea9cac0af272a394c9a9925512424c849c54f1b9d763acc29b538b92462484441847f1edd394e09d80af272a0bd498b80af272a4d4c491887b1ca602bc9ca82f9124e4d4c49190eb05ea4e2c78d80af27164e549a989231ca60be4193892721d60bd448f886927724ef42678143028a4b2c9ce85b923063ddc79993af1c3a4f2c49292df00de438423280c524761c9c84889630e62140c29c4f1b923e21a49dc93bb1e364e2c057939505f243ac9a98923277621a472982f5119e232c0a1814525964e7491c93470b923cf278dc92525be438423290910e4e3c6c7fd923909924f529ebcb5b026e2d729eac6670c9548e67fd905f0992197c3254f3d924643ac79e9393244a4bdc26486450c96204c32f923922ba4f4279ecffb1e7a417c2648ee90c954f2e37293be9e832ebc3328bb0a773225444b885d045208ac9d74e53a716051c471939aa73f32e48b5cccd19c53dae7fd915b208d3efe7df8f6b22d54c5e10d8217275d3cf67fd905f0a9a197c79e52cd98c231da77bcb5b0c122d72985ccd905d2336a9b0d36112454e569c580af272a4c2c77b832305e602bc96689212642088443e909d10d2247a7a3c9210b0a20847719240a59b070c92a533588c64cd49a64ef7815e053c0a88ef6a617248c057930b02764e52985c1c324aa2484990847f26154e569c580af272a4b340e18f47015e050c0a28ef69e8f4954490932106460bcc49082211e8e21f49ce4f4790d2247a77bc32327660bca9ccd3991241))))) (q (q (q (ReplayFast.packedGroup 6 0x56a62c7887d10315606ac0891eaaff161c320957e9c5b1a5c2a3853eab03360cad0907b1e5a560471691cf124d569e037816eab03360c83d8f2d0c5e18b41d0892706925602ac4ce772b11569682c94b2ab473b44a74549d88f611e48f7559b88f611e487855a19b06568405c80bb239e249aaccc30d126555fe82c853eab43360c1d095a11b060e84316862f2afe566431583a3029206d448f81c50382467486d86af2b3e273c1cd914b05e60bd48758323064a0c743f58923124e0cf4acd86e510f626eca3b8819246a24842c88483241a527473b947d277d527649283ff060e1194434850b0e463d3c87092192b165272ad0c91f20f63cb4317862d228e248c19182f2aaff3b44abf559f838602bc0da559d860e0bf2acdd0eb06465024491940f0dca21ec863940aab33360c1d080b7064e0bcaacbc9210d4e3dbaacac0af22f5564e25d85430a2556461a983552a71563e3f89088ab1b02dc9fc558b825a04d48025589a3064992ac3cbaf03362ec2ac2c9252426253c90a5583836a25740dd55819f220bcc1919147124555fe85c82f2a53324a41f99248a53b4a7494c8baf17622e9c4bd8b9a9d77143c75d850caafb070c0a381beaaf7248444390beaaf313ec27e8f76aaef03648284fc784f6520a9e8c66727a152764928f5b12660fec90c552baa5624a29f3c47327cd3ab64918e971d423a9429b874f1d5a3b427a9cf5329394ad67a992b49faf3f5c7e352b7a52e2daaa4ed49d256d3ef6a4e8d54a0bb417466f8cf89f8b3f149d38fbd18d555d67e28c66a93f3f14632505da0ba527a7d4ccfd1f5154e605c9538a343442c49293c30c0a180c8d04e4390fa0f44490519d8d26247a81ad03523394bde97b8922a13f427c72155739cfa2024917506f90fa1ff4837557192520524a5b54ed83864ebc0dc51dba3b63c948e794eca92713cca49556f838602bc0839302a7e7087413793f2aa531df4a9452dd924a0ffc96e53b58e024ed2a3dc10328f555b61a093f2a77f1c249df539386464e4a967c61f096e4b3a872c7fd1252200c8728926aad70d0410092e2a7d3087c9f454898e165222a12ce7d2849472e22e91caa9870e44a615569868e09a40f59162a5f70d5497d547fa8fe2492931c151017209fc9315567868209ec1009152aacb187c26184b1259d513ea278b5ca50b4a54942542784ce509aab1c8e123c9558643493eeaabf02dc17c555d923e1194434904caab718848f0555981760bd2aabc04b23dd555634d862b2625554e22f8f2aa7d30d4c9f4555199f63ea2aa7c47f204555360d182f4aa97200c3fe917caa930414aa3c04b241d55160e281c11265550e7bb91e6aa7b54f44945517923e21a4a8b9346aa8321a4a9fc4650e4554f63be88d32a77186ca0f552f8efa54baa9cc0bb1e4954de3fe8928a91311dca445535a7ca3caaa99c7fd10f63e629cdd39b125154c637093991e5554be7bb9528aa5b15f49d1552ba2fa4844a92523982a648e2a94c8d329ab186ca6a5527a84a3c9aa92c34d069e3c9296bd2d725b20d347924e3188a63ed2a85c0b92421509673c8e750c2e5092959d2b32569544ea89950b126552c6a588481124138be7178e3102e5548e6718e3ba93e33dc82e4e3d96b604e45ae4e399c7238f40b94e359c6a38ec0b955218a22269c289539d8bfa4e72a8ec5b70d0a547433f551f8d3a19faa8ec6290c4e3c9aa8dcee31e5554668588f2aaa17320ca858c84aa2f3b6c7fd55159d323caaa89cc8519060984a88d1a31245543e641898d1909543613082631265542e3b0826312454b069608f70a49324a48be89952491488623f9220a9bf248408394deaa13170c4008852aa0f192c4df86489f2f21ec7cb5505844a1c1c4915503923e119434991f49c6f05bc71b8174aa032e6c8d68ba31771517648f846528b953fe05c92caa11b063c84654fd84e20fdc1f454fb815e51aaa7cc9210bf2160c92054f789a618bc80954f5975e2ec48d4866b1269392649383ff03de39229e5c3ad279546965df91a517362e8a9bec72527de4df479554f384d6105483a54f18376255c0d954ef92463d8c4c190f0a9db07f413492e2a9d73c94754920ea9d311f42d584591f693d067a093cf1e55472e2d591caa9cf02c4a7150ad9ade35c48a690aca9cb0b9c81654e381024842a61c38f1e5220c4a6154e1a93a354aa6fc3c31ef553767a78170a9b725fc90b54d989763caa97dc10325f5535e2c8921ca9ab239446454d385a2260c16754d183de3ca2a67c69d0c89533641189c11039427e4918921008e0f0c8788e2b213d532e34184bf0a1946768789031233a3e0c40c54c98c42234c46454c78c56238c46454c59e6a0b9479454c39e6a3caaa60c6e7247552fe06c921ea97b21a442f4eb190d21c8a77ac6af0c993a467488ef51d6152ee49191a3191952e6185827526a552de47191e6a773248434c93b8a64f0ea49934fed9252054c7f654b58fca1fac492826705f950a613380af064650a282cc54320b152ce29c89b50a79391e0b78e4702e541ce49483f120e552c60278483124552be49383af231d52b61f99238a9573f8c9b7521b89fa16d423c92fea9532494a54921aa8df2494037946f07fe52a64c7923ca94f0fdc91e54a59e723caaa51c7e10fd224d2917d0e1288e48ea861c925218648ba9afd1b326bd) (ReplayFast.packedGroup 6 0x425a83cd68520f1435eb4290d6ad6f572465156b5acf22dfab59d67916f55ac6ae48ca6ad5f5664499831d05f95ab649186df25ee26bc7f356ab8d3a4164894d1290a755aa685d858d10315a9e49187f108f248d2b52c6e910455a8e494924512f245f2b50c2f512be0bf2b4fc32d016e0bcab4ec5851dca58c29adc65526b55a6e47495a8ad331fc49f8569781c24872b4ad1d705e5469e19390f49cc73fdc8be5207a40e398c734d21f1cd2481a7c2d6792b92518c7c292712d0e469aa1dd685252650eab49cf1117355a465dd8b8724ed5a3e3fe91c4ad1b248423f888324994cce23693329fa73f4c7eb568b8ffa4762b44c0d92be93d861988f60ad0f31b4a878c6ead0b370c4758dc4a34b2ea48d256839ff63e8449183bb0442081419191f0ab1724a448187fd23d54bb6976958b1eb55a0628889a90a2959fe0cf819b1e5159f620888eb2b5159ee0a39298ac9b2494369964cacf32dc40a48b72acef24a41f8827122f959d6057830f05e959ce494827d082a5902839c92904e241ca923cc830ede3212b20c9292c82491ab38d20912ce481ab37d08d236d59b620a9642acd7178c2f293e4acd353846b3504190d24102b33d005243159962de91c4acc749e4b30cfd522ed597e7e192c0acbb1b7c7f3565b85a6255416a54cd9df63c24a665223a99a3c24911565985160bcab2bc0d924dd595649183c3044247bab29c7eb05f95946a318ac328ca3d427e5d4631f9543de20a90f6ac9f527c63d564d924a1f9425f9136ac970fc41a2907312f24912b24c7090e163c9ab23cf4f02dd591679280830595590e1a2827d278959064cd903eac7f0a3c16a563d8b1e21f49f2563b868a4a62b1cc0db02e13f2ea328fcaac6f54e4179563589aa1ee2981c1072605560e8ce86712b0558ce2e191feac63207c4eb8820a4170c1417b531f8d4e4c7aaccc3032b31529617287d529494d0e83d9342a9a353448028f2920ee482ab16c0852c5958be7eb8bb9179958b6165898f0599588eb1191e6ac574e7c71d5629924a12fcb124fd7a52e3f5a8bbd29722ed3f6694b8fd8a53f4a5c94f4f81a52e3e027c2d2971f0945ce94b9172a34f4a5c8d3562791c656a2b12c92511a6420ab11c9cd23c95296a528f28ac4307dc916561f8ffa587643d885cac37473c1d783a6ac3323dc47e9416ac2f072c0d95615816e13d499e56138d4e163c264944aac233e0c0fe9476ac1f03b41bd560da96211dc7bd4e3385aa38cc165560b9f223c9496592e6ac13238c2c693e4ac0f21ac9f7960588ca247ab01c7e508ca1432b00c92911a61df48f655ff89e61a0c33f512b9cfa39e4490847f225557f60a68285010249b2969cbbd234a46b496955fb920609f49224ef5836e42a477a55f99ff6457c2319346abef0fcc208827d028e0fa2afac3ff02dd47de5ad861116b9546e9b6951b23ed4cf6353933cabe71a9c2c78650abe335e46a392c2ab8f35bc6b888332b8d57be6418c851ece3cf2af6d23f135647daaf5c4750bfa4932a6cd4d9124957a679d8f2aabcf063c0ba4ff582ea05c48ce8f4f0a195366a6c8ff4abcb11dcacb55e38326063449955e18212443aaefcc831f423212aeec6af0d364032aedc58d23fd57668c1891ea85b186ca1655d78502479aaead31d07e247aaae9c9210396041c80b52f9ab26269c97c55d188ca21a439655cf8da61f3c91855cd8aaa156c884529797b646745ec52b7a56e4a5cae58b52a52f4a5c5b455cb96b62d745a5896f1691572664d82811931571e6b794c31ae1390e721887b1245571627c9308ab873a8479555c18ffa55c2adfc6af0d3a436aadec4fb09fa3c9aaddc4b523bd56e6a8282f49c6b38d471c8e2f249d56de42e89c710a556d68c09525243956ce13383232b3942a685481b6ab3b0844ace55b1a75e06d2895c9211f6e408a7d2c92108fe565a981c13b260556b634e84f30a7556ae35781cb0c954bce481869d09e64bca8a5c9031eda1a74ad0c4f30cfd5606ac087092b4156be6718ce5235633147e14ea983863aa40da508f8f8e423aad0d5a12b0256bc8a595a104ce2494ac08281277d452e13f89931b060e841cd8f830dca47bc491804b239e249aad7d5a1132618ac6c183a32b5e13d448f90db0d5e273c1d0914b1242163c74b94b12b5611fc7c695a8ab5f360c1d095af1f065604372839b2b4256b41d18e590db63e941a489269f4b248c315953921b61abc48f899323de3e44066804b2afe3a5aaa9c87d273a16b42fb4e97924221f4830557f8c8655faad7d5a10502360c8a59581247656b431589cf2b5e360c19e8926ab5f56bc74b8587218e207441a88431dc63b7c7ba4e979b06452cad489212b1a052472c8e971b060e8cacf9059124e0d24a9c90db036a1abc8ce941324ae554c48f4e9784ce2492ad7c6cd04ce2492ad6c62b139e360c8a595ad2b5e3a5c9fc89212b520cf44934e979b063a5c19e89269d2f360c1d1862b029256bc0da919d0c36436c357914b2b420a04ac095ad247652c4acf891f1cee273c31683a12b52249c1a48e9708ce483c7c84e979d2e206441190c70c863c1482c853b24ae43ac84589249d2f52c46c18835108621ec86a91f51db63a5c8148fa31f4a44ac24355af9b06568472c95390692249a983d3071e5556b6ad089932b573e0ca5895811b060e841cd86e523dd)) (q (ReplayFast.packedGroup 6 0x26bc3f794132a315b8e1ca839b073a0e7ca0196e7123e531c8ce868528c2238c94496d10786248c72181bb036a5b8c357811b01763874b7a8703124e59c4a8a914f2a723e447958f33245a515ca1e56f587360e7c8c189271e6655fea8a9538a513247ca638685233a5b9c1cd839f1c8605240dd81b52b3e1abc05c80bb25f24a243c28783115622dc8c1957f2dea0eecb0596f912454a26b7387fd2512247cb7394c70d0a05241cf9583233a06d405d959f25f2394c49085ad1c862124427963d1092247cb7394c70d0a05241cf9583233a06d405d959f25f2394c49085ad07360e541ce8e43286e42cab1ed4bd12454a2648f96e7298e1a140a4839f2b0646740dd81b50176567c97c8e53124216b4357839b1c864a2448f96e7298e1a140a4839f2b0646740da80bb2b3e4be472989210b5a0e6c1ca839d1c8650dc8595289924611fcb4690610ba24e742c8885f114a249c944963cadf33cc48a356f5924258f48e4557f8786248c3169146a5134a24a8ac0d92439394e1cd8395073a0e7c72187fd28060f0c49189cf0c5a18bc76891471cee1b94729892320f61b9440c916f218e5454abf5485839a02dc0d954c7adce531c3c28281290a5bd448f85ad2df253a43819484a9d353a4a3e8f772a5a574482c92e70976119428b53899092213c471912ca5cf247c795845f29665654a8b55d19e620e6c1ca8e432ba20e6c1ce83bb25ce54e417990eb27123bec9f855d18dbe162c86088312ce15be6b7394c72dea521448f85ad1c8622c445b94bca98f531cb739485123e5bd42d6839f2df2240c42788372b3e44ec97c96eb1ff63cac36995d0a397232c9cd56f78db2394ab7cd6e7290a247cb7a85ad073e390cb7c94812b3e5bdab7cd6e7290a247cb7a85ad073e390cb7c959f0c6a472c7bb94bcadf3521448f96f50b5a5b9c72196f7a39652f4b0184b51eed47d641c870f0e223eb48fa54859c86247cb7396f50b5a248c1e1839f07360e741ca94370ffa4c1ca42507da0fa5202983c14902763d2426490b2a90b247c1cf94852b3e390cb7396f50b5a248c1e1839b073a0e54a1b87fd25f242caa59c45f0a8a495a859c8e30d4e163c9f291c8a90b5bd4b73891f1206520431a86332a37592483756f18db6394ab7ad6e712420f0c491839507360e741cf94030ffa247c72196f502925bc4a6382810f0a1e0c0a3813b2306238c896884f11ee20dca8d80af233e56fcb5f551b91c6247c97c9671229e546ca42947d216615bc414882f1e56416422f847326364f9ca5956f5adce5bd43c2891f0f06460c1ca839b124259c41e18923073a0e7ca0187fd1c864c1cb7396f50f0a247c3c1918312420f0c49187fd1c86240ca5e5307a60e0f0c49187fd1c86228ca5e56f191c65bc2a63c1492dce0e541cd814711c64e6c9fd946320524072b7ac39507362484b3883c312460e741cf94032dce1ff448f8e432dea247cb7383950ffa0e6c2db94c728c640a480e56f5adea5bdc98356f3ade63c9aa5ec70329794c1e8a796eb260d5bde47196e6adeb0e7cacf96e70786248c3fe891f276a5bd4b015307a0b24c1ab7ac4b523054bce31592f2ade73cb48a3551b9eea4db4a8d8f2b1daa2082983d59f2dc64c1aa63c903298d5bc60a4958d1206051c89656ef8c5a5bb62c491feadd7247c23288691db559c6b388926a3933e3c4908f2b08e24722b74c0b7234d568e73995a2a6f302dc9bc56e79252051c1cd9299124d5b960e481c103755b8ea7d92f8adc3416492b56df8b0a20ccb18536b8d2a1aa49b55071816e41c289dc91f0bfa117c86a507fa1d6248c4908fb708fe1a9c83f913309923b4489d4e9b9d361442b6ec32106060bdab6dc7eb05e95b66374969aab77134cadd56d7896a144ab6ac7eb05ed5b4e8bc943aa81702ec9d75461827651828a4ce6f23824522a26cc6f1246318c63b944ca3d31fcc8f45409a812502aa62ccd919b64c2ca6293c2ada312d49ff56cfa43a05ec0ba4eff9dfe45bab66ce871d0a416429f89af28115b2e5d7967f17615b263728fb6ad8f26dc29f4e3188de3db47188f26ad8b416428856c391d23e5ab60d34708c2457aacccf371e5539a673492072b320c7417b56bf8e0643ac70e88e3201e5012b5ec2671fc13b5e7708ed6ad773e4417954838502520a9e0cfe527823caab5cc61b11c64e6a7d3cf9122c5521623c94851f694a2605d80b90736582aa1ecf832d514ea68a38f332a715ab6b568f2aa7c310249f05173a2e649c29afce950a154a06414882f12695aa6b548f26a2df248c7f389af24493ec623c9308a74f18649ff4f71a582572494bd10b195d3dce7c1881f13863dca8a4d07921ae4522b3ccfe922c557c66ad8d632be14a4694890d6a8c74c7490f55c9ab92518cb3c92971ee24e9c7d8916f250233caa2cd67928c65162b42d68526bd4a0eb3c94632b924a5c94151b3ab9259e4a319297236645bc9d4943d274e3ec49448fa6a2e35724b3c9463252e45c2938d5c924e149d6a31967924e94aa6ae492a8a1e75724879527bab92518cb3c929724f545cea31967922e53f3ea3196791f9d49cea31967924e549feae4967928c64a5c93f54a1a8c659e4a504fbba8c659e47dd4f51a8c63d427dfd4631f7d40eeb3c903aa2b359e4a3191589f8359e47e05439acf250e45c18b98a12f5724b3c9463252e) (q (ReplayFast.packedGroup 6 0x1922ba5c3f32a6354948be53f992461ba49fc4f479e8e54c2865c4cb24655b1e82c96c721955d26b2494631e4d5d1e3e09230ae8b40ec93e57438422445aba0c2712b39479647b88cf23c95cfe71d973da9c2353c6b38d631af65cee6bb9739a51a4a2c8a4573592463b44b9a5737a51a4702ad4c8e90dce1ffcad4573592461ba4b4c573391d21354353858f289545ae8b58fa8ad6f323cb5b53a984fa4ea2b98d1ad17715cbe47b88650d1e526286bd0592286144a8e0ce6f251641e48e08fd121ae3f6ab96d3b32ba15cae36987590e515ca685d91c2ae4f24a4481955aae4b4bc49c38f2aa1731c0ca8290b8a6ab0c8c9aa90f4ae4726d47ac572191d6238cb8fc92904fa5902b8ecf392bdd5c6ea0b96809fab3f548bb51659ade35c48848391071e459277fc6df1dfe208a972c92904fa59cc97281571c815c6649481532c815c5e7de8d669cd30c8c1088e68a2af4e043f79156ae2b5494b3b4fd5a87a3f52b89d52522a551de37294769d373a6c28654c39066530aa5dd19d0375543eb5b950f29755c4663b96feae1f1c0ca8293db12455c3649383f906fe4812b48d6911e222ee2b85c929067e59eeb3d89289dff3c2477f5709901241ecb688f76ae0f2f447ec5705a62e415a85cd0b921e95c0e5b296b2ac8b3e44b22570187da0fa2864c3f721915bfe64696b6adfb24a4471907b22595bee943903aa7e35414ae852e78296053479255d184fa4f6aa96ccb919995b063f296c0a9d32f347eb8c60ac7b21644e4885ca16742cc6b84e53864e475c8c854e3a3ae538aac1cf4f20a95be6561946522b150f681d9276a263401489850e7a1ce495ab7ac3231f4a248aa52ccd919b64c2ca5253a9864e02dc8c8568bad1624a2a8cc5871066447ab66c4c92d99488e8e090d6acc7598c9385105882a5a12b7bc083237152963ed94a4a27b24847db913ca2f7099c17e5265991a5adc65c513399060974642544da89a5ada9c4d3972a695706b658f3b1e815a465c89690a87753846d8943aad232e6ca808ba32d2144c616a82d103f244c2a07cbcd1fad41fe0319210ad1b2abc56194651f9d50ee6b38d7b251a50eab05c1fd2459389e20383ed207d5a16a9293c4aa6b3d1ca9a5365a57253849b29684a1670e3c1c88f28a7ef02dc9fb56c19ff65b02b6ac4610e494a5e4949525253157aeaf58920ab5f32ec66695af252e338a7dad5bd1e4e11e47da4ead8ffa240c91fc5b729794c1e2b885812c6559e6b3c8f24a85b234ca164e6984fa0c3c05782feaa2f00ec90751dd8146070c8ee54bf924e0fcca5f52cf89a24b3a8fad1b118b14db61888932a9931ff448188e129915afe93c9270a8c71b3ca60553191d22484a9895a8a4170c74905555b9252234caad53f99da25a9ab25c92904e2592a726c1b31c9a06d2a63d4c712520e6cb3d8926a29f3a8428553cd9eee44b2a63d4c7072a0e6c1bb9670a98f1ff4a6384f507360e541ce839f1c864f341e18923229e05240a3813b11c644b4481885127f2436c35784ef28c60a043c196bf05e5518e3fe88e312464e6ca3190292bb64ed48a1514fa79a0f0c49187fd298e247c27784f1229e16cc8c1947d2769453e9e694c709ea13cc9bb9255038a46741cf81b303921abca359379123e1194721839507361ff41e1892311c6453c1ce94c709ea5b6c82a84bb11c60f0c49194c707820ed43fe84f507360e541ce8e4326da12ec1e18923298e13c41e083b509ea0e6c1ca839d1c8641ec8fa86e52a2e431c8b78e691e563a94983536d9c3a1c0c79595171cd240a49b695db247e20dc756925d2259453e8a79670a60f40a491f53cda98e0e741cf8e43123e1ff449085ad279a13d427984f1260e567c0d986af2daa11fc85f914328fa4ed2b6ace43123e24842d687fd12460c8cb6a90b308ca389a9e6c92109ea46744de9003036e06d435781490b1e4e5c4718f8f210a51a49f293cca7ff41ec9ff56dbadb6264cb6a54c78fca531ab71c7f109aa14eaae4d5c924fe33148d592c0a51323648f256e7828e55c2a63c91f298e1a14b73839b072a0e741cf8e4325125b8c14087850f06582c09d814502865a347ca948321b60bcc49186af21d641fca018e1d28121c0ca07560badce5b8c3c187850502247ca638685233a0e6c1ce839f1c8606ec0da86af017202ecb05828107360e7c72183c322c62484a9c8f3128fa249c23b95c0ac17248c8a38e751e62582ca9c922d1f06402ab46c39b073a390c05d95392c1648b48b18f831246402c73a9146aaf7248423f957aa017238cb5455c1aa2a164483056e3adce1ff4b7394c725125b8cae0900b1246247c0a18145028e24842d689a70736390c98386a72da211fcb46960b271244cc93285d101763c9c810917b25f25bdc9ce500b923e24842d6839b072a0e741cf8e43286e4c1aae0c91f2dc624842d69289298e1a1434889a7233a5b9c1cd839f1c8606ec0da959f0d5e02e405d92f92b8211fcb46930520c24e742c889272a2a582ca9c8f911e66458c80586df228e12d48a29521220a439c91155c1923e24842d6839b072a0e741cf8e43124650dc85956e3a512247ca6386850d224674b73839b072a0e741cf8e4328060f0cac6946112465b4447196e3028e050cae0939b27f623f441b88cb28c659c4814914f1eea576ca8c80bb27515466adf8e1d2812) (ReplayFast.packedGroup 6 0x5a42c07d18310bd60360a2946ab0170524a354fd385a243ac91a5693826e435293ad5392762585ab48c9230dd21fc491a55d784e2575a91bd195246d516e0e1813b28b540ee7e5929516a65c0c943903b2d222e1c93992752d263f4a995d0eb065a4caac03c221300d47669c0876d1efd50863f284650a1548fe7bb923eb00f601ca1091d8a3f71dcc8fd578daf9a38d2989c6a126255f8e23290d4b00f57443429807124e0d141e185b7020e0e9c43583af08ca1f94b75902522063b2cbf196490d9e1b4c99b949b2f193cf61328f3cb013036479257499fd65d22889cffd2bb539ae1b28e6b2225601ea1085b70d3a56828e6c32b081e4732c02d0f11cb647ba88dc70322355f7e35797dead2b3fdcb4a57558d3a5d527a2c3fd1e89600e34e862b2b415eae13d97aaaff3094cbfc5801a1e64aaabffc0e31e515ff6846825f2bc547ce34391f2a6af07249ab57fba7021932bfcc1f923e13d9e22e9346af0f5bfcbc391331ece5b2cb305421a842240c49457f78f2e1e649c650d391a6434abfacf832ca95086481827d2842249ab70c4f30d0a3b6cb704e4f81d251ec727920cadc31a14b7057f3a11a05c27b0c4171ec15fc6494862111a6478a71ad08d1c6a3ca2bf7c4192fdd5e2676d9788acaf04f4b2b57ef840a583a84acf25212a595a8ecc9290ffa4762bf6c7e508ca4242ad0c6852b415fae88981711e9e580abf4c107074d5f9e0978f28afcb515c79551f38fc623e446791f2afc71f94be7567f9e6a59faadac0d701be56d2bf0d0991aed48de91b8934afbf16442f48f7aafbb06740cc8f28a3f71ddc49a526d829a49b2a10c3f3068a051c8be5375a6ea50848fd4e3580d638d2bedced91dca191abecc40d12655f5e15d82b723dd5f562068f609f731a747dc57d39ffa5302bb4c0a32ed15f360c797ccafa316049d15757aeae35bab4ac32d2d295f3e23288692c921c8abe6c0db22254b4602592d0aed3041c0e8957ca163183c8588ea11d4a4634bb451e185024f6a9c9c75f27254ed640293b4a3c7478c4f391e0af972ee47ec57298e163db4b9457c99046270c40f54cf91d2533abe3c22f047a0bd2bbcd49f2ef15f16a9c9190af8711842a2850eaf0313e4bc04e8d8d3a3a32be0c4d50c955efe34e9408af7b467428757bb88c2143aac5c9290c56238cac557b999225ac2bdbcaaf15865a34a328f71acc246b4a50527ba4f63dc27e7d4a11f9e46b4b3057b5899248caaf2d5e512415ece0d89354af631ff4bd357afacf6249abd6c9210b1e4e5c997c645265e1932bd5c21d2c155ea64918c6d23465afabd3c8e31242163c8429469272e4cbe75b932eadd34b2cb7457a5abde3cdcaef579580ce5e52bd1c3f3028e45f2b60c7032d815e76bce94d8af43248c63791b12e215e7e1939192af3b1b4c861573ba9c2353c6b38d6327165cea997c82127ca4cbc7954ea79d4e573abcdd3af1d513f6e7a08f352d953f467e88fdaad474c7446996a2a6631a6c30a9330af3313d48ce9680a23b248c3f8911caf2f46b47e94ed79dae1932bcac22929c64b2a97bc9231ff64bdc2398ffe9f53338c7d45793aa72443abc8d5af1f515e3eaba8c7aae3b5c74aef53318b0619549985679a23259e2ba3c4bb2e8d5e3675d8f2aaf170fdc1359092af133e84390578798de248c631976718ee31648d896feaf0b051c85357838b1e4f92b52c8e12d493d7e7af8fc8a14f09ac85353318c9e26e49985501aa02503a7dacc592d7d3a3626a87f11d1a3ed2bc0c7e508b6532abbfd4711fad5df64ce917caef73efc943577998f65dde64896b4aeeb1854aff577388fe1a9cac757719aa2358c6be928d1cde3f447ed9223251635dc6bc90991a8a4b0abb7cc592ecd5a465c38b8f24fa5a42bb6c6e3277d5dae6698ce6aed345749135767a2ea5bfcb5b91a318de49e28e0cd77238152865c392732cc25a4ca5057659d0a39fca6c50f5864643d2926c471249938c627c8e731c6156d67048e052b694ffe73d8e7327fd4bce34292f2a60f200430e93069f631c142788fb09f8b051cacf55cf924a1f74ae755778686050cabb529fa53e3f127c0cf811f894a8694f92a0a5533e049504fd1a0f23f427afd0791ebd5ac6b5892a8aec75ac465f56b5ad6232f295bd2b72d693f665e98fd8ad672d9cb5951058282441283ec90320f94b969728928ae2b5c544944eff9dfe248a7b9c2011ee547968f289289c4f389c49450c9a19224a2addc77f2b753ab643d8eacad735ae449455a39cea568ab4cd699124543de87b8928acdb0504b3655f7867e57dab03c3af2c0d56267399588aec30b7c20c8267064601f410282d6aae739ecab94e499c26383c724522f9cf639f4917556f827655ba9d3c4b3274d57f605095fca7e70d049f9521b8e0a486aa3dd47b12414efe3c193beaad709a4ab54fa3a9623e8aad7d5af273d4b9613e93db04464b92ba4d0bb2e91533e2c694cea4d3019c9344f4791d23d1a972c21d25c95d7e138830b26a5530ea619630a5034a046b854cf89aa533abaec8e90b1a4f52badc3f322f95d660fa922c9ca709f472951778b1a5b0a9a2c4d3268941fe03b907ea94352848bb50b3a16635bababc8291ae15d5630a867eaea72ee47e954e998ee2eeca745751a05205ba7ebc2711f2549d693a8fd6ae9f1ca44ed8720ae9b23a42c396311dca)))) (q (q (ReplayFast.packedGroup 6 0xa043c490ef016e3f84a198d8305021df449290ef1e5a3b7c1108229074a0e5c1d0892308b641fca58847d1d1e24840e8947b23ae4b2aa19d4332d425a7c84587eb21d65a9c49081d1020e38c486d56a7ad4e248a718c45b12461c2c73a8e3109f25714491891f0d0a21a475d93f521be4dc28ebc1d1016e360cac693af23ae06fc8ce891f204a21a481490d52092448c83b8926a0ff360c877907f12420e943c4878b27ee57163858f6d2b8941fe6c1822112461c2c44187f124695a9e23e8883208543be6c190ef2a0a088449196a710863ec2877cd831dbe1df449282810f1243bc6c1907f10860c8c78950ef85fa43bc3f583070e16560438589251b0650cc22d9591291224841de97e910d61c8c87081071cea450c26a93e92a7203a499994891b06116c38590af2b12247a999d33329623a3cb068e4f241a074c0d492fb20523dd4a2f891f0c123992999c70b2b12247aac0c9232d4e210c7d8501992461fc435781cb22824ef480c50af8d3a248408394b10d5e147ca3d9539036e42bcbde4f139f62248a83fc32312461c44b5353f9924621ec9fc4edf9dbe1e243c5907f0ffa5a6c490877d13c60a046c181071e260524ac088b10c56186c44f84f12666460c48f5333a6663ec4984892304420f0c1d3886b10be21cc43c94df0b0e610440e54df92420f0c11094b1020e567c22d937909e2135449294df0d5e07240e981cb29320884406985120ca3bec82c9607124d3bee29d851321d63af4ace8efb1e55526640e8591241a39941919652a9bf088449081070376537c8ce859129322074c288ebb0a1e427c7954f138f121e2c7899183123d3c4e6c18edf1cea1e243c5907f0ffa5a6c490877d124a278c1408f132d86161cc2c81d1035a3a347f0892330aa615cbef5859ad86164478987fd2d363b7c3c4878b20fe61646c14e659cca2494110918908b6396c82c95b327dd396e29d85130a1e43ac7a7919d05fa5274acd83091cb638ac49997dd07f605ca84fc82b282d6166ae28fb12962537c49156c39e26360c76f87890f1641fc3fe969b12421df449289e305025b0c40c881d124620d4439887904425a7c26a914b0d3a571499586890ca252c478b98592b5a43acace4f139b061ff4b4d89211dbe39d43c4878b20fe1df449289e305023c4cc2a909f0f120a044f1877d124a1e2c83f8edf1e26615473a880d1dca0c2c057935327f13b963c4828113c61df4492878b20fe3b7c7899855101a161c6c187fd2d36248473a97df27f1427eb618819124620d4110943309aa450c22d930929624cacc2c851f0646248c1108921020e594c77d850f213e467477281bb02761922c2cc9230442248408386511dca0c8cc289858a6571abc0e59012afbf116c2c881071cea08841e1914326664c24a58960d2fbe4cac7828f090e520c8cb29532ba0b23cac99597e72ca6144ac2acd830ffa5a6c49081071cea207441185910b0e390c41a887b12460884a19914308b64c24b0683232ca6566c9f790d72fce5b52789cd83060e086417e8fb10646248a76fc7fd0efa24941408d8320d245dc49182211dbe0c1c19182fc9dbf1ff4834917712460c8c4f187fd0f121e2c83f90690b1a360c8058835103a0a048bb89230442210c83d91ff2d3e1df4492943330a23bec814883f1e6243bcc1495391dbe3c4c41791eb124e0fc41a298549dbf402c43988790ffa45dc491858d103a360c110884320f647fc76f84d530a25a6c4908107106a20fc721907f20b2614c3f68e2d09aa248483d85332026600c48f4e2dad8e38b435789352ffe247ac2ccefb213d615e05794b8b0ab07ac9024efb9df63c14395509f924243e484f8f372dab3cac7d096d4b0a7248c29e81fd296247bac28c3232ca5600e0e58d83020e41ec3fe980308ca5ffc391941721c2518486d9847233a02f4c2257ffb00611949f7905921b602f423286910a1d41fe6c1870b1082402a8ebd1d720fd386e70d9199008e5ffa7bdd1991c423dea7bfcf7f10ad613e401834510f650fac26c06d05be485ac25cf830e8247ba930c1ff24c15c66494827d2e313e3649183231f1961269c0861525dd4ede2db93b6b08f4c741fb91eab08b495c28a850f1e9e1fac91e58438276040406c92e0adf72d24490891f166a4744b7d55a783860fdc0a395a6b0833b8c76f8f74b07f02bcbaf583d9f061ba416752c7a5864b1ac1dd159281d5f869119737258a5f84945583999ca38eac1bcebb273960d60f5921eb0670964af15237a70248dab9bcd5b1aa2358caf88d7d2e6d3dfe4f288549df73bec784881ca3b347643b58f7ea2c70d5c8b1524f9e4a406c9275831900621f4adb524fa922551a730d2171cc2493aa6dc92529b64862969cb8f17524b4ab1fc28d2c7d60be300812f124160b6a82908ab05752c423f8f8cb05313d417958278ede1c82b98c41905ad45667e5929516a65c0c5c891592e6240eac12c92907e60cfc8be55ada82e56b2c11c3271f22467abcbd2732f2d4a069408d6eb0431fc426587b8b03f1f948815095a39e4252c0ec65f26195ea662c97a8b03712eca105819913222544115817898e477ac0ac92323fa262c81857e79d7a3accad5521180d248429ebcb5b16ba247c8e8892127ae5f9aa5bc9290c5652dac09c62b23cd60467808f2aa6334c64185826705e95a46491870310f6) (ReplayFast.packedGroup 6 0x2f49924efba75e567ac28d3250d1a12fc4dd94209fdf248423885fd1fdd47360e783bf239952663be94b91249518e3ff9462a9bf1abc0e893989ccb13343e087b8a0cf248c97893871ed65ab28ccc9212332252483355999dee56649eb5441828e5102a8fc62b2a3d517e2db85ad1e9a585c49052fb8b5a1ff443e885a9c9f16b47a685b71242072c0de55eb9242220caf54f57a2023cd47ab560d924a0c2ca3c50af91d6163ca25533fa67e3fea999cf7712514fa610c97e8aceb0864b3a5591876a0f0449955818ebe3ffa789c22121e94eae491875f2755448e490887d1f1d4126a48910e9c6321ec4294fab9f5606ca7aec92504ce6132a24ce771ce61ff443d94489f571abcac757cd82765f32bbec9292efa40fa9bac87b12453ba649483452cf5475eae69280ad4f1b4c3964e49a4ae3aecae14f7592063ddc9db564588325912906d807123d515649083bd28a93e8e7d1872aafb3101cbec4eb9a80e3c92aadc92928fa556a7c6c92920d24452895d12b1f195bee7e596faa8f70ffca3d5459a8b2247abadd75b12513b167628eb90c8d44de89b87e705f940663829308a71b11943428516a9474f74491523fa33a1a0c0da5737a56e2cd47e65159924a1f9c18c4f9b88d23e6a858c60b21615b3e4bb96ce9c37386c4905797af2e40eab70d6e1123d5e7649287e52f39452e315914aa95b0504a5653d39cf24f4a7ddcfbb22b1444e73a9112b0773eecc1d5337a66e247abc3d78712455d2eba58928afa739ecbe951af827e46baa49c62129255c36342970ca1df39f487753f99ce64fe2ae2ce732b8960761a2880310fa4102c26d84d12493c86790981c9cd70d8473557ef879a5fbabfcd7f912454c4e2799312ab6b3804ada53458efe4d12bc2d7851251429e8538928ae8f5d1c4925771aee25cdabbac69d2ee95d967439764a8c71deca3154c98efa5322c25d505309549861079260a2c70a0c8b151f390de47cab2bc3492cad4ed63c193b4a4d304fc934572f91a25cba967c77f259d49ae3f5926a9eaf3d5c66c5221a442248ac23c06d29b5558eab189289c1f383c70593d69dcf385470893d69dbb24940f682db2b09596e802965aa35f020c8d74e3f90d216b484e4e1f9cae387c71f4e23a3e2388c8f75817895e605a995c149263a22848be4f45838a3d12affd5450375604ec098928ad9f068c0d596ce9fbb3f74764c923206225248f851e3a3c624a2b19c92503e2421aaecd19d0d0a06e28a4d17923664522a19c88329793cfe3e287ed1e7d48a67be9228a927240ca4956d39aee36bcb69556da0b26112866c91f10d2119486656159eda3c9cb2495bd25fd5c368ce9460a1df247c8c1886921dd55363af9228b06b1c7c7fd871b1d753d5e66d930b1ead402649281f125b944ae1108922ad333c9cb24914308b64fbc82c850ea003011c8004edf8f663b7ab76c9210b125bb42e59240a9ff53fc05c80bb2a72473c9714fe1923e43be2b9945c9dbf3b7c87790691fc25a6489586af124241a43c58f770f1241ec7db96ed205216246c1877d124a0a048c38977038e06240c081cf201246e4c1a89270442462419e83ff286e05c40ba93cb2a9a0a54b86512b8d5e24842c48923110644aa804d069124216243c58f770f1241ec804891ea0270884b4f56999fc2248487790691e623b7c3be892505025a6480995392c2a248cab68926a0271df449296991fc2248487790690f163ddc3c4907b211613547db96ed2052162480982c52371404ec1a90db0d36404c09d81bf233a452ac1acd830732521c1d1892707fe60d2b4ccfe11242360ca8282212d313f8687790691e621e2c7bb878920f6360c76f877d124a278c0838fe12a0a0884114822b072e0e8410c92cb29fe248ca1995d921de41a42c69632abb34ebc8dc80692bb2135c76495ff0b2203b48ff932b2026192481490db1dba3b9c481869f308e247c0b8923f0cd619a490f887529464e32affc9252372135c6c195d9020e0ef483d95ff1e6a3dec0e8932b20323b1ca58920d026e247c4348f74abff24948dc84d71b064ebcaec8107077a41ecaff8d831c922492affcf29123e21a423295ff26563b1c9799503036957fe8cc90db305e1a1486a538d9ff643849c64ec980f646e2b19cd831fc2088487790691e6253fc965822b045254143c58f770f1241ec4f187b51b06041c798932b2c663b24aff8d83020e3cc4b53883f0d3a06cc93a815b23ae1922b53c69d2d4d57fe8099275120657fab19cd83020e3cc4b1991ff10865a9e49192750c92456c8b754339b063f8411095052d31475e31b91ea9fc31e2c87790690f123b7c3be892505023f8448f907b0b12360c0838f31124e475c6c19773110650ccac651d7924655b4a9c84d525e6475a7f0c77d124a43bc8348f311dbe3f84a9c956b124d3f863be89250502360c0838edf077a43bc834878920f6278c7f0908b05ea43ac18487eb06025a9c35781d303a207240e59089230e4e84a5884d50b223b3c76395ab241a247c80e886908ca3ba434693751eea04e409b812f12663d0c1fd81a11f563cdc7ae8f289f573cac33693ef0cde1c0c7d556a79b06041c86d92f3123d475e99590daa7a715fc9e9547b80da05c27d1c9a90e4d3eae7d58fa29ebb3d7417582c3205941fea589088a867240c91f891ea1df360c3be89250f16)) (q (ReplayFast.packedGroup 6 0x247c45688b9117622cc14091512b22056c192831d0b1a47fc4939029068a57dc1f993e3223e487c72681b5279655141c59202ab230a0445988b9123e614c49193f1208e4544192831d1e624b2c17a8927028e0d149f1921f10f639340da96f5279639b4ac897e8a2a321a48a85047b0a6248c756891ea7a34f4482353f1b0a6248c3c28ed10f06247c45c88b3301d5c062039700b1d349cc7b85853923e22e445987850f06614c3f2846531d24fc405d9147017602e479889272a725494bd590e110d24242c29c211123e22e445987850f0663a405c80bb124e3fa479891472306614c4348f312c922152c29c8b30f0a248c1918281123e4fc4108878305fa22e4c7480bb0172614c491810d290e59e40fe8231073e47c2c29c2810f061e1445988b9123e248cc74832327e2084445d80b90176446417e98530472248c48f93f10f061e1445988b931d2084405c80bb22325f9c4935853a86e0e9c8c18e4307862484493966d0d4e5e9a9f8c2810f061e1445988b9124663a419188ad11764fc411098e130520bf4c2887eb08ca614c0a380b9017663ac4938785017602e497c89231ff24384b3c8f312c913fe61f982810f0a1e0c45d81471ff2119445c97cf124608841918f310b1a54e40fe918310825d3c9e996091f423b24b6158eb924e0fccb3688690e464fbc87087952cf2580ca90810d01b2467482c81bb31d605d29f8c92331d20c8c9b4918310d254149f89649238660a417e8f31124e390c3f584652a7207f41a691f12f565f4497c930cb1d71abc98a530d9f424c32c74cf1321ea54149b455c3923e635c86695611e5539263f28e48abdb57b448f504fa842413cae158e7867a409c76c96a4a6bf3a4c9af58e5869e52fac71c87923b1638613e93dcb1bf149c97b57e1924e351c6a7938b251a39bcbf08fd09d7b1fac17c4eb39d663af4325560590d658148485171a2e24a0e9418d78b1bb0c9c8c958db924a41d449352c7a58e488a76ec92504ce3b72a85c06500f209cc0a8950aa43f041c0888fa59f4a248280ac1072b3d5f4e73e90692fa54b7e48f939d0b521a0496f8f2b08c6405486a902910d6487a9cfccc5273d636613e8ff8a1fb1f9487e926a9d333a6491a58d788ca3aeaa87c6150d3a4bc2bd0d7a12a1e5bfa9a5d649269563560a4941eabeb01bcafa58d39246096c8f858d1925209f481f4f939c0a37fc7f18f92b19f0d441f456b7adfe5adcb439278a013249418a9008af6321f4bd858cd879a3e2ac65c6a70b12461ab68c62f2da158d64749634a10f24940349086b193485c90c87eb21c21ca2c2dc213020e616aa71ce071c0a538ac63cffd125155ae114956aab4318cc35095a0b01f21a443d980eb18b239483d91e6a833506428958c39c8652c43a48f8ab18321cc430885eb0a7601cc2950118b12404288bc221222d62fe3f29560a3eb31bc49192a3254e47d4a4f4f8b92460c8c7c54eb183fa0b4aa37d00928de438475857c191ca5f02c5ec32704f60bcac5dd35d2ce1472e46d91cab1731ff4b7358b7924607f410f91eeb14b24845a491d1314962d69699706b06f60dc86a58b3a922585ac58c7c1304162be3f59352b15b3cc4b2452a5afba249ac23d005308e3ca2b7dd6fb24ed38c6494917d10060d1471852a3a5464a94b438c7aa61b43843904fa5910e3e92943cfcb250d414e26a87f10a813c863ae875b1e42414c98658ab92461c0c9b858a989664152c53d2cb233d51dea3b8922b14b2d4cb8158a39ade0d7449358a1925209c481f57af90061ff4bd75695a0260a1cb4a588f9246384c70a988ea4730cfc91c589f920659963fe9664b13b071c0e78932b13704ec0e181b8b02724a44819812b13320744f2881aaac31194ab052679252104419f9266b0bf084cc2f5897974e2ef2bf1c8692fc55c464918c6d23465c42c4ac8832a9d624e36f97beab3347dcacc5891a2325e2ab2dc2672cb55fe619197f8b11f0c8c7ee588d897e145ac45d10b124962261109802a3d718ac8f5588792461c0c97b558188e65602c42d1d1123d620ebee8926b103211c4259774b0ff5d9c65c587d920624a274cce99244961ee34e84d5277961e648f846523f14f5634e93d4b0ef12ccb2458758c12247a865c4bb219561ceb248854b0e3390ca4e586f8b224662c36c92318de57bc95351e991ce1a8c43c91e8abcf036caf3586b8a8a1184c2257dd923e02ecbee80b92a4a4bcc49450e788ca1a148f990e69fbb248c1088fdcb0d316dcad0501f8fca407aaa7d54f124148be40286e5245d619e98e83f323c5619625c9680b0c74cdc795586187e23fe2c2fc3af286d500e1d79402b0bb4bb470d4e4587e209ac722585b875e0f0c1d34e45882a0fa2725ce4b1c8a46628cdc1f123355ffe0f597aab0070c8ca5a4e2d924a099c9885853a62624827f0c91f0b623f82bf3c3af298e0e9abacc1e72eb1432e2a187c12195452e341890322961e0ca164f098efa1e04bad53158cca4c52beec91f25e65f72772c27d22095f760d892989c570c8c17e4e5b83ce5882ab1c9290ffa558ab4bc0d72d2d5f7e06c9494b0af3e0c1029626b0ab43ac17c4e8d81b2382497383f31c6d3fa6a928f251fd261660f4960a9ff310447fc518b8c9a3adc32254d99d0e39fc742931d07e60ffca6c918b12515b0e4908f2b273a3a64921509f815e) (q (ReplayFast.packedGroup 6 0x884c4e9569212a5bdca4383ff027650a4133832323c650dc490887d21165f74a9c951501b25b3c2c882fd2b3a1fac4348e5ca12b55a41918221212a0d24a9c908aa12b21a4ad99719313a478c49090e928521a34110980308ca425405e94190a1a12cc2d6964927de3e0482c50958646088484551e384420f0cbf4589dae3208841d7899910d60eb448f989d017602f405780b93006478cab4826723b6521c9d89095213e4ff4a0d8f4f09724bac48f868d08ca21f4aae90290aea4874a4a8f2b0b22429486790c0a5d724841e181cb25d63d84c2e836906d6486284ad89d0176478cab493b10172521c8ed891f075e02bc11098032fba21ac4cc971907fe4254bef951501b25b3c490859110fa39728f1c3af313a5f74057891f0442600c05c80bb075a0ea443589992e3204ec8f1962530660694c7582213006266419181fd2f5609ec72d90e1211a58141ca8e22b1d754e484a97df2a2a24842c8887d1cb960ce09d8221313a600c05c97dd075a0ea44cc832303760e4ca438f6103fa5eacc1990e12c0a47c2b12c91f313a249484f813b017a2664b1297ab06d60d9cc75920cac4b08841d7899910d60ea41d6891f313a478cbee80af0276600c05c80bb2e3254e4a4390952fbe5454490859110fa397609d81bb233a11943fe85ad21da436c05e9836a3c7249484f80af0276600c05e92f92e321abc0e581ab0346248443e91e30356073c09d80bb064605ec0be817f2bc654547c8953903fa0b5c72e82fca3c746dc7a7920d2f5654e4798951501b25b3c2c8931d20c211dca3e8fe50b5a4722906c36b06ce05d2c4ec32304420bcc845930f124a62740e5920d21b5627609d832304420bcc987892110fa422c492828105ee1fac87a9719313a12d425d91e306460884179930f2e320ebc435908b05ee1fac140892110fa589448f9003313a249425f91f321aa06cc7a78465209a40a498e818102e1478e48f892110d6400c232904d2c4a478ca2f884f2c0e47228f1c92123c63b2ca8d504592421a842d491c8a1ab249425d891f08ca248427985a92f863e3cb7090d5208a1b4c86790a50bfe430c39090e72d065334c0c889d26256276191822105e64c3c48f900308ca0bdc3f5905523e70884905832305e64c3c13f8fc7123e0eb41d4959f25d247cc0e381cf313a1a04be656258d5e1a840d951f38442482c19182f3261e248443e908b124a09fc14082f70fd63f1c87a891f075a0ea443589992e32567c97481c30d4216a40e381cf313a578c20583f923e61174be688d32c4a3d3c25e817923920d9436994e5218558963f58925123e234cb1296c31fca4384ab292dea3e7249448f91f30b52413486a8f690bf617fc46997f10c7e420c7f2947f11fe43848e392deaf9b0fe420583a9075a578c0e197cd1c4a39ac06c902d1e4a0b8c70c8e34b1db1abc8e4530d882a09f4168571992521054b8c56c38fd647fc874892511a6522a70cc10f1c313fe60a994f2b1d74674bf5540b8376502c86d51479da256da901d505276d572e481968aae0709fc13d949104fa24a4133892527ee240cb454fcb9f965c0cb5995cb250d480605b81d1036560bec1780e124016176c2e8920ae8b5d14b17940f2f1b3c44bc652dd86164b729e5cb351f7d447ea8282fcb0bb0b7c16d985ca3ff0c2c3f593fcaf2f2cd493b58d3924607e4c6957fd80c6498abfcc92304225fe2783ce430786216a811c04d20453c0e7818f070e4d43264948411219160cec1997fca09f0a1ca439070af1b2e6ca1e4e259266578c7125867838604ec340867130ce5e327dfcfbf2e065accae5977ab16b2cd49424fc19f8262d2770cee1209d5ad664996b4aec7324cbb156b199265ac2951cc912ec555d6aba92a2b19355d463e549fa93e4a8a7eccbbb1fb1503e5dd940eae6f5cdc5c95439ae6e50e295bd2b7172544f695b8b94a4fb4adca1c5459a8b249f293bd45924ed4a16a2c8b909f973f2c94252959f964a527dfcfbf250939d64908e751cfa39e443e913c9f033a147c054dba9b66322c23d84712493fa68db8926a2975b448a55137a26e2492c73c80331cd56862d895a0b18b631449457b1af622482a01c33d2805406e80d8fe89f773eecbcb5605875e5812808c5a7202150a61109428b1ab051cc6a51cba39624a2befc13d2fbd61661079858b0c309acc30563bac7624a2857c415215d4f4e73e93d2a95b0cfca5651138c5a444aa5bd4b712515f4e73b97d2ac47588c49454e384fe538ab68c7852da147a648091e89d1b380474654638e12518a9fcce7527f1571673b95c4a1df39e487755b5820256d29a2c619268952ee79790ba9f034e742ba85e0aa3f240cabc951eb16b4a74c5a8f80ab231c44ac85895b12a248290fcfbf2529564623c9588b01f2e6c8d69896abe7135447495f2a20b185473c85b10ae6444a8a8c6572195411e834946ca96f240c3fe94b6a7e311c4aa95279ae46419a938d2711f9e49e2c29d8531246247c45688b9117622cc3c2828127e2411c8a89105124d4546140915105e61e0ca828785123e22e44599853301e248a882c0af028e02dc05d8f312a7202e405e834d2bee44142c6887b0b661194b0497d12226564482c86af2386487ca5d9256ab23582440c932f28123e0c22f94b30e7a1cbc8a985d3268d45469f8891f0b66411c9f898531246) (ReplayFast.packedGroup 6 0x1ba443d88231db23e5a801c5c31f19448687081f11f4544463f0875b0e4942563f5830b2129434e492877d21a556962db88691206215ab55d5ef2dfd4dd610c9374a08f3ddc82358ddaf1e514a835d59931d141f6630907ca28f21ec8a358dba8ca4a128a4d2cf2e915a2ea16968aa1bf3d3c93150fd8442480aa5fd7dd05e54afe1a697feb11b4ecc9ed4e93ab9624a2a16c90330a650b283ed8c920f93b6e76d9094aa1321eca844e959d2a3a4cc4657bb9d2a5eea9cfc92503e20fc491e5375aa0a08449ba8852ad6b44b4c2988c8ab9b5734884855d2501514ebbb94532d695d4e5c39744a53f5e84bb752b198c631bca268c7719725d8c66992b1256a339c67491ab198a3332a53c06f294d434e8698924a02b603c5c392d29cf7247cc5f9862abf7240c49484112bf544ee48f886922756236341988ca04752c4811557f84d641d2a9fc50b1d6a541a851d0a30fd654fa96ed2dd124939f63f582f6a153248c3728701215221ec8b750a99246249c8548e7d276a24940838ff90eb21d7c1a28f3311c6186c8ad97250d5e1a744da86490b22051cabf90da9cfb247c4918ead12464ed449290a9124e247c0a38e7d1cee39ec83498611ab6442c6778cc511763bb43af87592cda3d0459a8fcd170e4adc5cd989704e20d141f883e911d6041c93e929d19621c048d18d47100a1b946368f33178a4de480a970715862abc94f8fbf28ca4a9c5c7927728b243ccba9966125565e3c63192b32eee31dc66896ff19ce4e7caa88e3b29c2353c6b3938b257e52fc23281470e6a206486c85911ff65454a9c925d20c643f486f54bfa8ee2d2ca5f81f103de3164acc9171229152fe4928923028e249cc308271068a0fc41f488eb297e1fac84398db05fa4b2c1cb98e4a97f11940a38927068a581443d94bf21b254e47fd925d20c6437e75990549cf7249cb368147020e4ed44928701100a1b9491d922f1cf61c04372880524761c5c38981470eb21d7c9da89251cee5f74315869d21be1a743158271068a0fc41f488eb1d6641acc6e96aaa1bf3cacc3091269cf74de480a87170e2a1c4c38c8271124e0d141f8814707d223ac3ac8f3330c239eca9c80bd2a2a03642c892051032546486f87352b4939ee0a398610e2e1c54389871904e20d141f883e90e0249748318e7b20aa3fec84a8f9f22220aa41578591305246e4a8a92ca9cf739dc73d90b71da6448284ad8d720b55aae2648e871d0a13ccb55525d8d5e1a740d958db924a09c4a7e82a92b0950262c39408a097467482550a992423ccc85498db02b2056ca9c92cb24ba4252c6dc92304fa4ed4c6d50a9882242a284ac9230e1e51da7cec8e31f3942a649090a912461b944438e771fe24ed4bc58924a1530d144934e678146399ab07c3bd2c1d544666295aeabdf57bca88546d92521e24a3656b1af725a1cb5858a59f96629459b562d840a1064199962cac73063cb1c507daeee5ad4b43d68718ed47f67b1898923f93dd6b248f74a423020c1369210b13b247cc4e907d2152425449285430fca606c97c80bd20056276854989d30ce41f484a892504420e9ca6390e123c624842d6943710fa5c643fe8e1906465b6c84a89250fca6274c3391e32152248470c907d212a249411083a7298e50dc43e97190ffa0c8c9d8989d30ce41f484a892504420e9ca6390e123c62484b8c87fd1e6607f413d915308ca21a4a4487232cda213cb7e53b1817202ec7928f31276202f487089210b5a249423288692a2a164472e8233312a1abc4d6940b248646742ff939d2cd6580c92b88d9096a5864a8d5895924a2484a44947d0b5a47248309895296260547c193bf103e3c9c78584b52461397649085ad1cba43b4c7656dbadb6400c86d86af239262dc232886920aa43b425a858d2f9d62de11d82f6a0fb42a4c4e986723c6248484a8925064608842e0810d261e41f405e953903fa5eac8a990e10fca119497c839f10d221f4ba7909123e262dc7d094b122c141f6987832304420bca854ce19044202bc19182f3261e070c8544e19ae3242544928221254a240c87a968ab0cf0d1c1a495390442619c93191cf1c324254492948720fa5bdc49094290d4221f43f58f2d29060d1440197270276411484a8925068e0d24a9c986724c6521c8e7907d2dee0884b8c8803068a520c70c892110fa50a435085a92e4e04ec79d966f233a070c7b794b1241e1fac2349055124a5bdc49086a10442520c11f886921a94116822959d06220c1497481c3039e46dcb3795e303f20eccc69825b1eca39d2acec4f325f15c9eb938924a85342544928347069254e4c339263290e473c83e96f72852248411094830fd621f4357959d2d9e249470c94872152030c736919d1e5a200c2329055096a42fc4928e17047e3e6c7d9831b22b2397ca0c972b2af6511a85fd20f296242fc79387092de150661cd94eeab3b24842d68f8ead9f42a4061919d124a4164b6789210b5a3fbab67d81b1e5550a61a383492a72619c931948721b55bde0e5980721b541f61a383492a72088482b586784420d1c1a4953920ae08841a383492a720c8c17980bf0fd63d3c1a383492a724c3c801846520a9634e2d4822110fa5c641a383492a72520c4018323076621a4756890310be634ca8d870930ce13ec83e5095a12a55a41918221069254e48455095ae32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4aea911d4e11ad138ee6698ce8a55f3344957529b99a233a293ed27d25354a7693e929ca51f36bc94752939b5e4a4a948cdaf25215ace6d8928e9f9b36c494851df9e9e477ab9bc7eb05f146ce8d997371f9a2d4c94396b3171e4694b83964f2eee3344673955129c2359c5d1962f18c231dcb7f8cb9199a338c71d8d4f1ac635f48bc922328724a74950949f21e64aac95992bd1cde3f2483c8ddaaff74bc4bfd5095860e4252a2bc5b928ad534ea69983ca0072724801519ba3362492ac0d5811245636e7df98daa86716b4a1954a7a94e2492c2fc33d30bd623ec478922b1cb63944935211827e4842a2cd28528b15f7e1a197de9cf339e488958ddb1ba4bd2942cfcb250947a68f4964b12524a2c4818621222a620ca4c51e9923e592c4948ead12455f8ebf1891ea59f0cf4922c3bd27d1592e493964b25164914a649718a87f21eca1f533590d24cd274cce991dfe3caa9bdd37b1e49592e945891f2c964b3c922583f8e0660fc79552cf90d216dc34084d50d3a185496791e9299e4bbca3195bd2292592447d8f66ac97592c9459245123e547c493827d26e65c7ab25c30f251602bc833c27d05860be2a8fc5b70d02240ca8f9528b07f3fec9a64f67a3b23d9ac12c14730494916922983f124949169228925124e4a2c491870310f6419c48f887b0b6e3ab4b259036a0cf248c3f895810c2a23a48335245924a02bcbaf891f10d2240c4e48927124a0fc4138830b2516248cc279245015e0b0c17c55bdab7a5d52afdcc592bf54dc69d593709c3323a470c933ea3f33184b888cb8ad575aac65c4ea59d4a47e2829c4730a8a414a8ebd1d70aae5732c5ec22931794a969528f12a0cf1a7483352e3924a07ac97182a724294a2e48f928b2d16249449397dd1fa65d047568922ad175a2c94553e9875e4fa2945cfd31dd2249ab07c33d083207ec1c0960ea7cf1d7c9f355af9ab63314ad78fc31c76353c6b1938b251a39bc7af9223251635dcaf88d6f1ae2480c9605387a7be497abbccc59124631b48d19778af5f01bcb06568b92065a2aafdcc612e21405ea58847f202d5976b2e89229fa7247c2db8fd3125257ecbd78e6904fa4a94c578323233e54144348f7f0cfa19d44939719286e5eccb2088eb270e543ca2b931b297657ec7e989292f5e4a94bd9891f1cd20c8c13e9339124a249c2db919f2a0a21a47bf86752e3250dcb2088eb270e543cc57931b2fe21a0499b8f2b0da6638c97784d724d9515e434945730214c6e494827d0646467c111974aabf75ebc952891f0b6e1a047e989292f660c8c13e98672bf60bccc5795c52a0a558443484651efe1c94391867d26364c94c6b850d124a3cac259963f260e15d485d8f270bc23bac76a8ee3124e2074bf7c8eb2c8157a677b91f72bd14b2666292c8a0ef41dcbf7563f925209f41918411040a4a94bd993532c7e5df2964d2c925463342b43ccc5255e4aac668910b195e41f2951d2a32d0e5d8a938c833072220c48b497a524e14e365cd944d28ca3f3abd7c91f0b6e248c43d88692f5e50fabf8c5b710ce23ec7bf565d9ff65974795520390660e44a625157a2ae248abfdc9231ae25d5c884875f275645bc3f7880f10265feaaafc3272abd4bd663689232f1e4bd27e9c927123e240c7e987fd24065fc44928267064652fabf8c90306465fc4a5f588f83f2623a7e9c90312461ff496d891eafe309f414097f0b07b60f44914ed992463f9c41188191db260d2c1ed83d1fa53ae69d98eb8af43318c63b97a0a2e7468c8b94e95976219945d74e159c2a384caf7514b9cfe3a04aef52e59d0e3a24aef4e0d9c163834af752f5a3465ddaaf4d5e927ad45d662c976f22ea5d8aa88d5111c7544cebd4965ea48f2494658910b2cbd4d96aa88db126c95adeb7f96b7248e44cca16d5991f9d52b67fb94acabf757ecb6d8411285a051cb8f8926b19b633449155fb924a5b6cafd814930c2249aafdc927124a5b6c34e833f07e257ec27992f5123d5b6e27996da9e0b24a44709600b1c758f4c71872aadb75b6c782869d2db64b9430a914b0e0621ec3f28e95124e4e3434e96db22961f9474a92e52a1e249c30a87032f66619cb909387271e247a9c6d067028e5c82782c92911a6562a8a5d2e52db6452c49489230c2a1a7495290b90fca3a5449397b330ce5c84b9298bf123d4b9697296db1e0a24a49da8479123e1884b6d87e5097e4e3428d9145220a3c9a782cf052cda249a782d2e52db61c0c78289290ffa240ca8494492ab53c169728153124e247c7569672a5cb1a74b6d8923123e4c9449392e50c42240c97a574186465d02886c8e320cd5b6eb6d892925e6247aba0c22121153f56bbd8fd4af771fac90a56dbadb61854bdd892504d61a7449389af08e6543cba08345221a249cba083450d3a5b6c30a97bb08e6543c4d788eb270e3c14b92510da21a4f647958f058dbe21ecc4098872f92478cc448f052c095d06bdd887b0e062494135974121ca58f4434891eae83249cb6d869d2fba5eec381887b2a1e11cc30a892504d623ac9c390672e4a5014c579741123d4ec68c58f2aadb72494bdd892707e2054c87b8ead123d5d06ba09560af7713cc4918683254a42e4191892504d65d048c998af2f76570a9f6d3ed20a938664749386a86f19e433b8f7ea44b390c1e19224b0cf084495290f49f2f) (ReplayFast.packedGroup 6 0x592ac56d8ad2a714e5e6a38925195e637465c92af25664e5aa28cf65178a2e1c55798a5171e2d24490891f23a251444908aaf28923f64a328f6527ca247c2d691d10276106449395f7252a2e1c95b98a5178a3f04969970723ea31bc5a4978f2d622cd435391a131d22b0c05b81cd2c5a5764492846526ce14842959256a34331bcbc789210b5a249c84c832319de33146c18d47289a318cb4792a3259223f447b92af2aa24acc43e858f1f1e5384920928f23423d7c948928d1af6488c6a79523199a38fc65c8caf1962099ca138293223d4e5e49085ad1b06351c4938ccd1c765544a70887d272e3e3c94793c31ebe548c95d53e5a7ca247c3fe89210b1e21f447186a70b5a5794bd3907b1de238fa9f2c9211eca2f145c38aaf314a2e3c5a4891f23a251445579295170e4adcc528f65178a3f047ec92d32e0e47d463794492f1e5ac44908aaf28923f64a328f650ffa615c43e88e30b1e4f9448f85ad0d4e53e494a8b87256e62945e292d32e0e249c7ba8c6f2f1e5a3c47b924111fa468474b94b120b247247f791d1027633145a492ab166a5b3cc748ac3016e0734c6995d930362492b67c87d1ab60c8c6778c6f198a360c6a38927289a318c9649113311638fc8b28ccd2a0a383465d90312d7e095462c5451ae8a2cd494356b1af725ac48d894509ceb5afcad98c58b117351c4938d5b2aa259a47a992bd251e3d7c948928d2716353c7b3988b2a453dd609d827d082a4f141a6834f2a7243d4a828e3eab431a8448198690c6a5684a448f749ecb240c49085bd2d1d4f36b6893ccb1a70c8c84595e3aa0a4102aceccaf2b393f668a9891eab3b356c6628d472b3a249a9d8d3a527615e36be5978d1fb14ba665d95ccaa5b54b48e0559da59232e46668f66a7b733349ed50d5821e02ec86d57df821a5f7a88acd4f22293d9e95995512cd24af4889928f1ade35c47af839110664a44a628f669f9342648838e3b2aa257dcc1c91ab1cb960e666296871f864accc1c8fc8ad4f3fecb538f2aaf3b3fccbce541fa0f6507aa3dc19128f53dbe7bb98c4a08b21a4bf656d39af65b4ab93d4651f09494e46f9252a85350f49e79660adef0434a43953924214456a1c8fbd222945ce6369173124562de6a8943927164a34b9c8e6f2be23d7cafb9290b1db099caaf5169a2d249da876c5432d0160569498d771da9547e6308d47198a5a1c964910b199a4accaa895232a3d546e05c80bb2e29547e6a389271a9e50e49c5928d2522547c7af5531925224940f88fd7060e09c410d98952a6159ae10c8fd6b12b24941399086a2a724842c7888708fe1a9c8305449924e51248a98ee8a503247c232938b1ac64a4c7af929122f235dc38185ad10d235bc6b8906f222220bc47e88f72502426c34597e2a2a751248a9892310a23e9272ed2ad2a464acc7e45771a57a5dc28a9c921123e248c381906ea1cb442cae6544992462484a2490fb123d556e7908ef4a893249c490892912461c0c48f981d2cf5629694a98a4a9a35344794560192522394b005007899e44a2b69d4e12da55426434892910aa588c2d99104a6e3248c3f89370a3d3234c30d88e32d6945169df9144aaaf0d0c1e692fd2766555ac08d18329793b568bc92911ebd4e4e9c98ed5302224a446991e9015e5ae4a418223043a542298bc2231f213b568f480af1daa4c5c0e59006a62f4e4c98b891f12464f243819811125247a40578ed50c3621ec86d86af22193f4e7e9891eaa134ebca354fd38d1a5f8a9c9c92527260c2c13380af26a54e4e8f480af1daa4e4c0e59006a727248c8f498111252186c3818925015e3b5443d91932726443435790daa9a307eca6852bb9a9e4aea98bc30f23d202bc82b80af262e51aa835d06b2f5141e695e9079251e35bc6b88f5f07223f4c94852bba8724e2c95d51058f161e248a2d64926d15d8e63096872592444a771c1f1124d54eea9d8928a7b73ea495a983c9dab04140808f912e1e47a40578101020a3e4476a93db301a4eca76ac91f10d2042408398111252427443d8922ad174a3cb45526ba4d65602983c3d924a940de95695232566353c95e8d631afa40dab1fc0e507060deac08d1e92881638eac0927925ed4706b348d7b251a4ab4a9192b31a9e3ef46b191c0a36721f48205171a2e246ca800c6392b554bb6976900120093e1e7c38f2aafe32cd47e554bb9b064a32a98c3f12a614c6e34b86ad1269543e7698648a7931c0c9e455ef9dce57ba901c3b52fd13a96bd491069d3f3a7c75253739a8e4dcaa1dd43b1ade35c41c892af2566333471d95512cd24af4a1d96b31ae23f444198fcd1fa73d5c7b355ed8ae657b2a4cd10b255a5dac95a9498a22b4a3c88a568ba5763f42ae6d2ad2ed6444a81bd6b3206d50ee9578ccd256638eca1d533f966a3efaa1dd2b92aa250ea9b9cd4f26e54d96955937f25664d9281bd0371ebd41e695e90789f93353c7de922327164a3c7e457559fd64e0a81bd28d1f995ceeaa8973aa6e7351c493922327164a347e68f5f2a3f39bc95e94e12132356a7b3d523251a353c9c551499a9e488aadecc6d1246468c95351f998b247e2a4cd2b92aa24a3cb3491159fa235ec95d564ba6fe444e9599551307b4ae4b349079a51e35ec7e4cf5f25774a34948505d99c64172961d2c31af13ef67de92baa8733ef46b454e1a9c2)) (q (ReplayFast.packedGroup 6 0x351c49396612f0e6314964973ab18b331462c8c6f12465444b1596bf25f25c72a73cbaf176246a47a0866b1ef9560e23281d12e0602dcc57984b2bb2560ca735103a8ea4f3cae34ecb923e16dc34290250fca11944348ecb220659247bf55e581660bc4ba550a5afc61f94434846531ae392473d90a510762114b24906d2c614df6812891f2fc6173c138982d2e6e4cdcae1516985920af481f4fbf9f7e2e3c5578ba32c5e503c74a9168a82721a43fe8ff724015a2eb34905d2d15612e86d810129224ecc7e3569bad360464c25585b868a616a7fbc0b7020a0404a178ff7205560ae95b929ca497571c8848e37233a5f0a7abce0d28a1526665889251a8e249ca4c8d7110660e447ab92ad256661666a389272ed6441caa895232cd25a2e6a792bd27165a2a7b7c77d2da23dba88acfa922295f6e63b9786a9bf5a3c2d6891ea02731646309012b14b5b2c65d56d992425124b6c98a529be247c2d68927067a088443493f32fb6119435398592e82600c191924b09ea02ec05c953930564ebca439515282616449be884120c15f6e1108ffc9ef311947bc97bd0375445e49086a70b1e4184238932e9f3b43847a787a32431537ec5296d9124e537c775c929028e41caa6fd4df28925b64c528927123e24841109741017202ec35391250b1e56cc19194b523b63cc443e906108ee3fc47938eeb2f9d3ff605b832d2115537ea2496d9313a249ac52d6d9124e6294774504f8512413a809d0132edd5a56086810f2d296296b6c98a512425124110832330561a9c48f85ad26cd616619e985930bd62963fe98a4b0b304341108323261e0bccc2c9538b14b5b6449296d1124262942c7891f11c2249ca6f8ffd10fa3a1c7ce88210dce445cb3697daa9bf248448f96d9314a2494b6894df2da22484353858f11c21df443e91e52b523d1c41092412bca631483d84bb21963c5c79388fd21365bbcb7687df0b9a4152b23d19d2c8d404ea3298e8a22f051c47089250efa51244909117202602dc3f582830512521c43e8f7520e206cc357858f1f3a53dc373935127125eb44509764ad972abcb6554dfa6a2210c3738f9c9ffb2484353858f11c621f42d695e51ffa4e22b63cd5b195e24946a3892722ca52949edccc519724b249ed58a59242163c471944906465b641108cef155e4a545c392b7314a4b4c4938925123e5b1c5e297071f8233146ad91d1195e351c5c78b490b5a1ff443e978330ae2cd494397452aea43cca6f8ac328ca1a9c8a99597239263a48918fef18de52c425d8c63289a4f0cbc7903523de32e496492b10736531c666955121c2548cb348d4f257a358c9c58fb522f239bc7af92912cda09f4bd88ec5265644da7dacd5b1a8e249c6bb92c322ca4b0470682551f6a3f0aa6fc9210ffa615cb13887d0b5a163c47183230442249488b9013016e1fac98790db0d5e0734a6f90231d2e54d47628747097644e48f790e1298d5b1e49085a9313a238c2c7862b0d36462c43e87fd27115f6e26a88e312421a9cc6597db1e4e450cb638e8f2bc94a264659288adb32484b6c89272892578c48f56d9adb224847b298cb123e41e643e912529f3592471f58cb8c5a632ab65cb872d7e385470696cb29f13eee2d6868b0bf65f8aa29d77728a6385470696cb2c5d5c267db95e49eeb240c2799554a63f56a498f948920f55b6649394492db2247c490887d1ee957cead4907b2be55b666778f1112423d946c18d47124e51245579295170e4adcc5292d316925b6484c9709124a32c49f98fbb2e122494490907928913eee561977328ca1a9ca448c6f123e2cd48e885ad25e651649398fbb178a5f2cb30978f28a63f048fa944d2d6232e43fe887d0b1e3a5c7f791231c7e4904a5891012a0a1c24956976b20f64accaa895f329c206549478f5f25224a346bd92231a9e548c88395b331a63e2c62c953906ee5afc06c982f2f495c267b2891f08ca24842d6877d29125c24b6886a70fca04ec43e94632e9241eca0f96ef2eba5bb498e9029032a537482a56d99e2224847b28d8328922e1c55798a5171e4a5495b92d316921ff4b6c8c6f2b422394490887d0ffa5e0c2c795a902761df43f286a72da252247db974920f6507c7a392412dde5d7498e84bb205206540ba891f233a119477055a1924a32c483c8ac328ca247c59a91d12b425be4939903b178a5f2cb30978f28a63f048fa944d2d6232e4b6f507990fa02dc196982d1c7e247ab6fccef1a8e249c6ad87fd10fa43946b78d712dbe0e44bd28f57255a4acc83c8e75220d5c9e5578ac32e4d445695695232566445283cce3b2aa2351c4938d5b20f243929f2d4172a4141e66b796692dbe41e2a7cd4651f09630e6a389272a46353c9c58d632e7235dc96190b32582383c7c28fc2a497492cc6194f8a8a350a4b5f4f659eca249ca248921123e578e494887d2cf6200c1a6834f2a72578c87a5429970e45948848e0f28513d965c38aaf314a2e3c7b28bc528a22e6c5d193e52df6503a9f2c92128a22e6c9f28aaf252a2e1c95b98a51eca2f147e08fd925a65c1c8fa8c6f28922d24bc796b1123e474459a9287287a4e5ca2697872cc25edc63b8baf176245b4a3a9587016e31840cb8c5904224314b6e97432ff20c348da539792421a9c49395f7213233bc662939727e61ff443e912531a662b471f564baeee) (q (ReplayFast.packedGroup 6 0x51eca8581eb01766022c31c91f2db221a4427988910a23e7cb8695612dd6618aaf3d6d90396248c191892709ea02e47bc8101034a52449d995e703fa3cf476450df83960c8c1f9827d21260d341a795392e6e5764c2590df20a941fec0d92f925d313d4aec517598de31646308c7712464a545c3982b25524adc7e592d32e0e47d4b2796b11a8e249cae395e92e3a5284b7f96bf22ea4ba2b18d505296a31bc4918927124a32c41ff910b305a514c27a92050a86635ca90919d1e9e12bc0b79649205239e2902cd5b1a8e249cae3971d24ca5732b9fc91f2db2248c49388690ffa1194b9f8d83109e622441f810710a21c8c8708f9f240a629473d919d28e613d4b68891f08ca21a439190e1017202ec8e797ab2a723cc4a8a97490b2258c4a2b5205978a2cd45578b8728ca249cb6c8923123e560c561945924ee503c6378c5918c231dcbc387fd2e7e360c41f810708ca213c43498890e4643847cf9205195e32e4392956111ee23f426a907f29ce5b545a58bc5170e49dcb308c6f18b24a5495b8fcb25a65c1cb279459281e318463b97872546248cc1592a923ea5ac46778d5b1a8e249cae395e92e3a425c71d95512cd235ec9028925195e46ac95895c92a464ae46a78ed49cf7247c4348e7ab14b24941ff806d05be099c90c4e7badd639ea7cfd8892db2249c2a194c31e822492a61d8892e8255a427a953931ae54848ce8f4f2d113b5694995f11da9481649383ff2e8255a405c80bb2a72473c06c9515240a1644a6156d5909e248c11087fd064622d413e966d305209f44348923064611941109643311220fc16382b12ac21c8cba68ec920b25b547cf9520ae7f5cfca3a930b1e6e384c7058bc5166a2abc5c394652db2248c48f95831586516493b940f18de31646308c772f0e33bc19198a5123e119449196d9124e0fcc13e90a504fa22d41f984d51e6e248c3fe83232a0a20ec85c94b5017202ec77296852a4a5d341638ec91f425d3c870973b2c165b44c5650a5acaa4294849834d069e5e4cbfe9490a14b22d449383f309aa3cdc48f96d910d21ff4232872321c25ceca3196d12306429427a914328e65f448ce8e7aa14b247cb6c892707e65ceca319183116a238423290a5124e0fccb6c80b901765494bd5953929220364a8a8ff50b22067c32450a5a8e64674b7590a4b14b62944918aaf252a60ac62c8bc525524adc59a8fcb25a65c1c8fa8c6f2c9e5194561945924ee503cb588cef123e21a43fe884d10761c2c38495f316964b54aef85872c6162968a58b4b10fa41fc71f514b970e519455792772cc231bc94a92b71f964b4cb83964f28b2503c6308c772f0e4a8c491982b255247d4b588d5b1a8e249c96a914b25ca4594acc98a52b9958c6c209630a5ab49dcb309295256e3f2c96997072c9e5164a078c6125464ab46ad8d472d7e32ecae6976b2212622c8fb9096acab1f943f58f5cae7f247cb6c89232b062cd45e2973f2caa5cfc5e28b352db2248c48f95830646541441d870b0e1252d496a95f316955956b2a8b4b10fa41fc71f565598de31645579295170e4adc7e592d32e0e593ca328ac328b249dca078c6118ee5e1c951892330564aa48fa96b119de5c9c3f292d4a0ff1ff449183232c4e615c35387b720fe5952af9c8e10ffa135483d8f492be6589cbc186a72d3a1edc82c90890a7652c427a969b2c2d4b566378c59155e4a545c392b71f964b4cb83964f28ca2b0ca2c9277281e318463b97872546248cc1592a923ea5ac467796d92e4e46ac96a85431e834be4c0d84f51d7b4674a3952d598de2abc94a8b87256e3f2c96997072c9e5194a2c9277281e318463b97872546248cc1592a923ea5ac46ad8d47124e571caf495cd29426292b93cd5b1a8e249c5c389251962442c65c92ad2ed65734c4590b32b8e441c70793cf2e4d5cfe48f84652b7609f445a8bc5166a2abc5c39465124e5b6449195831586516493b940f18de31646308c772f0e4a54c1592a9256e3f2c969970723ea593cb588cef10d223dc47e83231ab61354b9f8f49303a4b52b9fcb4b2e7e26ec27784f51d7a51ccab08725233a539cb3095ef2ea2518cc0d918327ea39eab9fc27d124e0fcc5e28aaf170e5194561945924ee503c6378c5918c231dcbc38923252a60ac95492b71f964b4cb8391f52c9e5ac4b6c88690646356cb9f87e10fca1facb2998af124a38b410e8223017254e49eb96852b6a5284b6582b11e525d44ac28f3529ea3d04890573f98de31645e28aaf252a2e1c95b8fcb25a65c1cb2794651586516493b940f18c231dcbc392a3124660ac95491f52d62249c43484651ab6351cab0872529ce5984af79751197646ac97c976b255a571caf4971d256a554495c909719c65cfa7a0c76d1e815d465e29295170e4adc7e592d32e0e593ca2c9277281e31849518d47124e2494658910b19724ab4bb592b32aa259a495e91072a46353cc5b8d6327164b04b9c8d772166383c706927eabdf5afcaf79726ab7709f445a88b31136249c1f996d912461ff41919505109a20ec38590b9305252d405c80bb2d0a3b9416382b11d921354ba695bb04fa4afca9c8f312b6a592479e93ff1f3a5d3aaddc9252f3a56ecbe1932d2e9246747a797511cf15f6e637964f1246503cb588c612fb65d8ab9dc92504d601b416f9218b18b31bc62c8c6118ee) (ReplayFast.packedGroup 6 0x1194491832311ee23f43fe883b0e165924ba6900b2c1216347c19059230e3b24357869723f6612cba784f50f3e5482a14d6512851499649196d9124e247c23287fd10d2499479b95831b06213cc44883f020e2144c5287231cf6407cb6890e1233a238ca3984f5017202ec8e797ab2a723cc4a8a8f270b22515cc208820ab0731bc62c8bc5166a2abc5c39465124e5b64491891f2b062b0ca2c926528ea58bc6308c772e7e4a54c1592a9256e3f2c969970723ea593cb58968726163cdc7098e0b19de21a447b88fd08ca618c6a396d91246249c677973f155e4a545c3982b18b22f1495492b7166a3f2c969970723ea31bcb279465123e560c561945924ca51d4b1796b12d0e4acc6308c771e6e3314434832308ca356c1f9827d21be59545cd92772f0e4b24aa89669257a38bc49383f32caa09f445a8f3719de1ff419184651ab65414426883b217260a492596d12c9239e4b0497d120524164bde8e36a497249c1f98d47124a58ac95f8d4f2a72358c9c580d9249538bec52901f2da2460c73d919d28e638bc7468e391d6254e2c31d7db1736072cc3195d91c22382c67787fd0646249c426883b0e161c24a3d907b2da2592480597d11f065e94b2d96ff2b395766c5287e5203e4d1cc5f96d12306566473d909d233a576443e966f09ea2d2c7a7806d20265074b6357db966a2abc5c3946528b24a54c158c5925524adc7e592d32e0e47d448f84651ab6351c93b914b2fb62d2c6b78d7123ae44247dd85fd08e220bc914524bae72492c6bb5265ae7e3314b6c8923124e33bc48f886911ee23f43fe8b35155e560cb288ac318de31645e29295170e4adc7e592d32e0e593cc1592a923ea1194a328d5b1a8e49946c1884f31123e7cc3195610e461c94ae395e92e3a2e6c7df90e129ce50f4bdc8c612d0e5984959944d2d7e4ae496495112aa2353cb348d63271635dc8bc8e6f1ebe4a449638f1322c649eca9c8b4b1e625224b139125227d4996b9f8cc52db2248c6778b35155e2e1ca32891f2b062b0ca2c965118de31645e29295256e3f2c96997072c9e60ac95491f524ca57bcb9f96d91246249c67787fd06462cd45578b8728ca247cac18ac328b231bc62c8bc5252a4adc7e592d32e0e593cc1592a923ea1194a82884d10761c2c38494b51c1a2e6c83d8f110396437cb1796b118c231dcb1896d12c925824be8905920fe5d8a706d73f198a5b64491892719de2cd45578b8728ca247cac18ac328b259446378c59178a4a5495b8fcb25a65c1cb27982b255247d46ad8d4724ee503cb588c612d0e31dc959978725925544b3492bd1c1a351c6ad8923124e33bc62c8c61178a31bc63b978725925544b3483232a0a52d441d884d198a1ff445988b504fa42e4c1480b9017654949ff96d125f25924ae38f312c125f44c6295391e562ebc5d897592cfd4ffe85c8d47124e2494b1592bf1a9e54e46b1938b1e625ce4b248d7727fe12bcae34e0dafb6622c8598ccd1e6a3834a288cbaabdf5cfcb6c8923124e33bc47b88fd166a2abc5c39465123e560c561945918de31645e29295256e3f2c96997072c9e60ac95491f508ca356c6a388b521be2e6c93b940f2d623184b438c7725665e1c96495512cd24af48d78543279e1324b308f49169657bcba887e51e814996a148b9b1e22072cb1796b118c25a1c63b97630a8649943f2907ea4cb356c63789231a8e249c4928cb12216514c9bf9113311642cc6668e0d24c950a66628b8728b231bc94a92b71f964b4cb83964f30564aa48fa8d5b1246351c4939277281e5f6cb588c612d0e42cc63b8f351c1a5e1ca1496bf259232ec666988aa35f3314434846518b2356c63789231a8e249cae3971d1af65ce46bb8d631a9e5444b1596bf268e62fca739660aec731646ad8d47124e571cb8e96ff2ec55cfe48f96d91246249c43488f711fa1ff419184652e7e2e6c0e590df30c6360c8d78e0b1c263cdc8c68f3711ee23f43fe891f109a20ec385870920f651ec3be96d12e92472ca0f900b1cf25824be8931d0f6e40a47958e3721625f8a8c6d8a50efa518c3f296d12306496473d919d0d165764b37918d09ea3d3c03695212456232cb0c51af924e5b64491891f08ca5cfc5cd90df18de31645e28b35155e2e1ca32958315865164788962f18c231dc94a982b25524adc7e592d32e0e47d4b2796b1039633bc6ad8d47235e1f94c018925196208741ff910b04ce514cc57920509ea02e4a9c85432922610c0dd919d0a2a61147a798a32c725aacae651afa35e31bc62c8bc5166a2abc5c394652db2248c48f958315865164b9f8b9b1e2258bc6308c77252a60ac95492b71f964b4cb8391f52c9e5ac40e58cef0ffa0c8c2328d5b2a0a213441d870b0e1256eca5a907b2be62d2cb1891ab2da25d24b0497d120b241fc8ba51af924e5b64491891f08ca5cfc5cd90df18de31645e28b35155e2e1ca32958315865164788962f18c231dc94a982b25524adc7e592d32e0e47d4b2796b1039633bc43487fd0e4a46bc8d594632da2460c9c8854329b2606caf395d8a7232cd45578b8728ca5164788962f123e21a46ad96d91cf645d4b869391169546be49396d91246119486f81cb19de2f14637892519620ffc8859453240a150caf391af3095629649298a500da0b7c13390a3a1c2428abf1d19d2fc551ee49298a5305a)))) (q (q (ReplayFast.packedGroup 6 0x248c637964f15865164a29937f256a4ae448f8b9b24ee4b34b658cb91f865e44666905d2e7955fe4928927124655fcb6c5103a33a070482a8f5b1f3950eea1d84f3124e5b644919265220624a41f9891f204a119434288690b6e40a470d9463300e39ecc0f96032dc25fac765870b2e925ca47a78f3b290261a4a678e4302de1abc0c8908d034e5a4a70dc91f124e4994881943b0b6e21a449290731efe5f7485c8928ad275a4c70d543ba8765b64881892712520fcca3197849fef3fdc9fb543b955e4a545c3982b18b22f149549265124e5b64491910312520fcca328c6f256e249465890732cee6284138951b123e2cd46c18803069a4954c57846510d23f2c8ce8e1525a6415456197071e9e51648fa964f28a643cca1d8cb9259a49dc5cd9049031646e2a1dc9291ab6351c4938cef28763d2c87a82232a55440e93288e122061f9497487fd2ac64ba49328923124e1ff448f90fd2fba43d2ab1d12d0c6618d4b2495c2a5d34994881877d25d2558c47087fd23ca4a24a31891f1ede21a43f284f10e1616e48c2885f31821e7c43c93e4a5d3249c1f996d924ca1ff448f886925d209f484952e9adb2248c932892719de4ba465791032356247c43494630ffa2e6c98f96d11696460cbb88f071b060d1411081072fd24c9c1d681071246088413e83232c860b1c20382fd081a3b2472f95fea127424c1a6834f2a725e4c85c942ea4af495cb239520a5d35b644919265124e440ca3188e1123e4ba40e5946110d21ff43f296d123064da48de91c30e1621e483d96b5119e232c3d29416a5d3499448f88692206518c3fe87e511c21354b68918325d2249cb6c957f12454ba69b491bd23861c2cb24887920f6576c76396b50c8a233c46587a50d5e505ea0b942125d25482881d10325e6247a801c5c52005570e48f868509e65f0cae15103a20632c4492926518b251946ad8c6f12465b646a38927155e4a545c3982b256e2f1495487fd19de4b94788891f166a21a47e58e1525a62b0cb83945923ea593cb1790f328a6318463b949925ca5b644918925124e595c9bb95692a7152666c192fb16964a7c65c90e51ade35c4a4c883110660e3c1c895992f4a49cc7b896bea5cb1ff48818b9b263e2d2c4918bc518de2e1cb6c8aaf252a5fc45c78ba31962316495b92d32e0e593ca29982b255247d48798cef124a4994a328d5b1a8e247c59a886925ca2abc59a891f08ca248c5e28c6f170e5b6494a97f1171e2e8c62c92b725a65c1cb27945330564aa48fa90f319de249c1ff926528ca356c6a383c3044256340838ac32f2e5b2c9668cbb220e38ecaa896692216099c1919741255a548c8c482fd017202ec9598d4f0612473c6b197e9264e5b4cc14927ea5cb360c70a8ac32f2e5b2c9668cbb293235bc8724e15a7ee0cb405b982d285d4a7eb7f929f1c2a4b94acc94a0a8c309c40838345044251848e6932727c24624aa2527f9ade35c41c68363106220cc9ab905903764674c225103a206249c4928923257e5b6493f978b069e54e4c59527f924e5b6449189252afe360c677910b19622e6c98f8b4b2ee152fe87e94bea2074bcc48f58b3a42262cabb8cd4712462f146378b872db22abc94a97f1171e2e8c62c92b725a65c1cb27945330564aa48fa90f3255a4acc93294651ab6249c48f8b3528262b0cbcb92cd19725dacaa896692d96441ca9191c12ee235bc6b892c1106220cc1c783912f4a5664881927ead97316463789232d96383c7738ef723ee5704bd29662ad972b0c63797b72d9555fe1388107068a08848f1957f264e4f8c8c483ad081a57fe9ab95fea4cb249cb6c92651252051c1f9891f08ca21a49be9785203f1c2480f5785923e24a492498d1069a0d3ca9c90b91cf6467434293069cf71f9448f846520aa12d425d91831cf54df6492891f124e5b644919265125221a462c8aaf252a2e1cc1592b7166a3f2c96992a1171e11940a383f31ab6351c87b826b17362e8c8b48cc50646546c85c98af0e464df46778929124a5e142068ee91b0609ac8858cb1028e0fcc6378923178a4954b83919d038a07048fa964f20aa43cca298f9d26ca45347ad537d89e619cc33d937ca2d324944949785124e0fcc0a39249069e0d34135891f2db221a423291690562546c8dc90b9315e52449d987231f3a42aa966cc6f281e4b34bc35265adb2248c481892724ca050c0a293b330962b0c67788f711fa04ec5cd8147178a316448f8b351f4e360ca148e0b1c263cdc985947522965f6c98f8b4aa8532cd4b6c8923120649940a181452766612c677813b1736051c5e28c592852247cb6c8923120649940a1814510d231bc62c8bc5155e4a545c392b7166a3f2c96997072c9e60ac95491f502762e6c5c78ba308ca0c8c9d994b519de23dc47e88e3028e052498f8b4b29d246ac3be939b23965d34c5f93470e46539c3cf87a12c5e415465796b118c263743458c7723f6481476492f9057660a2a74cc6f155e4a545c392b7166a3f2c96997072c9e60ac95491f5171e2e8c48f8cef28ca248c4928cb11ffa514c8798ac32e4e49dca7496b69f4f248c434846506464ecca5a884f107e1c8c8709583124a5b4480f8fa705e63e44796804b2fea402a7d3c0bb2a72473c7d35583a7660c8c84580bb23b5612eb81969ea85351945578ac328515d36a3196d109aa) (ReplayFast.packedGroup 6 0x4dfc13389230646249c87b95f7040a516443484652aee4fcca9c982b18b24aa48fa90f307fe42646a388fd11ee5cdcba0908b305a4d4c6778d8304464eccaa093ef0e4a0c24aa89645275e01a48dc90e1173651cc90c94e724ee070416e82af259a59849c28cb92a263334b5f9838a4cb55dc492892327e654e41ff83cd1f16099c9d9806924ca46e28d8d6d91246249c48f90f72aee24949f9953907fe012c7f18f2500d246e4932c86908ca249419182b32432485c87087eb305a1c8a8b3d6d91246249c87b8925079a55dc02689231f16459c9d9517b860e45ea87bc9272db2248c87b92651252247c8d888e30ffa5d14896862d2da20c8c108946308ca600c434964924ae45143678f830e5a095c7645745a1ee248c1918211124a0c1c13382fc9ea32e1c59a8fcb171e247ca2c8f512e8946c649190f70422499449496d9064656cc49291b109ea60a47e3905704fe08dc11f8ec9249e3e0c79893bf228546c649190f7236231bc5579295170e4adc59a8fcb24ca24a448f89272db24bcc5e28fc1254e560cad98caf21e633149699707171e0844c25965128ca2b0ca2c974531ba4abc492988f064623dc47e87fd19de238c6ad84653006564cc2c8d831ece4dfc94d8cdb261644bc66693d719725134c748f7d27862d2c79c98571fb93d9e59a891f1a8e249c7b39113199a35bc6b89109197220c48fb944d29424fc45a5546392460c8c10883c327d20d241a3953920ae0bcc13f8f91249e012c11a94ee9efb21a423289292da252cc996868b0f261e743cd8f7d27361cb43169648a7e3163c35393f0b0b30c8c10883c327d2041c1a483472a72415c179823f2a8e3e42ac1d58309ea248c87b96d904220c8c82b9829057608dc7645583ab06499449496d130b243dc93289290ffa247cb6c89230646084443494632306566c13d82bb1d9208dc17b95391e625d24b24930930e22162acdc9230646084417e9191046e3b240fe95391e625d24b24930910b2390cacd5859924e5b6449190f704220f0c9f48349068e54e4bebc92306460bcc7c8804b2fad560e49190f72b662492b2fd5b52a713d5e7ab965ea9bf467492a52659246499487b501b842243d4b3d80b901760d3c80d5745ac5e51d45c397452c5e38569e795e8a0930f6cc218283051254e482452658422249c87a827d064602e405d82fd203608f411d98e49eaf3cd47ab50f9809643e2c26c92504ce0ffcc268e2d1e5143de87b9265028e24a2a29c06d05be536a932d0f724ca514c0a4814711c61ff48965453923e4bcc6588c59155e4a545c3982b256e2cd47e592d325422f14b8391f521e62494885892318de593c5c790f702762e6c5d19453255a4994b6c891f10d21ff40a394651ab6351c70a8ac324ee4b3465c976b256a537c49190f7028a050c49395831249537e6c194df16965b2c6779858a1ef43dc93289232db2247cbc298071d961a74c345785923e43dc9328923124e2494bc28925123e43dc9328923124e1ff41918267297d5e16b1d929910064edc191951b305943deb6c8927123e119443490f7203e5e14a1d891f08ca21a487b901f166a4994849892321ee0c8c93296d907860884ac4892321ee0884b6c83c30646247c2328869203e1f9449383f304fa5b447899829017202ecb0487250e4639ec870919d2cf23cc4ada8e8d1e4e3cf4aed55898ffa247c2328869203e1f9447196fd09e21c2c2dc958925f25274a2b8f830b0e6104c4c5093a4ae1ff443492652db2249c1f9827d21262abc5c394652db249943fe88691fee2b0ca2c92fb1696360c232901f18de31645e29295256e3f2c96997072c9e60ac95491f5198a356c4918d47124e2e6cb68927726d2503c96696cb2172592463096b12d0e4b24bc88cef017202ec79892b32cd25494a9c92bd2b5e5ffc657578592520fccbc252578ffa5bf4b68870b26d1576eacd9588ac135b448c187fd0fca119438588412c9241ecb0495db2fa240a482c9256a1ef2f14a1d891f10d2119493294651ab6248cb6c8d47124e24941ff90f728763314492910b155e4a545c3982b18b22f1495492b7166a3f2c969970723ea32c487992ab18de593c5c7891f10d24994a328d5b12465b646a389270ffa55fcc1e957f28761ff4662892522162abc94a8b87305631645e292a9256e2cd47e592d32e0e47d465890f32556249c1ff8c6f2c9e247c434846524ca51946ad89232db2351c083956904ce0c8c70a822115865164a29937f256a5dc45cd9277259a32e46668fa92cd233bcba0982923120bf4b1580b901760c246a791cf1ac6478c993927f2da560f66c192fb169638549438ac328b2514c9bf92b5307a35bc6b8883110660e3c1c897a52b325d14c7490132d7e5a2a87bc9292c7643dc92490a704d6360c401840d2a363fdc92a98af21720714c18872322062d2c8a6905cad1732e47e19791199a5a2ac1eccc5124a442c5579295170e60ac62c92a9256e2cd47e592d32e0e47d465890f32556248c637964f15865164a29937f256a247c82e983d1e223ea4b178ccd18c232e463b929eaee3595ca9c9376aaff24948858cb1123e21a493289232db2249cabf8d8325f62d2c95f921119de2e6cbb8521184d6105496c95392422412282eccc5124a442c5579295170e60ac62c92a9256e2cd47e592d32e0e47d465890f32556)) (q (ReplayFast.packedGroup 6 0x51c48f8925124e0d14a7e88eb2cda21ec38187fd04e211949f1840d2c0a478c854959120f6637c47e88f71166214467781472c6e2494493834529fa23ac381887b2db209c448f846527c61034b0291e31dfe2abca328f5b15862f147a895fb18da21a4c529591166a59b45cd910b020e0ffc6588d5b234631646a38b87302e3314b158d4f1db61fac9888fdb27ae45c45a586a70b1e62aa76dc8690e0621ec493846504e20d141ff95411db64384345906331ca482488d953929fe20bc7b954dba0de52f4c088b4b0b6633bca6d878b1d563314b158d4f21ae1fac9888fdb27ae45c286bc70308ca550486b90e12a324822a6dc4cf2c6e1c0c43d8eff18da249c43498a52b222494885846507fe32c47ad8ac328ca356c8d18c591a8e2e1c557981724b6477c66284af2c5657a46a791711d2a3f6c7fd82db29b5637e27a914324ba16349e9918b31be1912c55c47f2d9a554ac0bc70310f61fc43748f9727565aa4c0b98aaac0b041c1d483ad072e5814b29831d2bfd58161d68107124a0ffcb0296a122060b649ab81baad430eb4083892507fe58148709103242a06ec1809356aa9b11ccaa64f5b9eb624a4b5096370e0621ecb6c92671d5a247a933d267123d5a867ad89292c6e5b64ac68ead123d3d6eb1b89272db23d6c731827d064e1c0cae187eb2e6e051cb5080b52bc93d6eb6c96371eb64bcc48f4f5bab1a1c0c43d8f5a9cc724a41f98147123e4fdc4348109020a0404c278e62a4cf21a49fb810921393d6e9fb891f021221a484e514d924a453485698a31eb60c04ac257c589ea6112930d10b255a622a87bd4a12f513b6e48f84651db558deb1b96d921ee249c4919577270a0c8c7c892612f8958deb6c89232c6e011c93390f7079a0814c6691fd2a0a099448f934988ca4d22b1bc92721ee58dcafb8928ac6f5b6487b89272c6e57dc48f846524ce21a480f810724ae421c75e891ea10f247c97996d9124e499c87b90872aee5f5a843d6d9124e499c48f90f7210e5b6449389e921ee55dc48f975924cd58deb1b892721ee499cafb95caac6f58dcb6c892724ce43dc48f95572db2247c232926710d2407cb1b87e5203a5b64b1b892724ce247c84390f6a03b436c35781cb2da2239426a9183203a467483181b51ede0524278870b1e024ef497c97e4aaaf555c9c28923064657dc102891f08ca21a480f83cd2da2460cb0584f10e164bfc73d949d233a0874ad8560b9eee5bf2aabd577270a3e4449183232bee08142328869203e1f941e684f5017254e497c93b32aae582c8f890e1230a5d3c7d08f391e7a38cc475907b2799407648f846510d2407cb6891830fca39ec82a901d0e1659247d68ec7230d5f5e48f846510d2407c49183cd270a5f5ca82821d1cf64ebca6f5087817202ec97e957712464ecc2328869203e1f94afb908721c246147b75637923e3af4b6c892710d2499c232901f178a4fdcb1b8d83155e2b0ca328cef21ee2cd47a88f63195e5e24b6c8923124e43dc93395770fca13d405c80bb2a724bf4bd592670fca5b6449393f725f243dc7b18caf155e51945618bc51ea22cd43be886908ca58dc6c18cef109a47d409d81cb03763de48ce95030a8a4154b7590291e563d3cbce8f3b2fe55eaeaa090e12f555e2686d86af039647d4b688e7b2306467484e94730292205c8c35759ada24e147c88923064608144348465203e1f941e684f5017254e497c93b32aae582c8f890e1230a5d3cbe7907b27a63e8275ec92721ee5b64abb93851f22248c191886924ce119480f8ebd124621a4232901f06464e14abb8f91040a23dc47e89e90fca0f3427a80b92a724be49d995572eb2582c8f890e12a824614ba7884d1f425e2479c868b1e5247ec71988cb268641ec2c393a328f93af61799505043a39ec9d78ebcafe74c74bf951f598de2abc94a8b87256e2b0ca32933f25a65c1cc6e89233056316495491f52c9e5ac4a2c892724ce43dc6a38b9b2da249dcb2492cd319632e45a596cb1f913d8e3be892310d2119480f95770fca0f349f995391ec6550473d87a1233a6354a394f63aa0a5f5ab1bd6d91246249c87b957724ce1f9419e8221109e247caa090e106464e147c897ab2c6d421e49183cd270a5f5cbd580b91e49499e87b96d912460f349338047210e09547b18925124e07c41839895292255dca9c8eb89ec7248c0ff820f1ec56096c128928a10f247c49396d921ee499cabb846510d2249449193f3008e0f341028267270a63348fe8f252a0a099439291210fd6421a864c2212115499e87b892524ce249c0f889232db255dc9f98307312a4e147925267924a43dc49196d9124e499c494833f27e624a4864938525cd499e93392f3123d499e49290f7124e499c6588aaf252a2e1c5e292b728ca459c561933f25a65c1c637891f166a3d44c6e94e72db2247c49390f723624992a73d4e72db243dc9c2892504ce248c19189272aee4fcca9c916715862f1462c982d315e55048708cc5124a442c9bf826712460c8c49390f72bee08145578b8728ca51649f98cb1252a60ac95492b72db24cfc969970723ea43ccabb83ff079a42646a38f252c8a01a48dc8b9b243249dc1579005259a58fc65c833d199a360c6779114a70b248c1e6804b04463e2aa73ccc518de32c45579295170e4adcb6c933f25a65c1cc6e89252216) (q (ReplayFast.packedGroup 6 0x4424ae3875f08c2514a994c92904e221a42db984f26513d6e6588c59155e51947ad8ac3178a630c49289271252051c7a88c61170e2cd4a8d96d91dd609c41f9954b2c6e1c0c43d891f10d22164af08b9b24ee56949e796612ece32e47a690db19de074c94a92b7267e4b4cb83907d265240fc98381c5038260ac950949f21e6360c6ad8d4722164534bb593652aa23314b3491691d4a40daad2d6d9318624a44938925028e546c48f8eeb04e20fccaa596370e0621ec43488591e9a436c0e99041169632c45579295170e4adca328f5b15864cfc9698bc52e0e31647a8907d18c24ca481f9307038a0704c1592a1293e43cc59a8d831ab6351c88598a5229a4ab4af494a12ece32e4bb592b525725acc7af8fcd251a35ecb348cef2aa1630eb1b870331861f94ae196371dd6630c9da870310f65b64ad281cb0276247c73d8869233a06ec7a6909cab4b58dcc61891f0e0660449a458c3ac6e3bac381887b3186569448f56cd89e65b32c61d8c3196231645579295170e60ac95b96d928ca3d6c561933f25a64a845e29707293e43cc493892507fe58dc775870310f6360c6ad8d4704ce442cb9c81cb0276247c59a8f5108ca43ec4348c6120fa33bc5a5909d314a63249568f4d28be06ec27a80b901764674c3f8e851d0e150c84a9681308a4c4425790e103d656648c18f2529425f4cc21976731464f6ac3fcc591a8e249caf495c7294261fcae64f0b91c61ff4381887b0fe21ba4b528f9709aa45dc7fd875708f211cc8348f2b1e161ee2b9ccb9b318632c462c8aaf252a2e1cc1592b728ca3d6c561933f25a64a845e29707293e43cc7758d832c6e247c59a8f512e7243ec93b8c6120fa3cdc9e78cef16965984bb39726b187051c49296d9124e630c722834d2421630e5e28b9b124a442c1388cb118b22abc94a8b8730564adca328f5b15864cfc96992a12e0e527c8798eeb0ffa58dc381887b1b06356c6a38927123e2cd47a890fb2b6e21a493b8c6120fa33bc5a588fd11ee22d445998a5255a4accb9c93cf2cc25d9c65c976b2aa259a495e98c309925644471870310f61fc437487b90f9a3afc3e5925b2802402c3f5922f2b09630e6628ccd31855ce66a38cb118b22abc94a8b8730564adca328f5b15864cfc96992a12e0e527c879892522163d4483e92ad2c6e3bac48f8cef2566249c3818869314a1194888887b0ffa56dc47b88fd21f62d2c6308b3511c62e6c6c18d5b2bd2571ca5092b92ece32e4bb595512cd235ecb9c8d771ac6353ca91962b220e33147c296a51f2e46a4a7a8e2920b23cac787954c9dd73bac77489269dd75b64b1b8eeb123e1c0c9da934930225c3473d56a98a8a5532c08d5910ffa1c0c43d93b511c65b4483d98112d52460c79388fd11ee1ccc39797d10b1a3c84a2192f69dd724947758929124e051c83956cd8d3a5b32775ceeb2c6e3ab448f4eeb924a249c77587fd2c6e1c0c43d8925221658146588c59155e4a545c3982b256e51947ad8ac3267e4b4c9508bc52e0e527c8798d5b2346351c493891f166a3d44ac8886920fa6294956965120de52f45a585b319de44cc95981490276050c7c68b9b2ad2331463695fb26fe58acaa88d4f2e2e4e2c6b192bd25265b4c7af95c721664a449e78e0f250645e2899d637123e5944677870320de2d2c6588c59155e4a545c3982b256e5b64a328f5b15864cfc96992a1178a5c1ca4f90f3124a442c7a8907d255a249c43498a5166a58146ad8d47226621a423296370e0621ec49398892ac21c9439990c71ff64164a615133abf632e4bb592b52aa259a495e913310f61ff4a5e85b310d256442328703020e1fc437488e11f1a3e647cb936120d2560474c8eff20b25b8cc105133998a58ac6a7938b1ac64a4cb698f5f21664a447079179294244cc96156e3a0f61904b7197d309ea1c4c82581b4aca332c462c8aaf252a2e1cc1592b728ca3d6c561933f25a64a845e29707293e43cc492910b1ea241f49568c613192249cb1b8703123e21a4c528b352ca258146ad8d4719de4acc940813b02862e6cab48c6d2bf6547c9648cc52aa258acb348d4f257a4e2c6b192931ebe4a448bc8d7725863d5c85952819a8e32c462c8aaf252a2e1cc1592b728ca3d6c561933f25a64a845e29707293e43cc492910b1ea241f49568cef2566249cb1b8703123e21a4c528b350ffa21ecb028d5b2502247c4348465155e51947ad8ac3178a3d443fe96370e0658146588c59252a2e1cc1592b7267e4b4c9509707293e43cc4708f972a3e62247cf905aa50333149bf95512cd24af4940891f08ca58dcc448f9f0e4a1ccc86c8ffaa50357ecb158d4f2716358c940929316963d7c94891791aee4b0c85992c11c1e43dc7e1551f91c21ff47cb887b2d4a3e6437487f119de23dc47e891f10d2119459a870328ca2abc9b08eff25ee547c3ae905909963b7c3dc908f1e2a3afc34594012d0241b438997d3228555a6ab495392e81547e492910b19625de4afd8cb92ed64ab462c8c6d2c9e356c6a389272226547c9308d6f1ae24474883838f10622d2c8355605924e59b45cd81472c6e24941a294fd081a09c49f1910b11d6247c23296d9020e2f141ff8cb11eb62b0ca328d5b234631646a38b87155e2cd47a8887b0e061ff4ac88869314a58148f18c6d215257ec77f907b31be536cb1b96d9020e) (ReplayFast.packedGroup 6 0x519499f827d31a259ec713840d20364b4c7e0834f069a31b4b8395392b7a49548c881c1038a0aa4161831d1ea2544c66c8cc5215a5e3cbdc936531ba32bc91c977eb0234ea4494523984fe0ffc0f88307237201a415582a4a0930fcc8249238a7874f0c955964ab12b13cc34294b2a2ef3e5c8bb8ed11d31592e6a391092bbe592a90ec0d902864872ba4c91f10d258dc381974931865b6449398952c3e564410c810728061ff4c0893b5068a5bf2c4ac91f10d258dc38197493186587c493892503e20c1cc4a96bd291a52baba4d63728ca630cb6c8927155e247c59a97491006240c5e2919b198a61646c190fb16964a1c434943f276a5b448c15287a50e4a545c392b71f964b4cb838fc119de2e3c493892519620ffc0f883072b66442c7ae989531da38b463695bd27ae2b0c879975331d24aac97a97a126fe32e4aa88ccd2efe4266c4590991cb95dfe1a6834f2a725dfac2cc9032b221c0c401846510a220fc1d1834706920cf4c2c95392d7a436c49286af03964ed483d88e32da2387477f8f270b1a39e499786452d5256042e585271c91466e48f88692b221c0c401892723365db4912943f0efa1fc4401883f067a6164c7390272d4a621c40888133161466e4018925233607c4183821b312a4bf4a388f3110f623848348f973041466e49283ff060e099c8cd82ad05f95d26c6196d9124e240cba495772ace62eca9c93af1f2251cc8c897c70382071418e832526ba59c411d822d20ad5d26ba48cc5123e249cb6c9637318621a44f4870312062f14a328aaf24ce21ec5619575276a6044a1f96d1230555d694a8b87256e2cd47e592d32e0e3f047a895751ab633bc48f8d47124e249465883ff060e56cc88592f521e63d747168c6d255e4dfc9eb92b32aa259a495e94af1b0643ec5a598e92f4258ac65c98b7199a4b04c458fc32f16229c5cd8eff1fb560463f288690e06119410c81072fce43840f4823b0e5a415cc0896572a713f6e7ed9172a95f24941338307124e0ffc10c94af2d7a45ec06c92e32a715d2648f89272db258dcc6189e92e924fa4bb69244a44b5b448c15245924e240c922957710d227a4ab398bb1e4a3cbc8c1943eb177249cabb95672a72086c082905721b60c0c186823b047a074c0e498baa7d358dcb6c98c3124e27a4ba49577124a0ffc0f88307312a51c4b855749923e21a4ac8870308ca21ec37488e11f2e5d244708f970dd221ec3f88703075e08649f491e3244a3a6438e94d927565c2aba4d43f0b6641a4c1087e52eda62c4b53974922861514b6b5821924a0ffc49286e90fe2466cad982e130423a629d5c77d31615c2e492919b055a45ea933d58d0e0621ec93358c3924e630cb8593ab2c6e3ab448f53ab924e58dcc6193ab1f1a247cafb8703208a4d24ac886cf1cf61a44345907b216a4f327c6cf8d21ba33146588aaf252a2e1cc158c59178a4aa495b8b351f964b4cb83949f21e6249488592ab124e630cb1b95f7123e4eacb6c957728ca42646a3958d020e21a4ab58703158654e4c528f5121b641f40e5937f17364ad493b8925221632c48d18c5920de2d2c67795692aa231b4afd962b1a9e50e4b6992c525824ca47e14f8dac6e247c9d5870310d2587a86ed6372756247c86e870310d2587a86ed6d92c6e563447284d5123e630c9d59591124e1c0c08388690fe2119449295772bee55acab495390dd221ec9b095810ffa436c42f87590d5e072c2d990dd20d23e349b890592ae21ee4b718ec4a147428c90c53ab924e630cb1b95f7123e11949d587e510d21c0cbf6934720425cac47e88f713d2564473d868b20be5b44790907b1e4e472c9e987910f2a57e482c97b4a7574eac6628cb1155e4a545c3982b18b22f1495492b72db251947ad8ac3267e4b4cb83949f21e6249cc6195772c6e247c59a8f5108ca318483e97111a8e32c494a8b87305631645e292a9256e4cfc9699707293e43cc662892522164aac83e937f256a099c49395f72aee42648d1810710d255ac381953921b6072c5cd927711fa23dc41f8cef2ad2554463695fb29c258ac6a7943927164a4c7af929122f235dc96292c11f865afcb308baf17623a548d493cf0cd6446ca029736ae232494885937f124e57dc6589099170e360c87d870310d22d2c67798a52aa239746668cb92e225dbc9f9832331d254e48458e0f1dce0904a68558fa7e60c8c9d9953921154eae48f93ab1eb62abc5e2946515863d4467789e9166a58dc87d8b4b1b0621a43818cb1178a2abc94a8b87256e5b64a328ac3267e4b4cb838c5920fa11943f8982b2552527c8798925124e630cabb90992346351ca1f82671e9a57dc88598a5255a4accac78c6d2bf64d8465c87612ed65544a70928f1ebe4a449468d7b2446353ca9191072d7e4194a504e5d9a8e397449350659c1e3b9ca68558fa7e654e486d98af0d5e1c9439d958ea75758dc48f84652db2630c7ad88692b22249449386e911ca135441f810711ee23f438187f12aee55acab4953927564d8486d87591e421abc0e5906525de43740a488b120b25b8c3dc5329ad7e5edc70a96609eb75b64b1b958d123e21a49fb8f4d13d250fac61d637124e5b64c618f5b26521f9438195c2a65324a40a3932924aa02e405d9296a6531c0c8ce8e7b123e1b3c8224f5b924e58dcc6189251eb64ca448f5453924a))))) (q (q (q (ReplayFast.packedGroup 6 0x55843f59066aac31194346956130e53936677891f2e9261446588bc518b22abc94a8b351f9644f494e92a91586636c8d29707293e43cc4928d83198a39348859501255641f49bf95511ea654acafd962b26e546ce8d989209f3b55047ce93fca193248c864952b84e2247cba489272a360fc4c5790b92a8243d4a8d98af2c82088c9fe8f4f1f3a0abca9550c9a3122492b0ed61d2192247c86684f32aa9433686490cd2c3a50bc49190c92e922484945891f0d066364b0e974921922484a4b891f285e248c96d928b124e42a4980986121a56366b6d98d909e642a4c1a8fe11eaa4c0480c8f26b06b248cc1a883510724eb2869c91f0d06249486984bf0fca5e04469942129163a84af654979eaa4a2a96dc91f0c421a0c96d85b7292e1a7433f58d9a5162384491870325161a0cb6d84f30dd2587c43d87fd1db14326a1789232e924324c6c891f2072249cc2894f3124963b63f598eca1a724943f290d2b1b35874ba4861b219250bc49198d90d4e42a4a3491251246221c929972f0e061ff47db98c122ad63664418927291263647f8968f224a5b22c6cc3f331b14326b0e942f12465d2486492c9124e3fe44929851123d4b26b0f8869123d61963ac8ffb20b261929ecc92530a2247ab91c61b11c65c8c9ec50c9ac3a50bcba4927912424324083961d2e92186ca178923259245acba4942f1246587486492c925ee3d54a97952910963ec297bc92530c2249a8b5d25d1e1549e674089230e06186c471887b24f149762a1925c9dff247c87796f2a5934324493942f2e922f144908aaf252a2d2cbf8937915865194c5a95012bf63164630810712461c0cb0e972f234631b489e929d25524a9cc0797072c9e5ee430d8b9b198a5a1c9648eff2bee249a77fcd5b0ffa238c43d91e91dfe24946589059221632e48b58f531a8e59a495e925d25ee33bcb158d4f271657c47e197a9123e2cd443498a52bd25eda92ec4b925e21abc92e9799037557c66ad89230fea1fbc67792c12be245e47378fd1258e35bc6b897572ff620bc98d50c9a85e248cb0e961f10d2247ab0ed61d1dd2249ab0ec91f124e50bc491870310d2587448f98512e9158764929677100658728b5ccc5221645aaa17c91f285e6144ba45189ae92614448f5837b06e4622a9fc4b90cae54faa17d42f124a60dc4929189285d60deba48323311208841389829123e43bc34684650b5a21a49fe983709665924ab051898646622449081070786088413897492312432417e8309123e43bc9fe84b3124e5f3c83a83f12ad24c9c9f18f9d081a56d49ab92ecac0f1a34a0d960731ae3caa7b6cf6d2ee950be492942f082a247c434826b124e4afc96c8e452a72200c85c945f10a950beba4942f123e21a459a949b198a40945e28d83124a2abc49398611ab64bec4908b4b28262b0ca3298db2a02587c6778925221632c462c8aaf252a3f2c89e90152e0e41f49bf955118c2351c493929d2552527c8798b9b18de4e3463b8e0f23ee5adc8b2952c9c9b5c64493561f8e06587aa17c91f124a09aca1785ad124e0fc4aa591c4a85f248448f886908ca249413590252e920c8c49383f12cee5c7ca8d8803080e1034c5790b910ba50bcaa087251c8621ec72690e127fa3d3c7ce923d055e0c24a95950d0446012c878538d9a8e249488592ab25664dfcaa89669257a31645cd892719622abc637938d197258ac66697e123824b046b78d7124e23f0a751cea31e55526ea4d94d512425a3c2d6891eb0e73cac25c9054a9ab526cba494d51eaa1ff4c3954d5a93640944928271124e0fc4ba481091eaa5354af081cb09ea02e405d81bb0ffa54948ce891f21de11942d6886923064414b248f332fa650acbc990e125c2039cc229029233241643049878a9ab5d24a4d902502123d5449282710c36239426a891f21de16e48c190691eee5354800974929363d548779649123e119434684d511ca186c4928271124e0fc427a8f592fa650ac870956ca00362bc0d9900127f9526e8128925124e5d24a8d96771006526c49397192e9249448128bc518b22e6c55792952e9246b493e92a9124a09c449383f12efa356cb2088eb2cee200ca8d8d471b0632c40849201247e39340d98ac30d5e074ca32973309aa512c99f8b4b1d9e44f480a9707316a527ca8090f318c241f495693ed19de4d4c9598301061242b495c96b31fa23f349468d7b2cd25544bb58cb9123e2cd48a394312d6d4946b998920a93747144909255233a4fb4c39c91f21de21a4c3953ed84e2546cc5784b327d9409649282712e921a0c48f90ef204a11942db88690c7e620c7bf8709293662bc286576ba2165daa956d10b25595b6649086a72f613856a8287033006248a864c35706b254e48645475a8ea3852b4ac2212d295d2648f97491252051c493974912520fccb6c833f08224942a8ecf271da25bc2b1bc869287d5b66ba48929124e5b642db83f32c6e5474a9896d92c6e5d244948927318621ec1f9890111f613cc34e989504fa5c7c20a97212a96394cb6697dd0cf2619c8c8932f21d616342c397bf31263a64be48ed1104e20ac26795acaa3b13cc34e95912a3a09f43878e309ca724a41f9917d069e0d347295531ae92249cc6196d92fba54c2b6cc9272db25d24c618ee91b0624a45e28d5b07e6351c5579295170e4adc67798111586) (ReplayFast.packedGroup 6 0x637cb4357b9955e247cb038923178a2484bf88cef124e46cc6c197b924020424b1b568789661452bdcc923234631645579295227a4a74954980f2e0e527c636964f2f723314561946530a262d44928cb12a02442c83e95fb2d0e4dfc65c95512133333484c56079242249c8d989290646247c8779703250a61446c1892504426224133956930524ff41a484b323c65924b919606ae07247c34680b72e0640ac90098af02125bac99b5285966a247c1918bc518b22abc94a8b4b2fe244f494e92a9301e5c1ca4f8b9b198a351c677892915865194c289285124a32c4a80910b04ce43cc83e8c6125564dfcb919541017255dc6ad988b222633346b78d7119720e3cbb78831285955de49095772b1d550648f9851124a21a4232868d305a4d4cc5793370e4a47fcaa095610b7212cca118e9f1dda18f4b5c532d924a32bc25f87e5265a4f0a931d3f32a72099c19182052b1e498c9a94fcf9f9e383c773984cac3b2f1459a983aa6b312e42a19358a367249c8d9961d2fba09f4481975aafbb5f74c3d892723665874ba48803120627248cb96732661465eb399196b0f7249cb0e91b312065d24bee89212ce64a2c30a88e930f54f5630a86550b0e4f52924c58f110e17dabeed7dd236658744819673124d465e94591970c2a4a2cb8f88eb08225eb2beed1b32c3a240c49397dd10060fcc92457dda366249cbee961d0cfa19d4ba486151392240c34191d52cee0fc4138833f069e628447597ad25165b6cc2798af1392185433a97ad2db65714945867d0d0645fcc16908b27663cbcbe1928b0cea240447d8615299e135479f8f2730921b2ca0a51d5ac3a46cc33a867d124e5f74ba48903124a1f948ea8683097e3a6cb2688d71d85613e19f89230e06613c43d86e91db15eb6490887d2f593b0e49287e52e9246cc34184bf23aa587448088fb20b25c6c36990b92829593649287e5097e1854b26935b1e563b0c75a922b0c960a2cbf7564d924a1f9425f8fe52c9a0a2c4ef8efd2c824a2cb3e8920af875f0cb9251b3a3664d04b0e90c9114e22bcba4891f0d1a119443493eb2dd6249c76990b7124220f48248820a367249c8d9966d268146ceb0e90c9115e247c43491b31e9a4f64ba490c91c8a247c87792d923663d34ba490c91c8a249c8c48105020224947ef90ef1eaa592499b98af017254e4a9297fea5b3248443e8e3f1eaa59229ecd43f12454cde48f88690d1a4cdcab051b3ae924324b0e88af1c8a43bc48f8f552c9246ccba4934127b2249ab98d1832c6d498e931808305225cc2722d0c92c3a4d04457841504fa247c4938e45123e6144ba44e45924a391496c92bf069a248ca9c945f2c6d4afe191827d082a4b6495f953926a643d49d9926301060a4498653d984fa1054b0b93d9017602e496b533b923e195426a864910d23b4a75dcebb26763caa9a0d0c92c3a5d2445993a72682247cc288925306e248c8548efea6834d0448f886908ca5d24346961d2192229c45a84d5263e42f4a87531fae924324b0e88af11664e9c493891f30a224941f8827121de59249a084650d1a23f4b9788a7116a618498f89212f821faca6b86971e06135425c86570a8649749198f4d24b2423a781cf031e6a1514c2254d7ae924324b0e88b3116a23f448f90ef268261444928271274e249c1f898612f824c7c490964909aa21a4232868d2e5e229c32594d723b2151493591212f895f06c288925274e592443484650d1a5cbc3928f9d2ac25a648ec82e126761b9cbe0852d2c694d0648f886908ca5d2434690c92c3a229c45789272bee4d04b7590b70b0e20f44105341ae92247c3469341016e42e4434827d2abe1facb4686af03663d3499b9560ad1b587486488b52e92247c34693412e5e23f423280b7217221a413e955f0fd61c948ec94691242480408493372ac14d0686497492e46587448f974930a2249486488af11664e9c493986121de592413e84650d1a33bc47e88a7116a2f149a086a70d2e24845a5968d1cfe12e42a1925d2ac2145408484f52c6e62bc491568d9ab6247cc288925274e249c1f8910b198a32c462c8aaf252a2cd47e5913d301e5c1ca328ac3316a540483e937f235a2e6c93e92a9293e43ccb4395511ea63184877964904fa1194346972f1b065a347815341923e5d2486490ef20f2587448f974930a22494864868d11664e9c45a88a72682249cc308d5b07e2442c6628cb118b22f145579295166a3f2c89e980f2e0e519456198b52a0241f49bf91ad173649f4954949f21e65a1c67795511ea63184877964904fa119447e972f1b0624845a5968d29ad3c0e9d3886908ca5cbc79595611e0650ac3f091831c52496491b568d9e6a47dc2a2968d2f6e5dbcb159717257a46bc3f59844a35f247cc28892521de5924232934b1f3a1d7c16f91aeb08b49ac27a9844a4d762bc93554d7ae92587486488b5114e4d0448f9851124a43bc45993a72c9209f443488fd2e5e22bc4938f2b2ac21f84a158eff2a4e460c4918f2d28ba4964c5792bf20524e0405c953929221934a9294d6b08b09f41f89681308a3d3c0f5965f28f143b625c90ec9c9b42bcb8f57d583a65f52864d0c92c76249a864d0c9123e454c8648e4d1cc6249a726c91f2e926144492886921921c0c1388e4d124e0fc4a8d96772c825df4401984f11d63d347cb8fab08e6)) (q (ReplayFast.packedGroup 6 0x1194877960102923d549fe964926965c8cab090551d3e434431e939aa50b55a44939285124a58047fe8223043a4eba942cd83250a5d228aac7eb124a059c0b0816522aa05240d495ab315e18ec13a939aa2ab502c1379154a0ab21a4ba4868d08ca41542599698aad32494b008927028655a28d9c8eb2f59491e6629246ac035804ba491b31252630c4819047251659944905047a3665804ba497759252240cbba8f550b86171482351b9a3724b2ac61d1b312525804c61988129262482c40c92925163d54481988128da3db2b00d6012e915aee19196baa913186c4918703110627a4b97948924a61a9c7bb9325274e133c2c188a90c963dac8b792210fde4e044308fa31df24d6c23086052d514c9630d94891eee4e9c26788a90c895806b0091b30ffa24a2b00d601123e16b499289230e061a349f5913b21de220c23f9851266e24943f582672cba43b427a914330aa51daa19c9291246247ca1988fd08ca1c0c43491111f7616b47e985ff232a5cbc30d9081270247b4a838eaf123e1a349f5892311061c0c23f8eff0d4e3dac7798fe6a9f321f487494f8a64b58044939325123e46cc49490ef313a1194346887d1c7e592470a98a8a64b58048d9932504ce247c49490110d1a0c8c2d693eb1d220884c4482fd30ee47fa748c91f1252404483c8928b0ef61dc99b5325923e2494b00868d236624a480893eb264a24a446987e5097e186c47196b91d221a342329349317e54fc7515601ac02581c8d9892921de247c491959120d23d5477f86e30e0648ec3f8886908ca1a34470887b2b024d8438995611da642dc4125601ac022484493891f30a2498c6c19377017602e48ed5263ac0e58048d9892924c6247c34690ef12423d54b2493f52c2e0424b759337043a600ab0bc91f0d1a5804490961709ea43b405c80bb24022b0c87791b31252581c7aa964930a223849318d47124e2f14aef91db2fe223f4a8457f1923e1a348769851124a46cc494972f04ce5fc46b78d712eae4424ae3882f2e365034a0d57f1923e61446588c59155e4a545a597f1227a4a749548b3531b64694b83949f21e61a3487691b3123e6144658892521de24a47aa964928ca356c4348b3519de31645578f0b18de593cbbb90e519725bfc63b8c6130766294af453f5923e21a42328ed327ea42dc73b903ca4c7247c493985124c62492b75c91f30a2249434681092dd654e2b00d607236624a430d96012f7646cc494960711ca186cb978921123e43bc346846510d23d5426a9649301e360c76f8107267654ec9fd9623119a51747e9933711fa18dc3f095ab0c923b34c3757bb924643bc48f8703124a24a44728f5509aa1fc4ac88eff20d21b8ca9d82670f7255cc98e82e12f763e72a9cc109020a040499b95391fc662bac07d0ef236624a4b038f552c92247c43484650d1a186cb008925169624846a3892704ce0c8cc078323236624a430d96072c02249413390ef1eaa592448f88690d1a248449393f32e46550427a80bb017254e487692fd20a240a4a2e85b9230641a4a60942b2a764384795931d30d5603e6ad9723301e55046b78d7109ea20c487690591d76571cb40940d8fd60b7ca06580f955e2cd4877891f178a316494a97f1227a4a74954980f2e0e527c65890f3124a2e6c6778927236624a4b818ac328ca3d54c5a96492a02318483e90e519725dbcbdb8fcf1dee47dc3f59560ac0f46cc494972f198a2f1462c8aaf252a24845a597f1227a4a749548d4719de249cb03891f166a1a3423298c926ee4de427a80bb0172427c56190ed124a32c4a3298db22164694b83949f21e64aac95991db12465de4381937f2aa221ecc32983b2bf658ac6a7943927164af4133892126ee02ec05c91cf020e072cae984192c1e515480b956b1c4249d4b4b8f28a57b356c6b192bd25263d7c94891791aee35bc6b89757221220bc9f39580b193632449187032c0e247c3468b35124233bc4938bc530a22494a2f8ac3290a63b408496eb266d517ec2889252216331462c8aaf252a2d2cbf8913d253a4aa449191a318da4a9c65890f3255651943818d83236662d48d297072ef24dfcaa8887b2c6e517c27a9865307657ec65c90989e533ca4802807d29a5476e4928267239e248408381cb078662248ed91e327fa039c93796971e9e3dec1b4836b2ccd619634690ed12463bdc8fb98652d5963266c18aaf2c0e247c434868d198a2f1462c929512425fc489e929d255233bc49391b306465c0c561946530a262d44928cb1234a442c1339707293e43cc95592631ab6632408481012dd658dc637964f2ec213d405c90ed2766592cc01941ab193249c48f9851124a498c6ad8cb1178a3164557929512422d2cbf8913d253a4aa4a3298b5234a5c1ca4f90f304ce0c8c34681cb2366585c0dd84f521da6324b0e8e0f1dce38f4af49131200a01f40c18417081605ac0b48e612a89632648f9851124a442c66292ab196211943468d4719de3164630907d31924dfc8898d6f1ae2392c85b932caec3247c34696eb30a22494c1698af266d498e49081cb01da0f349319761068604047bd9076a65b43b46628cef265a442c133964b1e6a11842a2941b200a14543f5940cac0f24848d989290c36581c4918703123e1a3423288692f72041cac8972311c621ec92e8ffb22de5ab437285452846) (q (ReplayFast.packedGroup 6 0x51c7f2892110fa499cbb986a722a2248c49383452fbe3c24ad493a71f6e5c2485d8f469f273e4c4949267124256cc8748f55123d3e4e9338fe504323e4cb3580bb312161464909851124d3c1649490e90ffa186c78257439fca43a448f868d124216b44929743016e499c109832d2cb2249c1a2887d097e5a54bf390e1282248c4ba388d70f761ef49ce858f26be49047f9936b1f114a2e874953d1249614687497192e6543a693390e9124656cc48f974930a22492874d0e912425d2494592671fca249c1d7810704324e0c0f883ff21525af47a28267060e45ec7c9948f2eea02ec192831d02da5b948e792072c354e0e9c189290ffa5d2430d88e3124a234cb6891ed123e1e0ca9350e9ae9243a47f292670432099c1838f932ab2564449383af239e58cc0b6918eab23614448f50e9ae924e0c494891f21d22494ac89734a153499c7f282191f265af405d8fe524ce07c48e797e69dd3489c84d53839fca4e0c7748926a7074e0c48192671fca42a471583031e2609f40a380b901764464b8091610786041c8f197d51f5d4586854938312423f9448f889b107e21448b0974924ce56cc49284bf0d1a60a2854d0a91fca3ba449350a99fca42a49c188b3123e248cba493a72a4f5644a935383a7064a949459748a54b4e0c7f292a528914e0e7f2938324ce08648f496bd1f2645ec05d831d2232480c7f2810724ce3d140a394fd2dca5f628f4cfe5270624948f48e27068a249a713cfe5020e499c10c920304fa051c71390e32dca45f420683ef2d5d47a63fe91e92e91480e9338fe504320eac9015383a4ce09f47f28921124e5d241a2887d123e1a342d69161270656cc49284bf25e23fb4b519828a707454c4914e658efa39949c15709924221f4b844fe5ae923f9499e892912064e7c31090030ffa238493394c9124a0c1c49395d52bae07c490a988326ea0ab417d535fa6be3a749214e2b84fa38aa99ed39f1fca499cc41933d12423ee418382711fae55649a991912a0a085c8c0892321d621ec37492352db661844934fb99fca4e7c4928fb90c2a620c93384f322a24f5434e94cf30ce3fac3c093f9232262bc8bf8e8b29953ee69338fe5273e4cf449293a91242054ca64988324ce13cc8a893d530ce1e048c890eb1f725b6c2099641124d619e34e84f311d2499cc3384d520a61fc49c15867b0ce248a99ecfe5273e499cc3393a909e64cf4491539f9fca4e7c9458921292624a29cfcfe5251624842de926730ce3e94491517792461ba443d93f911d242ec8bb89229fcb499c7f295b3124621ec13383070e06247c346886930a2454c9cf89291dc6186c84e89271e9a0ffcb00963302d206ec92a86af039613d4c35910ca73f499c7f295b31246247cac898510e0621ec13383072ab2249c1f8939f1e9e4ff438e916f1f061b94b89952723023cbc9d395b711665c52b9ac92911a651f4b5c55b790f609acaa595b69eab43a47aa5033a06624827aacf552e69556610d95589fcb247cc288924b0530c8c9338211124a09f4c298e2b30521fac7f25743a4ce1f9cba14fe59fca5b12978d425124a09f497898532b46614c35384cf028e3932ad1d5a3264642ec7938ef32cfa051cb8f52f1a5e209f4a1286a70b1e249425f9267274e568c99194b31d125c8c85795530a5e146c76895210fce38aaa59d3a704fa5094492926729663cac99190bb2a3a3c9cb7889231e661b6c36695051c5643d4b3e87eb017658a48c0971eab47499c27884f5232243ac1918ed0a647499c99195a30fce38ac49150af828e42bcb2052f18d4e4bc4b0981492e4145868b089ad1f1d38ae1088e2a9da3248c7938ed128ed5f7ebef94ad021e617aa59c68d29653ebeb728faea2f335dc8bc5777aeee4ae49bf96b32aa23d7cb3494bb1f995c4e7018e072e2545e66be9178a52735ec94954bb9af652ea962cd4f25895ace6c196b2aa3b42eca8e5335a66a247a9eac8e927a94fde48193f69d3b3a748a7504f82a6073420980b7209e06e40b598ce9dbb3b74c234f9381723e4abbac16702ca48f2991c459264558060b381652951499e93381472c01499e93397492eea4d2c0a39600a697499cba489292516524c4905267ac02051cb00813b12525d2493388d32696248c93c93b50ffa5ae43c29731123d49e69a5974924ce58040a4892911a61ff4b5c91e9106e2144471892324f23ec4b60947d0b1a5112933d2672c0204ec494934b12461c0cba4972f0fe258040a488e509aa21ec9b098e31c321d748ad84b90a8648cc34b86ad211d499e48f96010276499c494934b2e925224a19526792424d2c491892924ce2cd45578b4b124a442c662934b19622f1494a8fcb227a4054b83977926fe248c8d18c6d18b22e6cba491ad24fa4aa495390f325562b0cc6d8cef2a025544afd8f532c56249c6a38d4f28724e2c9a589230e0621a44928267178a5d24b00816702ca629485182db05c24f5cbdb97a9248e4b147de945309924d627decfbd30294d2eba4934b30a2247a9a5d34b2ad25d24b00949303624d544945569a69655a4bd99600aad34d2cba489212eea4a2a9a5d601028e580409d934b2ad25d2448f892921de41e29a5d60102764d2c94297491252239449090ef124e58047aa84d52c92455449297492c025bac0d7826f315d4d2e94297491252239448f88690d1a) (ReplayFast.packedGroup 6 0x2d6c5ae891f0c2661d40998e3d289e5c14b738f1d0cea56fca7d980d310a4ebc7208e5911ee0bd417987e706220c14875832312460c94b0689331d0e3d0c7c393c72635387e70f81490cf253ea70fd7a312525d240578ee71d522d6c5ae891f0c265c140e196e71c3e62144b6890311ee23f4a39980d29da626c7208e5905ea0bcc47187e721d60c8c49193d12c19387ebd189292e9202bc7738ea910065c14b738b5b11c6387ca7d94a721b6050c08a811723da5d24b738e1f29f6050c05790db294e5e8c49488e31dce2d6c5ae891f0c26513cb828281311a248c47b88fd2c1a56ac9ef893522ba417c92f51eda3da24a44658f1911fa60145ad8b5d123e184ca27915d126a417c381960d0fde5fdc9ef9226b00b248c9d98323300a4f5a70fd7a31252240cb734ee7924a3aa4ba481c32dce5e8c0578929120651ccc0681431dce5d24c428e1f29553b9e86d89252e920c2c057806f1c7a3b9c707919304ce401418e921707f60ff49ab4ea99c7a5d240e196e71dce383c7548903015e60349b78ea92e925b9cb1d890329f6238c0a18149015e603447e88f713d22d6c5ae891f0c26513cb8294eb21b6045408b93d71c2657a4ad5915d2236248c9d9832303f247ba9b7c92500de0c2c8c98267200a4dbc909831d242e39441fd83fd29224d5ca05511b90d258dc2e4911aa7af247c43493d72b323cdc369960d12464ecc1918e55241e474c87891bf304d583648f88690e065832a75d7492dce58ec754890329f6050c057980d13d2247cc4281091f226234b1b89229d535e8c494563bac765e8c494563badce240cb1d55ab8992199cad5563b820e2d745ad81331c7a513cb8297492dce529cb1d8e011c0602ac75490db028e045408b81d3125208aca758837109e23dc47e91bf29e224949a3920b20ae3d0c3f3911b23f653baa78d3192e9158ee49381072c762d6c08394f12e925b9cbcd9267022e0454a53891f2e0a06a4434884f259652ac49296211ca958eeb1d974926da5b9ab10d60d1e6e58840f393d6ac433cdc9eb8f912c41583648f8b5d16b661d47fd8465268d499eba481c3020e02bc0db54f1ae922d6c0a1921d022653c2a53d7491c0a529a9b6c9032b3d5c16ba4970526da5e8c494536dae925b9c48194fb1242474448f5885820a621449056e7adce24848e8891eb17362e449456e7adce249a905d05724164db2bd7c9290292238c89656e7adce3f94bd797a3125202bc4718f44af5f3b9c70797af12495b9ebd189292dce499c05788e31e8a5b9c933960d124d3d1649487fd225a3a4cc0556e7adce3d14aca90e89e8b0864bd1892905022d745ad81331c7a3b9c707877d124a0c1c7a2917b1dba0c941fd96aeadcf5d24bd189290ffa5b9ca5b94faac1b383c4928ee700de5832a53cdff1c0e5e6abd1c91f04fa5e8ca5392f3238a2b0c90f974927262e1c95b929d028e070c05785b7217221a47348c59124e0fccafb8d5b2a9650dc7bf8cef2c7a58dc80689030ce621f44918c6f2e3e5c6494c8b4b2ebe57444758b9b069e395c9e58caf04464d3cb96937b25a6019c93692a1236e391c26b8f4b166a4cd498a8d47298a61b497798012ef619a495997cb2c9d39a6bd185b7124e5d2405792f31cd2248c381830f04fa5e8c0a383f32a9621ec42989032ab24644c689297058249b2bd1c27d2f46247c97997492882248443e970f1c7d5e8eba4892728822484bd1891f2e1e6072a53d749124a0c2c9c9806f015e051c1fb8271242e529cad382f9055253f41af8926a5e709f4ba492f3123e454c9ee8922a5e75d244938345123e510413e92f32f4547168e293a924cd47168e28926ad3f4eccb4f500d8d5e19d480651c5a38a5da47e2810d2bfa5ba2bb4d1c52ed2248413e8147068a5d6c9e2841123ba18ac05b95dd07e616f4b9051c5a3ba0fcc13e8147016e552c8e283f3028e09f4aa581c3016e40acc4f81d12afa57f4ba551c5a882248443e902b2082247ac4fc3f3028e552c490989f26424714aee98252c8219e48d951dd87e609f40a381c3016e4774a2d92692cda552c815974b124221f4820891eae97041448f974b28e64eda8f5c92911c647aa727c13b1c9d5c16057830f2e094b7649281eb25b9519e057939303862494037830b04ce464ca33968920ae0aac8dc537ba75e4deab44c1432d115f2e5c397cb28ea5e32a03c22b0216501a93ed27d253a46b45c392b6a4bf1fbc92f54a7924a0c2ca535749ae925af6b5e89251e0a5c2c27a8fe524ce08648d396bd124a5c2c27a95b3124643a47f284f309e21fc4a9e81072516436c88786af237623a426a9151289616342c39754ad7b5c2c27a8fe52d7a499ab85cfe524ce5c2ca9e92cf124d5c2eb8595b3124643a49a291510fe245dab85d2671fca086449290e9124e0ffcb8555b3ab663f94933953d30b6249aad9d2672b664a2ab90d7212a965eb298bd353262e415a9c9c91f015e4e4c49095df284a42e4493981d2cf621f4c708e3ea84b509419180af272624844949193124a5cd44698e732d7253e41109482abbf4e4c48f91531245593eb2795deaf475e8c4944f87a7be3e1a926c9210bfa4932aefcd472bbe4424bbb50a192421a54850553daa7a24848748f932e6554f649090e92e6643a4492953d1242163c7f297732e86248cc2895332992413abb9d0e92a7a)))) (q (q (ReplayFast.packedGroup 6 0x380498c8924a22f5d241158e031c02381498c8924a24b47ac4909125222d3816ba48dff1c063814c098e831cfe3a048e1822b021e02bc9b1912d23d64fec493891f317208acc1f985f280657ac491583f9d0639fc740983f08c621a4b419385268e210492658b9af6262e4aca884f107e60fc9a6940512463e8487c4e05a25a52da7fdc8691ff54ebeba493af1c0a538c49181c32b1a399cb4f9490ab1b56347a453afab1a3f94490569f9c1209ecb4f4e059bfe381470393aea9c7538cac68fe51241538eac68f492e9256340e18e670212247c43d909ca90f08a4965948724393fee7fd8465268d4ebeba493af29c63c92ac6d58d2f3e0434ba480a3064e62f47c89823314e4ebcbca5823b0465d22bcfd749014662f4bcf958d2e924b7477d558daf3e5d246ff8e032386043c0e1891f25ba5634a0589210d5e21f42c790850a62418287fc22b10d244ac87f87610e064d1a8e1d749029240bcc09579fae922494051979eb18f5d247028e090286604ac46d88d22a6248ac46d3dd2e9144b6896988d1fc544b6c46974928ce249aa55d7491c06382411494aa9f6f61f47db912ca24b4494c63509daf4642729dad7a3276961f6bd1987c9f6f5e8c7db5537af4654daabcd7a32af16236bd1988caa875e8caa151ebaf4647aa732d7a31cc93a4ebd18e92a96f5e8ca5b56d1af465b42bd8d7a32f6151a6bd19468a7f75e8c9fd53a1af464e829dfd7a3277d4e6ebd1939aa30f5e8c8c35139af4644e2896d7a32259449ebd1912712514496bd19124a10b5e8c84258c7af46631a999d7a3266559d6bd19674ab175e8cac5502faf4640ba8f3d7a323cd43a6bd190e8a6db5e8c9b64f499fc65e8c7494fe59fca3f8cbd18e93015e3d240e1939323d6163c43e91c321d24db4803932103721abc920939929f6614c73c9029311a472c9cd931d124e3da40b795f5123e06047a7909b2b9e4ec2a7dcfe32f463a4c7a491c3200e3f940579321038606e4357936729624e6443e858f24824db487494fb272647aca9b8e3f2c925cc48e5891f213a410485085ff2136248ca82982d22ba3a9c0c08fe9099e3d3c8ef95cf30ae14a49ce903123f63c8a753d0851d4e4ec2b24d7a32a6e21f4b249041123d38febd1953710fa38fcb249041123d470ebd1953710fa4c848e154fb9e923f8cbd18e931fca53ec43e93212de93d267a489232f4643ec48f4f4986463d242d6891e9e935e8c7f195371d263f940a28143276602bc43e919f04f64ebcc2b8f492922247c02590db213a047c8f74f49af4654dc7f1813b0292615c7a484d70b1e47ac353918b2f5e3f940a28143276602bc73e91e123964db4874887d1f4a40ccacb96d927324e94a58851b0a5e50d47c58379123e39c47744fe39fc6248cb4497a3123e21a4b0f4fe39fca3f8c492830b2de64d4a7f1c26712495bce0578fe4ad135e8c7f281c3124e24940379689015e0c2c48f96f31fca61f4057980d1fc6436c35793f7200e47ac0a4891f124a1194434892707fe01bc18581c321d24db4b878281297256e491e93392012248c87090eb21223e8c3ac8f211dea140ca04570fb0fa401c0a48fe5015e247c49284650386249c037968906165c3c9fb90db0d5e3c7c48f89251fca1194434830b124e52a4381943f0dca099c8c1946f099e142492d54a99fca070c493892500de5a24057830b262e248a78fcf1f123e21a4493892507fe3f94037830b0e0650fc13394a90b6651bcab9850722853c7e98b8922ade7248487d931712453f8e7f281c3124e24940379689020a3f8ca485007a9f63f928a1d143200e5bca791cf231e3e4e1ac5cc14731715ebe0a397aea5234a44bd192929ce33fcc73882cc9ccb47ac7325689a7265a2284ec70310d242729b1c6a726c656faabcd1eb2af14a469488f5eb027521cacf5579aaf2604a9c9d3932d794a46bd19290b11b623449451eb91c624a2732ce651251587eb0f8928a7ef4fdc49456d9adb224a2b68d6d112515ec6bd88928b0af615c4944e799cf224a29dad3b5125155e6abc8928aae755cc4945469a8d224a29d0d3a11251427684e8928a77f4efc49450fba1f624a28c3d18712513d267a48928a27344e44945125a24a24a2842d08512515c3e4f48928aceb232c49457318f0a24a2ac5c8cf1251614e31689289c7f18bc49450e991ee24a29b6c8fd12513ede4058928a5bb5e8c7495129af463a4a760c4c91d82192a76bc9210b063b5a760cec122513f8e7f192dcaa87550c4945407815a501ac46c7830f0a62344908fb726da3e94491536da6da6234490877d21d24784a82891f10fa38faa71c06729c56236c46985313c2562ac46d36d0efa43a414087850f0602bcc0694fb0286623449187fd2e62247a9b6d36d0efa43a414096752e1e02bc0e191eb2606238c7ca81072b7e486cc05919f21d6415c3f393dd1246614c3c28783123e21a49dd847928fa3ddc9e9900f2bf14eee49193c9015e070c98181072b7e4eec471980b0fce45049c78fff1e8a161c47b955aa3d71df4874828127ba1e143c189211f6e3e94491521bb0a6238c31589030ffa44b29b6c3a5045608a43be90e91df64db4405877d21d20a049ee892328fa486c48f536d845608a49d7877d21d23becc2989e126da47aab73d6e71242474448f56e7ae925b9c70f97a312525d240578ee71d52) (ReplayFast.packedGroup 5 0x52dc66280af26c64e848e184d5225a47ac7f987b927ba1ba449154a3ae921fc4a5151c3ae9252dc66284d5015e4d8c13d826704fe470c49293a11c861fc47329749296e33144c9892704fe099c057936304f6470c8c38591290e38144924e658dd23992721d749296e264c493827f04ce3314057936304f6470c8c38591290e24944918e43273552de48f9749296e248c6ff915308fe2484083892728ce4924ba4892728ce4ebca5b892322a611fc4908107224a11e4aca80af26c644b48f5827b068e1c0c9ca987d2af2550c76084cf277a3fea8a9c9272e9237fc8a98921020e02bc70394ab1df64b74a334e07ae92454c49081071bfe24949249749124e24948a98921020e4494aca94b712464ebc0579363225a47ac7038f331c1209ec1148347314e415c43490eb0fd61c0c9e4914122be4e549de8fb7099e5852924d2dd1df5454e2d6858f2e9252dc49180af26c647ac44391532492041c2fc85fd224a462c381965ca90f5d248e79487233e4c3c7c8921d124d52de89694b72e9208840578dff318e5aea892d749029240bcacf4e43878624841dd858f1c86247c892847720c137fe6ff8f2d1c06470c74196751d06445c76b8e812e9202bc11583231cfa4b44ba4810f29621d1439d9517241e247c8df8869268d4b466ff8e032386043c79693af26c647ac968804b2a8e46fc48f90ff10d21c0c89393472d4e1cdc8a04ed7ae9208ac08780af20ae3b5ca5880c1241d3b5eba48dff1c06470c7418ed72e92043c1158dff1c06470c7419595234602bc82b87eb1c024c646578c5919de31b488b93af26c64e4c5c38ac3243e4adc5cd927d2dce501cae094a5124e351cc4b891f25424a9cc0092b322ca44a45e290d52e0e5de49bf955129c24f2c84294691d6e5caa9e5cb4b27964d3cb1791f9199a548c8a4929122f24b149608fc3166a3f54bd44ed7845602bc82b87eb2b2a380498c9117275e4d8c8f5892111063b5c48f912d1cfe45042648eb30fea1fbca8393c10cbe199cac5893527f64c12b3ac9232736390c1dd83c3224a247a9cdd74912460c8c0578dff1c06470c1159363225a47ac9cd8927123e4fecb3a97491bfe380c8e1912d23d64fec08780af26c64b44c2f97b0aceb39f44349675270a44aca589366aceb44b48f593fb2b1659d4491810f1e5a5ec4a9b804b2a8e479ca7791ef237e213c9b6883f1f064fbc391934723f64efc8058f0d1f0e5e8c86c89289f0f3e1c3cc879f1f42197c2629232a0175e8c8058928a73744b48f5939aae5704742c7920f237e1c0cb9595529d03454c48f4e7f92424d8c8f5891f10d2220c76b870322bd3a0eba48e030456)) (q (ReplayFast.packedGroup 3 0x4f24874936d226a4ee49c79611238e3c6c91690e12271553e443954f20862054a5e4fe5a8d63f94490546ba3865d2409d80af28d555be43d8f4992466276493989d23865d247a491c32ade5d227a4cf49027602bca35589da3862484c4e8fe4b027470cba4813b1dde604a8e1d1c3296e3f9449054b7923e52dc49191c32666470cb688fe2a6674ccc2dc887b21394ccea5b892323864ccc7f19637276a460aa5bd749296e02bca35980d02864ecc98b96bb01825522a5bcf4923875d2405791c3296e0524817946b311a247aa5bd749296e33148e194a3124e519cba494b7198a470c9b193dd124611ccb485363ae92) (q (ReplayFast.packedGroup 2 0x470cba4989d027602bcacf94ab2ded62768e19749313a3d2409d80af03863bbca3589211fca631cacf81b91e9a247c965930f0d5e11fc8cf90eb2a9e470cba4945b2b2a02bc0e1813b03721abcacf930f1dde631c965891f3026043c7a68927239e5d247a4919f21d6248423f9305124a415c3f388830e06) (ReplayFast.packedGroup 1 0x5d2474991c2ae935d247f19467124d470eba491c31e92627405781c3123e393cab7909cb13b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900400200000800000a000000004000000088000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900400200000800000a000000004000000088000000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900400200000800000a000000004000000088000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 87, 91, 122, 157, 159, 183, 205, 218, 228, 231, 235] 0x8900400200000800000a000000004000000088000000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
