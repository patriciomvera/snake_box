import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234467891)) (.fork (leaf 0xf61cc31833) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xa213c2684b)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b23544a855)) (.fork (leaf 0x101177) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xda1341680d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10e1f5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822e45b8b5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca19431845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2c45788f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2d452835) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xea1941a825)) (.fork (leaf 0x1822c456831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x10716f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12223c46889) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1d239c728e3)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722d44a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63b47586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19e32c6384f)) (.fork (leaf 0xde19c2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c632c61883)) (.fork (leaf 0xda19422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69853)) (.fork (leaf 0xf21dc39867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a3144684d)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e29c4b837) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a432849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a228448889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb355f2bc)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7)) (.fork (leaf 0x1622b44682d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac2582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14e29451883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1b235464859)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2e45a835) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3b47586b)) (.fork (leaf 0x11419b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43b859) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x104147) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1b434865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722644b889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1161a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc4b837) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da394628a5)) (.fork (leaf 0x14224446889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb155b2b4)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca1a432863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c638a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2d452835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4568a9) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d639c71863)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1a233c668cb)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1151df)) (.fork (leaf 0x15e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844f899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x2022043c871) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c66851)) (.fork (leaf 0xf61dc39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d239c71867)) (.fork (leaf 0x16625449883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431843) (leaf 0xb8569236))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5)) (.fork (leaf 0x17a2c45682d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61bc35863) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844f821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10c177) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1be344678cb)) (.fork (leaf 0x1de1bc35867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1181f5)) (.fork (leaf 0x15229c52889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec578ab)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x202304588a1)) (.fork (leaf 0xda1a432845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635469893)) (.fork (leaf 0xf21d432835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134838))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc59897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32849) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x104a07) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b448831) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10a16f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239452865)) (.fork (leaf 0x16224447889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1f63cc758e3)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219431845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a23346588d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c678af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f636c6585b)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2d452895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1bc33827) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc48831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1de39c678c7)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22844c889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x10f18d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21e434865) (leaf 0x123896))) (.fork (.fork (leaf 0x102139) (leaf 0x1da3ac668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1722d41c835)) (.fork (leaf 0x1762dc598a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e2344678cd)) (.fork (leaf 0xea1cc31853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x110a1f)) (.fork (leaf 0x1762bc5582b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb4561234)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e2644b893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x4e01c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac738af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1be3746d85b)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14227c4d88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc54831) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x128820))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718c3)) (.fork (leaf 0x15e27c4780f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1f63cc5d8b3)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1a432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x11620c05803)) (.fork (leaf 0x15e29c4782f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2344580d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x105603262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2d459893) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c437851) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea39452865)) (.fork (leaf 0x1a224446889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb255d2b8)) (leaf 0x1f62f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x118a2f)) (.fork (leaf 0x1ca1b432863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x6a054)) (.fork (leaf 0x1622bc5382f) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19623445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2f45a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13e26c4781f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf61cc3585b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c6788f)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc568ab) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11018f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1f63ac6d8cb)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023846f8d1)) (.fork (leaf 0x15e27c4888f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1de39c578a7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x20220438861) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1942a845)) (.fork (leaf 0x1e62dc59893) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16625c49883) (leaf 0x139842))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6565234)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2644a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0xe618c29833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba14426845) (leaf 0x20238460881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61b43582b) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c48821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646b859)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2cc52835) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca354668c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x108177) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc56891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1141f5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec568ab)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ca19431825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae35469853)) (.fork (leaf 0xea1cc2a835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc4782f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b232462889)) (.fork (leaf 0xf21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c456891) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0x129822))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3a472865)) (.fork (leaf 0x14224447889) (leaf 0x1378be))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1de3ac738e3)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de39c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5702e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba344668cb)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a835) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1bc33847) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1ec3986b) (leaf 0x130830))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be33c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1be35c678c7)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b432845) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba35469855)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3746688d)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21a432829) (leaf 0x123816))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3783f) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1d439853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10ea1b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1a22c448889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11a804)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x87)) (.fork (leaf 0x1da2c45682d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16629c51883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b23544c859)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722d452895) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227c4d897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43b839) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3446784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x107147) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17e2ec5b8b3)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19631c61883)) (.fork (leaf 0xd219422825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c69893)) (.fork (leaf 0xea1942a835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1171a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2dc53897) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d236464889)) (.fork (leaf 0xe21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d62b45588b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da39462865)) (.fork (leaf 0x16224446889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xb1d5c2b6)) (leaf 0x1f62f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xda19431825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6704e)) (.fork (leaf 0x1622bc5388f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x114a27)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2d44a835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da3a4728e3)) (.fork (leaf 0x10d18f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1da3ac668cb)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x19e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1b43584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x2022043c841) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda19426845)) (.fork (leaf 0x1762dc59833) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61dc39833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62ec5588b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13625c49883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619431823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa25449815) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x85)) (.fork (leaf 0x1da2c45688d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1c22844f821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10f19b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43b869) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e23c4580f) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f63ac5d8ab)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1a432825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644b889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1d432835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac2682d) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1131a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722dc59837) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b234464889)) (.fork (leaf 0xd219c32829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1be27c4781f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021f43685d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c456831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10c16f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224447889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10915f) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219431825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1dc37867) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4781f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1ec3585b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c457831) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d639c718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1322240c809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1141df)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21a432849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2022043f871) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc59893) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c718a7)) (.fork (leaf 0x13625449883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ce38c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4f01e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63746d85b)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d452835) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1be2844f89b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e434839) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c457891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba354668c5)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1d436865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d432835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44888d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21c434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x720dc1a833)) (.fork (leaf 0x1762d4598a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c436851) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16228448889) (leaf 0x138840))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb2d5e2ba)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xca18c22825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc32835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x79072)) (.fork (leaf 0x17e2c45788f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba3546685d)) (.fork (leaf 0x13623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x16a2944a835) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1f61ec3985b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de37c6784f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e4748b9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3a472865)) (.fork (leaf 0x11318f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235462895)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023846f8a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0x20220438841) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde19c27847)) (.fork (leaf 0x16a2cc52895) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c64851)) (.fork (leaf 0xee1cc29833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e460881)) (.fork (leaf 0x1622b45288d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb6d66234)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5b4387438b8ede1a321c4cb1f0a720cf21bdc6dd100e1d0439c437797ca29921b9c7410e8a2caa1b0cf4b08d23d321afcf830a5a3e121adc8ed175623aa1abcb1911722f6445b43479f26078c7ca41cb83962c4a1a2c8f311ea2caa1a1cb110e1e2f043864341909e238a19ecb1f03d60cf219fc8e517b2238a0cec19d16390cf628f850c8133026458a433b8a122c7a171c2eb05c50ce658885af0e861c5a19bc7590ebe0c1a19acb130d761cc2199c1c10d2a1b94346432f92ce2f5c4b2432d9596247c4af43298fb60c8a193c8e717aa23aa191c8f711e206da190c8871516238a18ec5390a090c3e29d8b14860f25bc183430d87860eac185c37f070206c2184cac7109a28ec510419d833a2524183c973036d0b8e17181b085fb025c12142f596261cec5de873485b7044408981b485b32dd43d142d7957a2abc28642d5923a24840d942d3962a09345b2824885a30f7c4b78968833b2c744a2819d12910b3e1bb837303610b361be837b03610b2e1a4834f03690b267d88fc083ff07fc70442c783fe381a162c1ff1c090b0e0ff8e02857b07fc70040fb81f6346a15dc0fb1a310ace07d8d16855f03ec68a42a781f6344a0fcc1f91a190a960fc8d0a854307e4684429f83f2341a14ec1f91a0907ee0fd8cee853707ec676429783f633aa14ac1fb19d10a460fd8ce6851308cc64642758466322a139c233191109c61198c8684cf081463542238446316a130c22318b1089e1138c4c8473089c6254201987a08e41008c2e84b708e4615424f96161762122cb070b65090642a8a1e847f0eec1d5423b96261cec5d58738846b1ad439c42298e7e1a6c38a421f810e06c210dc107161d080e70d88571c3907fe6fe80011bfd07f64888915165507160e28b1280a72c3c0818053021107ee67181c119c907e66808d0302bb1b04589815d162903fe6788b5f19e503ee68781c91a2103c665b80f11971002e0058cc9196e32e407f800b045a08cc66480fb18fa323464f800b1996329c65840ff99222d5c64940fb997232dc6398b4f18e9002e11d80fb0466323c1168c81045231c41118c6101fe07ec0fe81ff040607e40058fbf1f7a2fc2005c00b17fd07e60fc8c0c8407086c60b41ff840630920fec1ff186907ee0fd8c4481ff087c62940fb846608b41028223044e328c6528c911926323463e8c7f18e631d46368c5b189a03fc10081fd185a30bc6148c1d01f6306a07fcc3d186e30e407f82348477329c65a4239847230640dd8c1a847307f460e42358cb22c3a119cc8303863212116c205045231ba102c22d0466081410081fd187e310461c8c2d185e30a460e80f9183508ce1138c4e845b088c62e42298452089c10f8c508453088c62f4227988e000c624422398aa06f462b421f83f6081462141fb83fe07ec61941ff840607fc61142038436080c60a421b8436087c7de8fbb17dd087e0058bfc843707e4605420583f6080461841fb83fe07ec61041ff840607fc6094203840608147dd8fb917d908160058bfa840707e4604420183f607f460f41fb83fe07ec60841ff83fe08047dc8fb717d508060058bf883ff07e460341fd83f6303c0fe81ff1f6a3ecc5f341ff80162fd20fec1f9180507ee0fd81fd1f6e3ed45f441fd80162fda0fdcc0503f32c24600400b960a2fca004c0091746002a0f8c0091742002a0f1c009173e002a0f0c009173a002a0eec0091726002a003c00916f2002a002c0051676001a0e4c0051672001a0e1c005166e001a001c005166a001a000c0011666000a0e0c0011662000a0dec001165e000a0ddc001165a000a0dbcb0b160e2c9a0dacb09160a2c920d9cb0716162c8a0d8cb0516122c820d7c00b160600220d4c00b160200220d3c00b15fe00220d2c00b15fa00220d1c869000d06864338006833b218c003418d90be001a0c5c85b000d06264178002830f20b40014175904a002a0b9c6d5000d05c6369800682df1b44003416d8d9a001a0b5c6cb000d05a6364800682cf1b1c00341658d8a001a0b1c633000d0586318800682bf18ac00341598c52001a0a8c627000d05362fd8002829317cc00341358be2001a099c5ef000d04c62f68006825f17ac003412d8bd2001a095c5e7000d04a62f28006824f178c00341218bc2001a07ec59d000503ee2cd800281f3166400140f7800e165c00240f5800e165400240f3800e164c00240e7800e164400240df800e163c00240d1800e163400240cd8006162c00040c78006161c00040b58006161400040b38006160c00040b18006160400040af89de0022056c4ed001102ae1fa800881530fc400440a785aa0012052c2d30009028e168800481430a7c000409f82e6001204ec1710009026e0b68004811f05ac00240878266000203dc12d000101de05a800480eb02cc002407381620012038c0af000901be056800480db02a4002406b814e0012034c0a50009019e03b800480cb01d4002406380e60012030c06f0009017e036800480bb01ac002405780d20012029c067000900ae0328004805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xfc58644d79dde0f1477644858a76113209bc1c10302055409b4431877e135a215cb130e7e121203ec1bd010601f21efc42b07be10c2215c98d075d02e60de80b9012e01f20a9cb1502a610aa286c9a5135e26b421c83b0845308a45884509963e14345c88508820f041c085437b86f62c4a05bc1c3016d159639a8b128ac7143458f45058a0a2c7a287c50f163d154600388268a9f1ce4589454d8e2e2c421c2c3851639152e000883283c3078455141e383c62b822a4c00510d907c60f885688a8f070c31c454592962c722a1c94716390a8e00082a28a83252458e453f800617d229ec8c1163114d645f8b188a63070409b4387870e2c72296c1c90db114a60de807c81c3038458640eb81d62c32071c0e3161903960728b0c81d303a4586431186222c62016c1bb0059071e0e38b1283330664588419383262c4203cc00300f1063e0c78b10832b06545884197832e2c42290c1c10d19091e1238b148493092458a4299800e0a62125c24b16290c5e18b8b1886270c4c58c45198e262c42285c70d1621141e38a8b108a0322dc58c44ff8e1e2c4227dc8bd163113de5548b1e820b0414587410382062c3a278c507163d13be0de860089db19d458744918cd62c3a14bc673161d09ce3368b0e844f1fe458b40418cde2c3a004c0090ae900fe020803f163216c458840bf852e02fc66b8cd9199e33346538b0d023232dc65e8cab044e32440628c92817f09cc65b8491161a329c6558227192202fc649440b9d86102c762419183222c42177c2ef05ee06c2275c3c913320eb2274c765060d139e5778aed075113966a987471aa9138e20181b082130424587423596261cfc11a44e196260bd422e8743036d12fe25f8c3a84e709cc660435f86be3e2226fc35f1f0d12461398cc2891712446334449891631da033cb190076019c189431984aa094c58c81b50562112418c44dd963a210c4cf894489b722ec58c44d984262d8410b44d7963a0f0c1e48b191086253226acf6d151e3dba269ce7106a239ca268cec312ea3b12051cb190622028c18944cf8eaa07940db8005036913366f181fb1bc113166da8d991b21120673888f91ce50e4e1d48b5307650c5658c8319167e0c5202dc05b0b9e2c3a1c8c323090206da18ec3af17060ea2149c97112da2caa13ac91f1246099e18e8b1e84672c54128824a845b132c0bd8494840b1b9437581b283f72c5c0fd8293102e2c4a0fdc819161d07e61c88b1e826b052c108412d963204b409a88b681ff0e4c4ba8b1c81f71be437d81b281e306ec2d240ef8dee1bbc0d940cb963221cc53788c0801703fc26280fb03f2088c67f81fb04ea099c0058205045a08cc66f8ccd19c2324465380ef1922333463180cb161903be6358c7f01e2324c6488ccf199a31cc63a80ef0c962c3a078cc8d18f6322c6508cb101e23312133c2671936329c6574275994e09d46588cc700163382262c48d1a5103fe69e8d3b098a34ac07f8d2c898b088c67d82a505760a6e2468d2684470a6c2628273198e088c13a8cb2898b33741398cc1196e32e466d8ccf16b23332139c223194e32ba113c201192d088e10082671939080613984c5099a088c11384bf040113362488c68898b122c63c44bf897e2c3c61b85cf187112fe61b805b187112f66f780071be112de71480051c5512d671b84b51c6e0ba471c44b5963221dc71c44b389662c3c77e83df1dfd12ce77e89b31dfd126e7b2841d1ecd0d7e1af8f850a423e0a1afc35f163d12667d081f11f450a267d480091f5509d61338ca10512122c1168c7c84cf09d424c849104cd12662458c7a8923318c586808d18c9123668e8b170dfa347a121c2431629122e639809918e912260e181b4890f21044a644858d6a1cda240c83d118111fe00082e1055a0a8a237cf4b08de3d3223eca7114c911ee22a846288eb057404c824288d321cc5378a6486df0dbc47c8b1888cf0cd40d944639106221c1d5414996261cd422e8149036d11861b887dd06891176589841902ce1cd21b8c7df0fc60c8a1b3c37106ce06d222dcb1900760dc4189424d849a2c5222cc50b163d115e3888b1088ab21cc1e18b1888932c64128825304ae06d41b184491651114e0f381e90361114616d803901c9113642a8968889700f45884449963212641b28318887b220444281b2887302f4587405b8ba2016c589443788ca119c0da4433882610440d8443193662c3a217cb0f0cde0544335442d928a2c72215c253049510a612a81b4884f3d2c51a8f4c884b26244c581b688472c740db8603060e252a108c2111692085220ec4b314ee2c6220cc7311625103e3b1875f16550d7e7c18f8506be2ac458e440d8e722e9c39b440b930a25fc0db43f7946e28ec595402f805e2c321fac9d713aa06ca1f9cd591add0fc66d282591b4d0fbe4b48baf12c5042e0858b0e87db2c5c36e87f887d7253458e43e987fe0cf21f3c855152a0cfa1f2c47516510f8e35d8a1e87b73dd40f08f76879b3d2c7a68a41148606da086c10d161d0ef60db883d12990e9e4d3832e820f2c3c5a68106874b1b8453240998132188458743a19d2a3aaa1bbc6e1152621cc1bb41dd9e16077478643999f1e0e621cfcb8f0a190e6e1ff8506868f0d1c7cc4399868e3e5a1c4c3fb07110e462878b710a090e3e588871b0e4a1c421c6cb110e22)) (q (ReplayFast.packedGroup 6 0x1cfc34d8229174a153203fc09300fd195e24b8b2883431cfc0db415f92be06844b4815f036d19567a2859f0bfe3d4c7aa83611e763cfa329c8350a95190e045864283b7354c0ed8d54859313946a082708403329c1004239859200fc11c46519c9e3992327cd530eba35520eacd5303aa35520c9cb11036a073401b81928bef23dc2fb464d860e0fbc197884d0c2a06da325ccf3029633c2324c9730c2a2592323cf2f1e7d1366044826509b1191630685188c87051c10744fb91ee13ea212cec3084a3b12216c147088905861f58161085918f641b854a8c730bcc17681b08c6f025405b463591ce2f4c47446338b7e239a1bbca7506ed18c66a9874d1aa918be70582b91c190f3e77683cf1ddd18b670582b71c1918ae4b4815f12bd18a642189ee8c4f2e9429a40cb9632210c06546258a4206ca311c4bb092e1252310c6050a85187e75d8ed080ff01fc294461d9da23b9230cc0550b9906864248969034223b230bc323036e21244764613877e0eaa097c4ff025e141a307ca6b14e62caa306cbb708ad182e7a18f528c0f0f641c9460190aa2a2c47640ff81fe06d22ffc57709660d1c26f829b07320a222fec3af170a0eaa2fdcd831b3117de2fb8bd30bf113ee58c85af09f517e62e08a9311d113ee53a84db89b62f3c27d45f78b822a4c47345f58b960f9a2f9c5ab036517c618381b7109225a2276c4ed175e01021decb1d033a0c1c30483bc8bdf148c27845ed894208b225cc4b9092917ae58e81b7060e18242a245e98ffe0fb22f3c0c1018606c22f2cb19094e00f418845e3848e2d8c12445e18366177407841939622064c5ae81988bbf07cc0f785728bbb1bc437681b28bb705f40d8418b96262a1c3a285648293238c473818b0291176637386e30365175e2d580f08b6f2c3406085b68bab04ec0bb8530862f0c4c5bd83168ba706dc191884b11d917464e389c903650e461c88b188b9f28c451981b689c70b94061857488031004271428d850a0a3459445cd8062030c0bc802c8b8f14142ddc1f703ea06c22dccb1f0a3e07bc27845b7961a09ec04180e28b67055429845b1962212c40a385a9831e2d9c0c841cd839a07440da45a781160e122d2cb19056a12c418845a38a3a14422d0cb1104f604ec0c845758066060c01644ef8c7613ba1e7c3cf133e2c722b9c2f905f606c22b8c84f0a950ade15b8845163115be7958f3c858b3c7c77982c48adb3b2476e456b9d3e3ae22b4ce9f1d65159e73b8e8c899f392c73044bd9c96399a25ac4bd096913366d58dc0897f36ac6e344998932365225bcd7f1b29126e6bf8d9a891b12346b742918522352a15ecd311a950a861488d4484e334c46a24203840615d475a4203840615cc7504203840615c474742038406133473c4203840612dc7314203840609c415082bd1c25080e1018e4c84e3126c138856f1bb1126e24d856d1b85126e24d856b1b59126e24c85691b2d126624c85671b01126624684bf1ae11236153848d1ab50a9e14882a71a8d0a4614e82911a65114600e801b161a02f422843db8e9a077c267438b8dda27240e086bb0d320e2a12dcaf50bb908061008cbd04b6126c66a429d84020a7424c8cbe86bf0f6c1af45778aee0d7a2cfcf491eb116767a38f588b373d247ab45999e8e3d5a2cbcf271e7116567938f368b273ba422445919d823b5a2c7cebf1dad16367608ed48b173afc76a45899d2a3ab22c3ce6d1d0516167378e828b0739bc74245818586395a0ffcdcd03fd15fe6e781fe8afb36846db457b9b4636e215dcd771b15002e0058d66854b002c6b24201854a080464c42a5992a32b2144cf9b05110a6e7cd8f9e817f02fc6a74261817e3532005c0bf00163542111c2611a6902fe2bd829b05760a9405f822319f915ee1308d388af3098469b42899f3a0a221a3cf91068d0d7e7c0835e89bf3dfc26f43db9ec60f6a2bbcf6107b5122e7af848a89673d7424544499df61122163cef9058d077677b81dd09663c120eec1dd1e2515d674e85739d1615c673a84cd9cbe12de1018e488587386416142b39c2e0aca157ce15055d12d670882a084070af425a84b71c1e080c70f44b7896e38b225ac4b51c7507fe6ef81fe853f377414f42959bb60a5225ecdd704e10af62b782bd097a37542668de4897b12f46f9456f9b7e15b66d4856b9b2615a66be85679ada12fe6ab848d9a860a9e1488d2e853b334c12d429189361234153829d19ea3344148448d891a348224dccbb093332546544239985208e2164cc2704710a26164828909323e9a144c2891f5d0b26164849b09323e9224dc2891f590f6e1ed8f7309363daa1edc3db1ef5122e2458f7109363da2245c3db1ef1112622484b31e1111260ee8f16858f0b1c2598f06858f077478a42c5858a12cc78142c583ba3c42161c2c3058a080c71342c5896e38d2161c4b51c850ace15982c304063892161c4b71c650ace25a8e40855f0abc15982031c450ace25b8e30855f12d471f42a185420abc1018e20855f12dc71742a1896a38f20ffc1ff054213346f642a1897a37ea14fc2c7053e13346f5429f897a37e214ac2c5052a13346f44295897a37da138c2c304e213346f34271897a37d2130c261056602fc67c82a084c31234692425b84b60abc14f829519ed096e2468d22847309c4224848b04c208e412d84be8a77) (q (ReplayFast.packedGroup 6 0x39fc2cc8e930dfa164a25ac4d709691c9e26b829e8aff135c2bf472589ae07fa2cfc401093e125226acf3b05863d0c26a859f1e5e164c79484271ea51c864398b1906ea0eec23140c98192013c016430f861e0902356c6ad0a4205b439e471f861e14e4510454f96261ad43a4854e8e37354c3b28d548e2f2c4c2e5881308b91c5673889091ce51c4e1f88dae8d9b04bc36685068a37146c0f84711943e2f84510470f8b822424472470d9e963d3452186fe8e171534384cba50a0d1c1632485f08e071ff44018b2a8d9717043a18564898300140db40ed811203b222fc4c108bd124630d849084af0224365425184ae094459442b9812a0ae226bcdd30502374205fc4d7017e1c046a440bf817e3582380cd531aaa35045b68d3e8dff3d2c3548f4c8d071574309c3750c2519f633e8683036d083e045827b041e2dbc106469396221ffc34945ad82fe16b21f4c3e9163d0a6631d863f0365074e0e981cf165102de4af8bdf12c101ce4ca82e9075501be0378073053202da37ecea71ea61bee75d8f431da21b6c35b46f79a5a0af45888d5d1abe075469f82708a83150434583c5878a2c62377c07709a23b32375cb110e7e1a74283466b934e199e4d783ac8b2f0c1c0db884d12d10f061e08b288af715ec6ce8d908893157c58f43cf8cd22c440dd802d036600fc33342b7879e0ada157c449056d0a5614a82ae84c309846b044d7817e358a15bc2b70b2d0b0e15b8f3485670acc26b82c31cb118f61598e548c6f0acc72942c79dce0b1a140c2811619169e01086368a572c7429585a68b5b02ec335434b961a16ac2d6834b162117a6437863c8aeb17a458b44ef8ee2181427742eb85d615d2367c04f0d9d17fe47f8367121217fa354c4790d511a2e3458b1c8397072c58944db89b62c62371c76f0d2a1b8c2904317862e2c6215ec57905791b9e587809502111b9658789ac889b092456a844c8dbf2c7c21984f08c3b187479946db9dca0b1a36cc5cb08311b5e4ec89d309e11b5602a802c8da71a6429046659626198c42786648da3101420381b0876b0f641da40c5818a2c322cac3cf0b291b3e05d81790cd10dae1b5836f1651178e153848d07e6075469f4395872a134458e42b9961e04245a2810c853301a4036821283bb3b3403bc2b91dc2077203ac5e3162901ce0398077042501be0378075042506863a181a083b3076414c44e99aa6355432784e88d9b05cc0db46cb8042007c00c84290c6d1b0e04c86c2872b3b0c1ca8ec48c3b0adc75d861d058d0dbe738836f1ce50dae7398e7106d61b262408b188adb39c45c58e72858b15b416246c78b96239a190c85506410906545824085d30ba443b8b1880e3083c03882148d8b36646d7429d961a329c14e419b806e07440cd463785b618da214c25308510386586803d04f60382361c0b704aa2c52360cb1f0a7207ac28446bf80660c4232bc49d0cad11be09d819a87cb3d2c7a6846f07c91a366d2868d1b4d0c6618c849f16311aa623b81b514821aa235ec0a300ce06d235cced11ea63b947a182c70d6f0adc799410582062d4408246b38132257a18cc31916311abe0258106811b02345864319862e00e418c46ab827e083a354c003036d152e429854a848f2c541258b4d048d1a9e09d86a584f6083a057c13f087d02ae05580af16511a8e36e850680d7086c03581028973396c73d8e7d0902391c2674497892e12e20f2cd531aaa077c0f281b48d2f2c6415a849f0621023e107808f042501062e58040822f045408b8b288d272c443508a7109fd0e6e58f851d0735195603a806f04190a76100829d023232da167c2cf0c25192e31f86e70b8a175a316c523070917fe0e481b689ab135432a42238c9635045898b111a5a07541118d491ab9164e26a85fe879f0f3c2c942c58c5a0f3c16241dd879e07722bcc64b0af112d626b84b4855f135c15742b389ae0aca2c0c4d70b01098632582608523192c11142398472192c14840bf8c9602fa24cc64b04721262101c23909ae192c10142a18472192c150448d8c9608e424642a78c9608e4153429d8c9608e414e42018c9608e410042bb80160aea2bbc4d50aed0d7e26a835e8917135424544b389aa12ca2cbc62d0b2d16563168594858f0f3c1634449879e3bac22442b98c5a3c8a15bc62d1e49064615b82b9163901860c88061032d1a3e1f88db28d1b1f943f081b68c7b214431e468b8a862f3c2a04689961e02f40844687962215345dc84568397071c5b481ca8b632c4401e827b0b611a1658c8033062d1a062e58a9511c519fe17082e703610d3611c864b054e0fcc24684e51a810d2e13d80e281d30d2c1a68b2881cb2c340728b4901d119ee0448255042d190e29586428cf3134c7328e451c9d19de4378875036519d61d985fd05da179a339c55f163e2bac58b42a590e62992005c64b054a19d469f862f0ce6002a33ac261001518be0ea8d2a8c5b3c644ec8f1a847308e458644d78c5a18bc58e43cf961a135c1e78b188ce7088c05f467189ca34b2337cb1100621284336c1470321011e023802f005917e647b85f88233333c08c8ccc8cd70144334c0310059199e34a84fe8ccb2c4c54985cb01de0522022c02f008a00b2261c4c309290d0e5888a7d0d420d0a331ca930b96238a289c5130a21027604e81b48c4f189c29e465d9622) (ReplayFast.packedGroup 6 0x7dc33f4081812202020bbc17902ee06c2124c249049a0574187477f85ba0f0c3bf882f97221da201ac17900691f863f08f4a905b0e04416424b848601b4125482d86161b441b843998732152225fcdaf097d046e08d8b0e8eb736443ad436386c610a2415c0771d9a20a67578eb68a930c1c2e78549036d08fe1ba823e904f173c51448258a3e1b4427847a590aa1e92411c8f70b8223ba410c1731441182e2cc860a8f5f1d1c3e581b289371b4428743f387e6126a262ceb71da21312266c4b70bde0fca1d3c0f3074d126624c83f109991bde2e184188a2f10f428b4549909a21042a4451790aa1e4a0cac197167a0652111c2230f5512be37b87aa850739f43d7411d999e047466640ef81de29920f8c4af0a2e0f1c14181f0903f101c36886390b990c6e01e84b1078619fc18d4227978e089a38acaeb163d137e5578b1e89131c5425a44799e963d341e6847908ee12220c6c84b031a28a212ecda51b4e097426f437182ee0dc240ec28b02051c4e3898b1490370b0c7a1424f80b6093a40cc6d10f091c563f984cc8d5339c47398715073115b652186a889731ebc2b684b883473994405418d8346063240bcdc90e4d20467a58a351e991db60a3876c901f2c6401e87c6901b35743d543db87b63552405ce7b0f5d0d8e1b18250901307bc0f981b0900b07cc31c4801978e29923fcca6f13862f1c53247e18fc23d32262c6db1d9a13123f1c5911da2165436d87e28fd739fc2c587a90b2a3a9c2cc8ebb0fd51fde1f98d84898b01dc26247f590261b623f9c3f3096d159e26785ff0acd1fc67288e6488cf2c4c07784668fdf39ec3d78ea28bdf354c6aa81e5038617ba3f5c6b90b111fa675b81dc852b371414a47e787e636146cc4081810214a210cc429043109f613e851a8fcb12c414347e38b321adc305c60b0b111f8623b847903691f7e4e18bc7151611a2365c3070c2e06dc1918bd3107a1522175c6cb162502ee02780bb05d51e2614c81b30b8a03c234fc84314de1a7a348c6cf061516d634886b10a410dc60fa878886530dc4194425b84b616d20ecc1d90a311f6e30a832e8fb309fc1e8851a815f147c05747d795722ad459547d5836613be30d84ee8fa7193432480e70f75134e2698e448fa30f1c0f847cf8a6614542b1469f8d3e27ba3e6c4cf0acd1f2e41b854a874f03441838615074d1f264b9868a8f8f2c641e183108f8b21044f74105820a2c3a3e1c2db020d1e9621e87a486672c7c1ba875284bf369412f8da6829f1aec19941398272053a3e0caeb162d080e10184d105891efe09f85308f7b2c443708a710dd51c164d687048f7708d458981b70b7a13823dcc9a106e51ede42588ff11c91ed642683ee8f67184419746bf87861afa3d8ca410a911e1e2c585948ebb0f541db83ac8eab09441234571887a20ec4e685708e9b20ec2b844df84be06d20c6c18d09bd17be3a68755036d09ae6d2826b1b4d04ce09d8530824f049c09985648bc72c7c1ba85ee8a2714cc2894593947228fc59544df91d22ea4476439991fe06da056c4df073102a605680a8878302b42c940a987822ca405483b28b270f0459480a9075913562978abb087d131626284d486f31e1c3ae85e283ff0de426281fe869b1e1c3ae834c8b1313142c9456786f2159a26bc3790b110e861bc83a084731d7411c44998eba1e1c24c420386f21e1c3ae84d704050a863ae82a0891b1d743c3848c854f1d7415342018eba08021f9c78707e50aee3c382ba80171e1c0058d771b190d1e2628346873313141cc47af86f23a423d6c7871ae91eae3c38d728f530de474941e18e8a07823d3c3230c691e964d685c511c511860e0830a8653118419483448a1f2c7c2878b7309e11e7e56a80b68f3b0eac5aa83b28f371ad451987328f3304f42984035806a0322143c1470a3e10fa08dc28702361b9a3c9c9ad0cc5053e0a785308bcb2c641e185e48f231ce42ba41498b9610bc0a4478f9626172c5498564897f12fc14a478d85960c5a3c5ce5b0ad913167c58ad51f190de674383791d0e248c7444379963a0de4744426f9b3e131212fc25f162909ae137826b03691e2609e85b28f0f35a40f68d6a8d1f2c546c88d9d0d1d1e1658f851d06ea13c20f6c1ed16290e6e58f855d06ea0e6a01dc03b06251d8e05985c90ec51e0e4d783928e772c7c39d85048eff0f0c3b3477d8d6e3d0a1d2ca750749176e0bf85da8ef7133425a47798b9223a23bbc84b11d11dd66d2825d1b4d1db628f82148cf7051c33d476b87fe147c216467b84f619ea1d8c3b117120eba3b4c3d9017a0eb23b3c3d9017a0ec23b2c75d161e32e408c82a68ec710f431a476187060ea23afc13f026d0a7614e875d99220314649475b9b0a366438947598b9626b447747578c6e39a23a9c51d07fe0e6c5b9850e8e9f045c083442d894210b23a5c3bf017a0eba3a4c55d07351d1e43c887d0365083e0a3820e8e772e5422c47398ede1dc40d94265859609940744737811a022c2a1473597ba2992290c6f90a411cce5128bd7144d1cc60c0818306151cbe1e983b907591cae0bf817d0615102658f84090d810f061db83c08e5339c41b38e728dfb0a546d78dc48bff39c42ff8e728657016c19588e2853f04f421f429589ae0a520ffc4d70af6367c0ff8db30b0237242c3829f074218dc2c58e690b2a)))) (q (q (ReplayFast.packedGroup 6 0x18404e453b8a760c4a295cb1d056a14aa155c2ab07091e9e54987a6810b2c741df80850709221e2e48a93067d1e9654587a490ff2c4413d81470cda2d9c0c741c796ce071a436c9d907fe2a2c15247cd938621b23b9c7cd095d13de3b98aad09ed21ee04280b8905321dc58b481d9ea63d0c35b86db10523b4a2d9c13f0b651d6e40684e5095d1bd637a8b1687c7275c54683e28eb32a543ac46bb952a1c42359c75b05290d96359810c80ef3b3c03b426585160ae2129c25304aa09941b2836d03690d4e1a982508997016c47142ef85de132a2f2c6bb0bc91f6613d842900de050410847cd8af22c4c6a08d490fb11e264d2888310aa238a1e2c99f0789189e21e87888a4b1494313475b853a15e46a4880d0eb51ed67a9828d89660a3232ecb110dba19721dac3bf0769114e33b874c80eb2c54229842900e9164e2c98f4a8f5f2c3c04b881c832b0654588479f81061a920e9c3dd07aa074a064c1b10ae60322384cb0f197204641504661880221fa1e4ce450f990a361af80ad10ee0a220f2cb1106e61b740f287030e11079658886dd06e60a320edc3c91619075e6a98d5503ca2c442728b1303b6075a081c0990cc2040a34bcb1907761a5a3afc87315161a1a336c66d162119be588827b0cdd1cf642a879e8d0f21544d688e28aaf16bc34344d984ee1362293c87d00dd127624e855704fe149a352c1470d49181e2ae86068b3f04fc108447185aa1eba235c46b08e2045a2a6c3a10b15128e2a984a284c70f0c18583b481270d241a7826280eb024c03a435988520d6412844cb8b5a06c21f0c5e7075509a63ff86a10a0d098e1348262801314dc1f08008881f068439e43cf8e86146202ac05515d62c7a146c7030a9901565788054846325c420741d990120afa02ac3ff161a076417888770e62015458783d900b202f43b48b15020e036c06482970615076602a8b0f10ee181c586405595d60ffc02a40d5860e1ed40db4055961a015443d82f110ee132c06a87310702167a06ac8770a3e143c58a4055961a21dc58c82310a3e1d7c5308a5d01aa21dc3748b1914ea147c3af82810ffe015458a40d5962a132c1788731092a0dfc53a86e9052e07ac19e87530a6e0c2c2f387cb03761cbc1e7865704ee015626582f10e62125424e849706fe147c2f6829703d60cf43a985370616179c02a802d0e5e14ec128828d0cae1f5409a80d503b11d7e43b850f162908c61c188770a3e143c58a406f885201bc0da4215844208c410a429783ce1d7a139c297176609ca43fc1b108a61d7a092c429024a09420ebc1d703690bf614582fc823f047c09281b4881f25b418385af081d1f56594825104ee084a313c2690419023e06e808e86d30ef41838368879f0e0c277830503820c2c2f38055079d0c1616a87d48303060c0c043038c4e2c62136c303060a0392134c26d04d206d2121cb150516090a3ecc2c90c5e2032207c40f08ad01f60f9807c81d70224075460785e2181a037c08900dd090e58a853902b6090a362cd830d8a0a52116c4a70459128e25187d885930af440682c90f550ae65878111057121f6129887c830306040d8487d828a084243dc05509c520e641c830e90ef157c5758b1e8dcf2c3c08886e6908b0f0c33f850c8e4f36bc393425b8c6e2112127c25b049d21be53788731001219e14e886690db28cc34f4765961a329c3b241938036006400e819290d739fc26b48698902391a433c2bd10191f3672d84810f9921961e1879c90c70ee41ea83ae8fa30344212466d84f619b2293c5270fa121864b28bd312c5217e2978aaf0a1d217605d830c90b307ac17d88590ae517d64d685f48f932aec301468190aa26b434045dd90261bb42ee82990921180e30487c88ba725cc301868a864f0c8c2e985bf064d0b1e76682c6876b02f41da46f79626204c37b485b8c7a39a241bc855106d21661858834817307dc05c46258646185c2e086348bcb1774312429b96320b942f2428985360a2242bc6b51441214e09381b68cfb333c33e8ccc90a30b741da484f8b9a0c32425c9cd0e99211e1008270908b39a4420ce7f0f591bbe1ba83bb0f391a4605e8691075515ae2b586ee907f3af476846f98c6a048426d46c187f6147c3604369975a15121b1c97312cd0996128836906c5098e132826301d115c637c857101f50f6e1ed8d5290333d2c51a8f4c8f530c2c18e45b58b7a15922a3c1b7060e151a2bfc9d70ede16d2159c57f05651c9639282b28b0315fc2c043478e4a160214dc3470535135e3d484d68f9f1ea475447ad8f523a9a130c2610f5902fe05f87ac8e4f372c39347ab9abe1eaa3b1c819163d1b964cc89af133e0ebc58680bd0dc91d2648f83830e911d3648e874c8ea71f3c58f45a781621d8a2aac753163d0c3e29c830e8987007c2d343f987f205ec25084c286e3101c1b841f18aaa07c2113c227162d192e43a864a8eb71d6c58a4839818e02cc1fa44b5806e044c0e8804900f1126624c84b488e711c423982da8f5f0fd43d7483796262c3c4d685cb0eb21c5c21783228d132c3c08b86888d5f2c3c08986ae8a9f2c4c403854e83c728f40f14835810602e2399c375077e17f22c9c5931e991ac651986b10e6520ce58f81eb105a209215fc51f09e10a8e15f82a2906318d4300805b135e040a126c82d006b0b9c01a409183ea) (ReplayFast.packedGroup 6 0x2aec4f7485d85ca157442e47bf8f7e22fa3bacb110ffe1dd2473caeb162d1fd62bd87f4917f1c9445f881691c3205c39247f58fea1c92234ca9308d122fe6c4868e8f9b1f3405f829d0af122de58a8d9107e215f236cc6d91625223e10085788f9b36ec1a387cc90972c546c883f11175209615883148f9b364458a800b07e215f23dfc00b1b1215ea11ccb0f1972046411c474d84c235ec0058d870af506be58e8375035d142e2858b108e17215444746ed8a6e094204ec05501391a5e58986ed1626204c34b43c987922c6237cc70b162112e658783d9097105464b9815110c1152e440854a8d4f0dc431c464188521cd2310c1eb10f917b64f58208834b201c0d245e9935e264c2b0c3c305ca0eb22a8c5ed1049057e103815e85d72c4c54a82eb046a06da29ec08b0a4614f21b2c21b135e0d9229ec1ef0d4d14ae20380ae811f0b6c06c808e899f133c589451985ca0c32267ca8d066912e658780590f5d124e00a800d10121e7a1d1c4a10329027e04f821080c301841a5c0a7087d082e32088be841300fc01e84fe8313271c3a681890bd1081e45b88e282e712e4405415582aa2c52032cb1700c9038e58c88f70df1019657580650926123c17d82f90ac22c3458f880903b20c2c58f851f027e1efc284821104422c5206bcad510c1019624782fb05f215840328b1715d62c7c44681d915760b9458c83830eb61f341914065962e29441728a6109b62c644218b0d007e14f44ce83c51576123c17d82f914ba298c2b08aeb15ce2c7c446880900ca0e8c0ec406581ca019406b828104f6081c1a58b1109e21a84185838313de141c42581c102e606cc118862080cb0be417d8b1f10120b9426d8b1910862c3401f853d078a124c24780e30106082c10485730a1214c40ae830f1629017602e8065020d11f64988b1e8507202c141878b099d0aae1558b1c835f2c741e5852a83532c741558808834f270c23e41a5835e06a40d381a50e821c0c2a844f7959613da285c50b0a31237e172855d0929226644c88a711cd2376209813291b70ba417886808bb32c4405a80b114fa16ac2ec439f95aa2b2c1cf425984b22c520e3c383123e13c20e2c1c703891ed635b87b48283050439a42ab87960aaa025c1130096043a1aac35506a51da61e182dd0ed103b608880ec91b32c6401e84a707860b9405148d3962634fc27288c68feb1a3c40b475983221f1a22cc7f516250cee22c8b9b0675099e2dd82668817102c07f4585877e0f822c1c5830b0a1e2c734404180822c3a2a2c8550eb109c614e827089ab15140c884d48f5300d43d4462590e61892468c8730c2d233e02c83d902091fae31b85871cd20e843f547138e260a52464c5730725231e6a4880c918319fc3c7c3c307c116a633f85e7047d105620a8f4a83bf2c442d4818f03be1e3a1a0c9ad06820c1245fcb1710260fb245eca2317c6288245dcd9d1b65068e72d84810345103e36e840e8db32a4c36c47db860e1f6c0db48b995d62c7a45bc12b11d922ce0aa85d4915f18542e742ab963a022c29182aa89db13b458746d98db22c4a454cad51596158a10ac7bf027e0852154cb19079600f42d242a385520a8a452c91f12460afa44fc517029f1dbc4eb814e8d57147c355434396221ffc1a148538e2e214a2e3cad51596171c58f416d82da05c43d147758d42176212fc25f0ee91ed67a1859b0f69142e5e1850a80e304fc00b88090a3e01c2050c0a11621226e56a8acb0e75168e1ba85a28eeb1a3458a80030eea06d244bcb130b7a1d0c17a4895935a2154315895f0646186c33b875890af290c42b440393aa100a39ac1eb0421081610283f50e69224e3d283f508e520763748b1688e72a2c21e8a64888711cc08b43fd827a0ff4221464596262a4c175440196221b840d0864482af0bec17c857302ae1002367c2fb0d9d12ee25d84c9165118ce209830a880306c420087988b2323dc319422d80aa08b458845899d463af42c885950b3220742c4453b85ba0c82078cb1911c623bc07883510a750f9e2e483e68f97157417887ca90f7220442545d99622176427f483595aa0fa458a482580aa2c423e5c37507691a5e58985cb152a0cd2321cb1905ca1a5a2aacb1f0aba15521bcc27b0c850d361a6837916210afe15f8b1e8a831504359c1910621179607a80f3023219f458745e18366170c2f0426184c2354c05f82911a5a34ac5b58d54848b2c3401f8244846308c45884075802a01d21b4c0b30bc9098e16e826285a70da458e424985a60922313c3d9135e215419f418181f6189a064c1810191123624686b283b3076458f47c9904a2c7a2eec5dd161d1a7e55d869e876326941d847a581621e9216fc3ff13b22a341d2426584ca2c3a116c2df0459174e2e98b1c8c07180c58e475b8f922c7230ccaf1162d100e48e87ca873f2c7c1cf850486fb0df443d410383f6040a14bc403052d09ce1398b0e8b5b0bcc30c41e983d220d217bc2f70b591b063608b1e89df248427743df83b60f7a07fc0ff1d8516863ad877285930b24257421f8aba0b9437740a1807a1682030c44500c2065a014c0a10052087a2d4c5a916210aae1558b1c88170724205489195662adc595488f959625a2446cb1f1012178a445c5730d0522261ff85ec876326bc4d68439076103fe762839501fd02760bd8b1080c3)) (q (ReplayFast.packedGroup 6 0x21541ba83bf0d8a1d241cf83b1138a18ac2f041698b46181449089170ba61e8c3e283070bc2147c0b88169138a14242838a590e3d168e58886a10ffe17642e885e1114a1d6a2b8c05511122c421fcc05511122c421cdc8710c010bf63c88b1084eb045c1b2415b963a2bac1cd415794de2c5429c89191576210c48f83fb04ea168c4928b150a720fec13a8843157629bc2b88b1502b60bf4545886f02ae0fe22b8cb0f09de244c2b8876f0d321b4c50389ee924b2c443ff86e90d4218a409487c4923f2c5429c89d913960cf248ccb150a722c741fd85a2922f1814490868a876b0bc41da491390f6115a394c17b0e51243e17d85cc921b214c1f04899962234ac3278898920f0a0c75148219a921dd20e5c05b02ba1cb40e5416782ce2082475cd9111d62c52120c32f090a11d20b5c855151628a40b58240826f04f409b490588f21faa08ecf291d5e3a642bc829d0f4a205c34186370742162c2ca8d911e761fac12f84791b32047415e434f96320b741a78038920716b441647eb8f4a1a0c40b87ea8f5f0dc43d781b0920307b411346a396221c8c351488985e2157444441ff961e02f402f406b83fe11e43f08207135e01aa47fce9b108123f6405863c8d4f228c1ef88ec8c3b12e4353449b963e147424d45899c9e3d0c2c4861c8cef06ec1828b0e898b216c33b44779c9e162212fcf3b1d323ca4757875710823aec76884c50db6202c35b8e650c16393c7a58f4d0dfa11dc520825e88af1714182430d90a60c32094c1290242115a2a5c91d0a9523ae3fb88ea87e71fdc1f948278c56209a2dbcd830b6d23ee43d830491ef13bc23848798afe06da2c4c66310f1125674d8588851b1664420828c853f101c14f42e385c61252428c0c300890e1658e82b50a3a0e12337c6950199017e58780950222043202bc05700c6041a015c02b00be041a2edcb110362176c33743bb86ea0eec42844c5963a3a642688ea30989122658a8d9107e21222362c55d066519e628f85268cef210433c86768d730fc4362428d9d761ae414648eb9b321ed61f886fc8dd73aec2c68ed10b2a1b6c3da4557962229f437581a10aae06da474c351062d03ae586811101d5239e44b80d48c5b022c31642fd85fa2c523c4ca8b0f112386010801f00320a043ff806f161920160e8804d00f118ee727863a87532c7c1d485b9100a0afa3a5c51d0a1d1b960bd819a87db03141f643eb92d20fbc58689af134a1b94587874b07d5237e5758b168cbb2c443ff865c91bb076c1d64849801e16ec09b4779909214340af44bd9ca212f2143c4a1050d1bd602a85ad162110be54a8778830b061437a8b1280832c3c2e5842f0081233e17288648e53129c46f46c98e521b22433c86b10ce135a167c0c1059d22fe58c81b5059600e245ac29d11a634b201cc3c3007122ce2728899908e1fca3b9cd3f0ee521e6420867710cf1e2c7324825961e0f6435747ab96320d2441247019626204c36e87ba847707ec11d43198632094c58c429d853a20343d5870104e114364d7850d17220eb20e2c1c5162512fe3f984be903b20740d34853962e19fc173830b0fea0b842f3809115e219cc575831d0e7626bc39e809900f921264d2815e8feb2c7415a851d01091f3e56a853914511f1651985cf060e182437b47bf8a6614dc07447ad836e173c3e2403980720c5a3bac80d0c5e08021a6c7f30c5e0d321b1c61506c518a653e86288def2c7455d854286bb2c4c37886f686b32c4453e877484d309a4588435386a60d74214435386a60d623d2c5e90d1d1e4e4d680b68eeb16ac3ba479194fa1a842d781290a1514b612c852c8e4f363c3f94441888a2dec22045b79b321c9a229c4530365000657880008403080440687ab0e02211a000c8e7163e00043bf85b71b7632dc44784b70af61c9440b8b151b220fc445d4773911e35243d588d30ee334b442345b791ce2c7c000877f196e223c2f48771162a239c58f80010efe32dc44785e91a821b1c1e1803d0b6e34fc2d6887710651dc66a4880d0f56211c6958d2d03aa234a363cb111a56139443346ad85761fd2000c0011b7615e4341c4b70bd215ec34788e08cef3a043d6463d9d021f3a26bce8109ad160e31e85828cc718f473546378c6e160a31dc6371cd50a566d8829484c309846c345eb84c23622005c261001502fe05f8d868bd302fc6c444b7817e002a1a6c34d096d0af61a68d84853b0a7415e4579853a15e2100c2010579178653e88be82af05ec0ab426784ce2c7a2d0c791162d0da614c85e080eb006403a40cd819a0da22a5c9d50a9512be0be88dc8807233c587434195d62c5a19dc33b163d0b260f388b280e3003c038420b90f2100a0c3c0b30f490006164800111ce1f34723829d0ee612bc325820b0ee21dbc39c86770c96172c58f8af115260d040c3879286830e94172868306822c72105c29d0ee612bc36e864b0ffe204c58f83ed041618ec4398a930b422a4c43985cb10260f0c43b8a5d05ca17a434183ab0cc616443638899163a0e0c42488a106821ab42f545a187ea0e92164ccb9040215e42d08ca70471000658a80bd196e08042bc8b0f018a239c58f87cd1c8e1efc3b984af0592204c32588d31a561e4400083710bcd1efe05e8cb7040215e405f8dbb0f7d10be2178852916316bc45a88b105a522fe35085cf1086) (q (ReplayFast.packedGroup 6 0xc32084cb1114ea21545458873076a1de430088ad071902be17f8301015e19fa042c3230d9604a431a406b812e2c7428e8375021201ac0848aeb0ce62c741ba85ad0e66030424d8b1480d7072c08481d515d63df45e38673012e2c7428e8375077e3a6c76c8f291cb62a2c42a88730902056c7228b1506e215542878dbb1eb60fec43684051e76107453a83e10bce34b41d78291135e0c84300820700b623c447c868d053a17a4341868f0b0e205c1d0825b00d617d46a0827111d6393c0d184951e9611e420a841703a20214014819480d70a4414e85e9096e215472d81d51db22c3c3b2828b096a3abc3fb840b00d5072e58c82a909621fd415a829f0cfd056e4398b1d0a3a0dd425887f5056a0a7c422831b11f21802084c109162229d45758bc70ce62c74436846f162904260d78b1881f32c641b883270361025e04b810903960ba40ad8b150fbe098c33980f9012e2bc40848b1502b616b43ef8b1906e20c3207cc1cb05d2025c0ad8109162a1f7c13181cb05d2025c0ad8455076a04243ef8b19007a221442a8a8b162a19cc07c872108c6239458e8923163221540ad824d062e2c3c48488fb06c615fc1cc41cb95e204240e5815b162a087c58c82dd048e098e58c8371064e179a123c67302b6072c10f8b19021216b458a83710619087e04b87f91515072e578815b0abe025c54581090fbe2c6442a815b162a03e44718687135e2c3c05e83710f5106a6417876682db0e842c6410982b606a408480c101861b42084c09716221ba43498a8b034e03f444081a913b219cc3ef815b01f2072c58a8a710d422aec39c87ff03d60ba458c83c3025e11ec1da892302da15fc29083070f5a090414581088397056c58e87210182030c36841a99622025c5758a710ffe1a84374812f0d26056c3ef89c315162c6433981a7078603e417480fd11021ce40d4846f162906a658e8abb162a07ac0b6857f0a421eb40ae86090f460b640ac81a9017a091c1da873c82db2aec58886e91516069c440869301fa1ce417487df16320f0c4e18a7104d21ffc350812f02b611cc47d82d50c0a2c3c0b680bd060e1eb41da87b283532c3c4d68108812f025c2ae815a826f082418840b98b22185a04bc09707fe056a04bc137097602e404b8b0f10aa2a2c0b180f902b5058e4d6833e826f02e404b8b0f16221ffc35085d9026e2aec2778055135a174442a862908a61b8c0d489ff067d04de58e8b1511be11ba05cc15b163202e4116885501f2025c58789ad151629844714109961e182430a87a302c609ca05cc15b16322c741ba83c301160e1204bc15b07fe2c540e5821f01f2025c367813715160c2c3138af10725025e10f8b150d9e0a2c05e82f101f204dc2b9830b012e02e419089af135a0ec406c81088397072c10f80bd162a2c641e182e504c606a442a8a8b076a238c1ff8137110605c210fc15b07fe2c4410f8a7d0396210c1dd81a9017a2c54260829707d60e041bf80c9151600fc31384eb06ad0fae58881eb114a1a843ff885514fa210c55d82bf113627141f584e70c5225cc4b7862714b21b32260cb15052e21621ddc21f03962c4402a80bd07860b941da80f910aa2a2c19f43b5934a143210fc15b16322c4417281cb00aa2a2c42a80f9078602f4578850d14c2238a0e5cb1d0352072c1da815a83972c640e58b19017a0eec3c4821e83972c7c0e5893115da233a1dac3bf06ea0ed426083b110aa2a2c47142638dea08b4209826289830ba4438879c826f07d409b44bb9112056a237cb1f06ea1d2a146cf290b0218dc3ab83a10f0e0a32210c7b7036d0a3679486c90fc20a32207c00b116d096e7228b191cb6120412d434d961e046465c870906990fe635a840e82af193c38d815681d303a418b43cb8dfa160c19983a10dd50e7e1918777036d0e6e17083268667396c42d81c4864f00f425882ad0f8d05ce7288e6502e50bf61b8885284b3369c12c8da4849f008c01086c8848b034406f86a883af03d407b86a88037006400d86c8839f2c74183891683972c7c4e284f6838b21044348476835303e40adcaeb163d055e26081d682572c740f782cd035103e607c81eb1629048609581210a0103e60ad8abb01f2270c0ab8b110ffe1a8453886e9025e2ea448988550afe0c1c3d6861512ce2584491889a82af270c07c8b0d02ae2c640ad805b0b7e2ea45458b1515d6244c0e088530b9a0c2c39d88550e7a22bc3e7419f87860c2c48640f9961a055c58c8af1161e03e458a837102e30f0c429869081f32c443ff86a114e21ba409780f882d3067c23740f98d4603e427f415b961a055c58c8b1d0796056c5888375162a05a458a8b1d06820cca0b4c6e915162bac0d380730182030c24d415b95d6055c58c8169161a2c741ba82e702b505a65868b19163a0f2c01e85a481f303e4127824482af055c3ef415b963a1e1428e8763084202120abc05b02b62c540ab812b024215c42df82fd161a2c3c4218169134a0e6a0b4c90f017a21541b8882d151621cc28c80e30d4e14d20abcb0d02b62c544218abb10aa06240b48157161a056c58a8af107f2215402d890f07fe20b40f8889b0a262a2c439871102ba1cb40b8818910aa17145d484ef08ae174435883270c2a1e4a0b8cb0f051602f40e581c510c6073c25d416996221ffc53e86a10bb20ffc39c816907fe) (ReplayFast.packedGroup 6 0x8e672d858710d218da118c56f1ea1087e161859a84370b0c7a242198d6e166a103c6b71e8907fe75e8ed283ef3aec2c741cb9d763b4a0d1c2bb0af9002e005857a833f3df42bb418d9efa0d7a056cf7d0159056e1bb844880830104589405f8572017a094c7c51639048e00982ce823b18b458e410981620d62066c35506a500e601c8b1880eb003403a40c7818e033206ec6c5163d03660f784ae80e719cc03940af898a0cca04bc29d0579017e373805f135e132a035c06b15d62c7a035c55f012e2c5406e8b110252042472288891eb6240c2d68d2d052212dc6dd837103aa3abc08e8f3b00d62bac7be80af09a23b647948123031a0e4c0ad83d91d3232dc10085e90af60d1c3d288170c6e0e842c585950346005406081f700fe0f8439d870d0c161adc36d81531da2026475d852908ee03644758ca7033d068e2d68832833f3334153418d962a03745888129120616b41b8806b15d602bc17686390bce16ec39d8153013201f2091c097162a03745888129021239144448f5b120616b46968291096e36ec1b881f11d5e047479d806b15d63df405784d11db23ca407980d1038603d43468123015e01ac58a80dd162204a448185ad15d60bb42dd873b0c2a054a091c39307ae0f641e98cb7031a08042f4857b04de0d1c40b86371b22366437e8e4f0cc6219c0ad8e9908ee3aec19287e30fc20f9401b81231009056e167849a82a726b439e4109920616b41b883c3061a067c33a80c1080a11fc18f810882532c5406e8b1106e201ac05784ef135a215409480af00d6215454589ad030e2c54575887311ee16442bf88d10c2a0d8c39e892303d61cea094cb1907860bf401e832704c60c5c3c7884f124604a2084c37105fa0c6c156878e81bb03740848b1907860b740a9837f02b6070418585e70d0a0eb4192418d8cfa32dc1008ca70579056e04b806b015e037402a810916320f0c16e81530dd213bc545885502b627542a584730322107418880330a560c2a0adc4ef087a26b458c818108ae00fc47488ee82a703740848b1907862bac58a85fd0182030c368851f0a1d042606e80af00d6015453a86e909de0424057864a82130fd407cca8b0549037637487ff1d5e047479d806b15d63df458a80af09de134476c80971e52396c0c389ad151621541fa81531632391c1e180f907fe101c20288531eb6179c0cf890d0c2600cc34289230a063a6406e83630ede1a542bf866f0dc604243548d41109e34ac1488dbb1a92068c5008f4d0fd608044068cb709d20a2c12040f980d602bc58a815316320f0c42a89ad09de056c491838106c606340e5803d01f217340848316839702bc0358b1502b606340a981cb1632127c1bf83c31516061c37487ff14c22944343805b09c60c2c0e08849060a052c2a582090d65072e057806b012e13bc0c386e9039607044498305083a152c0c8852a839702bc0358b1515d6056c49189ad10aa0d8c0c6815316322a2c37487ff061600cc06e86950afe068c56a833c834717c40af8a4f025d063604b806b015e2c540a98b1909de061c1fa8a8b0dd20ba4172885314ca070420e83050a960644295415b95d6056c15f4171840e06340db415b83d62c5206ec18709de03720a9c9ad030e1ba4575875f14ea23dc2df81eb0a3e21b42bf8307038e1214284412986c6042208ecaeb0d822c52084ca8b00b60cac47287b7087a242443c40dd860a224c2a5841d0eb1032650d8a1d07dd02be58780af16322c5406483710abe04a2064c55f012e2c3c0578b19162a03747ad806b15d61b0479d81eb1efa1dfc65c888f096e34ac10085e90af60a2c72d83c31c8e02f42688ed91d5e1a3c0648407080a214c186890d0dde013c01984fd1d3236ec0ff8153102e0a3408980e4819332e44478d2b040217a43478d91161e2c540578b19012e03747ad806b15d61b047be877f0002391c08c84d11db211bc6dd88170192366465382bc809301241b240dd817a0a5c42e40c99e523abc31b8e990742162c2ca8f3b1cb6097c127801b048a097423c83ca815f2c54587828b017a02bc412805907b2086c25c80c90c3a240c2d6881f0ece1ebc06c80dd05460b6c0a180db83d6147c10c40c990e62c3c057806b162a0a2c201809915162c4453a805510022764573867315c61ba43ff8aeb10aa07ac360833d114a2b5443082310d36059c37c40af8abe2c3c58a80af15d603241ff86cf105a147c28740c9994e2c3c58a80af15d6032406d841d10fe00c441681e91065036e65c8b0f019234b47ad8097162a02bc1b881711c8a36ec545848110e6396c0358aeb1efa134476c80e31002276423786c1023903267ad8cb9111e08e43ba8b0f012e2c54057837102e239146dd8855151612044398e5b00d62bac7be828b017a134476c8f290dd229d443680e308de3a640f586c1067a229415f8f3b15aa3abc416804f06ca044c48240af96221ba453a886d10e6157c3ff8855151601ac5758b0f162a0a2c05e80af07d20a5c0f58ad510b2229415f838106fe0c2c064804f007e0d941c680db0ef102be0ad8cb91a562c3c6538b1500d62bac04b8b110dd229d443688730abe11bc3ff8a8b0902396c7be80bd09a23b647ad81eb067a229415f8ad5070236ec0d18b110dd229d443683c3015e04220d1ce4501c604720adcaeb0d822c52094c0bd006a))))) (q (q (q (ReplayFast.packedGroup 6 0x3abc74c84d10a9a0ecc0e58f290b2a069458a814905b22c6458780bd172208e42b082c7162e01ac1d9838310aa2c4c5738b110ffe1bcc1f48399090a18ac168897112da0bac4038130834b2c542688eaf16262c442728d3f1a560a4446388470bd609bc40b8e5b0576194423b861f0db611540ee8eb70fde091436081a483970ecc163814905b213441ba8e991c8e2c5c58c80011b7601ac69f8d2b05222c4c58884e5118e17ac65c884704de205c31b8eaf0a9a2e4476c8383161e04643ff8e5b0de6109c3498a710d421ef40978ca7091a072c36d82af06b22c546c8847f093201da1acc307007e2aec05e8b19093e0b9411c83590c1217c456a83e916290ece5758b1685b32bc458b42c7962e0b1c5758b1e858f2c741ba81488573039c0688b0f02220ae408381fb05b109b61ff826d163109661638eaf1d6d08a63f78259120d052658a8b171632134c1e1814910522bac2fe8b1f0182030c1148b171632052426983c305ba1d9c41485fd018a030c0608aeb00d62c4c58788130ffe24043e4422996220e3c36881d882932c5c0358b1304520524174868082932c5c0358b13045220a42e58813151a1bcc58c84d307861e741d583b3018a26bc0a48041110222143db85a108960c5a114cb1909a6138458f83c3161e02f441483ab0122214c17380130f9104c63078229026113865758b1689af05b441f85950db616643be819f07a60dba153c54d0bf616540e285990c3e067c36d82a70511110e5788b1686df02b4144c829051109b63f78e7106de1dac3f2844304d9134e5788b1688c31fc422b84d30fdd0af65898a8d03760af433443e796320f0c01e82dd0f19097624283e705a905265898b0f10260522126cf290b06153412e41a59e76091a098ca93060e25bc098415982b206943eb41318b8204c44724239935e26942b041ff9d32205c15982390a9a0ccc30f86db055e1fcc3bd81ff02e612cc126413181a204c21efc1b308c20f7a1cfcb0f036e0e7c002805b0f85135658986dd1026239a23ac5430bda0d62206cb1303421eec20681fb08e912ee5888d2b1165109658987430b690aee6c88b1509761ed20ffce99102e0ccc0b981fe83af1fbc0eb82ba84bb1654123cf29015e091a0e5ce9908ee194474c8b1d0c3e072c12e8424879f2c442d787430c1a0f3a24ac84709290186250814700c210b21e7c3cf162113360368116812f0a9469f8b130542025a265ccb90ee634fc5898709012f025c33887e6863f270c18f43cf8b5e0f3a262cb130dc22a3422444c19a7e2c4c39f8ca7081a1c22200cf290d520f3420044bf96262a54224889489771dcc69f8b13162234ac27288470fcd12e6268883e825304a44f743b59cb6216c1da42bb82e61fbc15d877a80ef3a640b98eb700ed12ce2138f28801712cc00544b784c2002a25ac5eb001512ce12f85ea895f0fac2f5449587e60a563da8727052901de74c807689173b6436d82af08ff087c0cf8289015a0f4c40d86c11e750dde1bb8b1c88f72c3c4d6804088db1a5c18243b59cb60ed41db88690ca10a0e72d87f10505093636d8eb7055e07742cc881b049911a60b5815e881b10345894463887a151222bc4bd120d0ebe26883ae833b2c740ce830709a9091e328861f0db611543be81dd048e3adc0cf87ef0512006c056847907a5114e3f7845680ef114c079807688af3adc0ee845482e7396c0b944559e520d82229ce99163a07743e880779cb601da1b0c207048e067c14480ad07a60a5c1b08f3b0c8d10fe32d843e889310ac5d38234887f1964197441795261c5a141c8fd10d20a0a20aced91056206a01dc42904a600ea205cf4f07c1100642085990c3e067c36d8289054f1df41e980ac83ff3adc0ff86db0efa0a9c0cf8289015a20641e94123801a048a12fc57904be0a921f5c773111e20820c6cf5503190a5e7aa829687c33d5424543d79ea606321e9cf53052d0f2e7988f3e87773944331419f9eb6067a0fbc86b03ed0ede435858a876b135c2c543b190d616321d7c4d70b1909be3fb826e85070a0c31e43a190163a921cdc3c312190d6634583588217042c58f4399959620d21c7c39b1631042605a810880eb008403a4389856608e21c2c8170d5a08e21bbc83b0ded0b3e16e83b7059d0d7e23b84691c8d0d662a0854284b3096424c435595d62c7a05cca8b10e60c8c05c883086a7210423b824f03ae17bc4754097812e366219bc3230a890cae1c78626864f26b41b1431f94661a7a110c2210a610c6e30d8152861b29d407c42fd935e0f640af400787ca001c2c942e1866e0a4a085c55d07fe143a036c4ab087e1114053846d036901a632a810b00da01a410642d980b61382135c0af04d62102031c063031d0b3e1e983ac85870e2458f42bd80b6119a15dc24f099909ae6bd824f0036075c13585ef097d0aa604c824884b3093c0eb85ee838b396c40b8757038a1bf412c417382e63a8a10dcf31043505265898149161d0a9e213821880ef077403b83950ace15a2152c57911690a7e2f5868e817326b405c424d9eb6093214ec6a114e21eb212fc25f05390a5e7ad84b2851b2c6443984fa826304c4200427385c22192134c89d05a5098e58780bd104901ae578806a84bf18bc463425d9d6e09143f7424d833e3d4c14484b30159091e2ce821906c23cea103cf2f040d) (ReplayFast.packedGroup 6 0x9ec01e855d059a003411c8855067e016c27184330e520afc18581690ba90da658f836f0a3e0da21b7c3ff163d0da658f855d0a1213c411c8a93163e0e0c1b4853916290da64398ad510aa29742344239935a10e411c416f95e21bcc3ef85f5161e07a40f18829078606bc0b78923123620a4432416f817a0d5c54983590a3e0d2c3608ae710aa07ac43985f70c260eb44d78601110e22ac47a88f311e203e44368ae313ae0fd4284842315aa097435a8a2110ae25c40b78441028e07921acc87311422bc430088290ccd0d5e43988a70c0226bc41484ea86ab1b0458a429d8c2a0a721a9c0f301ee0fe21a5caeb162d04762d6827b03d6147c293809f06e220b4368811c80ff0c2c03f81b086872c541ea8754868318544b9886086773abc26887e8865f2c4401b887e814b02941c34301963229f4180417d935e26941c940718a3e0ffc0388b1102fa0182180c5af06ad01065898b0f1026010217fc00f00220bec2c242d980d6147c0f583ff161a09ec25080a7028e1b943ec4061961a2c4413d806083d30e040f441b3853212440d9400d961a003400980c10a3104ae58f8b1d0256178a166caf1162d09f658787530e9d079e58e896f090d05060f3859e80df10a413d814100dd05fe0bf80c30cd1084e252827c81cb030c072409584aa0224587828b012a130c4ba844c8263006400f802100dd020e035827b163e157404186df086604c2041cb1f01060e04060807d0426089419d42ab8942051c1a5842c85472c7416682aa823b06c431c82a2814b029408e42d196320f0c0d8867f0066028a077ca9301dd0b1e17482dd0cc90ae63a382a78be60da214ec96d13460cba143c5150a660ffc2884279951a1172136c3a3162109162e781a1036e1ad4296422996261d0c09082f4840f107c18841e38cfe0c0417f852a8137026c0a2844083072c541f88d911af6223c05f884b03050776347838480d701ac58641a584022c4c69f84e50929060e10085b681cb0bec0c1804480c72c4413d803700c6039204fc51f0925026e04d809e814f1dac053828680d701ac58b414987fe0afa098c2c90615042e28f810a818b1df40624129962216bc1a1412795e22c5a07ecac703c503ae3578f4d08f21f844f882b8819302bc3c58840801315642638008818f34fc25d8b12818b0f5c32381a480032c5c1aa8b151632000401e8b1700d62c4c54680eb0de60524221877f07860b745c8838306ea2c3c58e881309620c5c40783510322031c0758b1905ba0f0c06283ad0649031e06480fd0ede275c2bf80c7044e0c1c3cb87950a8503f658b84ef1626118a064cb0f162616f409384ec80032c5c0358d3f1a560a445898b1109ca231c2f5814f151a03ac3798149163200047238dbb15e22bac76c877f07060dd45878cb71d5e2c7474c8813089213bc212884709a20c1c13788170c6e153415d84770c3e1b6c15780fd162e01ac5898b0f163a2c4454686f30892204c21283071d3232dc58c80eb15e20b7476c8aeb1052297424f834f01922c7458b87ff00d62c4c3798b190d422aec14e860908e9032623c8f2909a23abc7238b17163200046dd806b1a7e34ac1488b131622139446385eb108e09bc40b86370a9a165454686f30892204c21283071b220aec23b861f0db60864064839909aa1794653849881fb0d3c23c8129163a2c4434989c3034e2aec14e80fd0c120ddc0d941299e5208640cf8289015a0f4c3be86c11e7503267578e47097a241c75b81dd040e0f5c14480ad0816191c79d80c90db103ae0a48b1700d603ac587813106ea04a458e4131962e2bac58f40eb962e03ac5758b1e81d703ac58a412984f22c4a075cca70232052458b806b16262e441c183751d5e2c7474c8aeb09a209147578e47162e2c640008dbb00d6329c1528d3f053e205c31b84d10a9a2bac05e8d91023204a4098803d16262a4c72d86f315e20e2c4e1842710f63b641368cb909960714389861f0ca21b6c157827b01d611fc0ee8eb70fde08a473985ff1a5a25cc53881a708e623143d94245854e3b641228b1715d61b02122cf3b04f23ca47238b17163200046dd806b054a34fc14f88170c6e15342ca8d910252396c26581c50e26187c32882470db6091422942798d2e09e2153caf1162d0a6e1308d911c8e0a7c1c282a682532c5458b812915d62c7a13cc4ef0a2d09b60c3846c83970f5c0d2c40b06dd04a658c81490262129c3958129163204c401e866c8253069458e8b1700d62c4c09484ef113d04a658b8715161e05240d28b1d09a23a6458b806b1626139458c8131094e00f454983c317220b9405e83130472072c76c83ad0eba0f7409487c110aa1c3c3608f3b1e523abc7238b17163200046dd806b19721dcc69f829f102e18dc2a685951cb61d5c58780bd026207c41e18b13194e1c2447583530ca2187c13686db1d6e1df40ee859d0c8e063414480ad08160f9423c827908a104a60a48b9116320b9405e83c3047204c4253803d06260a6c0c881a5163a248c58b806b16262a4c53886a1157621544e1870f0251072e5788b16834b2c64098803d0c8504c658b806b029204c41a08b1f06ea2c4c5888b1d09de227a098cb1702622bac58f4131858e391c58b8b19000236ec0358d3f1a560a445898b1109ca231c2f58cb9108e09bc40b863702920b6476c8b9106ea)) (q (ReplayFast.packedGroup 6 0x4c04f888a807f2c340068b11005a1b3c0bd803f07f20c2c3198155026500fe01f8b0d059a0034588802d0d9e01840328b1c807f157458682cd07262c54586800d162200b401f817b0aba07ac14381d3028e09b2016c00d16222c3c01682fb0bbe07bc02a8b0d0a46020c58a405580aa2c742ae8099135a1cf424781b880ab01c42b98249162900b60068b11005a07bc0858b14809f0f2c0e580ad096608c41f0403f961a0f1c109402d801a2c3c5888197161a16b42e6805b0ebd0036006819709022c341668ed91b7601ac58b855d10aa147c24e83ff073203040a4825701760e041f4873106fe2c7474c8055162a36441f886610466042429b80e501860bec79d8a751516188c01688550516013c0958274805b2c3c65b89ad07de058c324896f00b616fc0db802d079a059c01f86691d5e134472d8e451af6068c1a385870a9a34ac1b4881704b6187c36d82b7040217ec37e85990a161a74091412b90aa058c32f815282473ca4722865108161fbc068833b08f20312060c1eb162901f62ae8b0d024601f2038c071161901f62ae8b0d06ea148c17f81be80e3030403e400d832e2c341668b170aba0b941e1800d00e20eac0618433025608b40b481eb1629065e58682cd162e157458c82e50786003403883ab018610cc095822d007607ac58a4071961a0b342ae800d162e0dd458e8b1503d600ec02a822d162216b42194061961a01ac13d814702f612840cd851f07fe0aac04f849d0aba01c4030819706162324044852503a507be319830b05922c52009c01306ea148c2ae81ef037d010e16388550c2a26b40218b171052010208ecb0d00d60472151c34b06c1063658986f3082d005e0088017054502b60c680ac833f067c056434393322372196c3dd06850906120832c84f309e458943a780d611b2031c06316190e0e2f0800086bb22c400042d385a600021a8c3bd00010056009801507020e6a194c3d10811026e04d8b0c864f112458941cf839e000216bc2d709bd00ee01d8b0c83d307a458642138aa6084a0bfc2fb02fd04a6094800080130a3c004431f8f962c3215dc3cf000107c618f800083bf01ac15d41c790a62c320d7c1af16190606301800082771d6c000410983d60d2c3a940f186520002077c407069616e205ac46102e502ce32e80008163042400040a183e22c32043c38308f9010658a81eb16261bc4409863f058e03d458c8a95161a010401d808712360e9a043c77f08f5010657880b5016202cc0c0843d161a171458986f110260bd458a8a9506ba18fc16380f5038603440798b190376010405980b1087a2c3458c85c515aa282c50c8473083a1c1c07880a1010e06e41f48326808303bc0208b0d007e2c641e1841d0e0e2c4413d813b031e077c35e82dd0d010106429830b072621944d7804081df02cc058843d03d602d407789d90a3e071c38240f196320f0c0dd885306161e0c07842c7962e2c6458980b5016202cc4098b0d087a06041e1803f135a151428b82c706a20c5a208c92302150cde43a833688173ca458c8e45090219443f7833b018a0a341e64409895a09fc28d40e981a609dc13f80e888031df4144c599033e0f4c056c0ad05110fe60f7830a87d30e0c23e43d7935e26441d643c19a822c4c035874c87673504589806b1af60982000c001161902b61a580ac80770d2c01d4149869605220b4c34b02d10d561a5835487532bac58f40838696020a095c34b025509f61a5827c818b0d2c062410b8696042a1d1c34b09ad0a6e1a5829a83970d2c0e5424d86960932123c34b048d07fe1a581fe87170d2c200418d869606320cfc34b033d0e1e1a5848a870b0d2c22a42c386960b0a1bbc34b08dd0dbe1a5849a86cb2bac58f433d86960ea206ec34b01b90cb63858b1e84cf0d2c13343198696223215fc34b057d07661a581d886270d2c3e442eb86961d8a171c34b10650b661a586c085530d2c2f1428586961cea12bc34b0f0908ce1a5840883f70d2c28741f986960fa20dfc34b0dbd06e61a581f881770d2c28440a986960cf2037c34b0ac5010e1968b1e80772c5458f855d00861864006816911b2000411c8855017607ec124803b082210cc1cd80e509ea01ba01dcb1f00862c540b4855d0472215405d81fb04920b9416c89c3094e0f0c01e831311b2186400084a30bc61d4c3948b1d099200ec054837f0616179c2e680e5078206e40df806f09e608ca054cb15163e1414054873d050a0aa2124c413059107ee58784a707860b9400088d916262a542e588e508b6147c03740bb8aba2c5425383c305ca1864000827b11b2128c05e83ad07ba00ec3b64043962e2bc458f83ff163e0ddc1bf83830aba003442a8b1506de08e458b8b110dd205a400084a305ca0f0c28f849f07320cf443e80b712d218ac29b896f12ea0c640a0830b0bce0b440218b1f061606ec04c8a8b1622157458b87010c361cc427183f505c606fc1244043961e02ec12b82db05d606d40fd804306c90dde58f855d02910dbe58f855d162e2c742f183750822104c578839a8293052458f4369852202fc4254169963e0da42ae823902d22c4453a8375163a0e0c54588551622157458b88730c021ba445688f511e60e644b4815f12e20e34573870286d32c7c2ae82cd001a0b941e183ab01861f220b4cb1f06d22c4c253817b1516) (q (ReplayFast.packedGroup 6 0x1b4420f86be809b1db408e80cd16220074026832f03a200dc255812500f103963d5834f005902b645c8b16810b0b7c588408396222c3443686d10062018202ec24f00361f6202bc2d9162900ae58985cb10260bd2005c829000201ac5898a931b7617d465c8773005618c435a80fd11d62c5c04280010fbe3ca40938ed901063a647578b1d09a2002c6dd806b162617d465c8773005618c469f84af15261ad407e826f102e0e242a68595161e2c340e48b15017a21cc379854f15c62b9c0788601135e18d402d810705b60444089857f10aa10bc23881bd0bee03cc1e680b30902396c199861f0db60e1410c833b033e1fbc1e986510efa391479d83c309620ac421b83ad07fa19fa015c85501062c7402e89af000201ac589887306b603940418b1d000201ac589808510e617dc1838b150bea32e43b9888f162e1f7c79488551d5e134405681271db23a646dd84811cb62b5429c83e31e7609744d7802b015a020c58e8b1500d62c4c00088730bee0c1c29c885515aa0f8c12e89a1135e2c342fa8b0f017a082c58b8ae715c62a4c02d85c90e7211c416a8963020618440a686cb036e089c3fd83f680571e9c02b86830c3e161c36d854d056e1df41448609005503962fb8307162a2c5c05686f306aa07ac054813d10da0fa4072413d90aa020c58e806b1626000444d828507c6097202ec12701062c7475784d11db2017436d861f02790176586800100d62c4c2fa8b0f162a02f402e805b020e044408987e1162e00040418b1d010a01ac5898b15024e17d465c8773111e1f7c7948eaf09a23b6474c8dbb0902396c34185870a9a165410c819f07a61df41618f3a827b2c540358001162617d465c8773015a02140418e991b762c5c69f8b0d053e205c0b7825a80bb021458a8127000201ac58985f519721dcc4478b170fbe3ca442a8eaf10e6020c58e84d11db22a4c74c8dbb0902396c3d3833f00ae1824341861f0056161c36d854d056e08640cf83d30efa0b0c79d405780d6000458985f519721dcc0938b0d161e02f443985f71526020c74c8dbb1a7e18d414f881704b6229c450831d07d20b4a015c9a1135e2c54586800100d62c4c2fa8b0f017a2c5c0428ae710e617dc0418b1d15c61bcc5498f4b1e9a0f3423c85931482044c015805700ba01e440387dd00b618d42b2841902ea27dc2a38a6512ae03964518268801701ac69f800a81af3cec20040ad91722c5a042c06b1626021458785f5000102160728b1501062c7406b8b11010a01ac58b8b1315260dec00088730bee2b8c059813d01ae02b41f48083010a06040418b1d156a2c440358b13162e02cc00088730bee0c1c57187ff0dba07e43d0883904ba1be457387b8827b18940db86cb135626841fb40ad82162c52042c08502162c52042c083163a01ac5898b1701ae02cc00088730bee0c1c5888a75152613447578b0d024e02f476c8d3f1a560a4446984b50ffe046474c8dbb07d217d458a8ae71972364414f81df102e0e2419983b50c3e1b6c15b813d10aa2c5c58887ff00d62c4c36e80b301062c740008a0714360214056896902a221840c089a102b104f679d813302e60cec40d859d009e0b142b483c90ac20d74195413380d62c4c58884e51a5636ec69f8ca70931035e072806b162e035c0c68b13162a0724000887301062c7457186f315262c3405e81f115ce153c1ff80f10c6a180402d89af020e029c16d40fd962e01ac58986f31a7e2c34260877081e3000447a88f301e20d143eb829301f9035e000806b1626039443985f7162e020c5718a93161a02f42fa8855162a2b9c09980d711ea23cc078810b163a182407a800104162c5c571806b16261bcc58680bd0e560e041bf83e903022ad43eb84a1100e050c02d856506e61d440ba81950a8e04f43088573057a06c20a1c3ff0a5e0fa41bf872b161a05fc18585bb0f320b5c4548237047a0bf408240d7800221cc58a8083163a01ac58985f7060e2a4c58686350c02169c02d817f02860c2c1f48633038207d40c0847105ae184406b414390aa2c740358b1300022c340be82f9091e171c133885f07c6073c238413380d62c4c0418b1d0002082c4398b1510aa17d42fb830715262c343d38625036e0c8c2a483ff0942016c2e489af047220f43d8817f073e050c2228a510a5e0e440e783de81cb1c5458b40db83662c3a041cb17010622e2060c3b703ee134447f40ad80d62c4c00088f5150e0782052c6191db1020e58b800100d62c4c3798873024e0dd458683bf0bea2c3c41480830f3a21b416f8b15083a0df41b78029004a19b2045cb1100d62c4c000815b152621cc1d289d906ed020e1bb8b1480e3126458a4065962a364435c4017963a019428e8829002e2c4458b83750dd201c453a886d03f62c52038c1af1631019645c8b1680c72c341df837500e62a2c40e4061961a107443f40179052005a02ac6fb0511005e00b8055163a14741ba8b1503f6276458b8b0d041e01ac58986f301f2107443982df080e10142f383bf011609ec01f814700c6036a02ac8b9162d005e00b8365162d005e5868001163a14f458c801700aa2c340008379163901564148b19161a07cc58b8af10b5100fe58e808b0a460dd41df80a4806b04fc1108140805b07ac33c4013806a0b24185400d80d62c34166800d162200b405e86cf007e) (ReplayFast.packedGroup 6 0x19442ca88fd0c3e1b6c3be82890fc2044c029810d135e016c29d400780562c440a38b0d04f602b428f8b1503d6001c1e1877f003200f4258800b0146063c03387d8800f215400b84d11d5e00ac5888b15002202b416c8f3b03d63b646dd800f1a7e103c5868b191c8a21cc1a38049015a36ec0078d3f081e39141a38b1910e62154573801709a23abc008802b1622028458a82d91e763b6458680bd1e52046454681a907b20ee41df8e99000e003c1524007853e205c31b854d0b2a20a4571876100ba00dc06f80d1104611dc4d689a10c3e1b6c3be82890dfe001c147805e80bb02b46dd800f1a7e0a7c40b8e99081e39141a38b1910aa005c2688eaf162a0b6479d8ed9161a1d8401b858308ee153430f85950db61df414483cd08f2098c4d683628093002c2fa85f906f232e474c87731052006a01bcb1507e21bf400b820b10aa1bcc0078d91151a01946bd803719720e9c38b89ad06c60cda01bcca7012d00ae58a8011015a0b6479d851f03d63b646dd8b0d017a3ca4379800f1a7e005c272802b02b60c3430989d913ae3a64757806f114a134456a84bf1972223c3b9829f0d06205c00c8e45051a18dc2a6859500360f6407582890efa1b6c30f847711d6329c384402b9052391c0568b0d16321dfc72d8dbb001e34fc0008d7b04c2212c40b87570f9a18dc1e180bd0a1a215400b84d11d5e2c5400882d91e763b6479486f3151a0eac3ae83ad0dde021c1ee8e990a9a165401587731972204c38b8363084a0e2a015c0ad16322c34194800f1a7e00046bd82611096205c72d8e470f9a2c540f58f2900ca0a6c1268f4b1e9a0f9406884d90ad9006e0078d3f053e205c72d800b049a35ec0324019815a2c54586877f02dd0046379800f1a7e02b46c88b15151a005c58689c3084e1f7c5788b191c8e000476c83c30efe1f346bd80bd1cb60fc40f582611b76212c40b863700223abc2688ae710aa143400c8877034e2b8c0318073075a3a64043854d0036204c22c802b0b9604040c582e10481006e65c87730bf601940e2861f070e01dc3bd80c704f6005c2688eaf162a3b64586835f0ca2187c1c3833b0fde093c00d802c80332c6405686f31c8e0004008800f084e20a45868b19078602f40008b11007a09ec0768d2d0522005c2688eaf1c8e1dfc72d8dbb1a7e35ec130884b102e1d5c3e68637162a07ac76c83ab0dde021c74c854d0a3e0174420861f070e0cec3f7865100ca1dcc4638cb906c60f6a008c0ad161a1dfc72d8dbb001e34fc6bd82611096205c3ab87cd0c6e2c541f881e91db2109c6c88a8d002e0ba433f81a710522c44696853d1d5e3a6426886810a9a32e43b988470bf6019413586510c3e075c19d8386801f02b428f8b17162a2c34056806b0c4220a40f58af1006e2c6419483c3001e0d3c16e8079095200e406180330daa1a140d681ab06920b2c125852704ee1efa007c0ad15e236ec0358d7b161a2c544148037163200540228d2b052202fc42588171c8e005c0f584d11d5e3b643108d9107e2068c72d83890eae00640248829015a2c545788855161a00dc58c83c3002a16c45468017001e0044061803305ce23041eb8317010e1c3c03f88130b960d8c1a9842080ff2c3401b8b1900662bc41e182e7062e2a3441480ad162a01ac0f5885501860f5c387823f1d32005c00a8011001e230404383ad0c42006472d8dbb1af601146958291017e212c40b8e470f9a0ca42688eaf1db20b0c79d8b0f197202541ee8201036a094c03282d10e6a10d4126404986260bac1858e990282153412a86c90fc2210430f838706761fbc32886c700c900e658c82dd0786005419481eb0da20c4c054830b0a6e050404986ed062e0b3c06980cf0d55006641480ad162a07ac42a8b0d16320f0c00a8329151a006403f81ab0092030c17383d7075a00e41b3836d11da239452d872d0b960c3c1968b0e809320a40568b1503d6215400b8b0d0da20c4c05488a506162b540e080490636145a03fc1eb00fe1b4418985b3061501fe1738850808b2c6403581eb04f60dc4171838f09620b440e380c302f201142934037962a2c34056806b0c4220a403f8019003a039404f827b028e0b8c0e6803702f2066406640e5815a01ac58a807f161a188458880cd94ea20a40568b1503d6005c10586f3161a2154439886d061a02a445289d715aa0334024c01d161e0a2c05e82db00910216586837905522c444ec830c80ff20a40568b1500d607ac586887300fe3a641bc8085055101fe3ef8f2900fe00843f0824f002e20a40568b1500d62bc42688eaf1b763b641618f3b1af636441f881a3161a03943ef8f2910e601fc01087e1105202b458a806b15e2005c10584d11d5e36ec76c86f305863cec6bd8d9107e2068c586811d162234ac18682df13ae02a41b4881705661b1c03285830a9a1654144877d0db6187c23b8e450ed2033458740e59cb617d40b78cb91c8a223c1a380bf0b0e212c2a688170b2a096c02a40cd854e186c0a9407f905202b458a806b03d62b8c57386f305862c343108a8d0a4e06d43ec84290502070c58881350df21c7439187450342213418481e5121621cc4d088ee80f32c641e1834f162a01ac28f862103d61eac07288bf085209dc13f8735028201d429b85330f7e03a418a8685055a01fa03acb190a3e2c540f580bb00ea)))) (q (q (ReplayFast.packedGroup 6 0x1c589806b1af60ecc6a08017161a3abc2688b1507e207ac01b80990c3618446c8884b161e32e440b80bd0516090c1f584031e7601940ee8e5b01720ed400d87df061a037c3bd8f2913b2021444c8595057e004c74c8e45048d00de45c8b15002e29d45e38829006e00f445c8dbb000e0f041d98b1300d6212c40b8725162a005c2688eaf15e23b644148d7b1a822c345878cb904c602f43bf83eb0e66099472280651d3218dc23b80310c3e1b6c15787df00873ca416187e101ad00f600788b91b76001c1d98b1300d6212c40b8b1503d6005c49084d11d5e2bc476c8bc7105235ec1e08d41161a396c1c487df061a3ca44ec82c3010a02a479d8e9915aa0c6c39e854d10c22c3c65c89af0b2a25cc05e828b07d61b9c032870d015e015201bc15310da02a200dc3bb002e13447578af11db22f1c4148007162601ac72d83b505061f7c30f8f290db602142ca83851d32006a018c47702d900be75780c0805735ec0324025814200942ad806b03d62c4413d804c801f20a445c8af1000e2c4c035800f19722c3c58680fb005602f41ec8031001e03ec017403181de0cf41c989d90c72027c588830c805f005c57888b909a23abc1bf8381000e2c4c28f8b0d161e02f465c802b0e663a643bf8e4500b20f646dd8ed910e61f7c42a802f14ea0c3414683f5037616ac40484db119a232c2eb87ed006221b456a806e8063005c043800716262c344b48307071a009458a402f87662c4c0358d7b1a8232e41f5868f102e1ab431b854d1e52165428f8b0d162234b402b81d504f6051c0bb88471e7601a40c983f3052a1f8401b402b91722bc46dd800707662c4c0358d7b1a820fac34788171db2005c5868e5b03ba1f7c2408f29005622e40038b1300d61f7c28f8f2909020ecc6bd8af11b76077434788171db229d4186886d07ea06ec2d5802f11721f7c53a886d0a3e21cc5458af1161a02f4573801707862154018808707020c2c1fc81e3027e01bc1ab83d706b2110456a88c302be25a42278a4311e623d40b38971117a1c0c0b28718806309cc0ec402f805e396c72287571b7635ec00b83751d5e3a6426883b704b6165430f86db05460cec3f7865100c900be0fd8b1480572c4469685b103aa027c4238e4501060fcc14a87570ca223f41d7859500560dd47578e9909a21fbc30f833b04b20e12015c51f03f62c52007c0fb001e2c5445c89d700220c32014c30b06250096035809f0b5a0b8a008c007162601ac5868b11013e0b8c018806101f1003e45c8007162601ac0078b11002e11c40dd8b0d013e0b8c58a400f802e11c4325400780222c5c00b8007161e13bc000820b001e204c3798a8d004a0a643a38836804b001c5878b17001e1a5a00dc0b5067500460038b0f015a2c5458681eb0a3e18840088b190786006c00b800f000e2c3c0088043015a2c5c34b8a8d0de611642e58813084a0c9c58a81eb060e21544d682d507de036c242896706c6282c44086530819006e588827b0cf6051c1f384b1007a063c35e82e90d0100460078007162e005c008820b00332c3c40985cb0d2e26b432580da80232c4458a80ad0a3e07ac586879f000e2c3c0568b1710261bcc28f8b1503d6003c54680170b9621cc34b802901761b440dd89ad0416036a003cb17015a36ec0078d3f081e2bc4586801900161dfc7228347162a001c17682f30b760cc41ec80110056005c26882e91db202f479486f302323644546851f03d20b6401286391e7602ec09f85370a6600a465c8263020e1dcc00d8111053e077c04587e1102e160c74c813308ee115c1d1401b8142006a014c7170a8a054c30a832280370444266401980222bc4003802b0902005c2688eaf1db202b46dd8f290de6003c69f840f1b222c545868d7b07e207ac28f81e905b2006413088bb1e76391440b83470c6e00bc01280bb003626b465c877300ca18ec0608595005239140568b1503d63b6400b815b051a021423c804880532c4413d876d044a00a200dc0ad162a07ac008851f0de62bc4003802b03d2009405d8ad5005e36ec0078d3f081e0064722834705b23cec42a801709a23abc1748ed9161a02f454688230e7a02640148b111a5613940ad830d0522231c04286d7114a3a641ce862b0036165c19881030469012674c80378b120a22014c0ad162a07ac28f80bb0a6614dc58680bd151a005c13d814701421db433d806d04a2045c10e83d50d12043c198812a804b0ba4586886d0da200a416f841d004a19b2017cb15002202b416c8f3b15e2001c015801903d2147c0f5848105d23b646dd8b0d017a1bcc0078113005e391469f840f068e35ec1308d91162a0fc445d88170c6e005c2688eaf1e522c344d789ad0d5e32e472d87730eae019406086510b2a23f430f86db0efa16740cf82970c8e0cec3f783a11d3200dc1e4402f805e2b5400b820b10aa1bcc0078a8d016e026402488130e2e172c30a83370636119a024c85515aa0f8c001800f015a2c545468017161a098c190825d00b60c1c08686b502ce08ea017c0bb10da1b4401482df083a00bc336403786f2031c3bd402b802e134475782e91db202b46dd8b0d017a3ca40078d3f1b222c5458c8e4700021dfc04881c71af6396c3408407027e0fc428f82d904c232e404d80bb042222ec79d877304aa089410e881700ca07743648757076a) (q (ReplayFast.packedGroup 6 0x15741bf851f03f208542ed401d84360b6479d859d009d00660858b14801300241788013163a2c542ae8b170aa2007400080190215007600e8009162e0bc40098b1d0aba154458988130de62a3458a8b0d03d6147c0fc810b114a0e041bf8035003f0e642f385db0cd60c9c3e9401d8aba0bc424b8b15000a2c345a983b9078e00740098b1d161a0f0c58c82f1162e15742a88009162a0064085401d83d6042428f81f9021614dc3768381165205040148277008e00b200ccb13162e00640e0814f006e2c4200ccb1709de082c5898813162a0c1415c85c316222c4c1ff8a8d01ba2c74395837f07022c5c3798b0d099e10640ae801f05de19dc185400985e2157458b8b0d161e02f4578872f0c0e06a41e384970aba2c540848b0f00120f6458680bd003a098c002801880432c6442181db01a2039c0908030803b07ac58a4019965209f408d8051036a04e4185401381ba2c52002c51f000a08cc58a40059e762c5400e802100321f8479486191db2008c07f824f1b76004c0058d7b001a34fc13083ff014e2c44695868f102e396c0028cb9034a216c0ee80251d320ccc1d885950b322c740f58eaf0076187c36d8122800b003400c83ff014e2c445898b170dba204c002818d162d00163228013001a009458e80050aba2c5c0db83070c2a26b458985f510aa0e6434b804105aa25aa009c51f00320ffc1558012806f2c4c58b88130de60bc4586837506fe1cac1858b1d0bce06ec33484ef1516016c19a8470803f07d43cc4013962a0034588801316262c5c379801f151a10aa00fc0191e52186476c855d161a3abc00e802301fe00f418f8e991b76003469f8b111a560a4446984b50ed239141a3829f102e18dc2a685950c0e0fa401b8b1309ca2c5c3798005003e364418f8e99161a186430383e90aba1da47228b11006e04640068d2b0522234c58984e5162e1bcc69f8ed9000a36ec19d803f16262c5c409802b135900fe65c884711d6115c6538070803f007c36d861f08ee23ac4238cb9135a00fa00fc0191e52007401087e104322c3430c803d0c0e0dfc1ec801307fe00345898b170de603145468f3b058214e4232845f01760574115822f0b761064409801e807f204c015403d962200dc009800d162615741ff8b170de600145878813162a07ec1f48279005626b201bc03f1619004e02d8b1100320ffc0068b130aba2c3417880130c3200942e588d5119a2c7458780bd0ed20f640d4872f06860f1c1818b1503220024083846b022a111c084865680632c64421812d16262c442ab81a10b5e08a440187fd0a7e205448881fd122a22444b88430805f2c4436e8b110ffe155a015c8970fb5006600c802b001a2c4c54a88550aba2c3400c8239004a2c7430c8005162e1dfc587802f0312247446c83630e022c42015c03b03d62c5200cc025163a0034589855d161a2c644218b15003200c4015800d162e009458e861900322c645898005031200bc42a855d161a181c17b830b01b205741cc86ba8063002c0f58855152a0b6443985f713861e6c18383ff0152147c35284110f9e278c39b402f96262a5458789ad1026172c34b82990bba11ea00ccb15004a2c740068b13000a2c5c00c8d7b157604a405981b70822060200cc0251d3239146dd800d163a0a9469f829f102e2c4c58884e51a56329c13888eb08ee12d41a38637003a008c07f80311b222c5458c88110c323b64127802f004a2c5c0068b1d16262c4458c88430c32157458682f10056215454a8189003202f430383d9010e0d0c18083990196270c4658826805f396c32887ef091212e41e486db0ad60abc10f82d907e2396c58984e5004a3a6458e8d3f1db236ec58b8b0d1e7606242fa8415003232e40278119040500ae16c8b14804b2c5c015800f1632009458a402b8c3215741ba8b0d077e0bfc015879d05f20ffc18c402b961e00345898b1503d6236c03e4025961a07ac578882906ea0ddc1428015080e101427c88c0803f2c3c028810480272c6424f87aa8023003c0088b0f161a2bc405e88291172005c58c80010786147c0098087162a07ac12a8141038e0f5c00380951625004e07783ab0cfe07cc0404011804a0ea400780010a3e2c640038b1300262c4437481c3002e2c3458a82d904aa07ac0a088e10e6a071c008841d00f201d40c38ad515160c6c42a89ad07ea05ac527817080232c6458a800104aa147c5868141038e07ac09a8735002209fc13b808907862c44010801f002e04bc2838209062e00ac254841b017614cc29b87d50156054c08f86c28057391c5868b190f9a36ec00080070766212c40b8637162a095428f8141038e1cd416c8f3b002209fc13b8b131d5e3ca41e183950386005c03c831100ea396c0c38191056a2b54299853715160c6c42a87570a963a641b5820502ce00bc76c859510520e2a012c3a9001e000428f8b0d16320f0c0098b110dd229c458a825503d605044708735026a071c21d8435026d006e1068b71042d004e00788b90a3e2c3458c83c3161a000413d80891632051c32a80e0802307ac098400f802e082c3ef8b15000e2c4c0358b0d001e16c472280571e7622e428f8dbb076635ec111868f102e1ab45888af11db22f1c4148017004a00441078e5b1d5e29545258a5b1d321344071802b0499003e00788b91b762bc476c8bc71052) (ReplayFast.packedGroup 5 0xd1c2c3854d00121b6c15780190e562c4469584e5034a211c32884890fde0f2419d8569058a0072002c51f003e00d41ba8b1d004e004c0148b13162e0014059801b060e00041ff83e916220bc400481850aba2c341e2899b133a06a4587881300422c4c4098b110ffe02cc0008b1d01ea06040158ab5136219ac1b983ed0f021be2010c0d515aa2b1c56880bb06e607b401082f4803f006c013801300522c4c58b800501660ffc01a8375163a0fa400f800906a22eb4241819c804310fc2ba401b804e2c440028001002600a45898009030a29d415d400580363ca401a8375163a134474c83e9002600a469f80271a560a445898b1109ca231c2f5801f1db23abc0048185162a00142ae8dbb162e2c346bd873503f208cc1cc86ad0d1e10a410e82251e76205c001826300ca160c2a68595004232dc42384890776032430f86db00460cec0168307152a1c5a011cf290efa167406283410799008605e83d90095006e01a8375163a0fa40138b11003e004c0148b1305e200240c28b15000a2c5c5868031161e098c0d4877f163229f4010801b0a5e2aec320401b963a210c0ed8b110012061458b8b0d0862079c0b084dd060e00bc2ab808d00460a0400d4031804e004c0148b1316222c5c01a83e906ea00240c28813163a00c407980f5005626b2018cb17004e00d41f48375162200240c2801300522c4c409889700622c7400f8b150aba2c3428f83990e6a008c06a4031963a13bc09d8030806b042c58a4031962202c42e88382804f002458a872b0215007e00f800100260bc458a81eb00fa2c74004807b029600a45898185000a157458b8b0d07fe0e6408588a5028a051c1bf830b162202cc2f380270ffe1be419c87450e8200c406a864d03020a744d887d680632c3c1ec87c2803f004c1788b1503d601f458e800900f600142ae8b0d07fe0e6428f810b114a051c1bf830b1622179c0138031162a042c1bf838107fe07ac00982f100fa2c742ae88a500522c4c0048185162e2c341ec8397161e204c546801e80630eb401a8009030a004c0148b13162e204c44b84c5006100d6587808f020d00c658e83070c9a0fbc46b402d962a157458684571c8a08e4242402985e2002458a8b17013a2c740f5807c804703dc34e824480272bc458b400987fe004c58e84d11d5e002458a800b03d600ec74c8dbb1af6003469f826116262c642fa8cb90ee61a3c40b825b0c3e396c25b8e45068e12042c3854d161a2c3c08c8b1715e23b6436d82af0046139403286510fde0cec00e82c50ad20f242448ca70541008e00c8b0d0012002c588827b162a003458981eb00762c642fa8b0f03d2))) (q (ReplayFast.packedGroup 4 0xf0c1d6832500020032008c0071625003628f8685001701e425480388003001458b800f0001002658b8005001e2c62001cb15000620a47578005002e13446dd800d0766002c4258817004a3a646bd8d41194e097c03283330c3e0f041c4854d1b222c4c00481eb07e2396c58b8af11db20044586800f10aa109c58c8e47070e01dc328833b0ef61fbc1a685ff135a22941b140039052001400b84d1004a3a64757800d078236ec1d9800b1096205c1c4854d1af6350412f80650666187c58b8af11db21b6c1578e5b0022010c16c80031e76091c0078e46801b0014003400990522c340028b17001e2c641e18dbb1c8e001c1e0834707663504545800b03d60fc40128e991af6396c5788ed90022005c00a800d0026006469583fb0da2101c2028b9510fa002479d82e70d0a0e6c7578cb7135a0d9c1f484d110aa3644425818307d6211c472836300ca16fc0ab81ff049900660028b17001e2c645868af1002a001c5898b950089004e0028b17001e2c6458680070b622c4a006c005162e003c0058b0f00132c3405e8b19162e2bc400a83c30da22e5419482e700661a141d683dd04a61cd420d8206800b02940028025163a13447578b15001607ac01d8e991b7635ec0068d3f04c22c6458985f519721a3c40b825b0c3e396c2408e45096e) (q (ReplayFast.packedGroup 1 0x2c5c00780010a3e2c34061800300120b7458b800515e2001c589800b16290036414800d000a003c58b400d800a004458a800300120b7458b8af1161a) (ReplayFast.packedGroup 0 0x162e22e40068829000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000808000004000001000000000000020084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000808000004000001000000000000020084000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000808000004000001000000000000020084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 156, 182, 207, 215, 231, 235, 251] 0x800088000808000004000001000000000000020084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
