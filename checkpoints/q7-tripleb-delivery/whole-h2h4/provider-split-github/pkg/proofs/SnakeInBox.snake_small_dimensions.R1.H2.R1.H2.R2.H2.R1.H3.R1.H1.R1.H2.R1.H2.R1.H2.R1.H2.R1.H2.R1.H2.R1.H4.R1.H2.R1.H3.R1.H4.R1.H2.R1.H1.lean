import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1822844e899) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xc3d802fe)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d639471863)) (.fork (leaf 0x1762744d88b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0xdfdb836e)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ce2bc53827) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0xd2d9e33a)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de39c638a7)) (.fork (leaf 0x14227c4b81f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1622bc56891) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x12a824)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f636c6989b)) (.fork (leaf 0x340580a012223846010) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19416825)) (.fork (leaf 0x1722dc53897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xcb58f240)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1422744a81d) (leaf 0x13683c))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1de39c678c7)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x1288a0)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1722644b889) (leaf 0x133836))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762bc568ab) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12581a)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xbc5712e0)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xa21342580d) (leaf 0x6a054)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x12c8a8)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23646a899)) (.fork (leaf 0x16224447889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14e29451883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xc758730c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x17627c4d81b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1de3ac578ab)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0xe2dbe37a)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45a839) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1622a452889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xd65a5348)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11b806)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x1488e0))) (.fork (.fork (leaf 0x13623445883) (leaf 0x12b826)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xcf597242)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13783e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1d239c728e3)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x2022043e841) (leaf 0xe7dc838e)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023846c8d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62b45588b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xdcdb2362)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4e891) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc59893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0xf75e725a)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c22844e891) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11f88e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1de39c578a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba372)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e2644b893) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba16c2684b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15229c52889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd4da2246)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17e2844f81f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb5563234)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x15226444809) (leaf 0xeddd4254)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f84e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xcd593242)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13a2544681d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1be36c678cb)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0xe6dc6250)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2ec5589b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762b4558a3) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xdbdb035e)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11d80a)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a224446889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63ac6586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x120890)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2744d895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ba354668c5)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5388f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0xe3dc037e)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1722d44c839) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1d22c454889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xd85a9248)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb956b236)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5602c)) (.fork (leaf 0x1822c456891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19623c45883) (leaf 0xf15db256)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2744a893) (leaf 0x131832))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xd159b244)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239c53867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xb155b2b4)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1468dc))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xe9dcc252)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0xdedb624c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1822844f899) (leaf 0x13c848))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11e88c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x1722d459895) (leaf 0x14b866))) (.fork (.fork (leaf 0x15e2444788b) (leaf 0xf95eb25a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4788b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1422744c821) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xc4d82302)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b4558a5) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0xe05b9370)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744a815) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xda19426845)) (.fork (leaf 0x1822e45b8a9) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x123896)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1be2844f88f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xb4561234)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622bc56831) (leaf 0x1478de))) (.fork (.fork (leaf 0x15224444809) (leaf 0xecdd2254)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 17 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2dc59897) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x121812)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1a233c668cb)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1458da))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe65c5250)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644a889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2ec5989b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x142854))) (.fork (.fork (leaf 0x102175) (leaf 0xdb5af24a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xbd5732e4)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x72064)) (.fork (leaf 0x16e2d459893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0xf45e1258)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 12 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b23544c859)) (.fork (leaf 0x14224446889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d638c6586b)) (.fork (leaf 0x15629c51883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xc8589310)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1722dc5a8b3)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148689288))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0xe35bf37c)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20238440861)) (.fork (leaf 0x1722d454839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d22a452889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x124898)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xb8569236)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x13623c45883) (leaf 0xf05d9256)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 18 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x10a16f) (leaf 0x122894)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c638a7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1de3ac738e3)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x2023f47d8f5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d693524))) (.fork (.fork (leaf 0x20220430841) (leaf 0x1298a2)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d88b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762cc5583b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0xdd5b3364)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc157b2f4)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x11620c05803)) (.fork (leaf 0x10f1b3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0xf85e925a)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1822844e821) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xc6d8623e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45a8ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x146685508))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0xe25bd24e)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722a453889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd5da4246)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17e27c4d897) (leaf 0x139842))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb6565234)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c457891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xee5d53a8)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 17 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a626c49883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ca2d452825) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xce595242)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1b235c6a8d3)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0xe75c738c)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2ec5583b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762b45588b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xdc5b1360)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xbf57723a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1762d459833) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x12d82a)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a228448889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xca58d240)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea39462865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1ea3946a8c5)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c45788f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x102a03) (leaf 0xe45c1380)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x17e2f45d83b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xd95ab248)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xba56d236)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x5a034)) (.fork (leaf 0x1e22c456891) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf25dd256)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140850))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd1d9c336)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14227c4b88f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xb255d2b8)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1622bc568a9) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x14624c41803) (leaf 0xeadce252)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1762744d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x10aa13) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0xdf5b736c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1822844f891) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xc357f23c)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12222408809)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x12e8ac)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x19222424809)) (.fork (leaf 0x1ea2d459895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1c22844e899) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xc4581300)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15a2ac5288d) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x20230440841)) (.fork (leaf 0x1722dc5a839) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x123816)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de39c53867)) (.fork (leaf 0x17e2844f88f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11a804)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14785e))) (.fork (.fork (leaf 0x13224444809) (leaf 0x12a8a4)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f636c6985b)) (.fork (leaf 0x13625449883) (leaf 0x130830))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xcbd9031e)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17a2844e88d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e2bc5582f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0xe5dc4250)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1b22644b889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62f45d83b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2b45588b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12589a)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xbcd722e2)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0x6b056)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0xf3de0258)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23646a899)) (.fork (leaf 0x1a224447889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16629451883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3a472865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1f63ac5d8ab)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0xe35bf24e)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722a452889) (leaf 0x141852))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x124818)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xb7d68236)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x85)) (.fork (leaf 0x1822c4568a9) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19623445883) (leaf 0x12b8a6)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x108a0f) (leaf 0x122814)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1378be))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1da3ac728e3)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2022043c841) (leaf 0x129822)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d893) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762cc5589b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023c4688b1)) (.fork (leaf 0x1762bc558a3) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xdd5b324a)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1822844f89d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0xf7de825a)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23646b899)) (.fork (leaf 0x19e27c4780f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x1722d452895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14227448821) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xc658523e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x12781e)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x132834))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd55a3246)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xb5d64234)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc54831) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19226444809) (leaf 0xee5d5254)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16626c49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x620bc1682b)) (.fork (leaf 0x16e29c4b837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2b452825) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xcdd94242)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0xe75c7250)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xdc5b124a)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a473869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11d88a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xde17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0xf5de4258)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16228448889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xc9d8c240)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1da394628a5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1da394668c5)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622bc5382f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0xe45c124e)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45a839) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d22e454889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xd8daa248)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb9d6c236)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5702e)) (.fork (leaf 0x1822c456831) (leaf 0x149862))) (.fork (.fork (leaf 0x19626c45883) (leaf 0xf1ddc256)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xd1d9c244)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14227c4d897) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xb1d5c2b6)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xea5cd252)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10415f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762ac4d83b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x143856))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0xdf5b724c)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1c22844f899) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x12e82c)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 13 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b859)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb615429813) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a895) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1822844e891) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11f80e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d639c71863)) (.fork (leaf 0x17627c4d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622b44682d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0xe0dba24c)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xea1942a845)) (.fork (leaf 0x1822e45b899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da394668ad)) (.fork (leaf 0x1101a7) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd45a1246)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xb4d62234)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c4578a9) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19224444809) (leaf 0xed5d3254)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f636c6585b)) (.fork (leaf 0x13625c49883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde19c17827)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x121892)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da3ac668cb)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0xe65c5388)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1722644a889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c4778b1)) (.fork (leaf 0x15e2b45582b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xdbdb024a)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xbdd742e6)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x79072)) (.fork (leaf 0x16e2d459833) (leaf 0x14a864))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0xf4de2258)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be3746d85b)) (.fork (leaf 0x16224446889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d638c5586b)) (.fork (leaf 0x16629c51883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x120810)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239462865)) (.fork (leaf 0x1422744d895) (leaf 0x114621440))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec5b8b3)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148689510))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0xe3dc024e)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45a899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722c454889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xd7da8248)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e25c4781f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xb8d6a236)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x87)) (.fork (leaf 0x1622b454831) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x15623c45883) (leaf 0xf0dda256)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x10c16f) (leaf 0xd0d9a244)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c63867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xb0d5a2b2)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14685c))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xe95cb252)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d639c728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x134838))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x12681c)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227c4e821) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11e80c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x1722d4598a5) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x13e2444788b) (leaf 0xf8dea25a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c4c859)) (.fork (leaf 0x14224447889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1c22844e821) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xc758723e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822f45a89d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144858))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0xe2dbe24e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xba16c2a853)) (.fork (leaf 0x1822e45a899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1d22a453889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd5da4346)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xb6d66234)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c457891) (leaf 0x148860))) (.fork (.fork (leaf 0x11e23445883) (leaf 0xeedd63aa)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xced96242)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1de3a473867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be36c6b8d3)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x10d1fb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe7dc8250)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xdcdb224a)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4e899) (leaf 0x128649276))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xcad8e240)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca31452865)) (.fork (leaf 0x1ba2844e895) (leaf 0x115623444))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1be35c678c7)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622bc4782f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x104a07) (leaf 0x128820)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xd9dac248)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d239c72869)) (.fork (leaf 0x17e27c4781f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xbbd702de)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5b036)) (.fork (leaf 0x1622b448831) (leaf 0x159eac292))) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x12c828)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722dc5a899) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xd259d338)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce38c53867)) (.fork (leaf 0x17e2844f897) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb2d5e2ba)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c4578ad) (leaf 0x15069928c))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xeb5cf252)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62744d893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0xdfdb824c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1c22844f891) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xc357f2fc)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x1322240c809)) (.fork (leaf 0x16a2cc52895) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0xfadee25c)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24f42c641c5838a06fc19d402d93ca0a9c157802d05a20d72254c9db01560c6c07b431d86360c742d744a58ba6176422f44a393b614ec2d744a18fe62a8c3f840fb81f6276a24fc64d0931126e3be8aa10f0112663c6878706bd12561c7812501b20552237c73312aa1de2236c20513cd11ae14b846986de0d0a233c37113bd117e3fd845e88cb096411f8463841e084419d4461840e1f2c22fc7ff06bd11764ef836f009e04ca22dc9db0b722a242d94459930a0d2a22bc7a70f520cf2229c9df027228a409a420793c21f1c15687ca8407081c101833a88a3072c1ea420b841a082c19d444d9cfe3a3a1e5c3cb19b111261e58cd6888f0f2c66a44458796334a219c3cb19a10e8e1d18bea885f0e8c5f4442d87462f9a215c3a317c910a61d18be2875b0eb45ee4427875a2f6a212c3ad17b1108e1d68bd6883f0eb45ea43b387662efa20ec3b31779106e1d98bba88330ecc5dc441787662eda20ac00b175d104e1df8b5c88230efc5ad440f877e2d62206c3bf16ad0fe61d88b3a876f0edc59543db876e2ca21dcc3b916390f061dc8b1a87572c341e083ab15fd0f661e08afa80a3275402843d78df623221eac251047d0f4e29a85b687a316f42918592879f279436e88db114d0f3636e88db0e250f2e6668001199d0f265e0852b178503de07b89da8087010c01f43c793b2164c5328590878b2ccc59a83bb888a27721dac45b13c50ece5d9837517690eb65e88bd3015b15044ed80ad13bd0ea65e08a2317850e9e5f68bef0193032406a89d90ace276a1d1cbdf06f22f82079cba1173e28745bb4085810a2e2a005c00b17362e2c1d0800b077a0efc5cd80f3169a2d745b7800b077e0ec45cd80f3173a2e0c5c28b7716d62d6c1e28b4a87432d8450c8b6281e72e2c5a18a0d1689002e1e380f3077e2d7c1de8b5107762d041db8b31074e0e8c1d483ad07660e840058e8d1d162b02005c00b159d0e861d08adc87670ecc57343ad875a2bd21d4c3a916090e8e1d18b14874f0ed459140f3877e0ef41d883b707722dcc5ba8b6316ba2d345a78b45167a2cac58e83c907560e9c57e8aff15f22bb40798aea87932c342658b08878f0efc1de83b1170e2e245bb83c316de2d745a783c596762ccc5058b3487872ddc5b08a1316c50f061e08ae906ce2baa1e0c3a715d90efe5a9837716a90ef61d883bb167d0ec61de83bf07620eac1d38b0f16222c2457e8aff15f22bb40788aea877f0ee458f43bd876e2cb21ddc3bb07720ed459043bb876e2cba1dccb1700062c621dbcb2506d62c9a1dac3a307622c4a1d1c3a907462c0a1d4c3ad07522bca1d6c3b3075a2b921d9c3b3076a3a2c7448abe876b002c56643b387422b6a1d8c3a307562c021d1c3a907462bc21d4c3ad07522b8a1d6c3ad07623a247438abc8763002c56543ad87422b621d5c3a3074e2bba1d1c3a907462b821d4c3a907563a1c7428aba8757002c56443a987422b5a1d3c3a315be0e9c1d48e831d022ada1d4c00b15890e9e1d08ad287470e8c1d38e851d062ae21d3c00b158d0e8e56a83a193aa2b42005c9d1158500260048a6300150e7e0048a6100150e5e0048a5f00150e160048a5d00150dee0048a550015001e0048a43001500160028a03000d0de60028a01000d0dde00289ff000d000e00289fd000d000600089fb00050dd600089f900050dae00089f700050d9e00089f500050d7e4eb89d313dd0d764ea89d113d90cf64e989d713d50cee4e889d513d10ce64e5800a866f272400543359382002a199c9bd00150cc64dd800a865f26d4005432b92e2002a194c96f00150bb64b6800a85bf25ac00542cf92d2002a166c96700150b263888006858f1c3c00342bb8e1a001a15bc70b000d0ab6384800685471c1c00342a18e0a001a140c703000d09fe380800684fb1bfc003427b8d96000a13cc6c5000509d6361800284e31afc00542678d7a002a132c55b000d09862ac8006846f155c00342358aaa001a112c553000d088e2a880068443153c003421f8a9a001a0fdc54b000d07d62a4800683e7145c00141e38a2a000a0f0c5130005076e288800283ab11bc00341c988da001a0ddc46b000d06d62348006835b119c00341a788ca001a0d2c463000d067623080068333117c0034197885e000a0cac42d0005064e2158002832310a4001418f884a000a0c6c41f000d062e20e80068313106c00341838832001a0bac417000d05b620a8006829b104c00341478822001a0a2c40f000d050e206800682630f64001412987ae000a089c3d3000503ce1e8800281e30f3c00140ef800e0f3400240ed800e0f2c00240eb800e0f2400240e3800e0f1c00240e1800e0f1400240df800e0f0c00240dd80060f0400040b580060efc00040b380060ef400040b180060eec00040af80060ee400040a380060edc000409380120ed4005409180120ecc005408f80120ec40054087875a0022040c3ab001101961d3800880bf0e8c00440578742002202ac37b001101361bc800880970ddc004404986720022023c27f001101160ca80088083064c004403d831e0022016c0b5000900a60488000804f023c000402380aa001200ec03d0001006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x174a050c9db0142040c08045c598461714612429185220cea1c4c00907120eba1e9c9db0b7a0f4a409c9db08b6195c2e0835e9023204440989f29037255c40cc927154e247a3d0c7a11615103e2078b928ee71dcc72948158ee63942406c40f17290f161e28b368a17142c5a341cf8396073c4af891e8f8f278437088470f8d16c62d889da8f9f278412f86e10f9d202e71789591c6107f669e81fd1a7d20266c788011b21201e2e8811706be2016002835c8fdf32cc0bf8cb08fd3321c6358c628fcf34f43c78d3e805308f45088246804f00a401380f68e9b12643a6835e8fb701cc1c8816081ff03fc4ed47d98486292411e47d38ffa1fe44f947c58f5611a623489e68f77092c13482468f5b0c8c05e82ee8f471c9c1f4875a897715ac2b8833c82ff05fc4ef449782ce055a20ac127024a0cea208c9db12ae128a1fcc16d03161d62116c22d100227821eec57f0b020cf21e1c9e5051a0be415343bf86ce0f721dec57b0aea0cf21d9c1f103d208f21d8c719126a1d8a1d6c9dd0c322a1430a43a98a4218421d1c7af0f5a0cf2042c93511021af2005c3a90f460e8c1d683b7179e0ecc20883f900160ec41de83bf175e2e7c5d88b61078602145b18ba1092e2cd2042cb3b169e02145b18ba109762d12042cb5d16962d6c5b88b83010a2e5a1fcc3f916d610540798b7e88231054079841117062e640058bb08f470e9c5fc43a9981a302c3d18bfb07522ff23d1c3b71796109c217841d874e2fda1dbc41d0f46103c5cc83b708222e123d1cbad081e2e4c5c58bab1742287c5cf440f876e2e045bf83c307730eac5b343b787560fe45b643ab881e1e8c3dd83b707721e841d547bb878a2ce23d1c50b16911e86583840b16111e5e65f800719811e5667c800519f51e06683871d1a111dde6e185e51b891dd6712893f1c4d1dce4f38e4f06b639323b8ce6f073e39c2209ce77001239e2208c3f916e2104c28583bd16990fe62088771078a0fe23b8c50b16951dbe4f18ceb0dfa33b2099c13313bd1db629486108a172d0c1da8b448a0b2e7c5d0850b0a0a0d7a3b5cd371a96353469e8d3f1a622934694476987ca12ba3b3c3eb0b291d9629a85b48e9b1b6c3b14733908620f44f9472586b60d32386c001038e1c32388c2c706bd1c3e3c887088e1b068c0cd470b8c2e277216ace0905aa382a384c79706bd1c1e49b89248e0b279416382a311491c0e05683b502651c0635986ff88e611d419e46e98e321b9e49a89248dcb276c4af84a30dca1bdc36746e58d421de2367c4a306791b2e3968733047d1b264ee821f03ea184a363c9db0b66195c0c6835e8d8b27944538a9d11511b0e100864f0a291afe3e289e08c1f183c4ee465793b616bc0fd85b28403194c32b849883ff08040ff835c866b1a5c19a8512827304e44ef46bd92422a44494435b86b61ad44f243498692279a35dc6ab09c11ade43e887f0679163e2c789d88447276c0fa82230b611ad64c189dc8d67139434a86b189e20d7a354c07304de0902179c2f305fa27c2353c6fb0fe91a9605481328d431cac398833c8d3f0a7c14e833a85ff0bd417f89f08d3727843e58a9d0f991a56272819909c11a360ab8161148219fa344c7c713c1142645189e489ff278c3fa84ff0fd5140e283850913e5140646e88d911ae236c1af85010a0627ca340ce0911be382a2d7c5af13b519ae63b814118f1177621c84ae8bb317742ec89f28cd323a447189f28cbf14ec19e464b8b6e29ac2da4649901e20241af40fd944a03f2323c8e111ce27ca322c7ef13c5190e442888306791906390875a8c7f30a461f455f8abe128a31eca6d09d518ee3fa8a790fdd18e63e789e08c6f1bec4b184ec8c6b0a1c2ed42d785ae27c2319c9db0202289c07d453383c614ca318c53b119118963ce86248c5f38e41c28e3a8c5b28e40ab44ff834a13fa315c1790a7118a637c88c88c4f382470588ed11de0d7a312c4f510e9188e1af86db0f9d18864f1885d0941187e14389e48c3b0904527823c8c37159449246079ac235da301cdcf06f637422f7ce590bdd17de43289e28be30a5c1a145d794a20d2a2b3c28d068915262b38549119d17362e685d7119d15362a68e628bdf153473045e791b2235c4f945e590d6278a2f1c7230eb5178635586bb0a72277a2edc359069916ee2dd84e68baf0adc16387588ba71a2c23b84b08b9b09f413f87588b7729ac27445b993b21a2c2dd41b1836216e22ddc56f0b3916e637289e48b3b27642c782230b19159e2b389d88a9315244ec458590de10242a0458388e610c22b3c261046a162a2adc52506bd15664268837047d155e2f485188aab16fc2db455393b60c8c07d45518b7e170c4f942d39c120b4c705454f8eb62a943ac454d9cba0e5c72f454b94a609122a4c1f503f6162a2a1c4090a7d15062708a7d09c514fe355847709c114f623f84ae8a7304740aa450d906e143229bc565125514ce0ed858c820304044ed452f8d22277228ec1bb044a0d7a28bc5af151a16c228ac7890f1627ca289c4af14fa12b2288c69113b9143e4ec858d151a162a286c845109a2784102823e89ff0b241af44fd98ee04ec63c44ed8ef62a943bc446188c2278213dc27b0679137e38c892289b726ac391892289b30e444f344d793b21a2c2b782d0899f0d1c4f344ab8daa1d6a168c9d907e2) (ReplayFast.packedGroup 6 0x2524a0c8db11ba0d7a07ec9db01fa03ea486c56f126e24aa148c28f0521241601080670176215a31ac63513cd23de08e89de91e30d0c473c12302420cea46fc1a30676026414a812111b302942ae48d585360a6419d41038206041c1ae46b582f2059c05c816086c31ad41b089e49187121c1fa48c183ba077c19d48718dea1b32403c9e1105e1a223e7cdeb1bf511166ef8dbb08891e866ca8da68f2f35ac6c247959ad635fa3c0cd431ab11dd668c8d2c8ee7346469947718f2e1e023b7cc7d1921185e30b8c668ecf3144633476598a231b2214c429187d0e9e1d38c1a8d27300460d462f874e3052312cc01182910ce21187cf1a89108e1ed87951a5d0f6e31283db084610cc67146258ede346a1edc62507b61e8465446258c321dd464946198c321dc463f46198c2e1d9c63446178c2e1d946294617885218bc6204429883e10a4615441f874e107c60b404386d6004c1058042874f105c1d38c02803f003c0068367006a071400f437b90820dec31245578b96045440345478ae621ec1ba853b0a42155a1cfc693073e210c4a4897f13850e764d9854686cb0e741b243ab875621c21e2c3ab171e0f1430c8ba6882f0eac20b8617172117962f28772902f179440b47ef8fde205a45fce071c2d22e67028e16916b381c70a48ab9c0a3852454cde51bed229e6f28df4914b36cc22448a39b16368a450cd8d1b4122766c58da0913335846bc48979ac635da449cd391a9d224669d8d4e911b34ec6a8488b885a34921e5cc9d0795222664f83ca910331d4645487f988e317243acc4918bd002e0058c3690e7002c61a4871971e105a1d5c87107562da2438cb6516f9104e7338412885f399420944279cce39aa20ece651cd501860308c1e87b3018460e400b80c2002c61043b787b23012030c871083a10bc2138061076e2f32438c3d91811219e1ec8c06882739a4209454d9cb615323b9ce4b0ee5205e7248772902b391440a45e59c4617923f7ce210bc9142e70f850a8eef387428544499b821122223cdbf088d180e6de86030eee3722301c6031ba91f3e69587958ede345a216cce9085910ae673842a884b3394212478199c2108a3b7c4330f021e5466f876f19dd1e563ca8cfc8f031e0468543cb995e0f2a20cccad08311036655840c8f2f329c1ed44338f4210cc3cb8ca50fde32d23cbc79719851e86647877598f61dc66328767989e1d9661e862f984e10a6609841f874e2ffa20bcba507890e9e30c83a70852107c5e28ba3082d0e9e1d38bf08c332e3430bcb6516f10f0657c83c0889b2bdc1e04413889a104c3b88e748827104c73e444d889a185c3b88e728c2f104c73d45e58bca38dc3ba8e2c8bcb18bc720450b8a1638d43ba8e2a8a1718bc71f444988921ddc6e644498c063762223c4470eee372a223c6031bad111622287771b8d11163018dd2885b10b4222876f19ed11163ca8d04885b1e04689442b885610b43b78cf4885b1e54681442b8f023442212c42508561dbc679442b8f2a3402212c7811a1d108e21184250ede33c2212c79519fd108e3c08d0c87970f2c21187ef1979108e3cb8cca8833112420c87ef197510663cb8cc8881b111c20687ef197110363cb8cc687b711141ed87ef196d0f6e3cb8cc487b30f642168061179210921ecc3a717e90f161e2842b084610645e343c5874e2fca1e0c40d0a160f141ed83c107b21e82296c52d13b9177643389e286e30dc4353409586ea033c0528094886b09543e7443186d610d4218450393b616f43b244df927a137a280c5e5102e090a145c3750516026404a405993b217043b3403f86d60164027803e8513235c46c85030a01066e00081a30512066a2c1c47d0bb9157e2af89da87a30dac2c143cd87a22762002c005079911ae23589e6874b2e8427b8b9e870312c453984b68697055c517815a85fb277430c8a750c2d014612b839f05fa0e041d2401d803a0ed4028434793ce0d2c52983468a6714cc4ec45b38b66276a360c34b13cd0d0e1a189e6869b0d344f346158c2a2772309c61313b9001e00386c08b6b16d44ed45b78b6e276a2cac59513b1087610e89e08d9b0004366486f870a25d2436c8a513c90e5e1cb899c8e2700143894471873e0e921bbc37708e11f363e689e08fe71fcc4f147ed8fda278a3fac7f513c51f263e489e08a8b02b44eb854490d700040cd47cb8f962782210c00308410a9e15389e48abb0dd404a428386f60a0a1bcc3790ab9216e1b5803e90af0d9c00f41bd800a06f2157c2af13c90a9615289e485570aac4f242a98552279207cc0f913b500ee001803a8a330dd428c4135826a277a09bc13713bd214e45389e490a322a44f245918b2227622c5c58b13b1164e2c989d88b1b16344ec484f91562792406c39f13851fc63f889e28fd71fac4f1400980122732250c61113b9106e45089e4868b0d144f3440f8942278a1fac36b08610ebe00483ae877327642b2893d0b210e864f289470d6a1422015c02b07ea2762030c41b00c22ea45cf84f717410186406840f17160e842078b8b101a01841dc8b7d16ca103428583c507b60f043d083d915ee281457c43a196ee2dec1d083b880c32d840308b62907305ec0b046499b1e19246c840e981d2276241ac07100da0cea418c687088612ca416c25f105e0902410c9db019e029407b45d387e2))) (q (ReplayFast.packedGroup 6 0xf261e4886687b728143b843c1879228141e083db1a65109650284248c330f241e08619192d10ae502842a9117281444543b787920eda1d3c3c107920e9a030c3c900c1108e1e48a050782108a30bc3c90782185a219c3c1079228142198d588c5f0f041e4862e95f30f041e48619192110a61e483c10851107e1e483c1083d105e1e483c1082d03ce1e483c101e521fe005887e90eb002c43a47ef90161fba2f2c80b0bc9205e40588168a17202c285477790161dda454c44d1151229e22688a6888f2b142234449958a36d42244af7889a378257ac44d1bc51b8e23e8481067906c637181b113c12bce054855c95e31a1c56e4aef819a034419d4aed815604da575c15d1436057a574c4750af625ca573c0d901b60cea572c7e918963152571c92d126627ca570c0e307fa1aca541c9d900b20fac2e08a828cab196432a835e95bf07dc14189f095bb1aac2bc867e943f1bdc50f4a998f922a643e54adb8636029c07b4a839506163a518c0f914620402546c83315192b6620489630ef12b5e0e381cd06752b56060849695a72e8427b8b9e95a32d8423d8b62959f0e542284acd81a62b2e0bc815c95931a047084ac793b20f94561c6910b1907e61e083c9083e18fc21485c5182107de0fb81f913e11fc642c882a87c31fc44f1432b87ee0f841df42cd859a0cac46848738e3224921ecc9351251002e1e4887307b2303c5048ac300150f661ec800a9413042c5fd444d9bb6221c6ee43c9978211345e08bc314120f244ee4a09813a2762226c9e50a5a2f0a1e0c3c107e61132502ca0514122782562cdb9109a36da561c3b700c126ae4d589e095830fa43d182a30eb92afe0638abd86320bba55dc5c517f92ae603489f48b3f09fc15d87f282230ab413e87f28063167c08880310c650a8615088d0956f0954124448d8912123419e495d934625721dcc9d90b8215941dc4aaf93b20cf425d851f13d500860108856954b051c0c484e29543147c2c64a9f89ce0514270495b93ca0d7c4ad86dd058e1d8a54ec4f107da26b4538ca7109612a5e27984f513e52a563cf892f0ec52a3e4f086e3151b110c3444a7394e618e2545c2bb05461f22543c35f07fe1aca4b8c9db12be10241de89708e1727944ee80e101d6149c4ad82650e152a0618d82ee94f71a441f885128a6f24f429b4a7793b2251c294850e8e0b27941ff840506be0cf4290870494df1a3c34b851494c7257c204877894c31d74151875a94bf0fcc1f88857018a276252ec4a1044a185252ac1b710d5293e01288569493062c0c184ac8a2f145c4ed4a47843e16c2150c2a1119113ee1a8834e89f313ec27c89f293df12644f7835e940328043b1477d92ca1df2521c36f069d23fe17889f08feb05e447f46ef8b7a0d7a0d2c7eb0dde1fd40d2835e8b7f16fc2d94a419c0622fc4e78a3f9c22384c1698df91bf928f636886cc8c2737f470643c59846044461243ab93ba184c540861481e70eac07983c4876324d43af8a67076128e627c85148217308c0858c24946b06242c74a2f8f1a271a514c9e308be18ec20786f3145128b622f863a9453113c1af4a2793b614d446882610b6d18ee31d89e2944b08dc2c947f18ffe113c3f849e99bda37f22c8c9e90b21288e31c81b50d11287e36a86cc943b07640e9833a8237046408d833a94331df454f877e94270ffc3be4a118a3e0cf2506cd671add282e61185cb1849282666d81b119b9281666d86e319b9280e3fa81a50fd505ae0b5816513e12806534876093ff149c46e841a84cf099c19889f293fb0cf41b3841493f7361c6ce49f9830223fe069815491e723fc47985b2837306e443546ef93c61bbc3fa82bb0f0514e60bd853893ef12641af86ef0f0527d612a823e93df1b743af49ed8a420cf24f5c58d02ea164a1dcc3b913d32a042c749d79be227567008e1093a709bc01449d18df625543c149cf8fde1ddc2a68815083a17bc217495d92ba00224e6c93d0aca255c49149cb8486292c11f49c7938e2a7c200895f0efd27263ae8a990ebd271e200895f0ef9271621d83f49387102431b49c189320d7c36e83b0937f07d417e49bd93c6117c1af86ef0fe926ee1f6875d0f32062c53884b49373142411a884e936f0554516815a936b0fbc3ae818d0b1d0f8e1f183be936713ac53c84e493631b844d7c75b03061d8a311c9e108c2117c2208622935b0fb427884b49357117c1af86db0f9926764f2893510ee196a4cdc4ef089e139a4ccc2fb0f59265e4f086e113021a224cac45507e90c3e18782ee932321141f8898c931f13c428e498d88861a4425749898aca15f424b89d8930b0ff42d9818909c9260e0b2817302b51f1e05688c886c326141b089e08f33062c0c184b0835b12840d6870a8e1313bc21e84b28cb727944a0895a80cf27844c087c680c7018c033833a8ca3194432a86590f31194632886590cb6195438489f28f331e641af497b92ca0c8c3bc4577867a15dc1df4975823a1ad24b9c3e7077d15de2bb85730679030e061833a92e31de43be827f0d8d25be1f483be92db278421d8981100d25ae0ce81bb09cd201e4f086e1100d25a621f84ef0965259e1af84990de21e0a4adc9e5109e214436e89598a4e0d7a4a8c851056e14224a7c87910f60cf24a6c6850ade19fa4a4c9e1088218540ea87ca8d6b01a435a49438232) (q (ReplayFast.packedGroup 6 0x38425e7c17902a901c6038803310ad2f364f1846707ad2f2e4f3873112be278c43284690686119c37d8b8d08aa1a84321853b11912f261a9835702092f1e1ab8470978b0e3c5074bc3806e297a5e0c93f05f629844ebc3f113b1225e68e8d370ed622346af88971ae622746c3844d1b3a22ac5ae89d70ee11f0e23b86870cfd1f0606e80b313b610245be41b5836a1f0c3e085be977f119c1b788ca977b19544ee4bbb93b614d42e385b6941f2b3450787f49773308c2ef8c24976f276c20486ab0cad1e6e69e879b1a7d2ed66418c4b0ecd2c964f58b250b252ece3978bb1880e1de25d7c8c91562232a16cce091c1623bc16c4a698b2a29a42c94bad854e027604e89dc9757038c07689aa9753278c0bf817b143e266c4de4ba787c226f20a0c141026d2c2e58589e092cb16f44f085c112ca1bba5d2c6ef0a520f1a5d1c45509c12e8634c817f02b92c2e585846096f327843fd8b78973f250437988d2973b03543154431889610c25a7c9db02f2034c2544a65969e29944b44a0599461a646504061940a018451b8c1880c301846184a37984630946088a37181d0b6670482d91c152e6e240897293eb08144fa4b9993ca14a43708b9788362ac42844b9591ba27844a08965887e11822f8c965063223422f6c5ed13be279c1b78205071a17c25c9c72310ee255c49a892a90db27944368a9b10a12e464ed80bd01ed0426243848b06790416084810513e12e3e21c83f4971b278c3f58aad0fd92e26413871d047d2e1e1ca80d302c12e1620a8b350ab92e0e5fe869313b230b4617810b181e18925c0c06902ce0562316c9db02fe10242d941598c5a05625bfc26f143a18725b0c1c116c10bd617a830e96fb276c1de85ae96f711dc33f451793b6255c28b46fd8dfa278a5bcc6df10cd2dd611b83c696e7095c4f84b6184a2091a5a5c1a716952d3e21f84ef096928560ab8a1502b90e5e4bb8396910322046378c62966f0e3c34f8342834f12c40d384ae95eb26044ee4aa197162b44079402b804227641b38857067a00ac55048a993ca179c4f9897710d9229e59b89e68893112445444258892229a206c40d084928160308c3291532bd4454442d95ea37ca215c42b140a10b46934b3f8856348a58cc42b1a41111e6d8844694ab01d45a746998d322772526c01514a902d605a8a4c8e6f02c4051873716312c560598b1495e311dc578494992922772574c84516c12b8605a8b3e943f038457047158e2a287a56dc0cf15b526262bc8988953311dc34e84f309c925d61c88974951717ac21d88c28bb7279c43b88870bb62792021c00d00850d8e1b0836289131c9c574405b8066016a16dc7b309110b6616d82d894e72a644f04a319462276a15dc2a313c20aec5398a8a8ad317a428f85690a310d6e1c9835b06911a4e1e4869296e302b409c817b13bd1cd639b873506792dbe59a89e696db24f453043058dc224d43ad4303860a0c0c4f84b6b87e226325b4c9e70d3e0d125b3c077047d2d862218b6096cb0fb43b04b638d3e21aa5b0c6e113021f425afc51f09412d766d7844696b710242d74b59910e0d125abc9e30f5211542074b55806e215a5a9c1430969295646a8a5496a324f41f8875a969f01dc19d4b4d93ce0e444e5834500ee2cd25a5ca6106bd2d26136838b048d2d1e4ec83e515912d162908518968710143214ae988062ba25a0c2a106bd2cfe05887a70df2293237ac9db0dea298a59ec9e707220d224b8c43907a11bd637a8970967725fc4064b3982fe26da59bc34510b62cd2521c11d14852cd6149829506752cce1c889e6962f2c5c4f24b3187be0efa597c26f04912cb603a885a8e030cf40bf817b02f2276c20183bd0cae1c02035c06b00de0cea226c44d114d016e02d80bb00412cae20f84290c7e042c607422f845e278c40489e0965321dc4aa890c95ef3664301caf71b56180a593c4b314ca12d2377c5c10ddd2c96130835e845f363c1178d908f1f34f43c78d3e949b1adc36c86cc8f4334f45268d3e888b1e8422247b58f6a278a591c9f1062a042407d473f8e7e3452586c9db01a62c32590c57f110a247a58fc85f163b20cc415446f8df611ba1b0c36113b90f5e4aa83d696370304062833a9633255c1de891e962f14a449b8508962b115c4e24ac393b20fc456149d795ea275a589ce110eed2a3654689e096231ec43d9833c91ff0bdc47f4b0182ba283c0aa4563880e158c16bc3e5077d0b567048e0b05aa0b5a295cc770caa31e204ec09d0a56276216cc2d906ba23b45804b0f95ea37c2586c32301ed1f1e3e3855c961710fc1af409b93ba026404d89d90d0a1282584c8590fd52a264698a8911992c1e291835e960b1a1c4ee4b038d0e110c2574b0180060d7a57fc6f90d9918de42c86368a6f255c391853695e724d44ad46a790b21a9a296caf313bd027604e852d13c911461c6845095fb1f9c6a345bf8ec626bc15d835e891312244ca411f823e277a178c9db0d4616fa08bc2f1061d04566118c25022a045c1ae46b189de1ac257dc40909c92b264ec8529126e16322b3c9e706b2159a562c47b0965290610189f4939f122c2b6840512dd0e864f286d707412296022803d01f5219e4f08a730f91202e433880b1481219e4f2880b1c0622fc56489ce8ee3202c4e7444d958a2292222c44d158a1112301cac50c05) (ReplayFast.packedGroup 6 0x30e44054a0598422b4459541f998422b440fc477198721dc23c0c2090f010f066108ad1140a0f0230ccad11842186244cc2091131181e1048606874f2b441d3461795a2308430b462f95a218ba57ccad118422be2214cad1184210a2079cad101e518fe610863e90ff308443f400b9842002c6238c5e8a9b30e42a645ef987217ba4a4c2091ab922fe6108c448c7b308462144078412357a0b7c3dd125502d60b789dd0622276c4a4854713c61bec05a87a70f52101a05ac63d090211f405a86e28c7b0b8417382e305ca05bc17a831113b6277434389e30df622fc31e4a2f908a0fcc25740b58d4202d2203c6a1080d25ce42289969293012417082dd055627743438443013a0b8416e83110092276c1578361094217ac2f486a1080e02c421988830e2918f6355863d189d22fe0b789dd0622276c2f585e90d423134203467f8e5a310228cc6f10a32259a31ec91d123219fa28cca6d0efd145631e84e682df05bc4ef422590ca0ffc4fb416f844a278c55689e704260b841718bef14760d844ee8687088605bc28a8a5d108a2fc4613871910ca31fc3a189d08a2b278c0b7822513ba1e9c4aa87dd0e621bec208c865080a1de20b7c9e705c60b84112821314762774221868706a20d541b08bef0f4a2ab416e82e505ce0c7c0b782e505c20b7417187ad13b608944ee87a718f905be1a084a1108a309c0b784770a3905be014826913e205bc0b9811d00d205821a0c3ad175908964ef89e3189a279c17082dd05ca0b9c4aa8719108a08944f18c4d13ce0b8416e82e505c61eb44ed89dd088631f41a085150d0e276c2bc82e505ce11dc2448af1132a1aac0348901067a10441ba840b0056118a28ac2dd05c227742218687108a08144cb8bad05ca0b8c3d689db05ce2af44aa84430d0e211423b8af112d226b44898c6d13550d0662682e505c20b7417187ad13b6277463e8341023a279a1a0c2e313ce2fbc4ee84430d0e0b8442289e3068a0d8452e820718f60fb463f422598822774343844312e622fc102820f132e2eb4112834106c225e44bf82a70132118c03180210816286424f88630df613b21a0c9dd040a265c52e84a1129231ec04e8499145e0a9c50c89db0682102c46c8514844b0b7417089dd08861a1c4228205132e2eb4422895508ee21944ca851312d226b41ee83e713ee0cf410f8225110a1462618c37508c50d3615782b1069914564828462893f1b0c24f8514917f279c17082e505c625545f786fb14760d8452e8949117e12646188028917f2974103894918f612641f688be9477279c1a68a3b068922fe45f877e92e717ac2f487dd07ba1b8c2028972990b264c5c64c7f88ee1ac425c4c7d89121f7263dca5d08c131d61038c2a98e7276c355840316f9285e11f8a17048d31c6103851c98df09bc039823c98db14d41328be098d314d446e8be098cf009400f4c6581321572630c1450efd2eb630a82fd06c22eb262ec02500e1314e61e860f046a07d45f04c51813a1282627c86514c531364418714989320d411e4c41906626a424287f0987f26a4242867e950f11dc432899b150d30f610f8265119d10ce22b89e2880f0cf4371840707ce15da026c9e513ce0d441a6804d055d108e610820915a2108c3c087a108650fde1fb83e298770fbc1af47a18f4234a261cc9e31caa264c72b42099aa608246a989e30f563552104c9e10412355243acc21188a21d23f4cc710fd130de4ee87870f1a126461ac43d186730ac553c4b314ce12da09fc13f13bd0fe61fc818b154e1d82618c5dd0f0514763058831095e05b428e40bf8afa02fc4ed4a1187ca2842615c4a10a3a185246cc09911b130a64f087a510661f2a613c9e10db62fc2610cc39023e30ea572cc6318de2b9260fc9e706b208141a24c1d80d2096411f456793ce0e341028566953f279c54f834297b338346c18dfd1b322f6260dc29505262952397cb0f1c011ca6394872f0679186e49e861a982f26a460ac5791035304e4f288db109d0f0e4f281af0785030e06580c2981b1dbc1ed4c0b83e60cf22b1c4830e5e158a13fc27f058e2a225f5c39517d5302663b813d18f10b260bd8073136d0a0614082c91511301e163877a980b278c3798a89059218ea507c395141d300e5f6892498030334068846290c321844ae4ab987222ae25ffc33d16221b325fcc21304792fde41b884d048d2fae03987f4883f2b445c58ad3083d105e5688416976b315c6358bb48c8b09f415b8a8885432fac54482c9058e255c15081f312ae278c3228bed17eb1024432878497e71e944f14bf193c2211422186be97df0d64146856714760d32322c197032219125f6c7210e4e0cf25f5c6f313c52fa64f28935109d2a7e52b83488fbb17a42f5833c882f2b4c20b47d588be1f543ee8a9e97cf249c555892497cb255c43b8924848b091c50d824497c715fc28c4be1919e2a8c4684aa593b60ff4208845b067a11545524bdf819e035c2314bdd84d2093c1204b73849a2dca5edc40d190232525ecc6031bd92f5e054828a881b281420643db940a0f6a20cca05083122265028888879728141e54423940a108a219ca0508652c7e23c8b1e97ab149c358477d86321df25e9c95512512f4614882f905dd22fe30a84a1095a051428e4079905201e411f480b9bf210b4700880b117e37b43b88de90d02)))) (q (q (ReplayFast.packedGroup 6 0x1f622f843f0d35019605a89e5054221dc03e81930866047c4f3807b05c20b9417382e312aa0d141a1806500960bd43f0836110ee064c4ed8481090a19cc332823d047e1774426821713c61b940cb8c6906391f864f187d58df6119c46489df03e61a84595431d8802302a17ac36105ea11dc0ab89dd02d2058c4f886e104d208f41248825042e2a32150c07d032610cc08f89e700f602d44f282e705c60a8410989e313ba1f544db817f063a14e44ef431d8632276c2fb84090a82113c37a891d0d4207cc18e47d5832612042f486b70fba1a8425342a1823e0b8c23589de80fb279c03e8205042602d44f287c713b901f605a89e50faa277421989db023e279c03d82e105ca0b8c4aa8345068601f402589e305c20b9c17182e505ea019405a89e51302110c08f807b0fc202d44f2887712aa0b8c172807b0bd217ac15086e117da2bfc63e47e182ae05a40b189f104d208f412487a50496201a03ec9e3023e0d0c43b89e718d2119c0cb807d136e277c4328ba88fab02d44f289dd13ce1f5410282130f8d1f5608f82e308d6277a380c84d10660902275c17302c1065e0cb86fb0f4a119c1eb823d03e617743508bb108ad0a863d2846718d21e9c11e82a104de13aa366c6d910fa21c2253c6d910e110ce25380b513ca277417382e313ce01ec38085e9090210cc36647018c56277a366c19310ee17a435086cd0dc5129e4f384a7016a27944ee820504261f1a253c0b513ca27744c082dd05c20b9417382e31502047c4f3807b12aa0d141a187d500fa278c0748701094d1f5605a89e51302110c17382e3023e01ec24b8c288f8f110c4b9407d823e0d144f180e900fa1c0610b823e894f084c16e82e105ca0b9c1718a8112aa03a462f8aad047e10fc42686e10d7d01f637d80e9023e279c11e823f068a0d0c2ee884d06c2119c5238191171901ee03e87e108f602d44f282e105ba0b9417382e312aa279c10782050426278c4ee8443130226545bc807b0d321a1c039807714aa10541ba815d02fe1f544ed88eb157a21dc4ef8c4d18d2129c3e38701013a1b6457089030a111f5656689de80f727744c0844308f60d04250898f013a14a403d8aa68f8f21dc039847b02fe1c0436c87c70faa219a364c43908aa230a1e8c13f06b901f605a89dd0fc20f4403e89de87a302d44f287e113b61b244f3811d13bd01f6039806913ce2794221847b05c20b9417382e312aa04741a1846b13c6119c43b881518d201f41e88c890de6236c4694c8992aa21dc63486b1154e1a640ae870117da2b821e8c4550f520f4203ec9e510ee26042218af10d0e24045538c130d6101ee03e807a8d930b8417189e70686277c16e82e105ca0b9c1718a8110ee27744c0844308f625545e689e30d92119c37d88d311b601a43588aa70d321a1c5664c87926a1c644954c4190d2002233fc99b06bd03a63d2867e80f701ec074470182fe0cf438084031889304e4f286df18251b3636c86f70d99302e5bc8b0a8ba31b6434445cb8b9617441af47e1816a2794620898113b91f7e3558a8689d7065c35586b10fc20d7c227899b09d61f7c2018c0b11911f8650f83fd0fc213aa62fc877032e1e9c23386fb07ae234c0f9894108ae1a841fd4c419882110c4ee4c4d96f231a45858c478d62287c1fe8c4594f213aa621c735166321744154a4790ee291c23383d703e61a84570833d07f70fec1ee8b310679310623d80b500d230a44ee4c3993c61bec4ef8bcb189d23ae35088ea985321144f28877126a1b844d685090cb617f43844c218d6212ca5cac6d90fb929be0a281890b65291e37d8467172a234a4cbc9c907da1d324a1c72d163d088e111860f046e291a475c9db0812219434a86f48f8f000437c87c714a9239659384b507e603a228cc51906bd20561ba853b102a295227dc36909f51df60b1817302b917c60a284ac8abb239447589f2816b279c05a811d13bd14b63bf8a6d0f0502d605a89e705c61574173849713ba110c0ab8699136e05fc2f889e3042614b41708c1f108a25544ef862b02f6276c244851307da1c6437d85f708122fd42a087870e861154227835f0d12190c29a8bcd08b115764f385f113c6083c109852d05c20b8c60f884505ba0b9c4aa847b00d2295404c855d015a27742218a9d054e265c23082ab11de2f8448a844314e61ff4422868913be250c4ed86fb17ea232c3a1898b14de12ba2f8c52d13ce02d42f889e705c20b8c4ee8443068614b442280b50ef917c661082e705c6055c4db803d092e279c170834513ba0d0c032835506a20d8460f82dd05ca1eb417a89f104d208f44f189930886211423c8a9d0be1308638c8bad85ce0b8c4f186fb13be2cae3158c4f13b5205646486fd10d51df638c806905c625544f189930df621945c689df08aa113c3be86fb0e3212245fa8643093214d45e6477d93b62b344bd8699097a2b122f8c9e313b621144aa87230f4a30a442e8a290ffa1fe441585351236267c4d189130be2289c47186a313e514b617082e3183e21144f380b505ce1c6440a8213041e14b424b815713ba1a64221877d13bd205623489de85630d8422c82b1055d1df618d89db06de11642fb84090a261a243a1877c8a5b295404c852c8bdf20542f74ad193ce0d441b486c0912f0d441aa89f0854f0d844c082a68413082461c88969017) (q (ReplayFast.packedGroup 6 0x84c0ca87a717f208fc1f0804713ca01341a6836106aa27c401e811f04d61284159851f10d627f202fc9e700be04744ef405f80b211ec17182e702aa0b7417089e713ba012c4ec852f00920c6c4ed86cd0562279460f85650886255431685c10b7a2114230403d82aa00f40ab404985c601644f3804913b60b9c23d862b13bd01264f189e7009204744ef404985c60b7417089e701ea084c17382e50096016423d81950f4a08fc5fc808107c2013402389dd08862764297895502aa055c1a1803d00be27c41878049175a09ac48a87d487c327642b289dd0a5e0fc456440f593c6279c07a811d13bd03d602c847b05c60b9c0aa80f5009627644f3852f13ba110c17086cd0be627942b286ed08b2119c1f046ed85c6016423d82e702aa0b841718c1f02fe2774221804b13b225544228461040e037c16846cd8d9a27722afc5dd06e10f8623a847313c605fc4aa86430dda276c2b28c0505a21ffc1f0863b09a21be42af86fe8ddb05e44ef4189831212b22cdc40b10ad138e4ed840914fa219427184730de9138e22784e28ad70884469454587d613c41c045078dda28f21d8c17913bd0ea64ec83f1127a167218cc9e310ca2e9a168c3d313b60d7c1fe881280b3012c4ec80590d222772135c2af05560d8462841938bba1c0202cc9df00b204744f3405993be211402c419188be103a02cc9e3009627640c885650632277422189e705c20b7417382e312aa01644f1804b13b206442b2831913ba110c4f382e105c6255419186fb0ad6064c1098205076209ac22f846108b2119c31d41938632278c37d804b13b206442b289dd13ce0b8417189550686064c23389e5175e24dc29483a880b30b441098205076217cc2838459054e119c04e805908be1bec31d42d18096064418c89dd08860b841718955068a0d842a289e5183e166c16845f58de618ea283c9d90aca1f2c23087f90ffa0fac1a084af097224c449d850714de27cc0bf86ad160117ce4ec856513ba0b8416e8955079a166c47d83610a220aba168c9d90aca0b4449e834085a327642b2844308c20b4428f848908ad166e4ec856513ba0f3429188fb18da183a2a2c9d90aca277429482d08753166c1e3439d80e627e20c8c8450632276c19189e30df6277c4ee844313ce012c17082e312aa1d3418c89db13c61bec4ef89dd0886279c02589d905c20b8c4aa89370a52260443b84a118a60644109820508c20fac1d484af0ade283a0c8c87713b214a44f186fb13ce0d0c5e6846703e615141ce85f505a2278c2b785710be6115c43281908e9b279460f819304261d344f3804b13b215bc5e28b6a8e9b09ac2b5846108be116443283708ad727641f583a90972240c0c58c6084d72774221804b13b20b8416e82e312aa148c3a6836108b20abc23388ef177e234c0fd88fb0b25064e17182e10326307c18c832313c61bec4ee844313ce012c4ec82e512aa0d0c1a2846706c21f8437d89dd0886012c4ec8955122e15c42b58c5304d6115c27884608fc31d343f0846108be1afc40387a90f4e277422183e51422115c32184a103e62f32403c4af097200a42ee8b8d03320d7c15b82a311a624543c147e193b20b9417183eb075212bc25c89030052062c0a285dd09351d364ee89d90a46314c30788fb16e906460c887ea863327744f382e105c6277c1b7846b0d8211641098a5113c6211402589d90636276c2b2831913ba110c10389650e9a27644ed856513ba148c1f885948e9b11841f583410972240c0c589c68d9b27642b283f1159119ce35883808ccb1b8435f451d930e27ca288c53511de2f821d8c9d90aca24dc54188770d360ec422f43a9875227621d8c9d911ba14945f081fb078d0ea61f58a35097109ae1f884b8842f21dc48641938096276428889e313ce064c17182e113be04745f9826b13ca1cb44ee83b113b6012c10b883305ba307c1d4890110ba20aa219c0730a710ea6221883313b20d041e68461054e02741d443b193be0474419804b13b22f141f8898c87530fc4287434193b217041f5858e84d72fcc02589d90e5a085c4ee869107e22b2210bc91b163d064e07489e2816b23b4389407b82da12ca032c26b049a0902025c9e70096278c109819300ca01ec05a89e505ce0b8c4ef83b1016a27940c989e300ca120423e8a7f0d6e0d0410b8af513ba110c1d443b182b2277434c8443130211cc23a84a10d6e148435084a706790d060c98a7f08fa019405a89e50d42277418ec44305eb26041d4421789020bd4371404b832601944f3807b016a279417082e505ce0b8c4ef804b05c60b844ef8a3b06c2279c173862b08fa29fc4f189dd08861284290831c8097276c0258341023a085a1a0ca3b06c2120423e8a7f0d6e278c4ee84430942148437186a105eb115c253404b9476279c18f811d0686012c17a431d8dc61a8457042a1909a20cc11f421797962eb20c9c9df05ce0b8c05a89e500f6064c4ee898108862e040ac8699154e13bc278899c8327279c05a89e50326081410987c713b9065e35086cc8327064c4f3811d13bd064e4ef82e105c60d141a1836100f601944f380b513ca0b74172895508d6278c43b86fb01d2119c11e823f11a6177442688db11ba2e344ee84430d0e0d04250851d033a223c44a871904b21d343c683b080cb279c05a89e500ca081410987c713b9) (ReplayFast.packedGroup 6 0x47c60f8d6513ba099c4ed84890c86115444288830dfe2114391885d0c422dac41585bb0ffa14d448889a3133e2a5c2e4864a84cf36941db806110ea22fc62d88810796315c3f48c99083210ac422888511061bfc4ed84890c8610e44d68ad317162ddc43b8de91af6303c4048e1918c62ed464a840d167e21945ab87fb08be14ac50586170ede0f6c6258d1f0ed634dc1e08407111a294444c8d73129222746c38d6f089a202a0c8c9e713c627641338191151a277a0c8c9dd13ce27644aa89df023a0e440c889d913ce276c4ef839100d2047456a8989170203144db817f08c60aac1978a9f08ce289c432898514510cbe40c89e5126a1b8463489810faa142438e8b890a42290403342ab9032279c391885d13fa20a416e89e5153e119c51382a794520fdc552426793ce278c4ec8955174e27644f38391191a2ff41db806110ea22fc5bb8417170618f462d88810796275462b87e91932106421589df023a06444ee844313ce277c08e82a71b4a0e4442289db191a2a7457489e518c62ed464a840d167e0cbc4228a9d15d237a44f284430912279c1c88e431af637e44048e1900ea01dc59a8c1f1aca2194541826713ce01dc03a8b3507220dd42318c39153e2874233881484cf2c7c22a8b570b761ffc3fe87f908be189c2888c6d0a6a08241548be11a2a238c1b0823506121a2430782ab0e8a1cec133809913a2262c52a8463038a2dba197c9b702fe2194541899b09ca0cc41978b7517451396272898b1452289c28880bf0aea19a40ac830d06d6115434c85410a262dd4205836105520a5459a8a1d14bd13964f389df023a0e444db817f13b612242728a10974f2a344ef419193b6122423d8473136e19a458f817f0a76128c0c88be097470d7c22f86db0fa12dd64ed8c6d0a6a2f8411a860e96df06e45c64b1f97da0b7419e4a8390360bb433484e51316204635c8c408cd315d45f682dd0779139622a8b570b761fec33442ed908a24e427242a793ba279c4ef8a8d08f2217421d899f1346276c3918a83027e122408e82dd072221142218a9d10220a9c23c885d13ce0e4403a8077047208ec5b7834308ce301440a866915160cf2153c9b702fe2dd4153847910ba276c2ba83bd05da11540778b1e854f2f9c49f892f054e0a542318a9f08ce289c51442a793ce307c15389ab14e62eec3e94b7d966a28ea5bac9db091203140ec81590d3228bc55388570cd2102c3fd8b570d9d2ba6634845f15d12b863ff87cc8c7f18fc3b2480b9b06367440542d585aa0822559c1c10d51119612c839100d204745c08ad5018a118c23289cb156506462db8261032104fe075813e943f05ec08e89b691e7312c57c44e58d2e2cea176c9db10ba11e409f8b6b143e1154514835f15c21cd44c589870a0e267c1de833d17ce100c47984e505da2a5a5b5c85d0c4216ec3fd86b0968308145b04b2b880616ba58fc6690b752a361c88a8c8cd313cc35884f50a6a19a45f04afd8d422a0a570c83308f2310a55ec72d15052ace38e8a82951b04741644a8b88aa16ea541c6fb189d29fe29d86fe94c735244a44a57963620e2510cad7149d11c635886ff09690abe42f8a62855327941578a2105510d560378c66860f0d841ac868882e30c1c1aa825d02e211c246cc295166a2874482408d816e2362045c08b011929463f38d46948f0d841ac8c74947b190c40c4a35971e0cf2508c9db0b7a1024367481193ca24d4221884513ca1b844c08ae9109e235c1448aa7096a1a3c1f688110a5d283e54b8aa693fb24d443b8be68fab24d45f246f79636055a1e8c7d50dee1b9209ecc7718f204f41e849d596ee2ff44ec8b8b15a62812378c8db0de2234a4e3c0b7093d25664ac86c4932f279c08e8391153d26560b18160931f2cd460f42a58556295c152470d966a1c3237bc3bd0dee2b624b9c8e3152d01ee03d84ae92cb2bf44a4495d9a62225249dcc9908312436616863c91d7248c559891e918703045eb48ad94aa055a44acd4712911bb642286ec90e324945498928904b24d443b83d915262492316c7190c59202e5ae8d991015204e31f8c569017180c40548078c7e1d9a3f0cd1f1a611b3e4ed83bd0d9d1f5639589db0d4214ec5be47819b061dc66a389491add1db63708be88ebb2504467474d992a103230bcb7717162b4c30b408d811a27c21ecc87707b11c565138b408deb22ac58789d50ee11ba643b86e88ddb12644cb46cd87da1d72316c8770c5a255454983d88c5b255437445f389f605aa2dec8830e290b9e370893505cd15ae37d8bcd08ce15aa297c52f13c9146e28d853117c5127e09088d88403080424f452f93022672153c361054e0d1404c846289a314ec2b4443b905e1c8c415443592fe25e44f941eb800e27ca0dac1eb10d5019e12c89351302019c21a843b17da06d21f0c33d069b1154545419193c60ff426584d103210c5e4f286e1126a2604284430d93b623ac204886517450b9e29388ac85c71dd43c042dd8daa2bfa159c98b12b90ac656889e4832b0adc13e88ce827f037c4f1845f089e188207ac5dd1059017e3ff8a7280b31874539404d8d421042025c9e7040a2fba024c9dd13021db201ec05908ee00f2023cc77027e31e201ec9e300b211e4024831b13b60c5c18689dd0886016423d82e30096276417389e70a5e0b8416e82e500be))) (q (q (ReplayFast.packedGroup 6 0x17a2dfca230b7e18e2206c0e108192a8624c896707fe126a223cd99088d2a0e52a862a94df1ac455346838d0612ca531c9db0d562caa1cbc987072d297e59f8d3494bb07242dd403f824600fa52cc4430d0e297252bc36b0d3d294641a8b2e949b10fc57047d1887e1ffc3e84a41834e0d7a4a7c33d129e28e62908508945b10540b38160942304842354a0b824611aa4f9c6d915fd10be1b08344883b107421745c994de0d7a2e3c5c70b9227ca4eac84507ce2c0a161c2c3057e0d0a4e7ca590689271e4438c1e90fb0704597431d93ba17a4343831c894f21f425349c581e618924dfcd35131f352c32b49839af61e524b8c20504a2285a37bc20f0422295437b494988c611a242dc04f10b524e64c08c0a8f3702e45654775912a298c3cd87750a563032479cd15113123666c48d9c917f28640a189c891331dcc3f3889488bb048c22e488b94ea1f32444c7ff0fe5065e2bf819707b911764ef818508b9150e1da854290eb03ac06f8b0a8b97308c2e58c2490d7118c3ec48618a4e0de2302c9e10c0a31c21fdc48101460fea12dc83304b5205600b80131709202e05880a318e5146e44285e90a3510ae444842a87970f2c21547c79112222a2a6c3cb1115109e2a68426883b153420e4407880e22623e0c4071ae9195e2038d7280c3018445f463d985e18f202ec05d0cad1dbe4c789e68ed72cdc4f344a78f4e129a3abcbef13cd1c6e0778baa8d870dbc5e64079873601e22dec2f91781152e0518b14890700445264411850a02f417d8a8087f31a5c2a5437d852a271a0b8c37d02e10fde3e389e087c71ae4430416d82da0fe21edc71b139d0d5656d89da854b02cc0578642816b03141aa4087810e02d42408087016a19f415243bf91e60f6a152c087016a25544f1847d0c86120c40c41e78c862c7a05ac0b513b906d64ed886508122fd45db8695093102d64aa89e3010e02d40f389a1134a06d2112c2a513c906d62de86fb0e3221942968411069a06d43bc878d0fba190c28d822508be113c22086c30fee0ddc4c38a3883cf02d44f1808712aa1c6459087190df616f40dac41107c102d64f1808713ce18b44f280b513b225540f381ef13be1d5c4d48a93073600a41028211036a276c2de871908120d3435583bf0d9e0f8c1fb88708eaf277c0f781e713c6021c4f3862d13ca1c6405a89d912aa1cec3ab839113cd1d5e0148205042206d44ed857912460efe4ed85bd0e3210241a686ab077e1b3a39dc82f0fe10a0e40082828caf059c52b43f78c86276c4418c73117622f429a8a2c877f276c2bc86ab07ee276c32b8c73080629d429a83bf08be1d5c3a987cc836b281c46c89c7143a2414246833b036a00a232bc9db08060fdc1df86570eae188a364c20504aa272a241c57f0b022c7a05ac08713c6255405a847d0902190c58f857f0cfa206205ac0870b7a02d43b589dc816b27644f1808713be18b44f286fb108a1dbc364888713ce27742218b0310620fb41f38a470c860aa424180b513ce1bec4aa88ef043e2efc08e8346816b117c24c835f0db602d210fc21f137d1b264aa8719010e21c4497893913c616f442289dd16060f9c36483dd067a206429889a50e751dbe043868713b915762ae8e0a8ed7211458183e70fb91cee4228443160620c41f6875308be1f444bc8a968a6314c45f0823517c51ace46e853117c106ce0d9886a8cd3123405dc1cd01750bd617a89dc8c3304840918ad68c2f2f8446989930e0515ae078877882732be41ed4135826a04e40568bcc817702ec62e455f8fa6103a2a5c849167513962938610893f26a4396891e891b084424640238266008c09b425b84b6152c380448d88c62cd44e344838896271223fcc63176911963ec855f153d10666bd8d82881b038c62343b7840a0f52104c53b0f8106e630c840c810f276404381b913be25d44f341b993ce021c4ef817913b202e408e81b908f60e440aa41b9991a2ff41db8061117e2ddc20b8b830c7a316c4ec89e3010e277c5728c990832318c4aa8a8d191a2ff41db806110ea22fc5bb8417170618f462d8881079610ac08e8179108a276405c8df9101238644ea8bb507222bac64a862b13ba1a64206807500ee110c54e87090a262cfc313852f07ce2cd424f8a5508c6119423f88770c860aac5ac8de91c86265c22a8d6506c235ec23386890e721d543a18d150412369442e823b0fd606e44e8447f8ad6265a232c443108a307c4d5443b9282234a200cb3506890cc642c89d0809b1bec02642d588fe120c19e42a790ba10ea133c44f06ed06463588c450d65021e4ee826713ce06444f189d9010e2a344ef408793b221dc4f289e7072205c40348de9110e390c6bd89db191a37e44048bfd076e018445f887512aa386455089df170604745c089830c7a307c56a8989136e031462d8d6502fe021c231888116b2265c61c83cb06c2119c0958c4b18c62b9463b8c5518d632646408419192a10ac2068b3f05aa220c44289db105e1c8c42e848d10c210ec4cf83310a6a0a9a198c9db0b5e16dc1fe84030c46190c5dd85c906610b566d284651396345412782d486631f4c5ab432f8f1a10043c2426793b2099c4f38a8d13bd0aae43b89e506b2082c5ac426796ee105c5c1863d032221dc4f288871c86279c4ed8c8d13c62ff44aa89d509120e44321845512e2) (ReplayFast.packedGroup 6 0x24d42f144db8726136c39dcab512411c4634c8167095d1a3605c80bf13b619de4ab8be6838b0cec0e28aef16a919ce2218833096517d642c872d0df61de22f9c71d0e4618722ecc76d13c911fe20b83c91832243423f45d387e2251c2cb43f58bd60fd22e6c8450fa116f63c68b648b4f038c1f68c7e8273318c09c455d8aba38222cfc865089e1fda1e2c8450b050b8e68a82e2822b27843d7896c821b308c612811513b217144ed83c50219164e38c8955098d14ce52a811b179d14264f186fb1909131e37d88650ef112fe1808abe87d30bec55f42f78bba09bc4cd421f81860c04177402b83ae00aa0b5c16b13c907861b784ce805700ac4f3410f908a0fc425640cf8e2e1cea04fc84d142d00ae067868b005614241468323071a15bc4cc80d305de24fc17c83f1108a0ea426b858303c2027c5f686d50db626d43718a40819f033c069802b023e14241468323071a15bc108820f13c62664177893f13ba1a142f485eb13be079c1b383e90676087c2c640cf819e00ac4ee89df0a120a341c185eb0bd21a14069811f06460e342b789e31332045c177802909f624fc17b826913e22fb40f3848b07d225bc2c7840b0806043c07e41e788ae079a1c1c9df07060db457044878f4a2cc2015c02b0b26278a067c59313c500ae284828d00560c8c1c6856f1332034c17780cf06461424146838d01a60bbc2b7802b090e2774342894d11ee01a44ef817f17ba1a340b28ad1071223fa067c2f9108a1a2c1f88583127e0e3414685d3148a033c25f84c711ee16f436d89df122a242c5f687590a66278c2cf87c50b990e26136836d0711121e4f1850906460a341c680d305de24fc2b7848b090e277434285a70426083c50080dd03cd169e1c6849117ba1424146802904da17cc4ef459d82fe169a2c9c7a5091d14962318b848a1327744f28981126e2e621a8c9e5126e21dc1a844838c0e227220dc987152d0eae4c58c4080c7018c11f435193ca149446e86c486570614410427190f227ca015c9e7135200aa12fc7fd0bb108de1da8ba2835b278c22f85f506bd00ae015828d13ca27740b5c981156100ae0eb8b6b00560c8c0b582f901a60bba0b5c9e503ae2dac0158b890ade244c4ee83ab13021b6458b40cf88ee1a2c2ce86728057075c5b5893d0ade033c4cc823713ba1a140eb8b6b019e26644f1893d005615bc48c891313be05ac1078bdf035a28041b383e908c61634090821e82d72dac06789df14760d440eb802904da09a40eb80d3022e01a408e817902d508de3458477108a0fc42a28a650b3a0d7c48c8a60843f027404a41ad8daa2bfa0b5c16b02c1035e4ee85230b2608dc17e40cf93ca1b8449e89dd130214a448985088057277420d8b6b0426075c60e891316d6084c0eb8b5f133224f44e989e30f521e9c4ee86850ade035c4ef8acb0056033c5b589e30f4e277434284910cee04244e585690a3e097c10f859305fa27ac0d684a104e20d7c3de879c819f246448484830fca1f8c22788c911a6088406787dd07d20cac38889c8819f2dac01485dd019e211c034823e89072dac1098acb03ae15bc4f180290bba24f42418ae108ce1bec5c6448396d6075c01485dd13a6246448480cf108e01a411f441b88ee26421d5c9dd08861a140248b470fb9033e4d289a113c6277434280cf0f521e9c4ee8685015e147c28d8aaf0b260bf40d684a104e20d7c3de841a819f115c1f48ac10f460cac2ce835f0f7a0eac338896a8057075c2418a111416018c19d80cf0055156e4f2894110a2304c2ad4b5f93ca27742948981126e1b844898508964b2c9442846738d1619ca558c9e5128e2e6210bc735042d153e42283f10a9d29163458b7a8f03034c1ca82ee821b04341ae45d98ff2117c1f785d88eb7180c3c08d9881af035c4f3409f908a2e0a04bc097013e205206bc1d713ba06c406b8887051a27944c08b1681af0e3419180d70eb6291406982ee8eb72ac449e882f03621c8c1f8875a9563035c1918ab1148a034c1774ab181ae15bc4cc89e313ba1a140d8893d158621141f885230a3e163c3ac818d108a0fc434287a31706115c2c180690d92222a54ac5e916bd222e311845f11152806109834d07c20dd42318063005700dc01545f380d2034c0bc811d022e17cc5c343e188ae0f823cec909123226844d2841b8de6280454a82c70f3a147446940d78362279449b89dd0a52260420d8ab10a11033e06b80ce8b4f02b42d380f68bab17543e94bab93be06145d14ba9941224322ecc5d90b1d2ca64d48b2893a7075c4e94ba793022a3a594c72d1651253e4c0894e9747277c1b780ab02652bb64ef836f15d92e2618087ac970b09bc62440cf819e0cea5c1c3f1127a2fb43ad416f8e3224d443b816e96eb0b0c6fc4b6f854a1b0a5b5c39313cd18464c0852108861a1c3084a3d87ba28f259dc887123d26fe58c89be966f19ec33e891e965f0fb427884b093ab12044ea4b2b87da12c258fcaad17e12c566a58406810f00f404342e39a521f9c1714b0b84b2285a57cc1c11839109e2138b0a8dcf2fb437345cf88be173c3e944278db6219a209c42708252ba63438c3e891f26a424782a695c3047c1a14a5994b2277256dc12117ad2b2e1b08a3a954b1f444a049c390ca270a511c98100bd18e637d886515b106e663181b88a33126428c405f8882)) (q (ReplayFast.packedGroup 6 0x2e7e4f089e510ee2de43d5834311162cc25cdc35f0d6210fc543865d154d2bd60fa8b8303b627940a9814f13b601cc43b8b9b13b601cc4ef81f51706076c4f28153029e2e6457a4b9b973e25bc44586c113ce06fc5cd8342973f276c3558a8697370d841098b78960b1a1c54a4af58d56277c4f087c515ea2de454340878362021a531c68b14c506ce0d989d88f0705343c14a638ade30fa10bc957042d07d60fa89de919f276c29a8a6283eb07d40ed89e510ee233a0fac1f50a87279c1b78b8302a6053c0a4807700e6252405488650a8604ca467c95503b6279463481f59706076c4f2815303ea276c07780e11706076c4f28153029e05245cd89e7173227845828af513ba110c5cf8aec83eb237443b86fb12aa233c46981f502020d844364b9f977a183a5cdc1db13ca149c4ee4b9993ce0dbc0df49499292279a5c4c40d0b5a16a44a08be08453363c1148d90961b102c05685a916192e1e43289d084cf10fc13346618cc2198c40c48258e3a2092429c36d065b0cb41d7449f87ba127a273c4f510aa139a427c84f150a214a2cbc5290b2d2e0e03b807517061a7c4f34b8383b618b44f24b8193161abc4a98c4096f727944c08c1317aa1b120edc1db13ce0a4c14a8a5496b7255c634449f92aa127a3e8c4f107da1f42402cc09100a14aa255c84509552b0e5ad89da952b10f45534a53928e14a4561480b936a0d7a31bc93d0c6d076e0ed89e102a6053c60f458d85f20c8c17742db886e0b6a152c2f9007a0bba0d9c3f10b19067e0cf81b284cf13bc3ff826683b727740a98a5313be053c4f189e716f62a5403b81510d0e202c2318acb153e2e042f482a50942076c3614b8193be053c4f3815114a62a544f1880b14aa00041a6806913aa0cf2405c34d06ea2b6c1be8c6513b602b44ab880b07c2190c3144a9593be01dc0a98a5313ce05440a7888b0686278c4ee8463091a0d341ba8c6513b602b44ab880b03cd294e0348a528bab2a544ee44a5894a17525bdc44313b9294e4ec8a5313b92dae28d81ac95e7110c56245c9976e1722478c88b11e2279a2abcc25184631dc63c80470cb2155a53ecaf313c907463d088948007011c00140cb819607445274a7791162a7a087c9910d22110c53e810e86bb27641f88a76800714ac4ef800318120d725b2c9e510ee2c5a1c4c9db07fa170422d431f82fa0c7c1c4405793b230ec02b4a07823a277a1bbc44106ed0b7644182dc8c6f1c8c5b24035881600d4019863713b504064f3888b0d8204744ef40ff93b603fc503810096cb15bc4d4873a96c715bc2b280c9179e276a5afc11f08d12d560628b8096632554378405793b2159437785908083010402a805713e12c964ec89e50a5224dc4a884bb16492a6e0928c6480b7077c02d476183961e02190ca9b0ec10c46188832113e1126e3c6849a95930a7c2314a138f1a284a55fc205071a1f924a8c9e50a5224dc4a841e193ce0d6414381e0826f05fc09b44979636125a558c955123d2abe0e0846e93070b0407b46038c06260c6cd43b193b602b41d880f694c31d7c21e8498894f1cac25349cf93ce273c1a446778aca19da529c4771321293601589d893e7278424288330d0e110c4f98830940b276c204896309451d8e21b8aa68ebf1d7c3b14993817a2a020fcc1f9140a2762445c99313c5184623b843f108a13bc1f8868b097107560ea89408aef0cf420185768c1b1a6434381568c0b17a4308425f84be2762033c06713c111fe3068604842f26a410b442793c2211421344539116278209ac453026910a6214847e8eb310a43ac45a781c2169a06bc0d713b126d64da89d88def294c37b42a78f4a0a9a173c98105cd0fee05883fa92470374491404d8146013247fc0a311fd2916146888712ae186a43cc8790f791a36063868c819f1e940674097801e025a520c1c31711282e50589e693ff27fc4f24a23949a278202fc05f13c121d651189e0902b03b443a42dd8f4e0b722ebc00f102906fe4f385d70685066e0df819a869b1ea41a64501909a1402086c11d0ef9006e1c681cb12e1006600d8019021928ae2b287068d0713cc34148e589661a644724a1192aa321a0b7c95502dd2806384899c93e701ec63a4725823e0d841a2446788ce1c924f5c11f08ce0d0a401c5510c95156e49b855a86f7200c42a837a8d8f150422786c68bff0a344cc45b993b224f41f885b88bfb17fc2fe8aa69247276425d893d124510863c684209393094c125810493831d2c24c8747034d0e1e0d8821c848f0e1c136824692df03b40718957173d1aee358835f089e13a2245c40309161aea4b6c9d90d160fc42c6496b93b21a44564494d93b2248e28f8ac292430e5449043e9850a0e540eb83e89243075c637490b89321c6436689c08ebf299c3af48ff8e4e0f745cd404d92aa0132247c7a5091d1cee39d89228b3b167407cca2b01f123de443828d12aa21ca410c687096212cc1f6843d12811fde20a806b13f106de5b1833a833706dc0cd47e586c228ea3f1c9f105fe0c3a17bc2f713c51f461c084b709620eec426821c8d7b24d435e4631910a255c318467790ee19da3dec6d715fd1e8e03486c88f3b20dc54e476d92c62fd20d5c963175d00b64f2835d035600b23acc47f0e991a9e35389e2846f05e411b41e183c2279a195c9db064600e419545e38dc2) (ReplayFast.packedGroup 6 0xafe34382be92a70d6451d45af881616ba2c6c28d0b1900264a9898b001105064ef836902812ed61c88b88975b23042084095801e239c04a4717906e1c5a519c361139d057e0af8a3302b5172620485c915f50e965c583a517592bd61808b9e900b0f2457a8bfc8f43303c4024657931e195c3d08d3097670fac289478183ae0c8c3c0456193b61aac2b082d0976305fc3558154975b204c55d8416946f0e3c14682ee928b04744f3463d93ca14a44be89450ee90f0e04e852913ca0d641e141b393b2251c0d943c98792243431e8a370c492e26039818102a903e607c89da8e0f312c3a68c63100d0d0e54f834313ca221c3834b8386c20d220eac88b167e07543f643af875e2cfa5c0cb6317592cfe445836f11a52c661b4836d03ed22265c58ad30c5d089e4038a090d2506f64f1844f111106a60d48227037916be01c85ae8d4b0eec38845cf8ffa171c2e7412182421a923b4c6e30d161da254dc6d315c927164f1886517190d76348835c81bb0374486863d146e2712402c805183218f457a8bfd1389264e4f088d18dc2260458f83f690ff21fc4c943cb971a2782132c00b0da6220457283ca83d714d446888e904c2099454b81ea930b26144ed4a718b562e221d3c805074d195e6a686568f8335343e044079a9a101a446cb3f11191d9e59f8d368ecb2c64446474d99061d32030c06118b11b4e0308c5a8017018400541f983f21d92349c1f90ecd105e0fc8c568793105c34940f3882e0f2206ec0f30d2502ce4ed80af01ba02cc4ab86ce80cf0954033460b8da60cf223fc60b08fd1f0e2f487c294232c6c53849f387222e0a2c6c1c30b1915de4f989dc885304242bb41b9885206e245fc883117d199633289e08d5f075c35745538aa6276a1d8c5350761127e14a8a9a87f721dc50840b7815e0fea053c0b7014d10c63d484308617127c4f3426384c60c2a5b6c9a517010b7639082dc809b02bc02648ff816223fa491c0b3124509c63d38270812f033404b487981c22db234ac50d0e35172634a85c890572174588882a8fe31c7c3d888788e2f1c5c3f84b09908a27642dc83f117612b6622c8622932722044c94a0582ce2c221e5c93b0795264e56c83ca885f10bc4ed4071839a01c2402c0f30791011e14b89928033011c00c8bb9100915ce4ed857313b61aac502428b92aa0f62053c0a7051529a642283e70e2129364ec85cd0b72194c1af499994d2276245fc72b15fd17c60a185f08b3b276c0bf80ad0b39128e4ed84a30a7616dc0a38714865b0bec06182ee84ef266452641a5895a06920c3c18704ee0cb23c1c3910f451af628d833c875f06744a0437386e60eba332c9810cc909ee35e89e6831f063c13d44ad8f061de20b6c3ed02da12b22e6c3f1034d16fe4dc85be87ab1e3445f420388ae1732100c9a513420802009c013001a080c1ea4bb18d0e110c63f47c38ae61f0a5d7c4b5028613a24c2ca27130a0d7a012c33b004a07125d6c8770e0d21be46b886e84571b5c19e42278456089c0824b9f83960e3417745538072154a538c11b17ae0cea25aca7109692bce279868f15e52e6e38e81d70c712e5e34c868502b52e3e44581be970709bc039820504910e6620e839908252db60778bbc878f276449b83c696a7084c1a24b4b908a194a4d3c4550c8503e607c80f692c3117c43346bd852e2e62357c71d0d790eae4b086af134e0eaa352c9df06de1a9258ec9e1007a06c43444b09818e0562157c72d055d2bd64ed8c0f0b8a257256ccae51275190649a86d70c81296e5778bce8b3f1ffc2cf44cf909a272a24fc34914b6133a051c0b10146127a0bbc17713292ad60d38940956315e44ab892a94bb1bec4b18bb286ff278c37d8b08861705a41bf830b178d018e12a80629123279c1a28887051a2ac2446c88d11221e8469a476d8df61db2312c4170c4926d61d689e490d702ec43548db8e3227da31ac2050c691b764f286dd11b6213a144c2891041260e3d28b1c92bb3064486484f909e2792466c9e7040a2cf2292c38f1242083c292455593b61a8c2aa48cb823a1e6a412c17302fa27c23bacb9713c91bae4668ab51195194e1f88b6c8a871c8c4ec893d0a8507463b981d08c9b279429382650ca6193457188508da71bac3698bfe8cbb1c8c35e46219a521f9c4ae41d183a21dd21b2c9e7023a2e621b1c36506c5150e41b83f1075226d45a544a98292278a24dc07700ea2352217c95f15850b060eb8824857f110c25c42818e3a070c56c41f58d622c120edc2bf1305065e44380ad058223320a9c719154105461ff849a800b1bcc140827f0009053e52e86208293277c5c18153029e05242488af5085e279c5cc84691746278410983b502a22e3c2f589dc82a3053c0a98b83085e277c5cc81db13ca279c4f0846904260dbc360836116f22bd40a48ba3076a07d40a88491032e01dc03989490a862a1c1ba86b110ca19c435084e90816255425488ea885f27740a98b83085e053c0df888b0cba01a40fa81db09222d4c1af86b116092d4e4f288771661197603981f501c619743388a868cbb076c4f2807301c621dc0fa8a8712aa19b4643442f93c2211421789e108862772217c42f01c607d4248806900e601ec32e84f116a60642217c07313c207d40ed8b8302a6053c2488069173627840768b9f06c210bc3d581010359))))) (q (q (q (ReplayFast.packedGroup 6 0xa60a189e10146278c01482050c5a0a341ac8a3b13bd00a623b802880c7277c0c2820508162b841c183690d8602b42d4816f172227241728a1680b7255443b89350df60384075855b0a4e051c15c875c800f24d443b811f0c5a159c36e82050096075c0038405053a0a7c3ee8b850dae20845434029805221dc3168411017a1c644aa82050df61a1c205814900b60a7414f82e105d2018c4328559095a08ac0fa8967087a290a02dc62d040a1a1c025814908a200a449a88770dba10440a38a8700b6053455f89de83eb03ac1d8875c80b7060405e82051572016c0ee8a2c829b1c6461b862913a214040a641478ab6119c2de4029926a21dc36e82050c5a11dc333892116b61f7a003cb6d082202f443b820503ae1eec191847713be047c025840b0e4a0d141c180071792274c01480fd05ee29c2003c877126a1b742de86b10d0e07d411585fd154e196c425884110da17e40a380068ccf0814343840b02921e8c4e584cf1656277c2088687017224d4102811d02f216ac314816317060db41b48b4a8c531b74619843d0cb517fe07681f482df102c05685a91461050e4f389e113ca050c1028359051a28ec4ef414393ce277c4f2816f0e3225544f189e102861a1c2d684810c862cda2d6c9e506b2081438c89550df604744ba8a7716b2156c43889c10a5905be4f389e113c6028c0a1804b0d0e102c102816f0a3617fc52581d303b2239c23b8a770f46052405c8179132e272c26785ab10a60da43848b2b02c616b22ffc205081611dc08e87a3029202e40bc8a770c3a08fc26785ab132e09b417b8b2b02c60da42d6416f93c2278c051814306b2081420585ff1496074c0ec88e714ee2d640a480b902f2272c2d5816310a605ba2ffc9e106b208144f180a30286102c08e8149017205e453b8b590c3a08fc2d5826d02c605ba2d6c35f16961bcc318416f932e0da45a585a9091216b4314833c8287277c4f38359040a27642b7893d11ee28ea051c9e3014626a443b85ff02dd028e4f0814313ce17a44ef811f090a278c4f28bb7183e221c4d480a3147117fe38f87b10f79050e4f1804b025312144d4814315d204a451c414d829a1b322dec0e101d6196a2d5c11d06710fbe63183ee8b3b278c20783710e05156e37d895511a608841eb4531882e2824409451d851a0a9226ec6bd06bd001e00385e6897319d433c891e820b2f2408283690691124659f8b8286ab279443b855a867305e40a481608573222c458826b970621420efc8830fb9050e2f4857f15d1049e0eb838d0bfd03c619c851c803331ac00c404b8cce279c1c8866d13ce050c4f1804b13c223444f280f105f6110c2d5817f0d0e102c14681df06360d5407c8211024e2a7c1a282b904d5077e4ef89e30096278446889e502860df442280f1051a1c64221868708160b740ef8211041e084c24688c1065a12e401e84910dc606c428d85bd08a509ae13583610985077e4f088d113ca0df414682fb017a16ac2058acb098600f42ce82ef03ba077c46088f106d62d0c1eb44c393c221140d88b1f151d03c64f1804b13c223444f284c313ce0a1c07842a988b231ea078c9df02fe050c20585ab098602ac07c895513c6012c4f088d1108a110c34382dd056a19bc5dc80f1042631ec1b082a90362114c28d8bbe89871c644aa84c3110e19c448f44c380962784422895513c60b743378bb913ce1bec38c88d113ca110c0a1868713be0df4078821308c60d9c25c81d909ba2eec29681bd110a14c424c44b98816241426184b281e3279c4aa89e111a22794422844315962f2c55687a917e2309c61584b901e21d4c32188728cdf120423e866f1479290e0dd83ac8097012c33883fa8097290c4f2804b13bd1eb60eb87ac948718b4521888712aa19c440c4a4393ce08144f283591476277a15fc20506b2290a0a1c9d90ade276434382bf127a050a15fc9e317ae0afc2dc892317c50afe5eb89e113b20fc426182be97c712044f088450dc62f7e22b86d508a52f5e4f3820517ae10444f2875713bd24ae4aa864312552f5e4ec893d0ade1c64338873a929f2794370894e9043237442744b186c2196a13bc1d704ed0e1e4278361070d08ae43b89350dba1a1c59584b1160a00ec41080f106be213c28d822a979b20dc415c72310552df64f3835916f92c2e5858bcc868715bc38e861906852f5605582c301f100665ed80190e0d195e68e8656979b027c2574bcb959628ec1ac8c7a97832b4c20b4bbf880a0f8243dc45f06be0dc422c82ba8287051c0a1858e8923124437180cb186110ee3d388be87df204c1f743af940610ea0eac3af03a905160a2887a977b051c0a1858a97770d340f344d78a360d7a208c9d90a52135a1aac41106aa230232bc7670cad0afe42282be836706cc4ec4a3996221c5a0d9c52903651ebe4aa8b20874727944c087af07461adc51c4bb9828a050c15f45d38a52174a595c145165521ee0a184b68ed3051461542cb90f62d1210ec9e1035e0d6410e42c5858a0b2c07c40b18d562bea057c0af01621da23d0c7a1074b303c4ed8b8b16ee2b4c31783a48ebb0a3414b875d13c921f6102825110f92ede1c6804a87df31ac38343b987de0ee23b1c7a50c4517d60d781e4820f25542fa403b8d0e1d8a017c107005e00ea5a5c24b04a627244f8831501f5202e4ec8b4b1015) (q (ReplayFast.packedGroup 6 0xe4403484631396020c1a542ab855625d44ef42ab93c200a44ef811d02f2276415583cb0f061c8c49e839f07222c02200c35908010e7e06980d50e750aae15580290726059c46589de855701a401489e113be04745e283930c5605e431a89d901a22d8c155893d08dd097e4ec893d04be267c1cf450b8a1617b21e5c3cb12ea277a1e5c02900d20e441e580d30c56277a1e5c9d90052278c02689df127a01a41c8895513c61bec38c886502f204743158b9d170218d4068887313ca118c32182ab14ee11541e545ed8bda196231ec6430ab517fe39786810bfd18d606681251601136e49e872309b506360c1818c8733384470685ed0c7a0e622ffc8ab0bfd0bf66f4863483672c1c17e40298366278c0748028836706cc4ec89e712ea277a2f2ca0912b90b666f489e51b0617f45ae85e50e5e37b445c8af70bde364420e880f0bb60b6458944a58bde129232cc5db083918de06e8a09074d06ce0d989e513c218dc20b89de8c6f18dc014463d8a16176a31acded0bc908ae44e89fb089a08aa2ffc5ef1c2212962ff841c84bf276412f8523094a2662209ce11082617fe3bb85da8bcb37a44f285ff147e1ddc2ed841d0bca18be45c861105a637e2314cded0bfd188669487e7112518663e78e0e885b10b47014611961e22d22ffcb0f1c0517f66c48d9e8bf3361c45145f59b0e367a005c00b110117be72187ee8bdb390c40b45db9c8617ba2a5cb2313b513562a589e0864f135419345c98b92276a1c3c6c5070d174e23c8bcc8b9f221c3ae400d801a28822dfc7f90b9d080610089e2899317ac264452d8c6a279a26fc0dd1781127e34885d288cf1aac3e142d789020b5a20bcbb713cd048609089de83f30c6c0fc43db8182127a05bc731016d0c6e1e48416805300a44f34285850a0c6c233414d886a13e40a6420190ca1422014c9df005225d44ec4029805224f44f18201005615bc1ed888508df255443943dd8c9e10d21edc3db17750806014820113c50e6e46288c70c75080634282dd069a01344aa86fb0e322eec1ee87dd0a5a147c10082fc8487257c5fa400990c626943568008805300a44f081b313ca277c121897513b1090e4aa856f176e137a014c39b13c2081412a89e300d21b244fa82430bba00a423743a7874e24322d6c9570af2249a2d4c9b912b5162e30388a08adb0c242fa44119a2a10422acca1313ed06ce4f381b312ea277a0d9c9d90d0a15bc0d9454b8ffe110443a86650f56133a22ec9df015611721c3c38710a114c631e88a8831b06342c54519824a029a264c47d0a95028e05189e6830f0db40c344c593ce08144a942e187760b82065c77b15521dfa019c03301950b5e2b682d688cf0be43b04095853e0252228cd151a521f9c4df44119a3a18821d1c7410e8e213a08ac9e5022a27843708981105e24d435b83a30b7d0ae62f3884e803303cc60c82b90c5e14c400c440593ca2604609894112b10f762b7893d12550ec636f86be870717ac5f6434f88ee03ac2ff4343852a0712193ca1709922134593431398ee31e416186590a310b966948a5f057d08863bf88d3119208844e0410587220412170caa709ee022216dcd1f1a622592161cc7910f231da15fc7e7131d0ae65d483c88553345447987730f8108ae5ae8e430de907d64a5892d10dd074622f859c83772eac30b41438636050a0b7c32701f1050e14b8142829b193c1bb414786d20d3a0a1c0bd15e904a61898040805311dc094800713c600a408f85e90bd6277c42282dd03ce2ee41ee8367028627943708877130223445f4827b115e1b9a0a1c84506de110c1438c1f153e12343e284590b721182098cc0d03a100a64f189df025221145dc8443000e1a1c1b7811d005223444f282870f8a0aa2094c9e313be2784014800713c208145af88870bda17ac2f489550d4212e2014c477000e0dbc1028687023a176c0a4802902f2001c055804b0816298c57489d90b4a0b0c07c4029820a27945198029029205e41b78205076e11444aa834302522762014c411126a25d4385802913960532094c2050816102430c8bd4820b0a1c15f40fd95961752003c477000d028e2468a9e800f277c051839513ce001c08e89e305ba03f45df86b51245028e4f38391023a041435a89e30146001c4aa87190d0e211416e8a6d177e25a428d8aa0820b001c4aa871913b2248c49e856f124a278c4418bbe8147047407e86b5014503f6343800713c6279c08e8845177227544188bbb12d2131425e851b0a5e0d7c22f86f30fe62e343d58a768147001c4f18845177227644c8863713b224f449185b9000e279c42284430f4618445dd8b09135604c456087ab15f1018e31f870680b7032405e81b2807720dc267400793ce0e444f3800700b6278c4f082050c5a17ac025812902922b3c4ef868708fa17ac38c895510ee24d420886fb086e25d401d8145075a30f40dd890b14ce27ba02dc9e713be2794003847d13c62784343805b00c62edc4f0406393ca0d6410285ad12aa1c6408e89d916b224f4438405b8bd6279c1028687029210dc1b582db0f46133c5be851303b22f0a003c00713cd00a64268255165618a2003c9e1040a278c0a1862d0146012c2058411126a21dc05e8029023e277c2b386dd000e016c5438063053a0a7c17082e9106a285c30e824b04a609cc08289c301f9) (ReplayFast.packedGroup 6 0x1adc1cf89db181e22642e583be810b0e444c985670bda307c4db888702f2276c042881a88e327943708981108a110c49a887705ba1b743ba89ff0a4211c41f683e7040626722cdc47b08ea296c25d89da8b0b03245da457b818e0bec01e8a3689770b741de84da882710d43e5439f9b4a0a1c1698c1f1af635944fd8d6f16ba0e7a1d9c3590432229a173c8dd05cd0e0e4ec84bb0a850bfe5d0870882c70e344f882ff02c50d4e1a9836906150d5e412899513e1058e1298169178d04ae1c680c70efa0c7c10287f500ea01dc34f81470d9900de4f189dd13c204ac4ef803706ae0e34102846b0ace279443b893502c61b741ae8541017a0c7c5f587f50efa01d403b876b0d3e0da44f186cd0b462e4a1abc56713ca21dc49a816309120ba42e9857517250ba62b389e5071a0814235887716b627741ae80c70efa0c7c16489350dba255c24481d70f760d5c14f829d05d2104c52a85dd1762091c2398383089e16121c1c38306bd0d5e1a2814706ae1f8a1c1c3ed07fa19043674247953a19fa0b1caf108ce0e0c558414786a6051a01bc12b071a277c4ed854113c2159c4f2820508d6277443b89350dba00dc41b879d09620d3c4f1800706be23fc28d85d2806f0e34102856713b615041d089dd13c608141c681d70f76276c06985410ace00dc01d824709521df201bc9db01a605e418f838d08d6279449a88770dba2a74258834f000e0ce432d835f128223fc0b4816317061f9428d884f06d21b5c2a5833d006e295a1d0c9dd13ca24d443b86dd13b214f414d86910a520ba41a287e5074216f41d984ba8a8311ec23b87f489631fd4566807500ee1a645b4870909610c861f689bb0f320c8229ec9d90b560a6a286c9d909760a6a1aec35d13b10f6623b80070321091e102838d03ae1eec42682e9048e0d141a98610825704ac4f143b3886e29ba117c4370a7907e65f6843714f504ae1c885a507b2278410283b3072216944f28359139e2a7c2f68c8d1c32359c68a8b7701e6277c5ce8b631af6276c607838b13b22ff42ba857b0da6287c4db862500162e2c3d0812b1896153456985d30fd2318c63b81f90cca369449d8bdb181a08ba1ecc9e113ca307c4438955103108be3b28d1d0cae23cc303822e8537294c4ec40858aca27642ba8a910afa24d41028391151a0f6454683911732221c14c829b010a1abc52a87210be62fb428685e102ae1bfc2ee836b086e115438885410b3616b21ecc87707b22d6c3908bed0dfe10dc22a85a10dba29dc4b745a18d622a9c2dd86990d1e1a5c434885515d6179c0bf8be10b4206422d2c71912aa0f622d1c8770b4a168c5ad81908b5b23545cc45ab87e229ec320843709750ece4f189e1040a16ac1d989d9127a15bc38c873a8b57276c2d589350b5916ae4f28359182a0e445ac43b393c2081431689e506b2180c4ee89e1040a18b44f289df03c2001c47f80bf0af215fc2e98391095205e42d58997139605a40b1836d06d2092c1d9854a8c070e445ac895510310b8602782e110b50e7e6c1839e8b5b21dc2d645fd8f2e180a20cc4190bf91b7e6bd85f8873f228457b844d073d1b661ad86f3167d1b360eb87bb0c230bfc3d645ff95a62e2c5bb8c550c6e1e822efc85d13350ba614e829f05d229542864413853a0a7c52a861085531a046fc8d150ee6259415485f90456113440485ff1ace104a210c5df0841184e6fc86810c2514e603585388a4b075c2924427884e2782283c33d0d42141a35ec5dd04de06922cdc3f30b351ad635888e90d69089e5bb8b8b0cea089a35bca5514b51a2e23b868b0a890a3e0d1828f05491ad64b986b0884313c41ff84208d5b0e341468a3a8c3b277c055817906de008a0cdc07714aa118c0cd461183ae0e5430e44ab8172070401b8077149d10fe07681ac845f37a42fc844d1bf208ba153c479054d08be6b7822e88731c8425543a9908a27641f88513087210fc25d89d9127a0ea440542c38332103a06ec0dd18aa2ddc6358bdb0e9a0b0c30846a79712300463744db8c86206a1e5c56509b508be6c1822f11b20f2a30cc44f0b7511162798646884709a412042ab9bf237a43b982ab1bf237a44f28b770ee622546b78d8315ee37b46fe8a3f0a16383430c8e0b088a23bc47684230f290aae44a8e090555149606c80db0a490b6624481e6845f37e46c7822f1012283416c4685944e128c22b81ac8cef01cc43e467596ee2222282c40b0d9d108e282842280fb01f41af45ff9bf217fa2fbcb570dc917262fb85c885b70b6c6b7466f86be1aec227847b16721502213c45f084d19b620485030631153e37089470a9d199e1c889708ccb201c55d86928cb3062c25b44e389c60c3231ac9370aca249a308c5050d2517d62778aa68bdb01d403b876e8bcb279c10288908ab3072c1db44a598d635bc5ed8410871703cc40240298052279a1b9c8650ab109b6136838b06e510b64f28b170db22c92209cd6f16ba360c2fa43cb96ba1cbc4508af7089a37b445c8dfd1c2612921cfc6111bda17bc2168412869724dc33b42ab9c2235bc5ec850a84bf07e45ed40d18bca0f22041ce190eed00a601489df02f204741c88b01017200a415589df02f204745e280d50106276426d893d0e460e7c4d189e30f4a0344066816b00d2118c5cb8a7704be1a9a041c02901a203344ef811d0796))) (q (ReplayFast.packedGroup 6 0x78c4ee89e308e2359c4f2893510ee1b743408de71b4a2b4c5c58e19191a00dc1c98d1516ee03cc08586370da6002c2a68d7b017e37e44ef8c631536094c49d8c4b18221d9433a82270c0e0fbc68e86570ece0aa41158c0d1b1e3644116800283c7276c204832f0cde078c51985bc817f27944aa86e9017e27744f18993006e0e4c11089de83f720dc4ec869107e208bc555865316a224f42a185cd13760e0c48881fa818b279449a898101890a2e377849e84eb27744c989e284bf2784143836f0f8a2b620fdc90704ea15241af41f590ee24d436e882307ee081434689a3133e20a441b8393179e1e6c11886990e1226744a0835f150a0d6c4bb884f070e222c1dd84af141e1d0c0fa81fb0599094e43b8b5b0d62255c05c8bcf0f3611ec34c85a3154e1f5421e843706be2fb454e840d0a76212c42083370d46179c5f0406380c617142ab8bfd04bd08de03b894884432e6424d862a818b2114370830513620c5c2ec875f07ce0b1c06240858f0e12643588a94806f0e444f1803713860212101c9e108be211422189ab06be084c5658c2683bb27842f48bdf0fb9029e1b08c26810b27744ed8085014e00dc4f18151800e164a053c037010a278c0a880a713b6077414689df08d608442dc808d1759077638c856713c221144ee8443051a1a1c4ef836f0f8a116440a846109321bb42f888f51431029e04289e5014e07720f1c9630df631a429a8887171e06aa0eec9db13c627740a88085006e07744f2899304f6277a0eec0070b2505464f180370e3218e40a880370e32278c4ee80850d0e276c37d89550f5e077400388ff143213b40f18687088621140f38457078a13243a1874b0fae21c44e387cc83c727841ac8c1f040a22444438a77125219ec11041dd850e307c4f089d503ce132411b89de82a3021431689e4819f312c31f40a78af20fea042c0cf014e27644ee80850ace043c4f040cf8722029c4ec80850e3224f406780a713b2043c4ee40cf93c2307c4438bd2814f00dc05389c313c5029e4f1803713ba02140f189db019e031c146838f05f62a0405381dd1506277a067c0c7071e25546fc8d290fce323468a8b7701e6304406886d300161534449810b0e32080c6f48567176a27846b28b8b0cea20243038ad3021e21944098c4b17fa05443f481b902720c4c49d8d1d08220b941718d6f114223643cb8425088e1cbc45c8d7b13be318c2a082ab019e36920f1c0370e3202141c889e304a60d6460f85ed119a17944438287136e222c05f83d702fe078c4ef8a8d179e138a129cd7b13c60e4401b87191c32277404282031bd232343f38d291a2a2ddc07989e11aca20244ef8a8d17162b4c08782a710ca2ff46d283c906361b4c3f4800b0f8e24ec44984510c0e17e44fd844d16ba0bf44aa815115ee0c4c63184a51b05080e10185671326278a125c5671326278a08ac83713ca278408a83e70bc502161c889dd13ca02141ae89db053627644ef8b9d08f6153c4f082050742080a10ccb7718aa17fc1ce838a810b02144f082050722279401b89dd0e3224d44ef820310ee1b744f18865138627440a889db0f36150434c84b107461d0446e8a6114dd080e38c828a818b1b844c085210a4e080c1af408593ba11c44f14037806e277404289d50d0e211406289d907e2160c4ec83f1124624f421c833c82db0dbc143852d08b22754343884508861f1434486d50fba169c63d40c5818a021401b89dd13be05b41c889e30432081453b89e305ba275434388450886169c1a78b6b07c1086642284430e3607ae16e89d50d0e211422185a7069e135c1f0416d8722278c109816d051a075c2b38acb098615ea0b6c9d513c60b743d489551479031601b89dd010a275434389e313ca1b844c08845088624d416e816d10ee213c4a787a91549021601b89dd010a043c4ec408593c600dc1538c631a2a2ddc079803713ba277c546810f17fa0f24369800b17162b4c18d87e90f8e323449d8765083e0e444f18809108a110c6d284711af60bb40428de9018a105c146812707d2075c6b289db181e37e42bd860712aa06c4261889d06c211345a981010e361f3451188110ff2172c1f783bf1a3a195c47989fb1ade2d746c1872f15ee22e46f68a3f1bfa142c70686270aba1a3c0b640c593be00dc4f18a8d13ba11c41c882ed108a110c70c839f0b4217b41ac8c1f040a26dc4e58b3d16b20a4c53b817f02f205cc0be812f04a60864125836913b60ecc59689f10912255c25d8811018a166c1c287a908aa183427381eb180a30822d0ce19073e37e45bb8d1513be00dc4f18809151a2b4c4ee810f17fa318c6d28471072235ec0428de917160c6c63580f307921b4c00587e90f8e323449d8765108a110c6b286070b4a084c108820f0e36166c54e852b17b6195c11586270df616822d2cde9101235ec68a8b7701e6043c5fe83c90da6002c569831b0fd21f1c646893b0eca181c70c8c6b108a2a7c2d2817913b6122425d8455040116964db847b153a312c349874d0cae08ac313844f0401168643281bc8b3711cc2cd439f93ba277c4f1803708e202146f48b77151a2e2c569810f17fa0c6c6318c6b1a2a03cc1e486d300161fa43e38c8d12761d941c88809108a110c082836f050e35944cb845918961f143038211041e2054349820716361d3456d8d1d0cae) (q (ReplayFast.packedGroup 6 0x2e1452888271392275c0624127800627944ee89e31326081401b8393007611dc4ef846b069e049c355840d06be04ac4ee8037110e240436e412b8fca2672093c34f13ca264c102839308ee1a1c4ed812b13ca1a1c4ed8393126a0d3c4c9820508ee221c36e83d90d620d7c19b8aa70f3a2cbc1dd8437109a212c420812682571f944d489a1134a244c4ce84f1165e2a9c4268841077610dc093411593ca24d448986dc8077277400189e303ea277c08a812b0262000c01b820503c20e4c54f888b183e221c4d289a115262774343834f031e000c25489dd022a000c01b89df040a04ac0f08007069e04c41c98a9f06d20db44458c1f052a221c4f189a5134226a4343803b13962cbc1af86f306f6069c0f181970d562a2422289b2832f0dec3798007111626944d089c90ce202e40bc89b301fe13cc3238196831f12a44ed86ab12ae128c24489e300762cbc1af86f306f6301413f8a890c8e1a0c0c7876c83eb1c644aa834f06e5078e137818500720b845bf41a78d0e2cbc4ec892303f22932098c0030cfa00da095c0030c5a2792093c9e5126a1b7400388ff024e064434e85e7109e0e1c36b89ec824f285c4aa82c0822b000c01b89e313ba0454001867d006d04564d089a513c2110c422868700f6117c41886b106f61a0c61386f30db6191c21a879f0e2503264f087d30825029e4f0845f108a110c4d5835f014e2d4a062c1a713760d7a05fc2ad04fa18ea042c43d0be900664d785a88007000c042801913ba27642b3810f13c1021600c89dd000600dc4f2891b0535006600c8a8d13bd006600c88370006031c01b839313ba11e43ce80bf051a0bec4f188230ace2784221891b122624244ef8085000600dc1c980bf0032278c4ef89dd0ace278442e8479159a1fd4093869900ee19cc0518107097a1422042c9db010a270c0eb813f146e080c58e83611596040411c8bb1144d02fe4ee801908f21e7441b8003006e0e4c4f289e310ba264c4ef827b017e276c4f2890112262d6c36e824714d61aea05fc003006e0e4c4f289dd13c6264c4ef827b0032279423c879d03e9006600180c7006e0e4c00c843313bd0066001803713ba246c48c89090032159c4f080bf000600642b38d651a2a2ddc07989dd13c2043c5fe83c90da6002c5c58ad306361fa43e38c8d12761d94303824b1bd200dc3f38909123224046d28393024e042c22889e31012270c1ea88a1182211343ac8d1d082235bc46c8b5d018a000c00c8037072614645d682111416277a062cdf906261cbc62588b9027235ec63182aa817f276c20489e310ca1db45cd857b0f0e1e243c586c709860cdc3518434810b0fa44e189e2803300dc001891913ba021401b80031b4a32341c9810b017e312c10c89e30032031409589de818b27943408df91a2a2ddc0798b8b15a618dc369800b0a9a2b9449d876513ba00dc48c8913018a359c30388651bce24241c986391426114460883130dbe19d4226863f11562f6c2088d6f08322d743978e110a16184c6f685fd05c630341138c62817f27944ee899313c502164ed808513c6277c1748638810b27944c989e28033081401b839308d6277a001c019000627644ee8719006e0e4c04289e5017e27740018019010a27944ec893d0d221c6401b8393176a035447b846f183e220c1d489e0817f276c5228c1f021e2782042c35d053616144ed40198006276401b839313ba043c4f08019106e11e429e81fb022a279200cc00313b2277408789e1127a00dc1c980190bda307c47b8b6313bd00664f18865000627644ee810f13c236946b38c8d1a2a2ddc0798bfb07921b4c005854d1716137c3f4893b0eca181c569893d0e320fc43488e19006e0e4c4f28de706ba0a6c4ed8c111222241c064801913ca0a6c064835d13b608844ef40199bf21bec340854913be318c5e780191af611ec32b808504561e141ff86488007000c01b83930592277a001c9e3006e0e4c4ee8865000611e43ce80bf03c6255437d89df02620d641028a9f14ee2d6459f855b104613fa098cc6303c637e44ee800308f21e7441b8ad31716278c70c8c8d006e0e4c68a8b7701e627846b28275088620243d2810f1bd21c6c09f8bfd0a5635ec31383c906362a6c1328c6b12762f6c3b28d1d0cae181c45089fb084a22ac2f7841d0bb61ddc708872f088e360c6b7813118961a4a0f1c0bf0006278c01b839313ba277c14384690422083c11c8b1b179e276c4af840903c504561ac8205139d02fe4ee800308f21e7401b883713c61c641c989e5022a24d410289550df621dc34689df017e279443b899d1282124205fc2ff0bbd000e4f188650e321f9c70c8c8d006e0e4c4ee8d1516ee03cc6d28003045a000c4f180370726277405c80bf0df6277c3cd837d179e2a0c34c847b0bda083c14989e114ee110c42289c5135a29a438484550c7a080a116c9db07160e944af84090da61fa44ef8c6304ca24ec63587651af6078c6fc86fb0eda0cbc3c3866f0a5603ac29a8bdb0c4e34743b38b15045a0d6410288cd16b21b0a116cd1513c235944c988090cae37a411541e393b60a1c082836f08d2278422c8211041e110c4228b1b142201dc3068bb10a26088c1f6825e817f02e4001803707260a1c28c89df046e2f3a001c9e310ca1c6401b839313ba279449a8993040a255437d88770dba) (ReplayFast.packedGroup 6 0x8441078b1b0336262c2ad419b8d6a066a13ec11d0d862a7a060c9e313c2110c05484610e360302111c20f04222c6c08e86f702ba04b41ed4209841e084458d80030612066a05fc9e10886117c23087cd06c2030408080be833712cc472869901321bda0abc00306122784546811d12ae110c54787cb044a1fe404c860f0d321a5c347879b0dee032453b88690d7223244c286fd0afa004445640c188861ac41af84b30c12099a054c9e1088626b2029c9e113ca21dc4c08b5b00a6302a04ac9e112ae110c3588461096612d41fe840d0d320f7c0ba817f04ee1e6c0ae80750afa2c6c2da80010cbd016637d840910ca2bec274817f0d721a8c2f3861680a7278422189ac8047055c2be80c0801b04744f0844300060dbc4f1802308e611d423d84790c8604dc006869100a601643d58aad0f4e115c4cb87d9164a147c4f285dd089e24dc36288b711661fb202cc9e1088604744f1802306de04dc006869100a6159423d805913ca265c108820f14b6159434889e1088602a41c483eb06821ae435184d3099a0cd4498855e80b325ac24e812a80a7159423c847b08ea11cc4ab800304ee26dc029817903820e241e9845f03360e6c02c85170bba02520cdc7ab08ae133c29d85130b0e16da04ac4cb081d003608e89e3004611cc23a847b13b2000c4f089b702f209dc1b789570336265c04a8211041e118c58d800d08160b74367419b93c204844f241379302187c22c412192ae102425386ce818309dc4db81790b65014e4328052804727840878022815327842b2895708862784204866d0a060bc44628461158616d441f88490b8603c2011c9e113c60dbc08e89570886000c4ec8a8d003a008c1438997012a11643e28211041e1bdc0cd894916361adc34c8277001a1034539840b0446117a011c9e108e2278a00ec40910ca0074270802300ab255c104830c80a710244ab8277136e05e41e84023876a09d200ec9df06de05fc355827700ea01dc46a834708d2252405480950182048409b802315d6007402a816906c6014a13bc17f0d5626da13ac9df023a05e45d1426d93b224dc2b28ba484571a442a241b98ee208ac20c81b884bf08bc15f822b089a22ac116841d0bb608dc3978b5d08321f9c3b842539ace1dc2126c4f715bd069e4be81a684971cb4243422b9af608aa123c9e101d603b417b870100f906e622688ab045a2d7420e872f046e176a09cc1b90272347c1e0401180220054386417d864a05f413640d181e603441c540839c26020a11bce11010508be68f8766845b38642f7422b880e17e2113c6070bf1088618d87e88433204c3f442158d0a278a101c6430a0d07ee2d689e683f310044f341a7933e069a037c38f00dd02b605689dc83eb1ab44f34119872219da007ca1b0bd90036007800c812b04644614017802e02520f1c42b0c41078643f862083bb276453286911649072610d803c834f20ec499880c832f1e945fc418f93c226042e8407d80fa2782037c29700dd00de6258b7717fa0f2462a89d9006e27720c4c0b508c631ba0c2c175031105b60638af482a7115c3718a3482a327842218689015e2e5204fc68713c2110c30a84a10aee027c23f412b93b2278449b8981025504c60e381cd0a65033e34880ce8257278422183cd06821182093c1c1049a108a08ac4ab0a65004e03a8012818b276434880c481bf0f944c640d58c6e0e2a037c1c3097d00ce0378032819f17041f58596800b276c6088004818b15c45a340c38d220fc441b822e8007277c001811d13cd02b64c08a58814f02140a9408793b2276c0858c1115a62e2c5fe8c8d16ee312c09c406389fa19ac2a5405b84d2209201dc3f1084100de5bb8ad300c5000e00189e6806b035405c829a800b0e9c4098c8d0e0e1d645fd810b019d000e01a800513ba000c01b803b13c603bc1c98c1f03d6278201dc035006e0e4c00189dd000a221c14389e301de00ec4f0820514ee156a01dc1eb13c500d64f289dd13c6264c1028005006e0e4c01d89e513ba278c4c98205000a149c01b8887006a0a5c46e886d06b6222c2ad403b81d603841a28361133900d64f2862d00050016002805b1386278a002c9df00062774002803b0ace27844ea8845088600dc4f1828d0d0e0e4c0eb816d006a11dc0014035932201ec4ec81dd014e00d41098211041e114c043832c806b2b2c01a405b93be000c4ee80050076159c4f08845088600dc4f186870726276c02d84770005016e03d825f07260a342b389e104ee05444f1403581be03b461a400593ba00dc1c980030076278c4ef89e51326081423580051386276c0038592800b277c01d8037072627944ee89e31326081400181d708ee049c1378bf7018a27944ee800313be00ec01b839313c6264c102846b00b6151c1ae81d7024e09bc5fb84770d0e221c14f829d170a294441a8827103e208c3f88321015a0d7c002888b0616085442d869f01860d9c01a8857022a0cf2062c037072627743f28003018a038c076899c818b279434389a1134a240448c891305120314427832107ce1b5c53e87dd087a30ac582411587e608ba056cb0503920b0a02dc127000627944ee89e31326081401b83930076075c23b89df08d60d4c34389db0656016c0c28323030e00e437d81150aa624d407b80ad02560a745c7891312122322095c26f17ee)))) (q (q (ReplayFast.packedGroup 6 0x255c43b86348153277c4f389d9151a02a202cc87716b61db4387895700b21ac45988793083502a64ed80a908f2278c42e80c1157a000c00289d913ce098c4ef811d12ae094410283910382032441180e1035e0c240828359132e003c53b8b5904ee26dc602840d02e626141af8b190afa2d6c288856d01ca0562070c0a913c6279c1c88005040a276c23c885d0182277c08e89e510ee1e7449a899d0dba28cc07040e581ca0892070cb5b06bd03264ed80a913c6279c1c88005040a11e44ef811d12ae03241ac8b590e6e1cb448f88370aea20aa064c9db0152279443b865c815302a41c889e68153001400180a913c603240e0847b076e279a064c47b000609444ed863908da136436540a981520e444f340a993c600144ec89df015203244f380d1800a000c12881c1002604741028359169903264f389db023a2a3402a800f04ed02a605489e6818313bc30c40a993b60014001825101522acc0e0801313c6279443b89df023a2d0410285dd013207ec5ad80c10b76113c49a86dd06be103454e86b90d461d444258841057103064f289db10ee2d6c4ab89df09e213bc35889410de62cfc5c1899c8153278c4e189da813307345b3402f93c227941a88938800b27840878004804727944c08354801b279443b8404800b279c1c889e10886003400280231106221416a887713ca276400189e713b602e441989df023a2f3c465810d02d21c441f9809913ce047418480b900ea01dc11d8231005e028a04cc0030e5a278c3a78330804700344ed8005004627644ef8479000612ac0e089e7017227844198443128a2f3c465810d00ea08e4118869902d21c44384807b07e60264184802f132d026629789e0805f237c58c81e4804700144f080230f4a278a011c00513b200344ed89df13c2250c4d1899f10be1cb44f380b91066110c4a28bcf119608e45798699158a13d44f1810706621bec06484bd0fd60ca416f8a7716f50016002810f13c1002e4f2898110ee1a44216835508e608aa002c9e113c620246b2800d18222ddc5fe862501a203cc36989db13b2042c10c800b191a24ec21580030132279c1c880a915a62e2c002888d03fa021c117898f0b1612ac0e080b91b4a110c4ef8c63023a18ac465810d189611ec03a869902d235ec4fd8b5d089211c40518b3506fa123458c8aa714aa13dc0cf8993145e00bc09e802302721d6a054c1c101722ed4092818881332ddc079800d18220344369800b17fa18944ed89d902160864646893b03c627844f188091b4a35944ef83ef05ca162c4f38391151a021c04a88d916ba11246bd8d8315ee264c01140959a520b6a011c9e51bd2008a041c0031066211c1c88ab2801b00344f3407d840e3082029c7fd0ff200de4f285c70c9a2182006c00d13bd008e314862f045a10742ed823701060b4c6fc89e8801b0e44006810f13c100462818a6b07a500364f1800d023a255c4ec801108e611d423d864304ee26dc0bc80230a6a2f8413084090b61008e4f189e113b2004408e847b04ee11d44db8179004600dc3d58457153e14ec5b7403793c2278c4ec8011023a11ec4db800d04ee05e4422847308ea190c4ab89e1088600dc22f80530f9a06543688a7e80a7278422f835f089e2194207403793c2255c1fe82dd0d9d008e23a847313c204844f2401193c2278c4ec8a8d001a04744ab8443002220cc3d2885d006e27940298887004614d403e809506c225e456581010422083c11c820907c6296c13b84f50b8e10242d8409593c2278c008885d001a2764029807d0f4a04745468833006e279444380230a6a255c22187cb0ff21ff404a898b14ee171c108820f0472296c13b824b122216da04ac3e313c2110c41987a50f961ff43fc853501de171c04a86b50df61baa04ac88310ba255c3398a8b0d32190c1de879b080616d203ec99f130623e41fc402393c21e94419802301c602fa029c9e10f4a0474546883310ba00dc4f2813f12ae110c02980e101de144429a8c6d17c2238c11a815712fe01f411c820904ee0acc35a407d92fe255c5f087a5027e2174546811d14ee2b2c1f188c905260a5435a86f914aa2a2c1de8277136e05e438a4053823a278454688330f4a217401b89e508861c6c011c9e10f4a04fc42e8833151a04744ab84430d620d7c33984b504122a2c1fe869902ea02540118c1b159500de4f0887713022d6c5bc807d012a1ac422a8bae8023278442289e313c200dc3d48011110a0b62008c9e113c600dc3d387a9077a1eac00689d9151a04744ab800300a629dc0088acb05260a5452a8277136e1f6420681790bba266c2448214802304744f189e1006e1eac00689d9155a014c53b800306121e9c3d483bd12ae110c35f81b10182144429a8b5b18da0894464809d01321bf430780110d3229543cd80a88183191400186b10eaa12d2054c277144d014e23889e0806f00344f189e113b22a346bd8da517fa2ddc07983c90da62b4c5c582210016323449d842b083e20246fc811d0886359400180530182221c43b8de9015202fc075862703362b2c22c82230e2200dc4468483089a22ac116841d0bb608dc3978b5d13f6195c39f874f0ed9066e4f0844300061a2438c87450ed903064ec8003023a00344f189e100a60c244ab8443018203ac07785110a6a2d6c6368be111c608d40ab897f04fa) (q (ReplayFast.packedGroup 6 0x3ae4f08443031e1f74343807b0c0a00ea061c00913b6001405889e2817312ac24640b193c20d3423b8b6d0e3a277c08e84430722052437d87310d42190c28d80250f562ab415088310d061ac427a807d13ca2a7c59f88e1056e10d435f407d93c226041d840258a360dd443286fb08ee277c0bc811d13c2110c1c881490d0e000c03e8211041e06f405c84770006051434584f113b212dc01280b08173117c1af87f30b3a0ed42b4827513b2001c5f08025180d01f643289e1054201ec03e845f06c20dc41a440b183061dea004c00500060e444f1814900120edc38e820504a2272c31c40a391d62cec075401d83be12e2004c9e3000a2784221895707220524343800313be007405480a3038200243d5819718de133c2ee883100f603045b684f509e627543d487a70f5615e44ab84570fba190c28d8b210a760b2c1af89a113ca1bcc3238079967e265a004c009000a27544f0405390ee014a004c01d13c6278400488830daa2bfa004c0a3000a255c00e80a913c2278c004808300f21304418400993c6001400489e112ae1aac1a6876d10ca10241f0864301622a6428d887109ea064416f8435057501e63ee8003038213240a9864300f102a6240847d0c862cda051c9e3003a18e201dc9e11302110c3438457067a2de421884e506bd00764ef89e3000a278401d801c80e304744cb83470422083c59a8aef00e100364f089e5001a260440a40798722000c1ba84d103122762029c9e1130231a423040418df6277c0bd811d13c2110c1c881490d0e000c143813715a2296463d86150942117c12d809d10ce177413981b1113e1fcc1da8135026604ec15e8303044900ee38e811d072205240018477069a00dc01d808318de2c0c108820f07e607141ba86a0807715e4001804d15fa190c26885e90a760b2c4ec86c313ca02ec0514037869a02e200ec9df000a278c4ab8b6d08ee1aac054821300f22684487801d11160dbc60280c3000e06444d985350075007603c890f000a268433c89e302920e444ef811d003a02a41098037041e0844001812708ee1aac2068b6d0e3a27844ab8687018605e457783390082001c4d984f509e6039412d85dd00a614fa072c4430d0e000c5818a4707e60d0c1a3404193be04744f084430722000c0be8137008231ec2ee825a81a32784221869503d5030e00289e113c60d3405cc5730d4101e600289e313c20d3423386a080a71c0c5f086470d6901064ef8179023a0a1c13a8aed0d820ed402085bb081e0e143fe8a96806f001423b89e30d5610345b6871d13c2279443b8981048e2de4006894106be23f4499853500f2014c41f864d072e00da054c00513c6277c08e801d08ee1aac20689e1069a0e440a48687099e1c2403c88fd001a265c53b836f010b1bec31886a080f300144f089e3069a11dc58181130c8620c427a84430d061aac2068b6d0af2255c343846715ba249c19e845704f21a243e683330c0217ec21a85bf08be0b3c29a8378803b27841a6847712ae0e440268afd0df6219420486430a36134429d877b0fbe2764163801d17c1018e03d800c806b216452e400f93ca24d443b88370e46000c19887450e9e1e3455a884e800b00d441b89e300f2277c00280630186043c53d83bb13ce000c1288205001e08744f287f10a19018e01a89df13ce01e400289d9001f02e423c879d023a20dc0bc800304a208141c88aeb0c561a64007808513ca02a443b893512822a1442783870eaa1a9201dc6b517c100d64f3800513c6277c01a803b0722001410289df023a00d41ac8b5913c629dc0828003035e094403c81790172232c4db837d0d3211ec09887d1048a02142ee80d112aa156c46d403b93b2000c1288205021e08741dd8a7b0e7a1d245c381c101c900d60018391000a08144ef811d13c601e40bc89e5006a18ac0ae847b0d320214031852902062d844f28877126a1b7409c85290206255437d81f103de049407d803b1281018e6468b7701e601e44ef811d13ca00d45da8b8b15a6035454d893b04ca278c2388d6702f20e44315807508f621dc49a86dd0d02379c001800504a2081404c8da518c627645fe810b04c6107c1f78c4b111a04f40e08b6116921eec031800513be04740fd40639bf211bc0f885a300c6304404380f8827b32345bb80f300f2277c08e89e5006a2ed45c58ad301aa099454d893b17fa107c4ec810b07de22344f184711ace0e440bc8da5000a270c2c98087081604f411789e50d02379c69482e50fce1f840dc41398aca0a2a081c9e5126a21dc2c989550df60ffc4a0812481f304e412f40cd8456008a013c179019a029401385d68143277c0bc80b90142000c131811d01561874162863301f207fc08182b5035104f66fc81db1731049659f826a815320dc3ce8a0080f3277c00289db12ae02a42b280790696279c4f2811d06b224f41e58be7040a2d62090c55b140626f2064c6fb06ca2e3c2ad81a480f30014001825113c6276c05489df019201e4072871d038218e2075c4c513c901e6002800304a2276c2b2895713ca21dc51589370a52033c38e89e7023a0814333824500f2177400880c112820d7c36c8850819302a44ed89df000a03244f280eb110e2ccc26240eb93b602a406489e5000a000c128856513be073c072c9e7023a08141c8800f047d038632589da8193) (ReplayFast.packedGroup 6 0x212441f85410c9e235c0788514808f0014036800306020e3c02389e30df621944ee89e1088604742a0808d01f2314c4f0809113c5023634c8687119501e652084ab053a0a7c2998a55011d01b64f3809313ca02344ee8051012e27644f0810f13b9014623c89e313c21e944198005051a276c4ab838f13be110c02886910aca00e400880be80a30474002828d071e27844f18ad1063e11e43d2883300060be40e1844313b2031c2bd811700da06c403c836115961f345b9823304722004306867309ee2b7c0b480508133278c5d98460812f278c4ef808d000a0c7c04989e5051a000c0e1811d071e2784063811700f22b445b980970f562d4c1228269112d025e002838f0126279414689e1012e0d84080809901de038c21f4099800a0e3c4ee89e10126279414689e313be0474046809708b22b2c18f80c70006070c08b807915a22dcc2bd81b1088607ac42282230f9a1a640b4880113e2049c134824d1589025e00289dd13c6023404989e50006070c4f084c30af5024e4f1899313b9024622f8a72811f0a84013408d93c6270c4ed4085800a0a3c001407d800a0e5405e8003039601dc03a8bd1052200f40d1811b011a0cea03cc08f0126024408684a906ad01c6002829f053a0e3c00180330fed01b64f082ef17e62c7201cc3eb0071012e14e829f05d614e2020c38d023a04340a38162807718a44f48398807313c425b403193f610644048252800b00144ee400995160212002c9e300120014018857f0b022c444d484850e2d00c64ef89e70722001400489a913c6255439680e901462782016c485086e1ecc1fa40098012279a013c9e1003a2ab44f089e5130221dc5b684430d0e20c403d87090d0601f435884f5080a2504326839715c500764f2887716da27842218687106201ec38486830d3613d420287fd15c5000634389e10886255437d803113be000c000851b0bd2117c00e812300da1192000c6fb12aa277c016811f0bd61f7454f8a770d4200041b7863d004d00b64aa89df003a0dac03686a1005900761be800315ae0072018c14500f6211c50b871d0efe060c0c58380805b1bec4ef89e108861a1c001837d0cd221ac2ee84ad0ef2001c143845d15962b5c1508c7a804f000c1be8669106a29dc35e87d8803b000c05d8669166a2b2c04f400993c600140018149072200244ed801d04a208141db809913961f6438e81c7082a17744aa86fb0ef22744205800713b60e444ef8179020a02ac4f28b8113b205bc050401d93c200244ed8391000a278c0a4800313be04740bc80c3003a1eac3ec85dd004e09bc4aa86fb0ef2102c00387c508ba0a6457781da804f00144f089d512aa00144f1801d13c2115c28d87a90c8611dc5b6800302920e443d587d90bba1e9c55680c313be00244ed8b21134219c44cd80270542133c3dc802d155e1c144e8402788ee278422188310d0613d435886f300fa191c03c89e4803b278c00180270382013400280c30006009c0e0895513c61bec0e381cd0096277c08e800913c2110c4ed8391003a00c4002801d13be05e408e844313c61a1c43b898104e221c417a84a102a6223c1da81ba80632794016821108c62bbc59a80a50bae026c22c836f000e131a016c00310ca265c557836f000d009e02580c313be2784221800913b60e440028687000625540548039004e020c0388c6e804f001401c858106ce030c4f181490012276c4ef804b12aa02a41c8800300ca05e408e89e108861a1c05b803b13ca0104108820f08c619a45778b35014a175c04b89d902c2027406f83e505ae2b1c2ca825b0816001c49f803104e6009c30e8aed025200b2038c07b015e00ec4ec80b913c9010637d8003161621942b5403b93c2110c00289e30d0e21dc4c0887109721284056889b12c100e600280c313c6052400489db13be012c4aa80a90722000c0328179023a27842218687003a00ec559808318de00e40c3825710622c0c03d8211041e0fcc57781c502c2029407f80f7008a0c544f88369028203944da403b800a278c0a4800913b6277c02589550186007405483910006019408e89e108861a1c37d80d10082278c37d8005003a02a44f0844302921a1c001827101d6096c2ee82f501f200ea020c9e50cd22764038825b0bba03e43bc800704ea0dbc1da8041026e1754441815280e3277c4f084430d0e000c4188b0300f6291c1f9807106de001c26340d193c61bec00281490012276c4ef895501860074054811d13c2110c1c88687054203444f08443072200144f181490542063c075831d0dc50346432883100f627943bc8a47139e001a025c0c30012276c4ef811d13c2110c1c8800513c61a1c001847701a207045c3804d12aa00742638007009609d41b783b5026e145415d876881a300144f1814907220342012c9e1069a190c4ef811d0722131c01280070096080c1b78a87026e2962061c9550185040e4ec86fb13be05e408e89e108861a1c07c8103110a146c0e8856882071a1c4f084430df603e44ec856f0e561f744ef8179023a1a840a98431076a2eac003877b0216221c47c80d70205042e1da86fb13be048430b813513160b1c32881b2820721ec4f040fb93be05e443b871d13be04744f0844302921a1c00186fb0e5603ac3ee808304b6177407c803b0a3615fc0e88b4481f305143bd81830cb1))) (q (q (ReplayFast.packedGroup 6 0xc04063830f0081002e4ef8001000600142ac807700ea1a7c4f1811d171e08144f289dd00121a4412881cb048a177423d895510ee09ec2ad80a68013000400180050ab201dc03a869f04a2072c102824513c605244ec8301018e05b40408009061e1eec005400993be278c0008003000a15640a48c8d16ee03cc625806100362e2c56980d515ca0784694825103960814122807700ea1a7c4ec816d13ca21dc13180c717fa24ec2ee847b1b4a1a046f3800d1ace04740868147171e1e3c13d8b751662156c6bd8c6301ba1ac41728227089a22ac00489db010e0c443f08095045200c46c18b5d15ee00ea004c9e3001218e2006c005072a279c00280010026036c06c820b13be1d5c4ee8017001a11e44198a650199004e4ee8017001a11e44198a65000600140e580010026033200bc00113c600343d28003000a20cc0e589d9018e004c23c89dd0886005c4ef811d003a08144ec8005000601dc03a869f16d207240b6401d8c1a04fc031401788f2278c42e8005120624044c14013800a000c0d7851c801b279c0008003000a072c00983b700ee1a7c23d8205001a005c4ee89e30df60004001800507861a4422189e51302012430789eb138a0674066401783f206bc0a582a4801b27644f38005018e000c18080010396004c1db820500ee1a7c5cf803d0342086c20a8b68801701044ef400193ce277c005801d000a034c1c789dd13c2110c4f18003023a00040e1858d010600344f08083000a034c001838f0b1a278c520807108ee009a006c9d900561a444fc86a709261e9403d802e8003001400e80d3001604741c7843300e6000c0e5800113ba00e434889e30df627842218955002e212415087010f56177400689e505f20a3414282a5146e001c0d8897b011e22fc39881030f7e17543714017800a0e3c0058073007204745b1801d01a610cc00089dd0d22278422189e3015e005c3d58457063a17544f2828d1595005e4ee89e1088602bc001800503961a4400e80d3071e278c00b89dd0d222784221898102a2012200bc9e5051a0a14152800703621f3418388bf02021f7400b895513c61bec00283eb030a29242c789030efd005e22f855b11f6035a006c9dd0d22110c4f180c50092129c3ee4001800a0074069838f0016011c4ee80390d222784002801d01a60e3c00584330886000c0e584770066060408e87db01ce005c2318b0b0b1201cc15080af12aa278c0a18007004a00dc000800c808f27844f180e9086500e6002801d01a60e3c005803913c627840748432807327844ee8443000a0e3c00e89d9011a000c0e5800b00e62554069843308ee00940c0811d0fb605a40a1800702ee01944f186fb006e00e415087010cd217744f287790e6203ea01cc00512aa278c37d8039051a003443289030ef100e64ec811d000a0e3c4f08443000605b458e831106d2116201bc00512aa278c37d8aad0f561ea44328779122a01f4350402593c61bec03d819301f100764ee801d13c600944ec869113b615944f0800b010601cc002838f0006070c137819702562794028800513c6276434889db0aca27840418073071e000c0e1826f032e04ac4f2828d0886149415281b10f9a288c4ef89e30ff600141c789db12ae15842194025803a002c4ed89dd13be278c4f08073000a0e3c00181c304de065c03780c70106110c08e831f143e20e40bb860d02d200dc242807b106200944f2828d0af62b4408b81b103ee2dcc1ab808b05061f3201bc9e313c200141c78073018e04740bb831f0006070c1378197016a0c0404189210d5208441078ac9043e0c3c01e8b73174e0ac2012c95713c2110c02989e2803b27744f0800b13c601cc37d89db000a0e3c221800313be281c31c804d157a2194204828102f6240c48e803702aa12540af8a8d01b6118c34c89d906820f34193845f0bed002e4f389dd00da009400589df13c2278c3d487ab0f4e00140698003071e16344f28877130204742a0801d000a0e3c08e854101a6000c2c681cb13c201e44f1401d93b207743db8b6480172774036802513be00140698003071e16344f2887713c2110c4f1811d0a8200744ec8691126e00e4005802f0a521b143ff844f04ce193c424883f0bce21a4207401d800a0e3c08e854101a6000c2c681cb13c2278c52084ab053a0a7c564853314aa0a8400e402580da278401289e30f521eac556804d08ae190c4ef837513c62194001800503960e3c06989dd088604742a0807d13b21a4402389e5010a0a3407e8a8280fb04741ba8955000600140e5838f01a627744f1808d008e2794042807d15060a8437d851b08861a1c418807b0c0a279453b8a9f0fda0dbc59f8199000e301c1af4047823a00141c789dd08860c7417a87f503e601dc03a8b6f0ed500964f186fb10ca000c00281cb071e01b406989dd13c2110c0268955008e0a3414282a50362277c08e809113c2278c002828d01a6000c0e5838f054a06c421d8955009a01f431587dd01620092048c54113b21a4401c808f08be02441b08459020208044d3855a812327744ec85230d22278c0028c530c1e245c47d8a24811f27841b884590f91011e4f186fb000a0e3c03689dd13c2110c4f2898110ee023c43b89e113ba26044aa804713bd023e4ec8691009214a449b800b06a202644ef811f0c1e214422784ef0b3e) (ReplayFast.packedGroup 6 0x31c1468117156e058427d805a8013000c01486ab13b5000e4ef800513ce00244f1800302ce01a401489db023a262456a815b0dee2a7c0bf86fb085e219438c8509048614d422784988013277c4f1800900d200a44ed89e7023a26240028a0513ca001c36487230fa900264c989e4800700a4002800713ce277c4f0820500d2276c08e8b5500122df400a800280132784034811d0d921c8c4c48a050faa2792003c0290e32278c31c89da800b0014014800913b100164f18069004a279c01489df0016001c36489e113b600143d48012800b00a44ed89d9127a00144f18069004a279c4ef800b000e1b244f0845f02d604744ab856500221c7430d8a45001e21a442a801713c2276c44589871176116407085550c46170c3994017835a18ec02f88bd12f225fc401400f93c2003c514401180d22764012802913b624f400289df0016001c4f386c913c20c644ec8069004a279c01489df0016001c36489e102d6276c49e8005023a278c2b2888b130e262c00785dd10aa20b4311845312fe11642a88a450e721642007c9e313162a8c4c3888b13c2117c49e89db12ae15942078b57037a006c36d8453108620f42a880e10a7622ec601400793b6276449e800513ce04744ab89e30aca27f400b8be713ca207440f8823110e307c00389e0801701a44ec802513c600a44ed893d000a002c4f386c913be27840b5811d051a2b4400787a90025003e03486c913c205ac14681d717ba0c7c08e89e3001e27840b5828d063e075c08e89e300d2222c53b84590422083c31180f50021003e51485dd003e0904108820f04ba003a009c9d9127a15944a682d8801f2b9c013811713e1002e01489db13b224f400289e3001600940eb89d9127a277c4f3811d13c601a401489db04aa08144f98567049227942ee88770a52004c1e788291046003c02b400b93c2002c3d2882f14ea04fc4d54011823a278c01489db0aca01a457385e1004e0e245148aa3037a008c14681170021009e0b284ea804b1c6401489e30c72276a00fcacb0a02188a00ec9db0d56172200dc9db0dde0b44070817f0e05005e39189cc801724f4002800b13c1004644b8100800f276c0088006802721dc29b400f889e053a006c87705cd002e41787628013276c2b289570021001e514888b171e2b62002c3b913b1000e4f389b7092e010c106812f153d0006002839513ce277c08e80030002159c0024003800e00044ee800513be003c4ed800d05d60a7c14e89e513b224dc001800507862a0c2b7896c800f277c00789db000e00244ee84790f39001e006800505d60a7c14e8297110e002c00489e513ba278c00181150956001c34f834f126a1fc447f836b0dba1372007c00913be003400282eb08f2047414f829d052e221c00589e500022774001800f0006002c000811913be004c002800d052e27944f1888716b6255c004847910ba03044a0835f17c214ec00b89e313ca00344438005052e25bc4c3898b001221744ee87b31516115427a84f315c6044442740178e6a1224305400f93b21a441e189370a1e0fcc007806b0096007c2a38a57042d003e001800513b20f0c4f28565126e033c4ab89e310ba03040078941154608140924013800a00344f1800908f2047414f829d0026000c00581190001004e2068a5504ed003e4f180c113c621dc4b7826c801b003c4f1800113be04745c78003000a002c00489e513ba1bec42c80170d220f0c0068a41126e05e44aa88770e5a0f5c5868785031a006c0df400d93b6277c006817b13c61bec4f2800f000204745c781ab0012005c2b1853b16220dfc381896313ba000c00283c30d22159449b8877019e006a006c00913ca003c00089df023a2e3c4ee8479001a004a00bc009001e00044ef811d171e000c002800b13ca27744ec8a4108f200344ed811900271cb44f1885901820f8c02c400f80020d944ef400b8016277a006c697034d002e002800b05d60014006800b053e0a7400489e5001e2ca429c400f92aa004c0bc800908f200044ee8003000a00341e1869100160a5c443811d13c6216437d89e5002e00740038a990756003c06587790e521acc35d82a30f261e44298401d80160014009829d053e2a0a00bc9e310b21bec39684ac8027004c004400f910e278c42c86fb13ba10dc00785eb03aa0eb2009c9db13c61bec157400d801a2762007c9e3000a00b4381844b0b9d003600280c7023a002423c89e313ba003c34c8687142a278c34c808d02ba276c0bf8054801700140098955001a279449b800b0002277400183c30d2204744f18b8f0012216437d8877020e1cb42058bbd169e156c598835f087a06fc06481d50f6a005a00dc9e310b21bec4ee86f111a623741d781d506be1ed421e80178fca183a009c00b000227740018005001a0f0c08e8b8f001227944f1800510ee041c2b283c704f616641eb400d93b2002e08e800908f2278c4f289dd0016276c046800e80171cb443b800512aa278c0008b8f10b21bec01a827b019218c4588400993be000c0008005001608140e587bb04a22d2400489e30ab2052400d807700ea1a7c122847b13ba04740a3800d13ca001434f87e50bba278c43b8b6512a206c400980c104d9004e08e80050d3e000c0e589db01a60c8c3c08179159a0bcc452804503da03fc05281b6801b081400180050396)) (q (ReplayFast.packedGroup 5 0xc1c889e68007277c00289e70016083c1088b1b040a27844f18213001200a44ed80030af2001c0b38069023a05841a6895705ba0044006800f08c6004c08e820513c208442318b3507b604b422c401386ea004c46781e6802700a4001800913ce002c10289e113c600441098426801f07644ed895706ce1414010400d93c2279443a852e8017278c4ef800b13c2004c001802913b6255c2bc800d0a36233c22b400d93ce002c4f08003001a265c0038069001e272c1b780290012047453b80130f522ab44ed8015110e0a541468c150cfa005c4bc801913b630544d0801112ae15e42ee826f003a0d7c25186f317da06d200cc23d0e3a287400c817b007e013c03f81e9011100664ed895710e224bc60a89a1002215e400d897916da113c00e84f910aa0f741bb4017800600a44ed89e7001a0054146800700d2003c4e58887182a19e44ab8661052a002400589e1002204740098aad099e15e400c823d143a005c0bd803f009e0eec03f86bf0c2a022436d865516e216ba00bc069001e00a44f3800b13c2000c00689db002a006411e871d12ae0a344438c150cfa00240088579002e006a00ecb6d13b6255c2bc844f091616ec5dd84f90a760b342db401b86be1bcc0da4019800600a44ed89e7001a0054146800700d2003c4438c150cfa255c00589e1132e0cfc004801106de047453b8013155a133c2bc85dd04de006401480070006276c2bc826f12ae03b400e401986be085436d836709161afc1da83bb114d00564f3800700d2003c4e58005023a005411e81d3003205ec02e803f009e01fc0f480888033000c01489db12ae01a40078015047a1c7400589e1001a279c4cb836f0012004408e8a7705ba15e400b835f0de618c408481b4802f002c4f0800d132e113c100401580162784001800d159600a400289e7132e0da40038069001e272c12e824f06da0dbc0048011023a29dc00987a905ba276c4ab85790bba09bc5258015018e045c1ab4015802a0d7c379863102122fb40da401585ba276c4ab857901da1104227848b09b61f74367867d0cc61da42dd401393be003400589e1000e01a400782dd000600a44ed8957099e00242bc89e7023a0044009851b119e0f82009cb6d14ee2784311845f145206b41b0897f12f2177453c885503ea2d6411e871d10e224bc0a6401185ba276c2bc834d07fa116c059817517da10a2006c00700d2003c4e58259099e002c4f080030052276c4f288770a8e260400689350dc2135403384570e4e0062007c9e30016278424780028017277c4f3811d000601a400386c9135200a44ed8579000a059c5c989e502e20d645ac8c1703ae) (ReplayFast.packedGroup 0 0x9dd0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408800000a00000400000a000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408800000a00000400000a000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408800000a00000400000a000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 157, 159, 182, 205, 207, 231, 235, 242] 0x408800000a00000400000a000000000000000084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j7.mp hpred)
