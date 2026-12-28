import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10960b264)) (leaf 0x3883906a0cc19031442044)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x15587a)) (leaf 0xbe16c0f81b))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x1418d2)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2a4528a3) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x12263d272)) (leaf 0x1ee3646b897)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0xd619c31823) (leaf 0x15b6af292)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c457831) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x11462126a)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19224444809) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x149e8c288)) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1d62b4558a3) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13e84c)) (leaf 0x1be36c6789f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1696cb594)) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722dc5a839) (leaf 0xfcdf23e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 25 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 52 7 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x10e615428)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x2b7)) (leaf 0xda1ac2684b))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x142e7e4fa)) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x129e4c276)) (leaf 0x1c23646b859)) (.fork (leaf 0x1b22644b889) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0xee1bc33847) (leaf 0x1626bd578)) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11a62d26e)) (leaf 0x1e635c698c3)) (.fork (leaf 0x13e2444788b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1478de)) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15e2ac5388f) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1376674cc)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x176ee62a2)) (leaf 0x640a813024043084)) (.fork (leaf 0x1fa2f45689d) (leaf 0x102dfe3fa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(start h 3 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 56 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1338b6)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x188f0a2ac)) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1428d4)) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2b452825) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x125e44274)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ae27c4c897) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x15eeb6294)) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x116e2626c)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19623c45883) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0xc21742d84d) (leaf 0x14d693524)) (leaf 0x1de3ac738af)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1346614c0)) (leaf 0x1e639c728e3)) (.fork (leaf 0x17e2844f88f) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x16fed829e)) (leaf 0x5a034)) (.fork (leaf 0x1f22e45a839) (leaf 0xffdf83ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 33 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11161b268)) (leaf 0x1d636c658c3)) (.fork (leaf 0x12622c41803) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x146685508)) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722c454889) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12de54278)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x1d21a433865) (leaf 0x165ec4298)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e29c4b837) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11e635270)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xce19431843) (leaf 0x156ea6290)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822c4578ad) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a66d4d8)) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1c22844e899) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x153876)) (leaf 0x1322240c809)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x105e04262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 42 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 51 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 39 4 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x10a60d418)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x185703604)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13e675282)) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x13a8c4)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1aa2d44c895) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0xe61ac31823) (leaf 0x15deb4294)) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622b448831) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11562326a)) (leaf 0x1c234467851)) (.fork (leaf 0x11e23445883) (leaf 0x1ea3945a8a5))) (.fork (.fork (.fork (leaf 0x1b21642a819) (leaf 0x14c69128a)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d62bc5588b) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13365f4bc)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xe21b43584d) (leaf 0x16c6d129c)) (leaf 0x7)) (.fork (leaf 0x1f22e45a8a9) (leaf 0xfedf63ea))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 53 6 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x110619268)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x2bf)) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x145683504)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1722a453889) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12be50278)) (leaf 0x1c23646a899)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x164ec2298)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x11c63126e)) (leaf 0x1ba3646a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1546a128e)) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x140850)) (leaf 0x1e639c718a3)) (.fork (leaf 0x1822844f89d) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x152874)) (leaf 0x12620c09803)) (.fork (leaf 0x17e2dc5789f) (leaf 0x103e003fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(start h 7 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 42 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 51 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10d613266)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x18c7112ae)) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0x19e14427847) (leaf 0x141e7c4f6)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13b8c6)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ae27c4b817) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1616bb296)) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1e62d459893) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11862926c)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15a2744688b) (leaf 0x1be35c678c7))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14fe9828c)) (leaf 0x1de33c5786f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x13666527e)) (leaf 0x1d6394718c3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x172ede2a0)) (leaf 0x72064)) (.fork (leaf 0x1822f45689d) (leaf 0x101dfc260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 49 (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1358ba)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x18624c41803) (leaf 0x17a2d44e895))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x148e8a288)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x12fe5827a)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1686c9590)) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x139842)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a224446889) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0xd619431823) (leaf 0x1498e2)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822c4578a9) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x13b66f4dc)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14227448821) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x154878)) (leaf 0xda1341680d)) (.fork (leaf 0x1ca324628c3) (leaf 0x107607262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 52 5 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x109e0c264)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x184f022aa)) (leaf 0xf616c1d81b))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x13de74282)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12363f272)) (leaf 0x1ee35c63897)) (.fork (leaf 0x16a2744c895) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0xe619c31823) (leaf 0x14a8e4)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e22c457831) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x114e2226a)) (leaf 0x1a233c64851)) (.fork (leaf 0x19226444809) (leaf 0x17a2d4568a5))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1458da)) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1d62bc558a3) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x132e5e27c)) (leaf 0x1be35c6785f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x14e8ec)) (leaf 0x5)) (.fork (leaf 0x1822e45a899) (leaf 0xfe5f525e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1348b8)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x2bb)) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x144e82286)) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15229c52889) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13c848)) (leaf 0x1f23646b899)) (.fork (leaf 0x1722844c889) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14c8e8)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x11b62f26e)) (leaf 0x1e635c69853)) (.fork (leaf 0x15e27c4888f) (leaf 0x1ea3cc728e3))) (.fork (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x15369f28e)) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x137e684ce)) (leaf 0x1d639c718a3)) (.fork (leaf 0x14227c4e899) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1776e72a2)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822fc5789f) (leaf 0x1035ff3fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(start h 5 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 56 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x10ce12266)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1578fe)) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x19e1442784b) (leaf 0x14167b4f4)) (leaf 0x1d239454869)) (.fork (leaf 0x15e2a4538a3) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x126e46274)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14b8e6)) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11762744c)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x13a2444688b) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1468dc)) (leaf 0x1de3ac678af)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x134e624c2)) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e26c4b88f) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x150870)) (leaf 0x6604c)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x130830))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x111e1c268)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x18622c41803) (leaf 0x1be33c4f88f))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x1448d8)) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d22e454889) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13d8ca)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1422744d895) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x1d21e434867) (leaf 0x14d86a)) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x11f637270)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1a224447889) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xe61ac32863) (leaf 0x157ea8290)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x13ae6e4da)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1822844e891) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0xde19c2782f) (leaf 0x17def42a6)) (leaf 0x19222424809)) (.fork (leaf 0x19631461883) (leaf 0x106605262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x10ae0e41a)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1568fc)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13f677282)) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x125643274)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16a2744a815) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x15e6b5294)) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2d4598a3) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x13683c)) (leaf 0x1e234467851)) (.fork (leaf 0x19623445883) (leaf 0x1da3ac568ab))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x14ce92522)) (leaf 0x1e23bc678af)) (.fork (leaf 0x1da2b45282d) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x133e604be)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14227c4d897) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x14f8ee)) (leaf 0x4f01e)) (.fork (leaf 0x1f22e45a899) (leaf 0xff5f73ec))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 37 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x110e1a268)) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021fc3785f) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x145e84506)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722a452889) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12ce52278)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13e2744d88b) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xd219c32849) (leaf 0x1656c3298)) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2dc53837) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1388c0)) (leaf 0x1ba35462855)) (.fork (leaf 0x19e27c4788b) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xd619c32863) (leaf 0x1488e0)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x139e6c280)) (leaf 0x1e63ac718a3)) (.fork (leaf 0x14227c4e821) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x17a6ed2a4)) (leaf 0x18620c21803)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1318b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 42 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 35 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 51 6 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 39 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x10de14266)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x2b3)) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x14267d4f8)) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x128e4a276)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1422644b889) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0xde1a433847) (leaf 0x161ebc576)) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x13783e)) (leaf 0x1e635469893)) (.fork (leaf 0x15a2744888d) (leaf 0x1b235c6a8d3))) (.fork (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x150e9a28c)) (leaf 0x2023c4748d1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x136e664ca)) (leaf 0x1e6394718c3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x173ee02a0)) (leaf 0x610a212422843084)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1025fd3f8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(start h 1 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 45 7 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 55 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x113e2026a)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x13224444809) (leaf 0x1ea3545a895))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x14968b288)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x130e5a27a)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ba2f45089d) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0x1d61b435863) (leaf 0x168eca592)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722dc5a8a9) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12163b272)) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1a22c448889) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15a6ad292)) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622bc54831) (leaf 0xeddd4254)))) (.fork (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x13be704de)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1816fb2a8)) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca354648c5) (leaf 0x1328b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 28 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 52 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10960b414)) (leaf 0x1151c5)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1558fa)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13d673282)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x122e3e272)) (leaf 0x1ae34c63897)) (.fork (leaf 0x16a2744a893) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0xe619c31843) (leaf 0x14a864)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc48831) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x114621440)) (leaf 0x1c2344678c9)) (.fork (leaf 0x15226444809) (leaf 0x14227c4e89b))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x149e8c516)) (leaf 0x1da3945686d)) (.fork (leaf 0x1d62b45588b) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x13e8cc)) (leaf 0x1be35c6789f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x14e86c)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822e45a8a9) (leaf 0x12f82e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 25 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x134838)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x2b9)) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x143856)) (leaf 0x1d638c5586b)) (.fork (leaf 0x16e2bc53827) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12a64d276)) (leaf 0x1b235c64859)) (.fork (leaf 0x1722644a889) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14c868)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x11ae2e26e)) (leaf 0x1e635c69893)) (.fork (leaf 0x19e2444788b) (leaf 0x1da3ac728e3))) (.fork (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x152e9e28e)) (leaf 0x1f63dc79873)) (.fork (leaf 0x17e2bc5582f) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x137e6827e)) (leaf 0x1d639c718c3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0xe21bc35867) (leaf 0x176ee65ca)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822fc5b89f) (leaf 0x1035ff260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(start h 4 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 46 4 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 56 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x10c611266)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x15787e)) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x14167b284)) (leaf 0x1d239464869)) (.fork (leaf 0x1ca2d452825) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x126645274)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16e27c4b893) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x15eeb656a)) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e2d459833) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x11762726c)) (leaf 0x1ae354698c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x14685c)) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x134e6227c)) (leaf 0x1ce394718c3)) (.fork (leaf 0x1be2fc5089f) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1706d929e)) (leaf 0x5b036)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1005f93f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 33 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x11161b434)) (leaf 0x1d636c6588b)) (.fork (leaf 0x14622c41803) (leaf 0x17e2bc4f88f))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x144858)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1d22c454889) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x13d84a)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13e2744d81b) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x1d21c434867) (leaf 0x165ec4586)) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11ee36270)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2bc4780f) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xce19431823) (leaf 0x1576a7290)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622bc56891) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13ae6e280)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1422744c821) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1538f6)) (leaf 0x15222414809)) (.fork (leaf 0x18e31461883) (leaf 0x105e04406))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 51 7 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10ae0e264)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x15687c)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13ee76282)) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x124e42274)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2d44e895) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x15deb4566)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x115623444)) (leaf 0x1e234467891)) (.fork (leaf 0x13623445883) (leaf 0x1622bc568ab))) (.fork (.fork (.fork (leaf 0xba16c2981b) (leaf 0x14ce9228a)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d62bc5582b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x133e6027c)) (leaf 0x116a2b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0xe21b43582d) (leaf 0x16ced229c)) (leaf 0x87)) (.fork (leaf 0x1722d454839) (leaf 0xff5f725e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 25 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 33 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 37 5 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 53 7 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x110619430)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x63e)) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x145e84286)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d22a453889) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12c651278)) (leaf 0x1f23646a899)) (.fork (leaf 0x13e2744d893) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x164ec2582)) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722dc53837) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x138840)) (leaf 0x1b235462855)) (.fork (leaf 0x15e27c4788b) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x1021842f851) (leaf 0x148860)) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1408d0)) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1c22844f89d) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1528f4)) (leaf 0x14620c11803)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x131832))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(finish h)⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 42 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 51 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 35 [33, 51, 99] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10d613424)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x18ff1862e)) (leaf 0xda19426845))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14267d284)) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x128649276)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x161ebc296)) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x118e2a26c)) (leaf 0x1e6354698c3)) (.fork (leaf 0x13a2344580d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x15069928c)) (leaf 0x2023c4768d1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x136e6627e)) (leaf 0x1d6394718a3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0xda1942682d) (leaf 0x1736df2a0)) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2d45689d) (leaf 0x1025fd260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 45 6 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 55 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x11361f26a)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x18628c41803) (leaf 0x1ba3544e895))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x148e8a512)) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15e2b45588b) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13065927a)) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x168eca29a)) (leaf 0x2023f4768dd)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1398c2)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1a228448889) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0xe619431823) (leaf 0x159eac292)) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e22c4578a9) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13be70280)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16629c51883) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1548f8)) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca354628c3) (leaf 0x132834))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 28 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 52 6 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x109e0c416)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1857032aa)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13de744e6)) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x13a844)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1aa2744c895) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xe61ac31843) (leaf 0x15d6b3294)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822c4568a9) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x114e22442)) (leaf 0x1c234467891)) (.fork (leaf 0x1922a444809) (leaf 0x1da394568a5))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14be9028a)) (leaf 0x1161ed)) (.fork (leaf 0x1d62ec578ab) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13365f27c)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x16bed029c)) (leaf 0x85)) (.fork (leaf 0x1822e45a839) (leaf 0xfedf625e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 49 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 44 4 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 53 5 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x10fe18268)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x2bd)) (leaf 0xd219c32863))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x145683286)) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1622a453889) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13c8c8)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1b22e44c889) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1646c1298)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11be3026e)) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19e27c4888f) (leaf 0x1f63cc758e3))) (.fork (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x153ea028e)) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1386694d0)) (leaf 0x1e639c718c3)) (.fork (leaf 0x14227c4e891) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1776e75cc)) (leaf 0x11620c05803)) (.fork (leaf 0x17e2ec5789f) (leaf 0x103e00260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(start h 6 (by decide))⟩,(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 51 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 46 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x10ce12422)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x18bf102ae)) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x141e7c284)) (leaf 0x1de3b47586b)) (.fork (leaf 0x16e2a4538a3) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x13b846)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x160eba296)) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62d4598a3) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x117e2826c)) (leaf 0x1ae35469853)) (.fork (leaf 0x15a2444688b) (leaf 0x1ea3946a8c5))) (.fork (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14f69728c)) (leaf 0x1de39c678af)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x13f84e)) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1be27c4d88f) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0xe21b42682d) (leaf 0x1508f0)) (leaf 0x6a054)) (.fork (leaf 0x1822f45a89d) (leaf 0x1308b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x111e1c436)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x14624c41803) (leaf 0x1de33c5788f))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x148689288)) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12f65727a)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ba2744d88d) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1686c929a)) (leaf 0x1f63cc758db)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11fe38270)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16224446889) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xd619431843) (leaf 0x149862)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622bc56831) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13b66f280)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1c22844e891) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0x1021c437851) (leaf 0x17e6f52a6)) (leaf 0x13a2340e80d)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x106e06262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 52 5 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x133836)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1887092ac)) (leaf 0xde19c17827))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x142854)) (leaf 0x1e23a472869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x125643484)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x16e27c4c897) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x15e6b5568)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2d459893) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1368bc)) (leaf 0x1a233c48851)) (.fork (leaf 0x13623c45883) (leaf 0x1de3ac578ab))) (.fork (.fork (.fork (leaf 0xc21742d855) (leaf 0x14d69328a)) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1da2f45682d) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13466127c)) (leaf 0x1d639c728e3)) (.fork (leaf 0x14227c4b88f) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x16f6d729e)) (leaf 0x5602c)) (.fork (leaf 0x1722d44c839) (leaf 0xffdf825e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x110e1a432)) (leaf 0x1d633c6588b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x146685286)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1d22a452889) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12d653278)) (leaf 0x1c23746d89d)) (.fork (leaf 0x17627c4e89b) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0xd219c32829) (leaf 0x1656c3584)) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ee2dc53897) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x11de34270)) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xe619c32863) (leaf 0x1566a5290)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622bc568a9) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x13a66d280)) (leaf 0x1e63ac71863)) (.fork (leaf 0x1822844e899) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x17aeee2a4)) (leaf 0x12222408809)) (.fork (leaf 0x2023045c8b1) (leaf 0x105603262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 42 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 51 6 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 47 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10de14426)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x2b5)) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x142e7e284)) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12964b276)) (leaf 0x1c23646b899)) (.fork (leaf 0x1722644b889) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xde1a433827) (leaf 0x1626bd296)) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1378be)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15a2744680d) (leaf 0x1be36c6b8d3))) (.fork (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x14785e)) (leaf 0x2023c4748b1)) (.fork (leaf 0x1622bc5382f) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x13766727e)) (leaf 0x1e6394718a3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x151872)) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2d44e83d) (leaf 0x102dfe260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(start h 2 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x113e2043e)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15224444809) (leaf 0x17e2dc4f897))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14968b514)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15e2b45582b) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x13165b27a)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ba2f44e88d) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1696cb29a)) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1722dc5a899) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x121e3c272)) (leaf 0x1b235c63897)) (.fork (leaf 0x16625c49883) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0xd619c31843) (leaf 0x15aeae292)) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822c457891) (leaf 0xee5d5254)))) (.fork (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x141852)) (leaf 0x1d239c63867)) (.fork (leaf 0x15a2a4528a3) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0xf21d439865) (leaf 0x181efc2a8)) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca35462845) (leaf 0x108e0a264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 28 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 52 7 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2eee19e852e96fb2df414c85cc9773243448f4bb792d62b9c4b64bb593ea2ed25cdcb9b13fd2ed65cd89fc97670ce418e8b74976316742ca85e4975f0b7c31982e0975b0aac1404bab86162b4a5d4cb8b090d2e9e204848e974b14bc333852c9747268c0d889a4974327a410689ea973f10fc31b843c973b12942f24b9b93f22bac4fd4b9988c62c625c9cb930b992e462e6827117212e2e2318b8a972f173415c82bd05bd2e562da85c297270b6432182da972317341f382af05b12e3e2d085e4971b0cf429a4b8b88c22b3a546ca8d15362b4a5c4c2c30c860b025c3c5cf06a6192c1a84b858b2e167c2f24b83881a10d25c0c1950c3a065a5bfc48f0cc212225b2cb650bad2df6016829b0ba52dee0f581ed06c92de62438aaf09192dde2e985a707652dd656c839706060bf25b9c3970b0a15ba5b8cad906060d0417e4b6f8822121a5b6c48f0cb612325b5c5a308aa121a5b4c4e709d22b3a5b1c49716c52d9e09d813d15992d965af847516c7126c5694b61863a13a417e4b5f8bae11c455a847496bb04d40988acc96b704840938ad096b3286c5154b1d963a22125abcb1d11052d5658e888096a72c7443f4b51963a21f2581cb030f3d2d3e581879c969b2c0c3cd4b4b96061e625a4cb030f2d2c065808790968f2c043c74b4596021e325a1cb010f152d06580878895e72bcc3b94b3f95e61dc259ecaf30edd2cee579876c96732bcc3b54b37962a1d8a59acaff0e1d2cce57f870c96632bfc3854b2f95fe1c22596cb0b0dd92c1658286dc96572c1436d4b07960e1b3a57dcb070d992c3e35f8b0f15f61ac2594cb0f0d592c9e2e38400964b03941ff85d89647161414583a696430c641b64b1f86de0c241ac4b1d90f22b6c43d4b1b8eea0c443bb4b1989d613b45674b178b6e14a2538c08b06b529062ea810b1482044a57bc5cf06b218c41ab4af18dca1b9c14685d095e71d9c56c876896031e143c38afd864601a42e94af98eea182c3bb4af58f421e8c03d833f0b9d2c0e3c98ae10f292c4e3a987510c0e1c9a537c73b008e1cf258acb150e9a1cec39e8b09162a2c3457f874d14de1bfc387871f162a2bfc585874d14de1d3c39987350e4e1c6c3868b130df92c26301871294df1cf439d86f50bfa1bda58acb1514de2bfc3888b0d0e062c243798b050dc62c0c57a8af915fa2c045798af11452289c3394af195e21a02579caf30d1d2c06580869895fb2bf43534af995f21ada57acaf50d8d2c0e58186d494df2bfc5868b0b160a2c1c39187250e261c3c37f87010dea1bdc37786dd0d9e29bc57d8af70d5e1ac4355869f14e21a72537c6bf0d721aec0248a6e962b2bfc5868b0b0e6e1ce43938b110e3e1c3c3808b138dda1b942fd86e696231c9c2ff8712961f2c3c34d8ad50d392c3e57b869e94df0b542e64aff8e0a2b7c3834b0d96162c243784b0b96162c3457f8afb15ee1b0436186bb0d5e1ac4355869f14de1a72586cb070da12c2e58286de96132c245838b030da52c2658286e0960f1b2456e86ca960b1b5c56b86d896072bd457f86c495eb2be457a86b495f32bf457c86a495fb2c0457e869696032c045818a27144a19c2581caf10cfd2c06579868c95ff2bd457d86b295eb2be457a86a295f32bf457c869495fb2bf457f8a25144619ba57fcaf10cf92bf6579868a95f72bd457b86a095eb2be457a869295f32be457d8a23144219b257dcaf10cf52be6579868895ef2bd43488af715f2287c50e866895f32bc433b4af795e61a1257acaf515ee288450f866a95ef2bc433c4af58d0e2bce2e4868295e3171433a4aef801218bc0054aed801218b40054aeb801218ac0054ae9801218a40054ae7801218940054ae58012185c0054ae3800a17d40034ae1800a17cc0034adf800a17c40034add800a17bc0034adb800217b40014ad9800217ac0014ad7800217a40014ad58002179c0014ad38b96171c2f04ad18b9217142ef4acf8b8e172c2ee4acd8b8a17242ed4acb8b82002a564c5bf00152b1e2dd800a958b16bc0054ac38b5a002a560c55f00152afe2ae800a957b156c0054abb884e001a55cc425000d2ade2118006956b10840034ab3883e001a558c41d000d2abe20d8006955b10640034aab882e001a554c3f500052a9e1f98002954b0fbc0054aa3866a001a550c333000d2a7e1988006953b0cbc0034a9b865a001a54cc32b000d2a5e1948006952b0c9c0034a93864a001a548c2fb00052a3e1538006951b0a940034a8b8546001a544c2a1000d2a1e14f8006950b0a740034a8384fe000a540c27d000d29fe13d800694fb09e40034a7b84ee001a53cc275000d29de128800294eb093c0014a73849a000a538c24b000529be124800294db001c123800494d7001c122800494d3001c121800494cf001c120800494cb001c11f800494c7001c11e800494c3000c11d800094bf000c11c800094bb000c11b800094b7000c11a800094b3000c119800094af000c118800094ab08b40044a5383ee0022528c16b0011293e0768004949b034c0004a4b80d60012524c04f0001291e0268000948b00c40024a43805e0012520c02b000928fe002801f000d28f6002801d000d28ee002801b000d28e60028019000d28de0028017000d28d60028015000d28ce0008013000528c60008011000528be000800f000528b6000800d0005) (ReplayFast.packedGroup 6 0x228259dcc41115d2d0e61f88bc968b2d145a18c37113d2d0e62088ac968b30fc45d4b4d969a2d1461b889c968b31044554b4d987e22e258ecb1d169a31544344b4d988621da5abcb57169a31544334b4d988621d25aacb55169a31544324b4d988621ca5a9cb53169a31544314b4d988621c25a5cb4b169a2cf43be8b4496972bd43d44c2f985e2d2c5a18b3b0ef530be57a87a6965f2cbc6178af116562bec5948c4499b30c4c2e84cd789be0c1c1cb8c94981b2c445f38acf04da30325e9c499092a2f4c5b14cd58bae0a1c254847498470dbc6114cd395b205cc02a8050984b173c1b98c249897160c6254bd795aa30325ecc5030a0a2f645eb4cd195b603640b880d4972b2b6403f806300a12bbe5778b94999f2b5c5d64ccd8a7215242974b1f963e173a5b0cad916c1332e162863b059533262e883a50c7a0e8a576c15715da074410d822a998f0a2456f83cd09560aa25c0cb810bb12ece2748bb2998b0eec2e94cc387421742660c39f0ba132fe1d285d0997b0ee42e94cbb876a174a572cae507e132e60a185d6996f2b6c1fb4cb589ee1762659caeb0b6132c6576822a995f2b7c1544cad88e6175a655cadb01a932a623a85d695cf2b9c2664ca783261762652cad900a1328e0a285d699432b8419b4c9f8216175264ec1090ba9326e0cc85d8993306442ec4c978126173a64acad905f9324e05985d2992302d42e94c8f816e174a646c1130ba9322e08885d4991304342ea4c8789f21762642c4fb0bb1320e1ac85ce99030d4c2e74c7f89fa176263ecaed0b7931ee1ce85d098f313cc2ec4c7785be173263acad7050131ce17185cc98e30b642e64b0985c21732582c2db0b99312616e85cc98cf2bbc1174b3d967a319c3ad8b130ea21d4c3ae82ed0b9a1cf43a0872b189200e43894c6798ce2c1439e873b16122c1439d8c6718e231243968715165e30bc5788b2b15f6311459486a90bee1aaa584c7270e562c246244c7180661c4a5e5c933179624d2637c0910b9d31b63ea83770fad31ae0bc8acc96430dbc5904c45988a1af2582cb050e892e865d089ee98d32e844f64c67960a1d1a578caf10dd130be61786f898cb15242984c6381ee03ec2aa852898c317441df83a098bf23a409488ea98bb208c1e0882498b724cc24e893498b30e0c0508ad318af2b8c5684c5590be2bfc42e4c53906220cc4118825103218544084c518766174a627c10f0ba931362bf857d0bc9312e2ec85850b12175c0708192961f15545f38528966f126424a85e494df053c0b0814c96230d041a18ace95ff033c06885d307d61732586c0af015a2b32585c16502ce173414b82d8962b051c24e85d6966717640ba81cd03252cd656a825295e70d241a28ace960317441d2864907412c0e2e88583060e0e7257cc5d306360ef41db4c47988e2be45818b01167e1e0c5798b3516662c545858b0d15fe1d8c3a88765162229bc3898753056a1b9a537c6ed0e0229bc38987530ea21bd437b8045059a1732537c70f0dfa1c34390873314de1d22599cb330e362cdc589872e966b2cdc5898b350e661d2c58a876495f32bd43d64c478f821efc62387af15f21ec2623cb3f0efe2d1c5a78b0795ea1eaa59fcb3f160e2c143a58c47166a1cd2583c761160a1d1439d873d0ebe1d4c3048750960b311c398872f162231265988716988f2cc4599871c96632cc46238c49160a2c1c6228b0e98932bc43754c47985e1bea622c6b904e61aea621c86b15ca21b2620c8a515c6229a61fc5d5116603ec45a4c3b987617344af816912c130ee4af84c912c130f62ea8c3d187617644e18543138930f62e789c303c2271261dc9c317a227125d0cba113d62fc44f44ba197421762596ca0b15da283261cca1315de285259acb330e422cd46178b0d0dfd2cce5998c3915e22cb261ccc2f0df930de44b8415113130d605885d2986717442c18c31861e0e72617c6f516fa1bda616c7510ea60be41798ad29857239447b88f911d223ac46f862311ad30a65698adf15a1309e2c183910ae9309612e835a98470c641b54c21887e10e4558826715a5307e2218c14983b16cc29f852a9837152c29c852e98330a141d34c178746174260ac44715a5304e26b8c118a7a14ba607c5d915762acc27b4c0d855a09641294c0b8bb20ff427e8ab1157610da604cafd16fa0ec40584c078b9a2fbc602c2ab055a2b3a601c5d10b0a0e7a600c369152a2a045694bff8bb213e432b84fa97fb0e6c2e84a9586ca2a541b44bfb825e04ac5684bf9904620941e885d0958f0f745638b8897ef14ac327853297eb136426d8ace97e70d542e74bf18b2217425f7c5cd05ba2f7c525c2e715a5293e2ea8113148217640cc8193149e292a5f6c58109a215da525ca4b15a12fae0e481d10bc52fa603280b097cf10ac2178ace97cb06240c38acc97c7072c0e985e297c3175c23a865708ed2f7e2e682dd150a0b625eec4710bad2f6e27a85d897b30bd417b85e497af142428285030a0e2b4c17782f10bc92f564d1850b13492f4e1bf85e497a307742ea4bcf8bb206bc02c8194979b0c745674ba193d227ac5d085870bad2f2e25384a315a52f2627284e3159d2f1e3ed87f0978b0ba41758bb0978718d41714bc18b4611842088bbf892219042454bbd88f2175a5c7c599171d2ba64ea8ae913ad2ea620985a31751)) (q (ReplayFast.packedGroup 6 0xc7c5b84de19956371c07585550869377e2d38d8894fb0b9c53e82c89bbb18e41624c75852631d26edc2e905d617926ecc5cd05ca0a3c6394b258bae2c941458bdc977b18ec5de4d4195722acc6564dd19ba218e46a04dd78b9a2b4c1338bee9bab15541388af31559374e0f581c6999f0a4c6674d418ba20ef46a04dd18ba20ef41868c169b9f104c2804dcd97a217626e5c0db1b8d37262aa8271086936065678af3062a360254dcc7b1536330a6e3c0e9195537166e2815f0ba9371625c85d69b8717341338dc18b9a0a5c5c94dbf952e0d9a6dec1ff03f933162e985a5198936ee10981fc9b730dbc5694a89890e35e42488a8915a536de1b883689b6b2df461a4db38b4e0a5c2434db181f203d46ca4daf933226a2617c1d9041632c2589c5d1198219146614b3f967e2c4c6174dad9196237a6d5c3091b530f6c5914da78a4e148c2b74da5934614544d24da38faa02743eb4b6d96c62efc5b6840b05222b4a6d0c295159d360658c8d809b3f069430f81a89b3b126c148848c9b3726244cc4d998faa0e0c3eb4d978ffa20126c5cb111b152a2e5478a8b1951365605180a51599364e21c86590875364648889169b1f1f541be87d69b1b124454484869b170bfc64a4d898ae6199c2b84d8784e21732662c5d3077a33126c2cc95159d360e54e8c169b032b3c1808c949aff24ac49e4d7d94ce298c53c8c009af7221c6aa88889af310242488ab9087d35de6408a7b190535d629c853f0bc935ce4c6899b135935c65888c80962b2c545684d6f877e2b4a6b6c3bf195d35ae40288189ad309a42aa84389ac717342618d629acf2b6c5674d6596c62b4c20484909ac7173414b827118e131d61418c749ac31734172829118ed357e0f281c6951b0b9c5464d5d85160f6c1614bf18b262fc42eb4d5b98f62a2c60b4d59889a11242f24d578bb207542e7830f0a8632126aacb2501c6175a60acc1507960f3c6aa4c15878e0f3c1e883cb182a17926aac44b15a5354e2a585370a6535462ea81d5004a327a648cc930c1a3242662c31b19892b0e56185e49a9f07b40f484349a9b01d45664d4b87f2101465b4d498a9a0dd41b44aad886a10e45568c009a8f05cc0b88acc9a8b322430d8c8a9a870a1c17282c6956f321455b8bda9a830c346604d3f89a613545674d3d8a0e14245694b318b0615ba635c17718d52c9e2eb85d501c615145938b310a8d34ee06b8caa9a7317540108d2e9a6f036c6554d3581b22b3402a817b015634ce0308ca49a6306140c18acc9a5f175407081db193d34b610381fc97e32fc410685d89a57160426b856e9a5304140838acc9a4f137426f8ace9a4b1374691c40d196d2c9659285d49a4301940d14b29934e2ca268fc987132d2bc64bd895715e12e8649b8946965b244c4944c3d922624925d6c8ef1209337646388da9883231c4704c4398863102672c82910792d4e414884296a3336c40a4b4d9002205259ccb390fe12bd657a87cc99c71ed43e64c3795ea1f1a674c7b50f8d339e6738ce91229339e62a8ce7120d315661f8c5511e130fe61f8c3711b930fe61f8ce3169a2d444474c3f987e2322671cce316a6339442a4ce399c2338c41f4ce199be33844154cdf99b6337c40b4cdb99b633744014cdb9672336c3f94b3996822ce43ee4b4195ea2d043e44af596922bd43db4c29825e1114227812b185131661be809f18b12b5e231828315ae0e6414a8bac9663132c2014b3f967e2cc2617cb3f0e8230bc61e875896932cfc5a48b2d0e852ba65748ba099db33b45d04cf195d233c268ecced19e1346e4d089b29a33267c4d94d17934226c268ac99f1361344e4c089929a2326044c84d0f929e2bea686c92f1285342e49889409a1324bc4a04d07921a2482682c8e711f5340e47388fc9a032cec4694b1d90922c7267fc84b163933f6410883499f7208441b4cf98ff2202a623cc470fd133de62387e696631d045a44b3f967e2cc438c4b3f8e2a1cb25acca0316b12cf65008b58968f280c5034b4f9402281a67accf50fa12c1e67a87ce988f33d462387d296972d2c3dc4cf599ea2c1c5a78b47167a2cfc3c04cf596961ef2679cb4b0f752d665028b58973727dc5cd4ba193ce2e82678c9e5174131a64f18c6899df27846344ae993822ba2676c9bf15d131164de8c4499d726ec6224b2993722ca261dc9b716512bee4ae8afa9657256c5954bb792b22edc61d8964976f2edc4b84ce99206339e4768c5591b230de61f88c49677225459d4b4391262d0a5a2c891168931064468b4c987f2d4461f8c41111630dc44d4c41988222a261fcc3f116d2c7642d8b1c96af21645ab4b5590ae2d52621c85316a52d466728b511886214462a88609887310c4374ce59076338e4138ce19026337e3ff8cdd8fde336e3ec8b398f8a2d0657a87b296931d5c6174af5987a2bd45a48b410ef21d5459c4af595ea1e9261ec73f165b1c543944b2f8d562cba61cc6a9165d2d665ac8c39165a284261ccc3914312d665ac8c3d165a283a61ecc39142d2ba657489d3187a272a574cae913b9311662289d1187a2722622cae913b52ca659489cf187a271a594cae913b12bee57d8c3b12d12bee5db897496572cac61d896696572edc4b94af195e230ec4b14af1976e25ba59dcb3b15e230dc4514af1988222c259dcc3f117d2d0e5a18b3b186e) (ReplayFast.packedGroup 6 0x19742444ed5806e1732769c5330c9a14a2768c5d502a603845204e9d8ba216141ed83971d393b3e1a6834f18f5361e57f80cb1b0e0da2766cca902b617525fac0f117e93b2e54d8ad29d932bcc1b24ec788c22dba762c55517192e7624f8b9c9d87173c1b7830b19053ac67588b349d8317341f182e918e53afe1fe8cec9d7b2d8c569840b09212f5e52d8bd69cb72f9c72d4ebb9aaa323275cc1570bc52fd60a9814c9c1f383c5fa4eb7850e0b941644eb582fe06047484dc18b9a130c6e04bd796222f5a759c25905953ac601385d499f7162c6594cfd99fa33ec4118825103a204430a880e967717642c18bda958717442c18d5a95932b245614b458b1e1742713c56f0caa15da57dcafb1c4d344657d8d1096ab2d545a24d1399ea1f92713ce271a2535ee713898e96872d0c6bd8b3b11a93abe5a188d09d5b2d0c4674b2b929a2caa748c03b1d2129c612f8a709d5700e415985cc9d5316ac10b85d29d4f0f7c2e84d25954e3492745ca651d1534fe2038d3e97eb297c5fa4ea594b6295c2198e689a1f29842758be71a1e32da700ce010bb137ae6f585d89c230abc7084dcb81fe04c46e54aef8aa62bba71cc0531c71385e5328e169ba337442e84d57839a355a6a0c4611a493a6e0808e9a9cbf060c72f4e5984d63962578c44517f6113c5784bbd9566175c55c8bbd1a8130be0ae8c2e9a8b35142ea4ce39872338a65dccbb0ba53a8e2198431159d3a862d185769d3f05fc0c08acc9d3b0c0c63d4c338ba20a2c1ed8c329d3705fc6e34e9992962caa5b9c4ed16e53a5e13883649d173a2c2ec4e9589ae16042bb4e9388aa16146efc3911bbd3a4601e8acc9d1f097c64f4e8d82c608740a64e8b9a7a0c3465a4e898b9e09646704c95860e3252743ce2104b6327a710c26b1c4137566e4840d1ba936ee0538dba97932f245674e659cca17625e4ca5d14b20e345e44def9bde3442742c8c31195368e5a08b39178e368c3e14e799cf2316c2eb4e8381162e1a5dbc9391c5338a44a48bb69d03143c4d24c919922174a73fc2c70c620b226dcc3731b7139f6236846f17b539ee5508ad29cf324cc0a489349cef1d4c3a8804b1c0a17326fecdfd19d531f62c68c7c9a7f34fc1fc8cb697eb2fd41fd8cb69be723a431188ea97432e846f94e75898239ce13884389ce31304737c4b109592fc65f885d09cdb06bc02f8d9e9cd701cc03b8acc9cd31544733caf30a513996187853d17b5398e07d85d49cc320644164d29807634a26b9cceb1c4e35ca577c3ed15dd397e09c80d701de371a72ec5d90b063802629c83318a6203c40c4baf975e17325f6c5a317d9396e137833b04b22cd272cc33b17ad395e4118e15104939562ea8c4f0c32322271ace350622173a729ce27131939466f18d3d18f301946cf4cd98bb2336463c4d559aaa1752727c05500ae32d2724ce490bb139366f18add15a1392e1ca85850af1392665a864718fd391e2c28c7a9c8b2a5c1b54e438baa17640708a4e9c83104465b4e3f89a2168c2bc4e3d9c4a174a71dc5d100ae015463d85830bb138e602e8075194938de02c81af033538d602d8cd90bb138ce46b88f511863372623cc470152174a6dbc3e51b6d38c63ea87d7013e02845684a4b85ca292a717c5d501c2073464f4e2d8b9a312431f8b0899c3173c187853d190133ce2ea8c9d0c42322a578cae115a535b66b68ad2964b175c2c28b249a1f35542ea4ced8bae2ef46564b2f965e33b26f7cdef1a1d37ce6f98def15e12ca65978b2898772cbc61d4bb79bde2eda61ccc3919e5310e6bd8c42968b35ec5a24df1987237c46708842968735ec5a14d019af634025a5cc3916952bd66f88c3915e933d661c8cf499cf37c46bd8c3919ce249261fcc391af637c461f4b51987237c45a84cdf987237c466f4c559be230e46bd8c55120930de6f88c39186d38ae6f88c3919c220f259ccc391be22ce25a0cc391be22d025a4cc391be22d2259fcc391be22cfa66dcc391be2336c40d4cf999ee33e268ecb2f1a392ba65978ae899e32cbc6784c45965e3112675cb2f19d5344e6f98d129a2337cc6884b2b9bde2caa57dcdef12a22bea714cdf312f9389e6f9897e9c4b01946524e1187aa3842711c6050181388615683491669387e0418085159938761ca83910ba6032430280c09c27096412d85cf039e384a70dcc530ff6201270cc5370a76179270bc5cd14ce09945f74e0d8b9e309412e83731c1938561e783cb15a5384e03c8c6e9c230f9c1a383d29c1f116c22e8ace9c1b191c5f94e0b91d230a44754e0984e2155c21a4e0781ea03e45664e058ea60bb43a84e0385661c4a700c4d11a7a32126f5cd271bd62b3a6ffc0c901812a1624d8a85091937f64d689af17aa26544cc4dfb9346378c4d24df99be230e45a08c6d178d37de09181250bc537d613082571669314646088ca9bdb2e6c6778bb51bd932ee65d865118a1311e1c985d09bd717642c08b0787f62f6a67bcc3919ee2c1c3e18b1b1bd6311a583cb07188d2c6e6d187ae9be725dc277897898731dd461c87750eee37cc58d85d09be7016c2e74c398bb233643bb4b2f8aaa27326f8cdf1165e097c61c4df18b9e175461c8027165d35ee6bd85d49bdf25546e289529bdb28245ac4deb969633d26f4c0791bcf07a40e34de598da1ec26f1c5150a262b4a5e4cacf1792))) (q (q (ReplayFast.packedGroup 6 0x103c65b4f1183d207ac78880370b9a09c401a8f590bb216046238eab037e06ec0e181c50382156422a8f070ba631c457f80c10ba23a9c145839707322c4c7138be718ee38942048d251c6a292c5798e449eab38d42ec858109ae0ff46078cd915623d52548c37d07062b4a722cbfd153f2a7c7224c718b9a31c45488efe9e230e542e84d5187f63502667c217042615da62ac5cd07ce3152589cb130ba9385e5258e1704ca31ce3208c7295073a8c25f84ac98e31734261827118e22a0c709cbe71c252e3e411882c9d831484292856e9ce316dc2168e709b7f2a7c6df4b1399963cb47a44e1384e2130c5ef8dd49e933d241634f5988aa3d62701c3d70bc93d662e8828b0b0a00dc2e68eab1eb206ec0e285591c06311c05f8d891b4e07a40f582711c2614942da85b31ac2028c2e98ed51bb22dec556836907520ebc25d8b131d822e3c1c28055192d384e2e885851eb2380c6238da7017e0a2c01b85cd1d562dcc2b78e270a4201540518e130ba6333c58c4d6183d200dc2e68271037e06ec0e185591d2235841f284c30b2e364c6ac8de102963232701c5d10516161470180370b9a3aac7ac81bb038607140e0855903d209c46a880370b9a06fc0e280551c4a3c446694d519ac2389c57f83ed07ca0e5c5b984ed0986030478085250b6610e475385971ab23542713c0370b9a09c40df81bb03863a4456d8ad709862b3c5f38de102963a1a709c26d1c262cd2669c0370b9a09c40df81c51ac2334c7128afd0ba62dec29385231c4d35860f480370b9a07ac1388eab0ab23a4456d84c31726358414a8ec91baa14842928be7152215ba7accf59014e2eb42e94f59837e07147ac8e031d56175457681e703c606fc0dd81c3038a070401b85cd04e238f42618d63195637842e981a1085a36f47ab8eb89eb33b9471e4f578186031c0604f55887618d421f4bad806e2eb2667c38f199d2e6e1f285e49c7b3a4478380551c79339e2228ad295db03145764da38826368a5d6ceab1ac5368e26182970b523b5a528c26f1d612bb61018aec99df33bc5da4eb98baa294c75c8c8c94a7294c75c85e314a20532701c5d1072a16e470880370b993cde79b8e031b4537e679b8e031bf13cf679e8bac9be3380c79b8df09a0f3cf46834bb99e7a2ee257ace0315e933d679e8e031e6e33d46734b519c063cdc5a84cdf9c063cdc66f4c379c0630da715ce031e6e38aa59cce031e6e2ce25a0ce0316812cfe7018b3e978f3cdc5e34cdb9e6e380c66d4cf99e6e33e267bcf3719ee1fe44064f3f9e7e2e6a5dacf3f17693d4e79e89089ea33cdc3fb4f4f9e6e1fd2795cf3d121535466468dc50baa35447958c4e98ef0b44169843497872f0c63b4cc9898609b421a4b01960233227a6c14b193d3d2e300814c9adf0ef46b74f499b8a327a777c055194933266618cc917e23bba7a3c4c31b9131562e682af098635846eb4d518baa05646a84c3f9e6e3cf47018c3f175a3d0462a4ded9e7e33c46f64de39dfa2b7c6f14cd99c6a32d43318cd89e8b09c42aa836896a72d4c5aa4f4395fa0d927a0cdf311ad3cfe4f88ea913e53cf647f8f3d11fe115c4804f3d8bae04dc4804f3b903e314a6c1caa31b053ce61e080bd0ba534ce02a8d329e6f1fac62387ec9c37174c408881d1c353cd611482230aed35ce49e8d729e67394c4cd4f319e5a327a63fc5d90a0e31fa599c5d901c22cca6a6c07d1a993cbe66e8ce599ca310a64dc5d901c2326a796c25f004e173a617c0c5185d326e1038c9a9e57009c1614f2981c23232724c5d90a0e3922793c0e119313c9641180bb1049398605e87fb104a20147304f238916197c2444f2197ce364a78fce030b9a1cec7028b4096932d24701c7131c0600e42e64f1d900e20647794f1b84e2130c2204f199d5a238a6b9ce991ae52d265a48b3f1c0a1cf278bc551099e14ba651c60502992e566988b949d73054475c4c9d8baa0384697811519392fee4748bfb11d530ae47b8c2b11d223ac77a88cb088a395c522cb55105a2102578c8e915e223aa787cf0f0ad93b2e0a98d2e98c331847654ca780aa329a65cccb9148a328a789c5d705163c4a78ac06519a52d5667a8b54988733d46214b5799ea2d5a67fccf519fd2c7667a8b1c987f33d461f4c5599ea3152789c5d70b0a2f72788c3e90ba53c3e32985769ce30ac47384f0d82523232593cabd15662c9a5e8cbd10ba93c2e2aa8af30a693c2663581cd038d3a762e8828b1d393c1e01b8eab1ac53c162608aac996308146584e678aaa399a781cab715462b4a780c58508aa15c277fca6114ba09c47644d979062314c62e8d969dfb06dc0dc8ad09c2b38542e84efb86320de41b64ef98faa0e243eb4ef784e20f9c54a4ef591d2113c4754ef3905e1fec5a64e4d8372393273dcd771cf6320a6b1cd6307d21732778c269089e10da777cca71c6b38d42e84d659b3a3592776c26906e60da2775cdb9061e2bda726c1b71c993ba614a8c709dcf2bfc0604ebf8bae125c75f4ee5946628bc5b34ee38b0a3b7c2bc4ee1904602f44124edf872e0e645674d4397e2081c2ba4bd197a207842ec853d0b9d3ade75b86311a8533d64278ea71099344e6898cf51dba1f2a67accf50fc53b763ea87d70c261f0a6c2c5d10b0631ea693cd271b093b561f48ed49db7135c2ec4ed9882a03a421a4ed7890e) (ReplayFast.packedGroup 6 0x2d1c1f382af0b9e088c6b18b430ba2163c14583d507162d546e88e1718c12d162e98213168a3afc5c84b478b9e088c6b18b43006e175407881f5151a15645a38dc70ace15ac2b18ee30b0217540788dc70b9a0fa4755803b1d2239ac2e88dd10516385c5b18b770426389478a8e3519820efc6b78e5107fa13da5bbc28b0b9a0a5c2c08b77197a2bf46b78ca507fa3afc71d847b1eca13145cb4ee38ba63aac01d8e911cd638942e88e350516361477185810b9a3afc1388c0318e53b8e7538ee2968717540788f6502a62d0a6b1c5b7151937fe0378dfe9e7b230c2ea87b10b9e3cf46b18f5a9dc72bfc7114a8d8b9e31542e880370b9a2b5c2ac8af30986174414584d70baa2a342988e63085610bc7b5853b0a6e3b8c1eb85970b3e2e1459b8ddb096a2f8457381531ab2352a62ac42b1aa12e462e684c30ab20d1c5c88c5516fa3bdc04b809518693bd66c38f531dea337472b8ce49b83173413883e91b81341e6348c3b135226ac5d189831a3d3bce496893c978f126c2474e339022174c7198bc71de52b0656087d495231f5454887d6968f06140c18e9099430c346504b438236352a6e3c13b1b8d32be5698b63195d2e563fd8c3e946302b45188b949c1f296c5308e0e9a7f296c52f8d3e99ff33fc5a14b1d963a2d0a680ccff1a013cfe79f8b46969f3cfc5a74f2b9e56341a621cf2b12393d46795891a9a27344c7a84b57908e2d5a7a7c7e11e9d360676f8d809ce311647384c7189a631c2691c4531a452f5e52b8bd69d1729a47454d0f94be343a70ecc471c393ba60bd8ee899b333642ec4a719c6a29c26e5c1711b9538e60c08e389c5738ac6214d73925635ca63ec4b718f93dce0948d4a948730d45218c8e9b7b36f478e4f719246249a70bc5cd14ce385a7b7c4b50bc92d562c78ebe9be337c45aa4f6d898a328a6eac4131ba93dae217842b0ba22b5c76f8b0317cd3da659b84929ecf0a446574da7863a335a639c5cd149631cc5f74bf9904620945fc8da69c571fec7154f6582662fd27b1cedf1e013d7e5f38f5e950712c41588a829ec310b47afc4131e8d3d7626784131e8e10ac5f38af3063a325265dc5d30b520a5c1f4832119753d4e47a8f529eb71fec2e88f3d187e23a44758ef5088a395a6dece3d1059398602f8ad095c713046e44bc7978e2b8c7308e309ac71f543eb8d8f013e382a699c06d1a653b266218e571b3238aa53acacf14ea3b2257cc63f15f138f662e88109acf359c7484aed904630544124ee79046209405d8ee69c8b1c9c3d885cf0b9a1cec7028f369dd301b47744e33902220b47798e331cad2eb641188251cae02f405d8c569957208c41280bd01762d6a692cd7b1335334e474844911d5339e47488eb1dea339a589c40f1c1138ce6cc8bc69be73d4c6f98e3298df21145ab4efd93463bf44d24deb8fbe3d3a546c52d0cc614a276dcbd103b63b6c2984ac980e63c52560cc590fad361e4798f529eab33a45e34dbf978e201a649cbc716992ed661d8c6998d22ed2797cf2f1e792bc666e8af11e793d0e7a18c929c4f1f543eb8e3115be2a427a2c84116a92d4639385cd0e7638145a84d4b8baa32342fc8c8a98eb268c6f189a49dd302ac6994e138b9a384c13884c31dd1392e27085b90b46392a6a7ccdd1e79396e09685e29bab2f9c6644c318ba2163c6184f3990463ce44124eff9d563bfa582c5cd04e2190c2618b0505563752582c29116093bfe77f80370b993bfe77f85cf1d3a174472d8d4e9bb310ac76f4ed5888a102421b4c978b2a15da523c25d16f70b9c6654d6195aa3032743c5cf067a14f47614d4f95ae09c42618acf17ce10346a74d658986359272dca571cb53b062058bbe9b4f0f1c2f24b018b3617925f9c5cf06e609745f94c778f8631da63dc5d105162c0a6b6cb631ad931de61b8c769eb309bc59a4d2387f6348a6f6cc451bd93bfe77f80370b993c466f78d149dff3bfc0a58f111d563d642ec81bb0386071426b858108ca00dc01e8c7b0ba230cc5808d2b1b4e3b042b885b90b6a16cc28e8e871ac22b64519827116f602fc6ca8a470ba6325c76a8dd918ea352c7a24b7b84e22b642e88eab037e07145bd8559038207142ec81e904e2300c2e8828b006e135c75581bf1c4e38946df8ea707ae3d545ff80c114962bfc6c38c4915822b22713c5d1037e07146c28b031c6a389a5bdc5d31daa31d45bd8a8d1bd5352e5678d4b15212a3657e8e3519492b2625d8ac896031744755803d006e11942c081bf0376070c0e281c1026607ec5b38ad91d7e2b5c5808ea707aa030457f8de71c2531ee0df81bb038607140e08dd2960317442c7828b1d562c0463d8a8d1c6a0c3c6378b129dff3bfc7ac85d91e2217442c7803d19a634940f481bf038636540538cab082a11547608f469a4b3c1c2e94cd399a615640e081c51eb217647888d2503d209c46018eab0ba200dc01a84d70b1e06ec0e18bad07fa36fc55b8c0f196a147c7224bad8ba20a2c5258b131d4e0f540608aff09862fba669cf070ba53bfe01b85cc9c8b2ac421d4dbf837e071471a83071c4f38947134ee79e722b42601c5d10b1e0a2c1868a9b18063a9c1ea8ee71b7d34960df81bb038607140e08dd298df010c6374c77978e379479b4dd794ce375a637c04118dd38062ec8a6514d20c347004c7f8bb20ff463f4c7187f6)) (q (ReplayFast.packedGroup 6 0x3d561858af698ef31dc7aa4d3d8a7a34f2771cee30ba938462dc8e109bdb26a44ef8dec980317345c9829118012d0e0d58611034d2c5649a8e7916293b8e7718ad9136a11542eb84651d222d0c23284550bae117c4da80f71e962e4426b8d2908c2118c5798ee3007e2b6474881531946131471b85cd136a2f440de81d51a76173c20a830515ee2d0c1b9836f0aaa09c421b8cb915662aec6434e3781ae29642e6855504e2371c71b85cd04e20b9c58484831de2323271bccb91b0217426e3c409086e11146464ee388c2118c5798d2917223d2c2e689b5159e3b8c0ea85cf006a00fc6e385d09dc72e442e885831e9617342308463159e09ac5798d2909ae117c4da80f708aa175c0a98f070ba61194112803b194600d401f8dc70b9e01e47718eb51c6e2b547968a731caa327c6aa80d7159a365471284c5136a38d466c8a49181e2ac40e3811b173d3b8e4da8f4b0b9a2e44230846315e62b3c2e8846508be11542eb80f7007e054c65184c504d63b8c1868cb904aa2f9c59a4ee3936a119422f84550bae03dc0a98ca3098a00fc5c885d10b063d2c2e6846108c62b3c1358af31a52135c7718f2d04aa327c6aa8bdb196a145c65c8a991542350a771cf4b0b9a11842318af3159e00fc1358be7166938de2178b349a872d141b54cb98b9a292c56982911611371e26b853d061e0f6c764825906ba36e41728285059534a6230846315e61154232845f0cc23d2c2e68b910bae03844da81cd09ae03dc0a9803d0076328c63584c51a5226d407b815314b2371c5398cb89a532e2c56c8acd1a5210546a180f71e5a30ea6a1cab91e8e15541388525086e3ca42e88edf1b0233846a18e3718512e464da8b911dc6149423280f708aa175c2ec8f4b0b9a054c6e38b8b15b234a4748841516863d1a6e3cdc713692e464da80f708aa175c2ec81531e96173423184610ba23b7c1cb8b9119732f9c7104ee388c611542eb8f4b0b9a17644da846501ee3b8c0a9803d007631ac07081cd0cc2350c65c8e429dc726d407b81530a422c646e3ce2117233cb47174f4b88be26d407b84550bae054c23282251e9531867968c88968b02041128eb51ba534de6c08ad299c3173c1ed8ce09a5334a401d803d1d2231ac69b4d1b82da08940818d1a9b170c5c6c54b4381ae3a6a6eac54f1ba9358e0ea8e549dc313847704ec98bb20c3c2c18ab69adb160c2b84cf5861e160c6424f298baa07347944ab981d23342557caaf157210da770c5b70a9e10b47694dcd8a8637327aac7c30b9e1ebc6368f54953b2a8454e8af698f3084c63c4b299a3e2ca25c1c4bd17052d4e49d8e289c8f391c2e84b3b861e2cea653cca70bb1293e65c8a4e9c7f160c22f8e3e9b07356c6c18ad29b2f201470d881f1b2d36f625e842d082610d266dcb4918721f2c6f5880719b636f42e84cdf99be2d4a726c4c30522124a718ce3118da173a61dc5d502a638ba659c413098610d2626cc4d1965341e0ea8de89a37073c6f44e498bb20ff47244f238bb214f42678f229e7b150463e4f238bb20c2c2848bfe967b134c59e4a87950e3c8a760cb631d822b4a5d5c3fb1cc934f62ec8d3d190a31fc5d54beb9bee2fac6464d9d9cf63212696c081044a071a5aac53d09ae2f6a7aec1b50366178a5f6c45517d930ae20a8bbe9e3b02e46fb4daf932a2e8c6d74cb399661792740ce811345314e12c8cca9697174c109806718692da65b48e4098330efc60c4df191ee3caa540c40d1e8d32be1438cae968f2d745a34b598a662e941a48b189e7f3cfc5ac4d699ad209a45404e3d81563c52546ceff1519382620984c31c112d4e5a98e3d1be1385e5328e16965724e45954c159d5e238a5c7c93b16552a06540836a967b0fec7204b4f969e2cf2719ce33171d35e61bc837b0bc9348e26c8d229ed72cfc6744a8d806a2a32722c8f71ea131564918c3c9ba304cc5a3c1531e952a3654680a70ba600dc6e04a8d951a16e45a38183030a3a425a3cb47006e37442e8828b0b1e174c10985cd09862a342ac82230b9e15ac2da85b30ac6315456b8e450c1e37fc0648ea7191e31ec7b58cc3159e35e470a8c1504c2364a722ca8d044626d45a380370b9a1cec6e885d3102239143fd8b4d0f621c9c5a48ce31e3e3d3c403881911ae230c5a58d131012207c6298f1d16ae3ab447185d1107230ac67b8cfd1a02340c7958f451196237c2db894515ae158c2b582130986381462d87c31eba26545aa81331a5a260c4918d9d1a1237bc79e8a6d14ce359279ec7fb0ba2235c46187b11dea3cf462189191256249c49e89391d3238a472989891336266468d89af1a0e33ac5d08ae9169e2cf46348c3b1352268c4d28da51bf639346738d991dc233d25aac5cd0ba21cec72287fb169a1ec43938b4919c63c7c7a788071032235c4618b4b1a26202440f8c531e3a2d5c75688e3107230ac67b8cfd1a02340c7958f451196237c56b8f5d132a1f0c4a28e0518b6243c5aa8f511dea3cf46858917165a24b449f89391d3238a457d8d7b1336346c6838ba1124630f26e8c037151a17342e8858f052e130c2b585631ba235b42048497092535b614585cd052e292c6b685cd0986099c7558e2c9e7b1fec2e888d711861ec479e8cdd1d923392683c98b133226bc6758ae9169e341c59e4b47968e173c1118d63168600dc5a280370b9a) (q (ReplayFast.packedGroup 6 0x3e7e0b78f9e9e03168c7804b9f99ca2e7c48b4d5b9ea6245a7bac8111ee934f62ec84cf1a792a4e5498d5b15a53d3e1c382e915cb0f0c5724dbf9b7e3d3a565cacb16013e7e09982071b752d5e07a8d3a9e5f382c7974f4f902220647a78b5698bb17540788ca69df3291477c8c5c986f204461b85d29f3b232c7a84a3b9186175446f8dd51b0e28ec6494f759b7e3dd27cdcc411ea53e667968c8a9f2f232c6ea89169ea32d347a84c378ff635ac61b4f4f8ff6324a61bcc5d1df229126b1cd630ba9315e3e18c57186e3d3a797cc0f1e5d38a671489889eeb206462e4a8983d22a226dec54f1b7929fe0ba8a7e9e0f175478385d31eea11547cb840d1a1d3dd610f85d70266081c7ba4f9781ee05f410f8c4915b600ec70f4f9599ca3be47154bdd9b8a054c5ee4ac1919a310252fc0370b9a297c5308f5e95632ac42ea4e779bf2324c73b8ac09f27268c28889a49f2307547c24bfb97f617527c7cdf11e823caa7bccb491ef21ec262bc7c318ad3d467228f511e833d0446f4f8d8baa048406f8c4e9dbb09745c44f4f9b7e37946714b339c6a0c3c2ec8207166539562ea8edb1ca92d265a48deb1e9e3b746744c5d8ff617445228f4518ba20446494a79897a29e2714ce29190e24e27c5c5cd0e76381461b4b69971634a266fc1e916852f1e1488bc697d302ac5f44f6b9a26386a76bc4c31dad2cfe59f8deb1e9e3b747b54c5798ae1f2c7a78f790f623daa5ffcce31b7e31b43d84cf999f22ffa58eccf71a2633f470d8b1c956707e45594af598ae2bd27a8c8f91ea1310e47c8c429e5723e47954d0391ee310a757ceaf1a052d3675788e49d5b3ab46814b57905e2d5a7a2c82f1e89344e689880899ef344c67b4df99bf22d32671cdf9100d2d265a48ce298732d2461c4b3f967e338a5f5cbeb0ba931a65348c6896732ce466f4ca7994e175278ace6b1e2929fe0798a7e9897312c2ec4a8b951617325ddc1cd177529765308a5c97872f0c2e64a5b94b62da2682c15d1a09295e52c8a56967b114c59e4b9994ca2e627c4cd55189131a66dc830906b92ffe67e8bfe963b31bc58e4bff97fe2c725ebc42f17ad315e59f8c3897af09b45eb4dd382fa374a77ccf3914723be462b4eef877e3d9a544c16d1ef53a962708ea49c8f17441458e4694f329e45444c658a7231926a6cd4d1ddd2ca65948c6898cf08546334ae587b22b925b4ca6117162da253cca79086937ce6f98d8699bb087c0be81fc9ea7361c7a98f4119b93e1e2eb845516493e1607b821f038d3e0e26284c119453e066ac8e54966b095459a4f159b2a3c545664ddd9bba0b2254ccb4f044e3cfa5ccca6d1c29329e2ec81db0bae0384653815317222d745274af78b9e14f457b4be98ba6084c5f44d6189d63582540cbe71501358658c84ed1ac12b8e2168ae29ef31f0c6368f7897ff365c6374f039e062ffa559cbf115662e646c44aa195422a641b54a8b85d612ec5844b5f96be2a2c6dc4e4d893639327bfc1e303ce178a7bec5d902da2f3a63bcc7716992b865708b149ef7039c0d68b429a0b031410c81df1961340e6818d051e82238a674cb4919d138ce7198f449cdf11447374f798f9637aa7bbcad3089e3ca27a1c0a71bfd32466488f429eeb05bc6dd4ef78b4611542bc4f4b9e961752721c0f31c852e7e6208b9e954717641868aa307920f0c70c8c849deb0f941f685e4973f2e7c77a4f5b8faa1f5c1c083850bc93a5e2aa8e969baf298c5328dd6980700a404d8098972f00dc2e68e110ba132be70a8cae94f329e421f4d9198b6364271dc5d501e2054c5ae80d71a762fd408b8d4a9ecf0a1c7b34caf95a6292c1488cae956304845584cbd861e0d72728cbd1193d337e3fd8cde9adf03746a54cc19e4a321a62bcf2518ae395a5bbc28515a5390e0e68de69a872f440e68530996b2f6c2e88ad716312f6e5f88207146129fe0e681f1038d3d2666d8f489893073477f81c69ecf0b9424d8f66952f13847504a9395262a5a62cc7d70faa208c4128f39079e316254bca97182d2f7e5ef8c4914fe2b4a5cfcf411b0d375646f8d871baa23aa607cf39181d2ac606e8c8a981f317472b85d315ba3c945684a4989c610c42994b0d961a07f2539c54f17ce14ba5ddc1db17a22eec2e74abb89ae2aea643cbcb15ba2c52661c5d10b0a0a2c6614d9d8b9e1764187853d156e2c446ce4abb8b0628c2696c0f71a593bbe5668c6b1ddd2ace5f881f90ae92ade2ec830f0a7a2ada71bcaff07d2323a59ac263166928ee51d8e0a98c3175421a8441166a04a46304b3b96761762694c5a31d42194c2b64dd59b0e3bd422288e898ab38a462a893a9a4710ac6914ed18baa03dc7684c3b8baa03dc61d4cdb85963cb679685d49e6f175407e8d389ba701c46e94c77969231da6fccdf91e6e173a6c5cecd1aaa327a657ca6b14c629a46574f318baa03cc7984beb81e62faa66fccdf0ba12a0e2288a8294bb29746c54b399672336a5b4ca5f16d138461ca8e1094af295c6ea4cf599ea176276dc1d51db5392e22a8e4a946315d4330856e957303bc55c4f3d87c23cf2516ca2d14612c5658a8932972317540a98d389e4f029c7ab4e31843e03dc6e84a39947228d47184a3b947e28ec7184c11867a3042625cbf10b0a312c2eb86271e4d3d2e0e68a409b0b17441878edf07b63612570cae11795) (ReplayFast.packedGroup 6 0xf6c5aa8fc9128a1554636833d171a318c46185d9130a3ab45d18d43177232345208c9f14e21f0c62b8f8b1472232c7ce8ec5132a17645d189851b6a37bc68a88c318da248c2e684c31c0a1cec48888390baa1c9c112816d15c217640b682250bae054c79b80790116329c0e38b8117b6067c0ce803b188e3532570c7af1c563e6c48b8d911ee2249c7718e991e1e3ccc7548daf176e24d458a8ae108fa39b47784ec5936a2c3c58d8397122e28c47cd8c4b1c56022c3d74d4d96ae3532538c33d0aaa2e342ec8d431a5a2c3c1cb8b7114620d7c5388c4a9f9317347e284c30baa117c21682b11f9212b42cf8597095e09c42aa833d1fa63b1476985d91aea34b46db4d419aaa35025c6c555157614f41cb8be71719383e1a28af317ce383a6eac8390b9a381439d87271baa1fec6fc4d8791be361c6ea4f2f934626946d28f2e967f2cfc7bc4d879b0e3f6c5a84c338ba2155419e8c3317ae37646094b3186ea1154187858505162cc46d48d890b6616d45af8ac51edd341e0798d069473204440c85d31eea29142e88a391b322eb265ec37304ba32f2527c8d7149d3f2e4c48fca9d130d0c7444c31988e30c2598c4d708aa2cc2573cddb09762b9a692cb35159d31a6284854f099e373a7d6ce9915f63eb46348d249f9726646bdcd7b1f952fe60e7816d1bd13ede39385cd0e7638146fc4fb19f6215b2673cd0d15563ecc62d8d7e9a07248c6818d909dfb24444918bfb134626946d28efd03722b7c6734fb18cca15ca74dc1311d3532c66588d4e9a4b3a6457d8d251f6208a47db4b8f922e3dc44938d111a2a347479f8cef19d626b47998b2b171e24cc49a8c3d0942128c2538bf9152230fa722ce451f3a28fc51b8e271ee938ce408872716921cec78f8ce31c653fb6671881895573c6448888cb1f3a2aaa7f5cbcb1fd5339e6738c871b0e245c6bf89271fd73a6457d8fae9fd30f6c187839c9b4f0d146d34fe79b963c52581cb03159d3ed66da8fb49a2f391468b4aab91be2fea55acab515562efa62ccce518b238aa531ca6314d63f627f2ce59159d3316100820f19b92be62e983910b4a2be46624cb1947e389a719c8191c652f8e10f85e317c605540628cb09f4708047d14c699746260a62acb2d18a93dc67b88c689b6b248c6864b7f96fe36d45df4db3898611846d94a35807a3a445b38ab89fa308a42db8fd097f73f745fd8a349fc7291c5694fe188aa3a827efc291175d3f767a08d919a1a3ecc7e78d911afd2dbe16b8b6f180937f674c8dfc9cef10245de8dea992f15ec64b4ce98f861c9c2e787b119d2324a7c5c7271f15379606c8f1498a337c47c78c5f18a1324e6498de51ced3f6e51f8a371c4d382e46b8c6f1e323e947228a451732382a7ecceab19712b7656e8cb89faf2ca454c4dfd922e3ccc729c927176e36ba7d6c9891f5a394c68e8b4f1bfa33ba616c271184635926d7c5d9130a2e8c6d74dd18446374273bc7271cee324a6f6c9ad1bd939de6c78df91cee29ac6164fd5992637946fc4faf976e3ebc692898317463ec27d7c9891f5a394c5ea8fae9c53245c7e74bd5935a2f547144fd38aaa135c21685b70a7a2e32582cb051c253ede6bd8fb695e314f419e85309ca7394c68c8bd513293f2e67889a91f9539e65db8b531cf22bc461e4a359a1a24447e78fb3122e35fc6c38a3515c13f464a28fb29f9f248c686892718d23eca7bccc391ef137b67298dec98cf058c10e8c66949f30545274fcd8bb239941fd8d9c9b5f26244d68daf19e23f2e6228cef1531345e6858d871bde345448b8d1d1de6345a577c59f15dd3eee46b89231f753f262db845f1e1d2d566aa80e10bb20c3c2c18b549ae7117c2db84e11a513eee4658fa511be34347dd8def122e34546c38d1d146a299479f8ae11ae53f1e68e8d7f1a2f3cfc74c8d1699832e646604db59d5236d27e2cad71ac12e7e5cf89269843307c6104fc3936a33aa7e0c9ad18892c1e2ec84d9160d2bd62c284e11dbe3bda742ce851e81293e7428f8e9b9b14f46e68a4e9c5326544d689af134626946d28999037238a258dc9231f753ee66858ef31a223ee27dbcd1d1f6d2cfe59f8b1b15e936862618da117513ec668c8fb09f5f34747d74d179e66345a6b9cd7319dd3efe5d18e529f5726247d54fbd91863ab26d9c40d1b653eee68689271bde33f47dccd151d3234747998fb79e7e345e4d68d169f6b35fc7d9cdef1d3234547998fb19a3a26b47d7cb4f1a2f33ac6774d1f9a3e26aa6bdcd7b1a2d3eb66bd899c9ca7394c68b4fab9ca62672634c92d127d34364958d0c99fb24ac49f4cf799ee33f268ec9df1a3933c64ef8cf099df277c6774ab384522aca536ca6d18d12d6e2148b5a96032c042e84c37986e1742721c16d1c85312e2c18c4a96af04c45ab4be997d2174a671cb4919c53ea60378c029a5b05b40f58d2c9bd7155478d4af595ea37aa7d3cbb91a153cbe0db851303723cba5fdca651b0d310e5be8b7e96b712f420684409a67028c0b98d329adf17540a98d6e9a5b07346964f1d9e3a2d6a7a0cd031e82310a51ece811f2617927cfc2231f3d37ce46688df1be52e664128b99104528fe51f8a3d17f529965318a6519cd28de5358a6d19cd28d651a8a3717f53e964618f9c9477232c51d4fa183d605f47d04fa3842207f27d0c0711f212c061e5830917f9))))) (q (q (q (ReplayFast.packedGroup 6 0x199c2da85b3045226545aa83db061e33847438e0d1906230c7968e8f17960dc41ba8f9d191634246bf812718ea2d0c5aa80f102a6322c0938c75061e160c29e899518762ac40de8d5713063b247548e7b1bc63ecc5ce8cdf1dc630aa5a1c9b51fa2260c0c6818b023e04645a14bf58ba23f242eb85cd15ae175411486670b6e2d545fa4fe7807600f47f34bf582a603c42aa8de71822352c5f3811d15b22fd40988e909f6300dc6e04d6d872235b2585c3e908ca2e2c651826b161532065db8fac9f3317542e7853d07b60c3c5aa8b111f3232027e4c5d1006e3f225fbcf47081a3f927e4cfc917ee3ec42e7845516e6173456b8bd717ce2b3c2068f469f6300dc7d84fc5867a2b5c7e28b0e9f63175462f88391f923a4c3938c3917ee1ebc5a48f6b18de2c742e788110ba611545b98fb10bb22e8c4c28c5b132a173439d8f1f1c0a2b5c5418bff128a230c40c8ead1df2232c5a68c511f8e3f245fb85cf0b9a2b5c6f68d610b0a28c46238ad708aa2dcc74985d30192019c2618bd717ce3b7c2068cb708d62dfa6f6c9951f6217645d189850b9a2b5c7e4845516e62a0c4a28c5b10721c9c61c8e9317ee1ebc5a48b1d1ed631bc2e788c31d5a174c78f88111c0a1cec5ff88191df2232c5a68c510baa248c6848def1a2a1f0c6368e2b1f363d046bf8e991e6626b46f68cf113323cfc4c48cef176e33ac49389b5123207345448ed11dce2e527e3c90f1f3a342c6f78d151f8e1f0c6368e2b1f36310448b8d171de626d474c8f331246394a7e3c5d9174626144ca8d2d136a248c7e34d8b9b1632b25c8c0f917212fde01b8bf711ae17547d885d91f923a4c40885d308aa2dcc5d1898518b620e44ca87271872173439d8e0515ae2a0c2618b3f17ce25147b58b1d18de3ef41388dc9082a10346028af3159e3f947ac8a5115aa1ec44618e331e32232c5278dd51e823c3c2778fb90b0a11542ea822501ee01e461d8c491aaa3e1c67682bb08fe2c227dcc9b51f72245c4878b5700763c52787c585051611542ea8f0f161e318c23e822500f205b461d8f8919592fde01b88390e4e30e47e48e930b9a381439d8b3f163a3dac6378bf711863ab422a8b7309d6301456b8af316322a0c4a28fb10bb2346c4da85d501e2317c0ed8811174626142c28c5b17ce35845288b350f623e3471988cb169a37c476585d518be20e43938c390b9a381439d8b3f163a3dac63788c31d5a37c43d88fb10bb2346c4da88110ba62e8c4c28fc918b62654064806703ea01bc60187fb175a3edc6728abb1882243c68b4ecb8f863b2c70289950e4e243c68b8c411c5639dc7134bf79f923a4c2e6845516e63ec42ec8d1b0baa076c2e98f0f0b3e165c55d8ad70baa03c42c2828b08aa2c3c5f38af317ee10346f58d0f02522af47b98c4f1b8a3b34796849517122b1c7014fb19f923ec422a8d2b1d12348c76f4e898b9e0f6c7444fb19f9211547d88b731a563a547858fc908aa34ac1cc8b731aa13c2e01b83991a462b3c5f385970b3e135c2e68c0504da3c2c2e684c308aa16142e984d7199e311c064806700de2e3470e8c351aa63a9c5be8b0915160ba46ed8e1918f93c2e7098f0b1e8e0f9470c8485151528ee4618a3a9aa3175407884d717ce354411281d51d6a37a26a8cd511ccd2b762898adc9fcb2b5c7f24abb82a603c46e5803b1cc334e478a4fc9806e3f2256fccab1ade3b9a7d8c5a707223ec274dc0d71d352ac6078815315620c3c29e8c3b037a355c55b8e7b1bc62b7c7308d9e9f93174449187270e7617347028b3f0bae244441c8995187237042e988111ed62c746378fc90b9e1ec478f8e331d5e2ee455d85d9130a2e8c3fd8c931ea21c9c7e487b11e3e370440885cf0e76175c2ea8abb0ff6324c2ec81db01c22e8c4c28911107217347028b3f18723dac6378b1d1c663abc5dc892302a6265407b8d2d1efa05b468d87c311ae3e9462c8df31b6a245c7b889271a2234546d785d90aaa09c456b85d7085a0ac45c18e2f194e2bcc5288edf196936be4a28e991e6636bc5db8f4b16293d464da8f51136a17542e785d903b6175c0708ba3130a15541388ad702a624444ca8d33193a173c2ea85d903b6155413884c30bae054c22f842d05622d6425684b3164e2c6428c8eb11a5e03d47484b279cce103465b8b2716b532764a28c9d128a24442eb8e631722352c4618b5d1f7604746514c9d96b23dcc27584ed163214644618c051d6232747dd4f518f8631644668f511b6a2c6c3938f1f0e76324c2e68e0518b226d42ea81db0bae03845d1855509862bbc1388ad702a624444ca845f085a0ac44618b591ee612b47cd8b190a3212cc7588b8f193a2af473a4b1b928a2c6c48b88c31f353dce733840d1e8e3dcc6f54abb8ba6173456b85d502a6160c26b8abb188e0e5c5f38d430b9a09c42e984c30192019c5c68b0f1cce0d8c206846117262dfc24085769a87350c2e68ad715760e5c5f38c4709ae15542618aef04e2175411280f703aa01e47ab8de71e8e364c582840d15fe0f9476f8af3180a3c2c0608eb51d6214ec06281c71f02079c0f18e5515d6396a6a1ce67081a11846878f471bd63dce0788f729bcf01e40ea80f7044a3ad46f34b8d8baa03dc0ea8b449f9320e4393873b0b9a381459f8c391b823dac6378b1d1022174c56b85d70baa054c48889951f8a) (ReplayFast.packedGroup 6 0x17446ef8b7117160c0c60b4db18bae17545fa81530ba22d542e68bd71f92199c56b8fb1061e14f46d88b8d1a5a0cf42aa8cbd182210ac01d8edf1a4e29b41af8af6971b14f42e88583061e3f2433383db0b9a2b5c55b8cf5171a0cf42aa8cbd1822360c1cb8be6971b2e346bb4db18a7a174418785d70baa2fd40a98b550b9a2f5c7e4866707b62b5c7d884c3188e36c45618a9d1a5a0cf42aa8271197a30442158d811a4e2b4c1af8dc703b62bda54ecc470a7a17442c1830f1f92199c1ed8ab719ea360c19e8cbc96e3377c1d58b7117153cbe7e78fad1e5e3152536c3db0b9a09c426185d503b62b247038e8f1b8e29b47ec4cbd87b632f26bbc5cd0986149c1388eab1aee2a7465c4fb19b82174a5fac03717e92fce2eb828b163e2fcc5b24bf58ff63f245fa85d90b6e25145d189851f6220441148839132a1c9c61c85cd0e76381459f8f6b163a201463788191982316c6e5890f16a2173c3d88d1b1f6e26d47a28eaf1772248c6848fb31afe230c7ce4b519b96243c6608c5b10723ec43938c390e7617347028b3f1ed631bc58e8fc917ea17642db894517462614114899511863ab45a88bb9136a30dc2ea8bf50bb21c9c41c8fc904523ec42e98811130a17442db89451b96243c61c873b0b9a381459f8b1d1ed631bc66088c31d5a2ee462d8b51136a0cf474e858505161fec402881915ae199c5d18995124634247d98d7f1f3a3d1463b855517ce2ae42978c471d9d30de3d78f1f186e3e746858fb3124635fa6e5ccc110723ec43938c390e7617347028b3f1ed631bc58e8bf50ba22b5c3fd85d51f9217642db80f1128a199c5d189851022174c62f8229132a00ec7f380e11b96054c2e787af16623a7478f8fb7136a230c61b8ead11962d346f88d031f3633945f38cab191a15545dd4cc190723ec43938c390e7617347028b3f1ed631bc58e8bf50ff617547e485d90b6e25145d189851022174c11489950bae244401d8fe71b96173c3d78b3112463c7c7db89b5186e3abc5dc88c311963e746da8d911f663e6c6bf8cc119c92d4641c872718723ec439d85cd1c0a2cfc58e8f6b18de3ab45dc8fc90baa2fd42ec85b7128a2e8c2e889851022174c4ca8d1b1a5a248c3d787c31a1231b45a88b391f2a37bc4658f9d1f3634546bf8dfc9b1f363c5318a9097eb00fc01b8bf51d6e173c6198bf50b9a3adc73e8ae708aa160475f85cd0b9e3f242928e591a46130c1388b070ba130ce61985cc960f173456b83db1b022c1a6ccc8c31f392b9e2ea8fc9045200ec6e58b311866173a598ce1f1c8539f62e68eb717ea3f243338e7d0ba12c1e5238cb89f972edc7e54e7d8b9e0cf429e85811d120f6c1878cf51d9239f45838e7b19063b7c7b383c516613ade5fa8fc90b6e3adc3d88ae70ba2316c41c8fb10e4e30e439d85cd1c0a2cfc7b58c6f163a338c78f8a391d5e174c7f3890f1772230c7ce8d0b119611542c08ebf1022130c1388d991f9208a47d885d31fce230c4878d1b136a25144088839132a1c9c0fa8d330ff6248c7488fd51afe05c474c8f7b15f63ebc6078b9e9b331f0c6cc8bd295cf2b9c2e84bd39f9208a468d89b518b625144ca8ef31d322bec7d78923124d2b9e4c18ae71186260c7e485d504522f4c7e485b7128a260c5fa85d5124620e47d8872718721cec2e68e05167e3dac6378eb70f62338c78f8a391186232c5a68b1d1d5e3e3c114803b0b6a16cc40885d3132a07d4064806700de00f43fd8c031faa3a7c4da8adf19ca3e6c7408fdc97a71f0c5e98eb51a0d2f4e4da8bd295cf243c393873b0b9a38147d88eb70f623c7c7e485b715ce26d45fa8c5b107230e459f8f6b18de338c51c88c311962d3458e8eaf1f1e3e7468589450b6a16cc114899515ba3ecc4918d7e9b33245c7cd8e2b1b32363c65c4ae79f9217541148d07030205fc7484bd38baa3f242db88391f621c9c61c873b0b9a381459f8f6b18de3adc3d88ce31e3e28e44658b4d163a3abc7c78bf508aa25142da85b31022317c1148995098609c456e8d031f3638ac3ea87d71b32363c1c0838517a6359465c8597170a12d42218ae695bb173413884c3134626946d28add1d012b7e0788ade9d03173413884c3134626947c98e811b4a31d42898bef07ca2cdc51e84b5088e2b9a74fce9f1a0d3ade2e88bf508aa16047d885d31d6e3f9c75f85cd07b6291c2e68ad71a462f5c26182711b023f6255ccac903b603c46ff8e91011a2ae45268f4c9d6f174475b8fb10b9a3f243338bf508aa160475f833d0a7a175407885d304520a2c1ed830f19ea30c45238f030aaa130c1388aa11fb13c0e6ff8bfd011a023c781849b1b153ade5fa85cd1f92199c2e88e7d8a7a160456b83db061e3b245238b071cfa3adc6ae8ad304b236025fac5d11f9216dc5fa85cf0f6217342eb89111bce26d441c8fb10e4e30e439d8e05167e3dac6378b1d19c63c7c51c8eaf177217547e482290ba63f9c4c180f1128a20444ca84c304e2230c4658f9d169a1fec6fc8bfb1882339462c8cab1e4a3ce43e18d6f15a207d406480671f512fee6da892317f63bf44d189a51b4a2b726f3cde70ba92fd67e485d7122220e47d8872718721cec2e68e05167e3dac6378b1d0ba62fd43d78f1f19c628e47578bb91d0e1742706c9a3134a36942898cb89d0f0cf429e89230b6e17540a980f1128a)) (q (ReplayFast.packedGroup 6 0x235c7498e33182a33dc67f8fbd149e20442e98ad718b63c7c4ca8d3314721fec01d8fb712463424742855504e2076c0a984c301c2371c22a8d231a7239846468b5d1a8e2d5c6f08415085e3bc45e38d369d0b26147e88d7f1d0a37cc6728b9914753d1e6cb8bf50b9a3f241148bb908aa33e42e7855504e2161414586670b6a16cc26185d50a4e149407b80791a5a05b47a384391e5e3124204840d180235541f28bdd19da126423e8d591ec635141568a509b2f20e43938c390e7617347028b3f1a2633e43d88ce31e7631bc5fa88d71f922ee42e78e931c66305467b8cff1f7a293c2aa88110b0a2b5c33385b50b6626542ec89831a462bcc46188cb1baa3d046cb8d911b2e1f0c7e485cd1772115467c85cf0b6e25144c18c5b10721c9c61c873b1c0a2cfc68987b119c63cec6378bf519ee33fc7de8e931c66293c33385d91a46230c46588d7182a20446ea8f411a1637bc56b8af30aaa09c42c285b50b66130c4ca851d0a4a302c21c8c0115da0f943fd8ce918b232c448c8ef31d323ccc5ea8983132a3f242e68bb919f2173c2db89451d261ec470288391c66199c5fa85d91a46230c465872718721cec59f8d1319c63cec63788d7182a20446ea8f4118b615542c284c304e214746058ad715e6365c292843918021fec2da85b315da1f0c6748c59196224647798e991e660f942ea81d501ee33dc67f8fbd149e342c6f78f9312463f2a5eac90f165a2edc5ea8989133235ec4d28da5147a12d466a8c209b2326d46c88a65123216dc4a28c5b1a1637bc1148ef31d323ebc491892694cb1ec446b8d8f8f86173413884c31c0a1cec41c87271b1e38ac6a788e911d62994669844d18023f641f28aa1153e2cdc5c28c4c9b23155413884c31816102428d8dc89f9726b44938fca9b2f17647e485cd04522ee467c85cf0b662fd42da8e931d562b7440887b11c0a20e471988c311961c9c61c873b167e344c6718f3b18de235c60a8dd51e82260c67b8cff1f7a293c2db8945132a365c4da89231b212ee62e8872718721cec2e68e05167e344c67c87b119c63cec67b883918de33fc5fa8fbd12222ee42eb8f1f0b9e235c7e48229132a16dc4a28dc11c6620447d28db50bb226145d187fb192638a46da85d9174626143938c390e7617347028b3f1a2633e43d88ce31e7633dc41c8c6f19fe2fd47de8911177237042e78e331f9217542db894511ae08a44ca8d2d136a248c4618aaa9c531f0c7978c59136a37cc7144db58e4e30e439d85cd1c0a2cfc6898cf90f62338c79d8cf7107231bc67f8bf51f7a24445dc85d71b82173c7198fa51b6a20447e485b7128a16d42d98f1f11ae08a44ca8f971f5a17542eb8f9701c21c9c61c873b0b9a381459f8d1319f21ec46718f3b19ee20e46378cff17ea3ef44888bb91b82173c7198fa51b6a20442e982710aaa3f242db894502a62b5c26188d7045226546968d33136a28e44618b911a9600ec49188cb16ba3a446a38dd515b634ec6f08917082a10bc7b889271de236047f54fad8f863cbc4da88c31196375448b8f711f5a31543fd8c9318b2353c4758a3715da32c2797c5d51b82174c2e681530a4a03dc0b68f47007610545ab8e609f2f20e43938c390e7617347028b3f1a2633e43d88ce31e7631bc5fa89111b82173c7198fa510223f242ea85b7128a33dc67f8fbd17723c7c46b822913063e5c3e187fb192631646f989171e5e3f242ea8cf90b9e16dc4a2872718721cec2e68e05167e344c3d88ce31e7633dc41c8c6f19fe2fd47de89111772175c6e08e331f4a36d44c18def132a235c7cb87c310223c7c3fd8c9318b237cc48b8f711d323ccc68c82710aaa16d42d984c30452149c29280f703aa3d1c739840915da30041f28f93135a33c45a78cef188a26a44cc898918aa230c6584f2f936a230c7974cb1996230fa7c9cf93147a3e04223802318e93e5e4c188390e4e30e439d85cd1c0a2cfc6898cf90f62338c79d8c6f17ea24446e085cf1c663e944088fc90baa16dc4a28cf719fe3ef45dc8f1f11ae08a43fd8d97192626d44618f971e5d28e607a8e909b2f33e42e785d501ee07545a24cf98b9a2fd42e88cf91d3a2fda797cf711b6a26547974cf98e4e1cec2e68e05167e30e468988390ff633e45fa8d9718de3ef44888bb90bae20142e888d71f9208a44ca85d50b6e251451c8fc90b6e25145fa87270e7617347028b3f1872344c41c87fb19f2365c6378fbd12222ee44028fb111ae08a44ca85d51b6217644c28ba31a5a26d45b888111032230c7924a398f86370419e855504e23e2c4088db714723f547d28a610bb226145d18ee301ee26d44618f971f9d3b8e5fa85d714c217645d189850ba22fdc18189111f4a17540a98fc90b6e251426188d7045226544918ee319ce15f42aa85d516aa16d42d983db0a3a14940e68e731d1e312c7418f8099cf26d44618ce69dc717445fb83970aaa16dc4a285b30bae130c46b822911862aac4da8ee30a4a3ca46c48e73089211345c24a618ba22fdc1cb8a6104e2155419e85d502a62d541ed8ad709860c3c2c1853d197a335c54984091b9210dc73184451a963e625fbcad717ce2fda792c923155629145cc8f251c16321c7da4b718ba217345eb866707b62b5c26185a7052e0e445b8856116f236cc5678b1106062dd452e83ab075a32fc6e18b7696e3) (ReplayFast.packedGroup 6 0x2df45a58c911d2e35246db8a951dda2bf45b28b631b3e12dc25a81b1170a17941e88c4c951b2fdc1cb8303073939be2eb8585051616dc2588e6f16ca10cc2188d8098cf155401b85cd098609c42e88bb9165e174c56b858318ce29a45408a8d0bae0a2c22a8d231d7e302454685d71a462ee422a85d1051600dc2e68ad718ce2a0426b8aef1c221554138830d1b022964156842f1eb22c3c5d285b30ad63fa429b8a95153e0f945918b37057e2f82604cad318122bfc0648b931bae301c6be8397060e10dc23f839d05722f82546c0370b9a174456b8c6715022ee42618b2f151a302457f8eab1bad2a3601b85cd0ba22b5c6338a8104e2130c5978bb914d215545468b9316fa2d2c5568e631d5617540a98bb9026600dc2e685d115ae319c540827104462cbc2e980a715e215542618213007600f469881fd17062444691814114a2352c6c08ed519712e0e01b85cd0ba22b5c4618c6711ae2bc426b8bb9165e174c7088f9f0b0620e440887271c0a1cec59f85d5044609c45c187fb1ad6330c6d68a610f623edc2618a691bf6260c4a28c391a26386c6378f19163a3ab44ca8d991e5637bc68a8e0d01921f0c62c892319f930262e682e70ba6029c2aa82131d562ebc5be8c091696335c5f38d689697174c05380c916952a061a28a8115e52a3663380370b9a2ee42e88223165e174c57880a715fe00ec01e8a610266084c69881fd1d5617540a985551c1a244422a8141151a32542178cc914a210546908e06992b348c26b85cd15ae130c1388d811dbe2b3c65c8b63192a30245d34a518aaa10bc5288e51174938365788bb9006e17342e88e11165e174c75584c304e2383456b88c318ce235c702883914c21ec47198dad0ff620447db8f9f130629a426b8b83128a1c9c61c873b167e344c70d8c6f1e322c7475689951b323cac78880370b9a09c42e88ad709ae319c5c1894511ae230c5dc8e1104462cbc2e980a710722bc42aa84c31022381439d89950baa1c9c4918cfd18b233943e18e57169610245578c4294d329a45314b838aaa16dc2168b831ccd319e75580370b9a174456b8c670bae348c57985831772115475f8b2f0ba6029c26182710426350401b85cd0ba22b5c63385d71a462bcc22a828b0baa03c426b858315de3844578855504e2360452c842f14a22c3c5d285b31fd214dc5e88a951ee6362a6a0ccb918e6292c57f8baf1812335c5f38d249ee70f9459b4c6789ae00dc2e685d115ae2bc42ea815318ce16dc2168f731a82399a578c5cf0aaa174401b85cd1772135c7e98af10ad23cf46338a60948b131c2f24eeb8b9e14f419e8eea99872cbc01b85cd1c0a38cc6618a44948f0f6c5234f3d8b063afc2eb8aef0b9e14f419e83db061e3cf465e8c831d8636e45f9837106ea292c1488cc71edd319e59785d3006e17342e88e1118ce2ee411180a709ae160c56b85d501e2084c09981531f3e397c537803b1eca131401e8e911a622c3456c8c791f4608147448e6b1e4e38947ae8df70bc6393c0eb8eba9d13135c2c185cf1d1214f419e83db061e33d47648e65159e2e2c65e8e7b1b062a9c2b28d8c9a0b341472f81530266174c6338223014e03c41098aff007600f47488e6b1a6201947128e231f4638dc5218089010e3c746444cc38f622adc72b4fe98bae163c1458b2f0ba62ee40538067042603246478223006e173456b85690ad63afc7f485cf1bfe3a9c54d8cc31496391c70a4b2f806e370255ac5d7092e2ad267ecd5b124e33f474c8f331f862cbc5a78bb5135239e46cd4ab5956a33b26dcc5cf1b723d545694fd795d23f5a723ceab1772391c63d8ccb1c6a09545168d669b570f6c6d58fe29e7b16cc79e4f2b92463caa633c1f3019a319a574c9ad15d13f0e4d68fc2969b23345a64bb5936a2ed268ec9b51a392cbe4da8b2e9e573cac6864df19be234227a9cf5312312dbe16a8b6e945f28bc5198e3a9b3b08846ce4b9197221752564c0a315912bbe2638aee99ff33fc7de4d9d82fa341a7c8c0791f212fce2e785d70a7a163c5f94bb9972e2ee26d5c391077a36aa6efc5cf0bb20c3c2c183db072230642ec85830cce377c23084631b392ee601b85d11772316c41c872718721cec2e68e05167e344c67c87b119c63cec6378bf519ee33fc7de8fc90b9e3a4c7198a4f182a243c7d28d0b1e8e26d46cb8ba3132a3f447e4822917ea17345dc8cf90b9e3a4c62d88390e4e30e439d8e05167e344c3d88ce31e7631bc67b8cff1f7a38cc5278c15121e3e946858f47136a20442db894511ae265446188cb1baa245c7798e9915f63ebc49189269fa326147e889231afd30567a389b51b2e2e8c41c872718721cec2e68e05167e344c67c87b119c63cec6378bf511ae3f241148bb90b9e3a4c7198c1519ee33fc7de8a4f102216dc4a289951e3e1f0c6748bf50b9a3f241148bb919f2173c2ea8d9703b6054c0708dc91e3e1f0c7a389b510721c9c61c873b1c0a2cfc68987b119c63cec63788d71d2638cc60a8cf719fe3ef4527855510222b5c2db89450b6a16cc62d89951a462bcc46188cb14ca361c48c89231e823bcc4938d09190133a64c287fb19d231644668df312463f726e4c55504e2130c2048dc71cc6372278fcbf50b9a3f245dc8cf90b9e17547a389b51b2e2e8c41c872718721cec7028b3f1a261ec46718f3b18de))) (q (q (ReplayFast.packedGroup 6 0x2c0c2ec81db1a6a3ba47488a391e920b9c56d8a851dbe2a6a581cd231dbe2c0a6c2c58507b62a342ec8f23156e2eac5258d85055a314a6c2c28b1b092a165428ebc98e331c401b85cc98e3175c22a8a8d0aa231c419e8ab516422bd42eb8af91e462d241ed858509c2175465084b5096e311c1b7833d0b0a2a3427082291e6a319464b8bb1178a3bd45724c479fc23c046238fe50a362ae458f4ca18bae2bd463883db156a2a3419e8ad70b0a32845d984e105162e247898ca904b22b3c5548c1d199a126424a8b371dea3d3a7f2ca8d17663f94720846717812ad62eb845515ea31c475583db0bae161454684e1148e168c5b18ab51782292c6298f6297572eac2ec4b49951a31c45d98bf698e3175c57a8e9315ea2a346b985d715ea161454684e118e208a47f04c7198e2251441c87270f622d2461c8f6b18de2c742e78a8d15ea1384702890f0bae17547508b990632248c62d8ad70b463c041cb80371ebe38cc67288c318be3abc5a68ac11ab63e746f889271de62edc5958afb1f5631a44c24ce590221ec441c8ce49d433aac2eb84550ba6173c2eb8af50b0a2a342708ad71d42168c78085b3156a311c1cb80371bba12d46b24fab9f563efc68e8b4f174633ba6b2ca8d0aa2104c13884c31aca2f9c5df8c73088212642258ef498e3175c22a85d90bae2bd42c28a8d09c20a2c6508c711c1e0c6470085090a763a2c5f08499092a35e2745c5d9151a1614700853b0a1213847458319096a119c5518d790b2a33ea638ca8d0bae2b5c2ec8da718e23012707cad70bb22a346d385d70b46104c6918be71aca383c6924c7197ce31c2650c4e10b6a16742bb4d798bb235e45518ca095eb2bd465d8a8c97472e8c7e14ebf8bae163c75f8bf29643308c3198b209bbb175c54685510516292c5b282c71bba099470b8ea704aa29ec57f8dff018200ec1a58e6b06d62b6c5e64af59d562bd42eb8a4707b6084c053828b151a11542c285a3156a3bbc61680670192323c5808cae985b175c19e8a8d0aa230b2777ceef1b552bd62eb85cf006e2a342ea8ad708aa16142d18ab515ea2bbc5648a3495df175c5468ad70bb2369c54685a308aa2bbc2a884131b46130c5f38d231c1e12445b58f171b42125424c8b7d1c322cd45a583e51df62db257ac5a315de13842a88a571c123d7c2098271098610ac18e84371c9a124457a8d811b9e2f7c60f84990b662afc5cd4a838b0a2a342708ad70b6e3bdc1cb8a8296272b3c5f38b12951b2a345dc821f006e17342e88e1117722a340be8b2f0ba62c9410985d1026617540a98f9f1b7617645f884d7198a341c2e78b3319da0cf41ed8c2519c23cb47988ab1024e33ca662cbb9151a05f459785d3164a174401b85cd15ae04cc6dd82051f3e17640538cc50baa03dc0a98a61150215541388f830b9e01e47c88fa11eae29a47bf8eb9085a2b8c6c98f05082a04b457f8b571ac6030474880871c493ae65468bb90baa05f47c881e703c63e840ea8b25165e174c0998dbb040a029c66280f7042600dc01d8eb914a63aac01e80d701ba358c566802315b238e40328e1315a22bfc5214bf38b9e0cf42eb85cd07b60c3c7758ce117e62bdc14882e51ece12dc25a82b7154a0dd46638a45175d2c962e88b250b9e175c22a80370b9a2b5c63682b1097e291c7374c6d9d562c943d78a8d17722cbc01b85cd1c2220e42e78c6d0e761c9c40885d31c0a17542eb84551e7a176469687c31c56248c4878c5b128a26144ca88c318722cfc6898e1b168236fc7f68ef91f3a2b046ad8ef31d323ccc5d18927176e366c4d48fc119ee34047568fa71a2234545748a9916522e8461e821f1e0e390c0418a349e0f00dc2e68bd7098609c44618a8d1772235c7838d4f146e2c1a676cd550a7a135c0c78b3a964b17442eb85850baa2a345dc8fa108aa05f459785d3006e17340538d9d00f23e442ac8eff1aaa2c9467684b715ae2bbc66e813d1dca3aac2e68271007a3a4478a8ad900ca32947908e1319b20f947eb4cdd951a2ee42eb85d51f4205f47c88eff1246156459785d3014e084c66e8eab007600f46f28727187200dc2e68e050e762cfc6898cf7165e386c5dc85d5151a36742eb84551c2220e46378cff0f863e2c6aa88c3121e235c78c8e4518b63e9c6bf8e71128a3a6457d8b25096a12dc2c28ced09322bbc7ad8f751b5a2b5c54084971022265426b818f15ba39944c18d150f623ccc6c78e2b1ea630f45968b531742347a6f2cde50bb13f5e55f8b369a3f366c68f8fc11fad339667287fb1f6d2a362e88bb9165e174c5468c670bb20cf42e780370b9a0d2c71e85d515ae28d45404a8d951a2ee401b85cd165e174c2e88c670bb23e7c2eb84550b0a130c13885d514d22e4c2e880370b9a2cbc2e98c670bb22b2456b85d503b6175c1458555098609c45dc816f1d5600ec01e8e911c0e2d9c56d8cd101b2105476c8bcf086e10bc5de8d8115a630a453e8dc51a952e4e5648a34951b00dc2e685cf0ba20f6c5dc8b2f0ba6319c2ec8f9f0bae16141458a8d0ba200dc2e68aef0b9e2ee459785d318ce17647cf85d702de029c22a82130b0a0a2c2aa84c304e22e4c2ea80370b9a173c2e88ad717ae2c645dc8b2f0ba6319c2ec8f9f0bae2bbc22a84c315fe0f9401e8a3515b22fa45f38c0d1f8a2df460e8c1b081a158c7b44b939726) (ReplayFast.packedGroup 6 0x3846e081cd02a63aac6e38fdf1eed3b862ea8dc101e6173c0ba80e1040e07340a981331dc237345c34dbd806e36f253cca8d0aae104c2d1842d08be29e418c850d09c214026decdbd1b823d842ea80f317f136f62e68f611d7e174454682711b7a3aac6e44f61951a168c2ea8dc11ec2328c2ec8d9d0b9e14f454685d9099e17442ea8dc11b3a173c67a84ff1d7e2ccc1ed8583170e097472e828517fa2a3c5434f6199462a347b080370b99328e75f85d11b82175471880f702a604cc7558ca3098a3e4476485d51d7e370452b813301ee29bc0a98e8d1f222e5c718803d00762f946518eab0ba2357c55b4ec99d92174a55bc5d90b06131454684cf156e3f7c7754d5f826617546e080f703aa01e46af8f2694af295c2ec4f919d7e17546e0803d00762f940a980f70266328c5cb8e310b9a174454685cf03aa01e47c88a551626357c5378cba9627176452bcebf0baa370454681330ba238c42e680f714ae054c65184c515ae2c4a780cdc1044a00dc78085cd15061742780c0371d7e17546e080f70076054c2e8828b151a173478083db0b46115456b8e9d1c9207340708e8f171211a45e08bbf159e105456a8c6b16ae3e8a724c5cd0ba23c0474e8e4896af2d5c70f4e49951a16142ec84d11c920a2c7918bab14963012780cebf0b9e3c0462485cd151a3e142708fe09893370403c85d501ee00ec0708c49007a31aa7f0c5d51b8207542ec8ebf0baa174454685851fc211542d181531b8203dc54b85251c022cf47b18e2104aa3cc45b6813f1ed93c0654685cd0b9e3e142e884e11e020e5c7af4f859b8201e42ea81d51d7e03dc01d81530ba22a340998b97007a328c7d18be50bb23e1477f8a5501ae3a4456c8ad71a4629bc6af8cbb9e4e32ea54bcdc1151a147454b4ebf806e17442e68ebf1a5a370474981f10baa03cc2eb84550b0a2a342d180810516362454b84e1044a387428e85251d563a9c01e803b1e1217646c28c7f1c022cf42e78f6303aa2dec66d4e93951a175c7498e4b1e6a32cc2e74d2d8bae11542ea8dc101ee3afc6968a8d082617342e885d7051617642c784cf1f9a37041108ebf0baa07546e94fcd8b9e0f6c187853d1f9a3c8c76e8bfd190a0a441728e4d096e12d475583c50a062b2c5e14cdb8bae292c66d4ebf9b82175c75f84550ba216142e68a8d17da176477b828b0aa2138454b85270a4a2ea41ed8b211fca3b725d4cdc1044a17540798bf90b9d3afe2eb8455151a3afc2e785510b9a0cf459085d71752299c53585a31d812ea62eb85d10b9a3afc5468bed0bb237042e785d51dee03cc2a8833d1642292c2c283db0baa37040e685d705163aac2eb8ba919b7336c5b14edd9dba2d9275fc5d51dee36746e04bed8bae17445f684551d7d2fb66e08ef717da089c2e685d10a3a149454685d51b8203cc0ea85d70b1e362c5fc8e009b172a342eb8b3d0b1e0a2c56b84551b4e2b3c7108f2d04aa2d8e5b18d8a97db175c54685d51b823bdc6ce8bec9def2a342e68dc11c1214942e685d70ba22a342c284e11dee295c76f4fa39b8217540708c6b18912ea612e8ba89dbf2a3452f8ede9e4f087c0538f271f462f8a65ec30f151a14f419e8cbd1cb92ea617382ca97af2a342618bd71751348e52b8d23159d37066e085d096f709545bd4dc1972e00dc6e04ec98bb20c3c29e83db151a133c2e682970b522b5c67a8ec918323b1c2848a4b17922c447168a771be930662ec8a8d0722160c60c8e5c9b83370469e4ee18baa054c7704c63951a2ecc7af4b139b4e2c4a770c0f11d1d34f65468d3d1dc2318c01b85cc98c7318c5468d3d1766138463885d5182203840a98ad717ee03c45ddca8d0aa217542098be71e362eec7864c11951a15442ec84cf1822176429e833d197a0c3c54684cf176616d42d98b3b19ea39745548bd9050a301401b85cc980b0f6c56b8c051d662b3a631ca8d09c22a3469e8c710baa0cf42a8852918c62ecc6e88a8d1a7a2ecc7e24dd18b9a37442178b689a7b34f401b85cc9a7b00dc69e85cf18e22a342e98d731f3e2a342db8ea515ae117c2d184e11ec212fc1588d730aa231c42ea8e3f1b4e3b7c751841114b6292469f8b1709e21404682831906c22fba7cfcf9f0bb134f67558c710baa054c2e78a8d0aa234f4111822909c234a4230846315e639a46318edb161e038454685a309c215445f38a51063a369c1cb8b611b9e2acc71a81b119312c3e69e8229151a088c2708d2908c6118457985d91b4e2c3a69ecc710ba6173c69e8fe71b93372401b85cc9b932a3420985d503b603840a985511c12295c6e4827109862b5c7af8e6308562e4421b8ad91a9636045a3844f197134f601b85cd0986173c63885d502a634f401b85cd0bb203c45394fdf8b9a0b947ef4a7395ae2a346d384cf0aa21754209827117ce3c6c0948d4b1aaa296c6d08af314e62f446304d3d8bb22a346d38f5f006e17327afca8d15ae3d7a6d0cda71b413f362ec858f151a133c1ed8fcd1a7a0aac5234cb3951a1384780839707322f9c22a85a30826153c1458a5719663d8c52d8ed7177e2dbc16784671cfd3cd62e98a8d00de175c14584e10b463cd478083991c3a00dc75385cd007600f452b8f6316062b6c78a85d89e6b11542c28a8d09c2168c79a85d300de0a2c2ea80371e861734755803b007a3a9c56b8a570986)) (q (ReplayFast.packedGroup 4 0x17445468d731d7e13845464ebf97ce3afc7af80370b9a3b842e885d502a63a6c546855107d22b5c19085d51b8203cc2d18d6d1b4e118453a8b0a9d373a6c2ec4be79dc217445468d731ebe3afc2ea8dc1006e17342e88be70b9e2a345d984e115ae054c7b080e101e62eea74dc5d51b8200ec74d8b3097cf2f9c01b85cd0ba238447b08ebf0baa30bc6e0807902a63d7c079803b01c2174c7808f291a72048c7848c6b03de28bc62e8d9504123d5c5f54be79d7e37047af80370b9a174454685d51ec2038456b80f309c2054c6d38bba9ec300dc75f85d502a63d7c2e68a8d0ba23b842d185d909a2160c7b08a8d0aae104c2ec85d51b8203cc6d38be71e3604a46a585d9151a369c65e829117ad352e2e78d4b1ac635547968a5b1c4236827afc0371dc22a342e88d731ebe3afc2e68c631d5637242e74f5f9ebe17627b0c39908c615c27afc5d1151a369c7af80370b993b866e08ee101023d842ea8a7f0ba23afc7808dbd14f217546e085cf16660f6c0ba80e1040e07345468e3101ee054c09985cd1d1e373452f8ad71ae13b8601b8ee094f3173c6e081750baa073453c8fd319353b8675f85d10baa37046de85cf16660f6c7b08f011dc217346de85cf1d7e3d84546855704e20cf461185cd09862a342ab841304e210dc7048e630baa) (q (ReplayFast.packedGroup 1 0x37041128dc11ebe35cc0f880810baa03cc01d8ee1007a3c22770cdc11ebe3b8454685d117ce17540798d7309c2168c2ec8c271bbe07545a24d739dc2) (ReplayFast.packedGroup 0 0x6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080000809000000080002000000000000080084000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080000809000000080002000000000000080084000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080000809000000080002000000000000080084000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 86, 91, 103, 157, 175, 204, 207, 215, 235, 243] 0x8080000809000000080002000000000000080084000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
