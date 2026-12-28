import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232463889)) (.fork (leaf 0xee1bc33827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2844f897) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c456891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c437831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11e80c)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15a2744888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ee2dc59837) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d432835) (leaf 0x131832))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1941a825)) (.fork (leaf 0x1de2c45788f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023c4778d1)) (.fork (leaf 0x1762744d893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd0d9a244)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be344678cb)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b45282d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x120810)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023fc778bf)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021e43b869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd7da8248)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220430841) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14620c11803)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11f80e)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c234467891)) (.fork (leaf 0xfa1b43284d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ca2b452825) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb4d62234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d479873)) (.fork (leaf 0x17627c4d88b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd45a1246)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15629451883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xea1cc32855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x121892)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5b036)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x340580a012223846010) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbdd742e6)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc54831) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xdbdb035e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c456831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c434831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f2fc)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4888f) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x1ea1d432835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd259d338)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac3182b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744c821) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1922a444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d439835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10c15f) (leaf 0xcad8e240)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7)) (.fork (leaf 0x1d22a452889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14224446889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbbd702de)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021e42c839) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c4578ad) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ba2844e895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd9dac248)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4e891) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14624c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15222414809)) (.fork (leaf 0x17a2b4558a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc758723e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b42682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4780f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646a899)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda17426845) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd5da4346)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c62cc51883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da39462865)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x17e2dc598a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d439835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb613425843) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc5388f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xce19431823) (leaf 0xced96242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x6b056)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbfd782ee)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c457831) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xdcdb2362)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x104a07) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c456891) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235462855)) (.fork (leaf 0x1021c436851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62b45588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1942a835) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xde19c17827)) (.fork (leaf 0x1de2c45782f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d88b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c244)) (leaf 0x37c3f8600bf1742d85703e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c6388f)) (.fork (leaf 0x104169) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844f891) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15226444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea1541a815)) (.fork (leaf 0x1da2c45682d) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc9d8c240)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b6354698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb9d6c236)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c4578ad) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1422744a88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd8daa248)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219c32849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d459893) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc658523e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e234467891)) (.fork (leaf 0xda1942682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb5d64234)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1722d41c835)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd55a3246)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1141f7)) (.fork (leaf 0x15629c51883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19626c45883) (leaf 0x118629450))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf616c1d81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xcdd94242)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x6704e)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16625449883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11d88a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c457831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142854))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xdc5b1360)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x103145) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc4581300)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc5388f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17627c4d893) (leaf 0x140850))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x123816)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14227448821) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13623445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xcbd9031e)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x5602c)) (.fork (leaf 0x1d22c454889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63b47586b)) (.fork (leaf 0x16228448889) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbcd722e2)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822c4578a9) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdb5af24a)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21e434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d6394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c69897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc7d8830e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1131e9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1ee1dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17a2744d895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x124818)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e4748d9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x17e2dc59837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda19416825)) (.fork (leaf 0x1de2fc588af) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x114a27)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x122814)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021c437869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x73066)) (.fork (leaf 0x1762b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a2744a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc0d7a2f2)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xdd5b3364)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a232462889)) (.fork (leaf 0xde19c23827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x102a03) (leaf 0x110619268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c456831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c436869) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11e88c)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2744680d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb155b2b4)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d42a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc4782f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b62744d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd159b244)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c6584f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f899) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c63897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2f4588ad) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13225c4a889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x120890)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x14224447889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141852))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd85a9248)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21a433865) (leaf 0x12781e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12622c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b43282d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e23c4580f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd4da2246)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x16629451883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19623c45883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722dc59837) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc32835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcd593242)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6604c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x12e25449883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x11d80a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea1cc32863)) (.fork (leaf 0x1822c457891) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xdc5b124a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d234464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1d439853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc5588b) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b43282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62744d81b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd2d9e33a)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d61b435863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1da39471865)) (.fork (leaf 0x11e23445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c63897)) (.fork (leaf 0xfa1d439865) (leaf 0x130830))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722644a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x87)) (.fork (leaf 0x1722c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbc5712e0)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc56831) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12589a)) (leaf 0x1181c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x18624c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d459893) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x19222424809)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc758730c)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc53827) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19e27c4780f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba15426845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1422744d895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd65a5348)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea39452865)) (.fork (leaf 0x15a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc5382f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xcf597242)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c69893)) (.fork (leaf 0x108a0f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x72064)) (.fork (leaf 0x15e2b45582b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x13a2644a893) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xdd5b324a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b448831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c436831) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1762bc558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc357f23c)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1da1b43584d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2444788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb255d2b8)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646b899)) (.fork (leaf 0x1ea1d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b62744d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd1d9c336)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844f891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19226444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d439855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b44682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10aa13) (leaf 0xca58d240)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c828))) (.fork (.fork (leaf 0xa611421803) (leaf 0x85)) (.fork (leaf 0x1722a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xba56d236)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e434839) (leaf 0x133836))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc56891) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x13d673282))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd95ab248)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0xd219c32829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4e899) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023846e8d9)) (.fork (leaf 0x18622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1622b45588d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234467851)) (.fork (leaf 0x1da1b43284d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10ca17) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb6565234)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd5da4246)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16629c51883) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1da394628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e2e45b837) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1cc2a835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1422741081d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13e2744d893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xce595242)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x6a054)) (.fork (leaf 0x15e2b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63bc758ab)) (.fork (leaf 0x16625c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xbf57723a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc48831) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xdcdb224a)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c861) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d459893) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61d439853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d632c5586b)) (.fork (leaf 0x117195) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc4d82302)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c64851)) (.fork (leaf 0x1da1c43684d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0xf21dc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2bc5382f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1b627c4d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x123896)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14e29451883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19623445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1722dc598a7) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d439835) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722844c889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x121812)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5702e)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbd5732e4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x20238440861)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xdbdb024a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c658c7)) (.fork (leaf 0x1d21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e821) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x13224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762dc59893) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda1341680d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc8589310)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1622a453889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63bc768eb)) (.fork (leaf 0x10d18f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10e1d9)) (.fork (leaf 0x1021e43b875) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1942a845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2744d895) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x124898)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2344580d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f63cc758e3)) (.fork (leaf 0x16e2cc53837) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e2744d81b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd619431823) (leaf 0x122894)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c437851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x79072)) (.fork (leaf 0x1d62b4558a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc157b2f4)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b454831) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4d897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12681c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c4430543498e4a1c8c0d143478f3216ec2fa4343823e1aaa1a0c873034505860b08a6e867317d458885f2823b04740d343239442289c545431f87ce2b7c1f4431994fe063418c431d94f222d459b88ae863705f40d342cf859e29da18cc4b3093d031e063865114f50c5e53d83e307d6015c20a81a4862729bc06c846702ad0556456815511650c365388a2b0e910c2606c8404860f29fc38c8a1313e90c160ea86430cfe18ea0adc15b14dd0c0e5098a1706b10c0653f89fb167227da17fca7911660bbc53e83b509450bd61e282f189aa125a177c4d9146229c216bc8bd05ad0ba619d833d03350b3e167889505af23040d342d595aa1caa169c85d10c2068a168ca7103d62b1c0f342cf94ee22440bb889485930ccc197819a85830c3418981a4856f3cc47a0425984b2358a157c2591ac10ab612c8d5e855709646ae42a984b2356a100c20118e50a9e1008c70854b080463742a3840231b2150c20118d5086610c8c64853f0864631429d8432318214dc21918bd0a6610c8c5c846308c462342978462311214ac23118850a2e1188c40851308c461f4271801630da137c23b17cd09b611d8be484d708ec5f1426984762f82133c2111789086e10d8bb484cb086c5d9421f843e2e9a122c21f174908165cb8245040a2e22131c24517090986532828a808729a4021425f85121f9453d425d94261624395425b8c4a189c54542599aae00046ac415782ae29ba12bc925124e068a017ca7305ba00bc172425594da1ac457f86ae84a72ef45df80618b16018453b42518b4229e2118cc3b03aa30f210ccc5918b6036e53780db14f9084e6248abf1895082663a8c770407042c537420198ce076463441fd9852309c55b8bfe8137026c609400b8016308c60981ff001608cc11d8c2303fa2f5c5f38bf7001608ec1088c2303fa30946058c0d17fe2fcc5f2825117a907fe5598bea83fb304c5e68aa9179d002e129820104762fa41198bdb04622f2c10d8bbb043207fc1018209042607f40058f3f1e7a2d2a005c00b16b107f60fe8b668427084c5b8420984122dfa101c203171d07fe0ff8b9e843308645d64201847608cc108821b043e2fec5fe8beb17ce2f5c5ec8bcf178e2ed45d38255040a08045c38b8917062ddc0748b7484ab2e5c3038b9284a708ec1198211181e30445ff824717ee2f9c5ec8251978a2ef45518bbe848f2ffc5568bea848b09145b981ab16e909161008b7684772f740eb8bde846708441188bc8842308cc11d8211040a08045cc8b9b17262e1c5c48b8316ee039c5ba423b843e2ea2119c21b176d08c6118821f04322eaa118c21b1771087e5d080031745086e5d781c5176108660ff8211173907fe10181ff1719080e104820316f90826109820916dd084e10982191e7a3cec5a4421980162d5a109c1fd16c908460ff8205171507fe10181ff16f5080e104820316d9082610482111e763ce45a3421180162d52104c1fd16c508160ff820116f107fe10181ff16d5080e10182051e723cdc5a2420580162d4a101c1fd16c108060ff8b690402080c79a8f331681080e0058b4e840307f45ae41ff83fe080479b8f35168508060058b5083ff2d7c0feca6916b5002e5328b4c8013002457e800a83ef002457d800a83bf002457c800a83bb002457b800a83b70024577800a800f002456c800a800b001454d800683b3001454c800683af001454b80068007001454a800680030004549800283ab00045488002838b00045478002835700045468002834f29ac5338a86834b29a45328a848347299c5358a82833729945348a80833329740054185938e002a0c0c917001505f6406800682f7202c0034179900e001a0bbc805000d05ce400800682ab1ffc00341538ff6001a0a8c66f000d053e3368006829b19ac00341478cd2001a09cc667000d04de3328006826b198c00341338cc2001a098c65f000d04be32e8006824f18d400141258c62000a08fc62f000504762d88006823716bc00341198b52001a08bc5a7000d04562d28006822715b400341118ad6001a087c563000d03fe2b0800681e314cc00140eb8a62000a074c52d0005039e295800281cb001c294800481c7001c293800481c3001c292800481bf001c291800481bb001c290800481a3001c28f80048173000c28e80008167000c28d8000815f000c28c80008157000c28b80008153000c28a8000814f000c2898000814b0024287800a8147142c00440a18a12002204cc48900110236241800881131204004408788fe0022041c47d001101fe1d6800880fb0eac004407b855a001203cc2ab000901de154800480eb0a9c002407385460012038c2a1000901be14f800480db0a74002406b85360012034c2710001019e134800080cb099c000406384ca000202dc0e900090166073800480af0394002405581c60012029c0e1000901460538000809f01fc002404d80f60012025c0790009012603b8004808b01d4002404180e6001201cc071000900de03680048067015c002402f80a60012015c051000900a60278004804f0134002402580960012011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0xee405b80ac8a0f29b44d286510d611026507840888ef071423b442f835611ea1d1c1d507450c7e53d8417063d033653880cd085d13c6000827b076e09ca1a6c1d502060354056400980120d32276c1c506f1127e53e8a2b145a0c2453842f585ea29fa235c46b00120e7c278850c83ef17dc58485fc827f0e440fb844309da141a09eca6d027a2aec09f449b94fe127c576849a86870d0c536415582aa29e2040c1d70101153624f8a7e892f125c53f4405880a29f22a4c74d14e1151e3a78a708a8b1d2c538453f8d6629b21acc35914ed14ee00087da8a7307744e54537928229ea29ac1f70a0d14ce0eb85b48a6322d453c452f915e29e2296c8b714f114ae4498a768a5300041394527800615c21f1c3e314f514960ea80ac86b70d6c53b435d86ba29da1b0c36114ed0ec60ed83b086bf0d7c53b452383b219c216ec2dd14e505760ae8a6e85b70b6c53943eb87d629ea1f0c3e114f50f9e1f38a7a87cb0f9453d43e987d229ea203c40714f9103e2078a7c881b103453e440b881629f20acc15914dd050e0a18a6c8a4304f45364141828229b228fc1d50c7507960f28a7083cf079c53841e983d229c228ec2e514e50b8e1718a728a37250c53d4519928a29ea28bc6a914d914563588a6c8a271aac5364511928e29ea287c1f714b5142e4598a788a1322b453c44f393ee29fa277c9fb14fd13a60048a6289cf27cc53f44e5927a29ea26cc9fd14fd12664fc8a7e852b27d453f426b893229fa10fc1c50af107fe004850c810b0a540428c31184e187c614408589b209ac60981ff04d6304c26c8085043e30145f68269090e094c1328245094a098c5c08a9d170507fe5ff8c0303fe087a042c08517d5138e71083f31c4504ee09d8a6c89c329bc066816502c10efe1df819a894b12945ca426b84d6306a1aac3551e09137e1aa8f0289b309ac60e425384a62f02243c48717a10c566e683151b9d135e67e875d19fd0b7e71088c31c4501ce53982dd00e60b7a269c005034912fe69e82311a7512e66858d0d19fa33fc6788ad719d112d63a48a70895b2aac1c442e185c229ca255c0d90819129e17484a2882b269423f415f82be29ba204ca7b1426285c53b828507c50e2e53d8285098a0f8a1bec8bf11762a2a178c85f10c609c61788a7e84db29ec140841507cd099e53881ed03d109261c5839d0711091e538859f061908ee23780f3087508ce33f8685034508c612487c114e108662cf860884270df453f421186d6230c53b42018d261a540d140c7881229f2062c1ab0a6d026e06280c714d9002e10984a70402086410d8c57046209b4133800b042208cc11d8c37184e30e4123809b17d630a42ed8bbe81372f145ec809b17d630a42ff8bce81372f9c5ea8be517f2302c04d8c1e84cf099c5f9827103fa301a136c27103fa09b46058c21001630e2253c2091901084e64a8c93094e320c1098c84894f086c629829f054e0a5e1048c7e84370a5c253826b1842086c1368c0c894f30d41358c1b182630cc6148ab9184d09ae10d8c09180e091c10fc20517dd086e102826717e9081613584a70956086c10f84a5040912ae1298bc2894f121c5e944a59722156c5c944a19a92001c6a5449d9b0a00146c3449594e6364c15f8d948923396c1bf8e5c88bb29cc248845d14f63b544d68ed6892329b476a845b1dad117676a84191dad0d561aa8f01089a3bfa1aaca7b06aa3c0422e8efe86ab0d5453f448f9e4207dc791426f9e520024795426d84ce2fe4137848704662f5a133c26d091e094c133448f890e2f52246ca791aee1fd46bc448b83e2073c02f88f314ed078e0f18a708913033c0b2815e890f2f341288bce890b371c6ed8ddd1b9a373c6e08ae71b6d120e0d381d70349120653f8a0f0e2227ea23fc999165a264a23ec5830e5511ee2dc853d0a6d11de435857f0af105ee53d87e3128e05cc0bd883e88db16dc2dc81a286570cac539441b9d66106c75a446994f6250c594894488c70cb419281a488bf29fc4f98b3513f507ae0f58a70839b013c02581cc88bb12d422bc44d14f5114e24e8a7e88a3247448f81a2889f1ab4536444d942212e453f41158c1a0454225c619034d062e0c4818b0335015e53982e5005e29ec1f583e300f2015c0d2406d80da0692224c43d08862a22220ca6d017a05940a044399022205c0d14437882a105c0d2443594ee22545948896822b183408a86088867224453b4431927e29ea08cca79116e0464456442f83de07a2216c1f10349106622b8a72863f02fc18f440194f6105c05f83e887f31c143808a8a87ef1c0c3848a8a86ab3bfc7808355142a29da1f9c8d3119a069a1f8c4c506b10f7e561815c87b30d044f943d5916229e21e9ccb1198d0f0e67e81f519fd0f065818612875f22dc58688b0875b226453b43ab916e2c3c45a43a98c361bec3e843a794de0584562815a8687049c1a143a58cfa0e8e322863a87433ba40ee8eea8233046418d439b9be2381a1cbce6903b639aa1c3cf0b070d0e4e575849e86a30d4478a438786a23c4a1bfc91314f10c661da831886fb1284567849686f729b435681370d550de62db857886eb1fc445a4367896e127218cca7f09aa0c621b2ceb308323ad21aaceff098e3c021a9c8cf15150d4678781df1e210d3e394872703450d0643a8340869b291c531434b8c12) (ReplayFast.packedGroup 6 0xd2a310c6230c422a2a346c59f0ea51a2e26a84a28013289c004468984a2078a343ca791456167c28446819d7e3b041b28e9d1d4d19f67538eba8cf732ac0ba8cac84a733f43b38cfe840b326424341fd840a07f412946799b56370233bccab0dfe32b2324c64904bb1e8412e46759d66256475a4673995605b465643af875e29e2063ca7d018e2b84206467191821654285466f9d223a9a336ccd319b518f6119863c8cd733f43b58cfe8267151c09984b4801326d4004419f88f229ba0cec19d033e066a334c18f0322066a333cdf71bfd199626e8a7c8cc709f40cd463d8c7a147a330ca2b0b3e091c09985468cbf126459f84f28cb31d5432c465d8a3e068a32dc1a705ae1fc445c46598eb62a2a32bce191c5d194e6b2825f1acd044628981110a29194611989928c8f3a5431fceab1d7d18ee10881a48c733b7c23c8ee08c6f16c424883510ac60a5c1c382a68c6b1d640d34411882229f2319c17d0a61047653c859f0a16055408e860e8c631fc40d3441188221184206462f94f20b5c0d387f10a5918b63098b0d0c1918ae30b85950c1d18a653f81930c4f12dc13544c98b36087a22bc4bb07d10a1e264845684bf097c1438a7683cf26bc4cf899a83cb079456181e68c4b29b42908abd028501ce53680730baa1482303c5930c2e185207cc0f903351816340867d034518061dc83b70335062e0cd818b02350f3e4948a7f079e29f22ffc2510c1117c605a85ef81aa149208dc0b501da149208bc1170236183a2f6c5850c2e17e20bcc51902f210c22f4c6830f25179e0cd818b015911365368169006204f21efca6f07be056a1dfc4b7089a0a521dec3bd077d0e2e53d80c308aa0a141c58af107c1178e13c8528817f02fc0a045df8f6629c22eec27d0a51176e06985248bb30f341e5819a8bab05940b481a48ba729cc142845505b9131e25884a2889b11342638a7a882b1a0c20a45cb94fe283448d8294859b173410f42cb85960b340cd45b79242248c0d145b5924216ce3f9853a84bf097c53945699d1a3a8a152ce7d1ca20a922afce271c75120e2418e168abb37ec70b45599bf638422abcdd31bd115561328dbc8aa7369c6de44a19b4e370a24ac4a1092914166818d168a07340c68e44bf865a33b2252ccd719d9127666b8cf285430a8466342098412328a247cc89194512361048c9c890f322464e44838906157c6fe4483855215746f542a9851612fc6ea428b84ca12746df42658906099414582a91ad9120e2468da884cb117413285591a5d117621285571a3110961d485551a090ea6196855319dd0cb619684a519b10cb6150848f19910a8614c82a119650a661048299193d082614482091915001e3cf800707510c96196884f10b20c94241437990ea15f40e2871b0b360de21d2c1d512461c9c1d243a18a0a10920c1c50303050816102856884a7081460b8253090e30ba144c2050512117460c435587420d522b0c56106a915961d085648b6315842b245af9d623b122d6ceaf1d8916ae7588ec28b533abc76145a79d0a3a6a2d2ce851d31168e72382ac8b43387c71a458f9c3a38d22c6ce1f1c65162e70e8e328b0f37c470445839be6381a2bccdcb1bbd15de6e58de08aeb0a8c6d942599a4609622b9cd2504b115c667d8d0e8adf33ec688456d999e338a005c00b197d15ae0058cbc8ad3305c14442058ad208145f8456997da3012137cf1904dd0a9e78b826e853f3c6478e42979e2e3c72042c085194d098e0428ca4801702140058ca88437098c64640858ad20a5c153829f010a086c62a456984c632422b3c263191d09be78d826e86a33c341a843559dfa0d522b2cefb06a9137e77c84de8ac73bdc26f43a19da60e822b0ced107410b9676782e489233b3417242af9d920aba156ce5905590aae72b82aa872f39541cb84911cc50e5e1cb8e708abf379c2aecdd1097f36ec24ec48d1b490a8e6b982a2853b35c414e429b9ade0a6a24acd6b051512361548495093a35a42468d7a893b12746c44495892a365a12ccd3704b109ce699827284d334c413444a19a5a0992154c5590552128469584bf1a7d12862508d4c8ab334542abcd010aab33ac2a9ccd5094b3314247ccaf0543326c14cc209190d0a2661682528413121c10482a10532313461582888413082463c4487982a11765f68c00848b2e0c12242b797020912137c2b704de123c793426f84de3cba15bc2b708ba123c792445d84de3cb21d0c3a11dce117476e43a187423bc2172c2e51dca117476d42e587423bba157c2af1dc6117476c42af87423bb2156c2ad0922399a156c3971ce90aae15584911cc90aae1cb8e72854b0a942488e60854b0e5c73742a385460a942468d82854b12746c842a3892a367a14ec29d054612346c042a3893a363a14ec4951b390a6e14d829d091a35fa14ec49d1b190a6e24a8d9a85170a2c14d848d1af90a6e24e8d8a851712546cc425984b20a2c25f8d46851712846aa4273855e09cc25f8d4484e712846a94269855a09a425f8d4284d312846a842658556099425f8d4084cb12846a7426384c60a940428c510539098e1048c7c84a7094c151829b0516313a129c20918f50916134848704a609941228263094901b60008a7305ca00bc036827288f708cc21c81a30aa211ea056c1d5020a034c056454f845a030c0e8450d83aa))) (q (ReplayFast.packedGroup 6 0x2a941b047cf806a29ca376caaf044d194650685a68ae32694328456f8ae215bc67e8cff19ea33a456b8ce68ca70a1c50687688b4f29fc14a8b2509b1169605d834c855b0ab42d3429b855a1692134c269053502160428cba8b4f1bb42d342a38dda3a5a14ec29d0ca60a8c6da47c1853a36c23d3c29d1b5d0aae72282aa8f37024c3e044dd94f228c426e8a70847308e43d38a6c8e2b02cc3cd452b8172249421c852b0a751a6e161832f0d351b9e5158a710cca1b9a05fc0bf14d90c461888a7e8a7f041429f46618cc229c2306c5bb0f56186c30645b5887e115420c8a6d0d0611fa2c0c8730b690b3638a8581059917c607685f0895729f426a84aa858b0b143e7433787960cda2d1c84f08c621642d1441d9d663ad420d841c8bdf0f242f74009921a0022130c25f04c1123e24a848e8d631ac453847d5903620640d147d394f628340bc47d1945612621d5c3ab14f11f3e1e386968f9b390c155430794fe249c18347cb845e08a454447c78f8e29fa3e4c91b141a13623e3c85f14261f1638886a88f8729e442f8a2b0a151f0604a819a8f7b150c16e463994da14f431c465f8cbe29fa3ddc1a10d15159e2b385a48f6f368c6d5432986520cac544437185320a841e98673192d073e1b88a7905be29da01bc0370072073a377ce2b072f1bbc71f83968f6b253c75a41e599560fdc656404f83ca29c2026c04b009e073a022c045009a073a3d8c5f915fe17ea3d7c7b30f251ea638f871d03451e8e444888b08611e760a781a686e338841b88e228d673a1c7488ead0b5e16c41a886b3070e158c363c6c70921143e50d850e865737341958dce8f3711443f0853a8653373c6e6832914e5157e6e68ae71b9d0a962af82a4839b01dc0e681a48e9f29bc084874e8f1b24243bfc8f311dd1dee5368143153e05023b0c5c30afa1c3c3b042bf857e29ca3bcc077034901260e5804903a11dde5388ce709ae1dd66788d068ee7024c16547718922191e376864689131224537414582d20512216c1ef08591dbe19884b709451016202807108191db653d864b08611da653f84d5031a126a3b2ca71021e04cc08e476390da21c40d1476190e2167410f4337866e1d7e13c82b10d2d12e668684b919ce33c2173c27905cd094e129866b034d107620e8a888db733f436d8cfe8ea710fc53947518dda3a523a7c46f02ad1d3613f81a48e972b6c1ae47498b0a069a3a3ca7d08ce10123a1ca7d08ce10323a0c41f14f917be08285ee8e7f1c8439eca2b13fd097e12f8a728e671ecc25a47038e0629ea397c799016a29b2389c5cf0e13000c0d247038a6e2c5428846f994e629ec14280568def28ac53e86eb14e11bd602f835c8de736dc6ec8da30aa51ade26a866509dd112e30b844a8d6b18345858610819702c406585248c7329b432789a50a2503ee14083e0805b00b407d813a8c6f12cc34542db94e60b6c57182e282cb29bc067816502b9168e0ec81a68a57097c53943ad94ee0eb429542b7856e18da2b0c2b70ac1159e35a85a2854b1adc35a82a4855f0adc15743978d6a0e5a24ac6390acd09963298494848b18e4329824504ca370a14dc6530535109631c8245084a347214ec653053915d63298574843718e410d4209848a18e410440858c720212145c6390ca609141454555848a18e43298554897f18e412284be875318e412283a88553091431c8653055237a2246c2450c72123222ec639048a1172378c2450c72109468b42a18c72091415042998c72091414c42898c72091414441fd8c7209140fe432d8c7209141968cf28adb002c2b644838c72194c12284828b630adc2d84355856e0d522b2c2b70ac90b9615b82e489230adc24845a78d6e169a2d2c6b70b490aae35a82aa855b1ad472482ac8ddf1adc74046ed8d6e3a0a2e2c5c10b8a068a375c0d70a491ba609d802b0281041e081810703351b9e53e86e581b207a2371cab5044d1b8638b871114e2090c55a82268dbf0f0c68546dd933e268c54546db8ef21dd40d343b1861e0ec454446d990d221ac0d1453f88ce03540ab444f94da14fc58a844e864b37341928dce8daf33f41058cfe8dab0ae415e819a8da729fc3908a2b09cd1b462cb83d48d9f30a430f8c268d9b16fc5f546cb82121b2612182268d8f3b0474f8ea68d8b3acc2e78eb48d87091431c82a119310c4648d8a4f09b10c3e1878311151119c63388a788d8329bc12186bf81b2057a35ecda11b551aee1a88563070e1aca358c545164212d22b5c42114f9098e3f08430801718e42b58263192e1ae4358800a84c7098c00546b98ce6320a35bce77079e39e231ccc490136312a15bca7d0c7229ba122c6b7048a150c15b46b794da29cc15b80350489194e3298a728d6b39341cc8e4a8d673c7c13746b184360212357c0fd0d5b119421d45cf92b2255c0d3410b8212042c4c940bf82ca02fa2ccc5cf0b32184a23cc47908ce266a355ca4f123627fa296c17702a614b2074ca6d034608cc321811081cf03a40738608821f183c08786088c6705cc31946a994fe28ac32f46a58c36187454543ad96120eb2351c1a70a960452350c6170b26183a34fc467087513b62cc84ec8d3b106453d469b84fa1a5a34cca6f007a29bc23a80d9020e055a34bc2930a510e6634b839914e51a5e47d8a768d23152c311468f80f60dc40d246238b3e) (q (ReplayFast.packedGroup 6 0x22a249dca0d13fd24e668d8268926f2ffc60986cf097d24ce3e685a90ea23aac75f86bb89221aea31fc63f14e512be53982b30fba0c3c1714237846e12ba31fc51d153e0b8a22ec45d04c90ade2d487510c7e0ada376c22d0dd924be75988ab1d6917362e681a30aa20312496c70f0ab10b362cd82cc8c5718ac53d44cd899a24ae254854c8e1f154c2ab470d8e1a1c3c0d146cd8d9a29ea0fdccfd03f633fa276c34909d924a6487859f0c1d248e0ea847a9243026c28949198a8218640fb41ed922e068a017c1f303da00bc53945e98e4217a248bc1ab08f500be3ee802e87cf0f9c53d467194f2243c3384229847e08a41134915889607da489c91314f91b4653c88c10da1244e2338a6e8b3b1c7c2ce490d850e15322cec59d0101242e16b85850869241638e871f08721ea422888fc8b671f8448e85b291fb1f842d948fb812a19a247bc5ed034d1b2e0c386ca91af065c46b44e9922213a2351c6a10d4523b62bf84ec91d71f7c16744338fc210ca473c7e10b01238e33284d509b1237e07180e10896184c58186a091bb33f41038cfe91b72c3430948d98faa241c477410194e61f7408048d7816a1492313ca7f0662189a46ac1d7034d1b3606186cc9163293c3c6c8130f19226645885f88aab15542ab48979c023852115c22b047e089a427c70f09d9213642781a6900708c43ec475d8eb21d5c32c884d034d158e2b18386810f29cc03f87dd0a3901fe04387dd151201fc1c446cd850e28341f145838eba22642c14371912e1b341b846b391321aca361c8970d9a1b0a15bc899056d155e3ae8556848b225c36688030489109636688970849161e3ae858687371d741cd42098d9a08222aac6cd112e155225fc6cd112e12fa1d4c6cd112e0ea2246c6cd09191176366889708b91bc636688970de10a86366889705410a66366829883fb1b340fe43d3912e0f4a196c8970d9a0cb22b6c8970ad9002e44b800b199e3392241c75d112e1b34401848286a322641a8438791320e1a467c75d1bd9231e44b8ccc9173225c66540798eba37ba017c51d005e01e421646a7806a1a9c09d4235846a059c0a048b7818612cc1f648b5921e154441e48b395620e2231ac7570c6922c61cc82dc915f02dc292462b818612cc1f142a98b76243c31586a28517225c3ae86cd0516155c44d82a88d7722642b286ba915b0f0c67348ab9046075c2e748a99a12334c25248a7934a1a0c4c945038a0609a2451c09b0bdd228620c8992913f17642514831818620c244dcdb70abd226653e8f0709ba3c223aecde30eba378c53c88631bc91d7653b83351bc9082e67b84b883f71d740fd8a70840f082c10381a481eb03d453748979982065466146df94e233a467a86de912b29fc258833104d50f9e1f58ac107cd21667538e2b10b11dc6717877091271d447554101806a0b7207cc10101f122462a9888f8a0a099201ac543006a29b20e9c42d034a017c0e9488d850a0f820fcccfd03f233fa3baccd30786336c3ba488b8d9a304c367829883d710b40f542898d9a0a223ceccdd19e21e72444c7a71b891dc63e68770910701840e542898d9e0a2243dc37f063a167c53c4879956a0e2243bc5d9069921c6349851e8f63041408682e88bf717ec2fc87b1006a08e409d47dd871a1f72231cdcd08c6373a436c2691a0e346a434cdcd0b46373a432c05903491bb60c984f90dd921661cb8e9090a321442734857830e1b8a07dca6d045a29ec061854f0dd205040248059086e03ec0d2404b86b2012c1b0485381ae1432134c80304d10996401826484e7200c1394573900615ca12cc80304b10a2e401828a8aab200c2aa42a990060aa2428cb2309b1212650086a48f1b16f43c64419883229ca423c3bd087e10ea39ec86f0e791d1e06d874714dd191e53f8a1310be13ca2c1cdab1b8e12142bb8def0b06380c2c58e190ace38bc2d487cd0c8e0ada421c5bb0f2e1e4a420ca7b0182105c1f4466d9a1612e426b866c906313140e5482d850e283c0e548238e8215ac0d24821888e10fc234470799561c1c656481f94f21fc445e83aa903b373442c8dce8f3b0f0c68347138ad61c4a29ac1110f3a1452257c4af0a69111e2238a728ce319c431742cf859e29da3a4c005034d1c4e3a08712859f1d2416747df94ee22f43ef481b92460e8a40cc1f303da2a2240ac015001e0ba2407c015001e0ba2406c7190e36068a404c80914f9202e0cf84271331202623a8308900f29fc3f284e68833106422d8a7b134a29b2402ca6f0486042418943c987922bfc2f648039a5208e46934085810a3264650419f833e29f232ec5b70cb920061438a0d06b9050e013802502851ffe1df84c506bf246c53d406f8fe615440d1406b80d601bc1af407b80f601d41af45d1851e14a2184ca7d09aa0c222e6c5cd0ba2068a3fec91b069e27fa040c57f043d011653c8509166214ba01bc1a5085a017c022804d006e02023fdc99b163626423fcca73071e0a140174395872a29ca3edc2b30fb51fde11882430a8d17a652887b30b7617a23faca5104021ecc3f6c5bb0f250d4e46383528fd7192c28a47e98fea29e23e7c7cf01891f9e3d6861b0c251f9643b8a788fbf1f8c1d6442f815610ba3eec39115111f6e1c783888793161430b85fa878f0f1c1e4879a8fb3243c311442f846610ba3ebca7706be) (ReplayFast.packedGroup 6 0x161a254ca0d0d990a7e129800311b909be14f826e88370df41eac50b16560f52201c1cf05490ffe281897504d10aae71582aa87eb090c42b43ef8f2a17e21c3c7c11b890d9e71682aa809f244c02742a7850e28341354297852e0a9a195c77712710af62cf890f01ce1732157cb2b0da102263138af5011108f657a826a809f022c0274237923a1a9a10dc1fd090d062e6ed845681d7382c2ac404f8326368c642821b010a2ffc144848f0122222c2098ce106e2337467b84b901d633a428282730f4e002c2b7857514fa29c426a8a73009e29e416f8ec709f229b41e1823714aa294471b8ef507ea02247438df503160fbc74f8eb314de326433989370a06382c2c1418b89f229f40758a7109aa013c536823714a2125c19d833d14de2b1404a818a846f29c4116808714dd071619d879a81d729f407583cb079a1e6a075ca6d14f229bc4878a7314fa13e407540f585d209c2075cac501de169419d82b90a521fa41ff8687092d02261988366810f03bc3644083911e1282027c08b009d01fe265892a809f29f453c8a6d00fe020c0438a0d12361cfc53884d514e608dc0c680eb0d261a5410085c5069e29bc23b846108e62b1412081c504a2022402740eb941a246c39f8a71031a29cc11b808709aa067c4af82bf102e1ff4537846108e62b14120808904861b9a044ca7303e60af44a340879022239a041c07f033e29f453c84f914da03ac53880f512ce29e416f8da31a26321410d808517fe0a242478a6d09f23264243841319c2067c03f862b01d61b7c41187a7001615bc1a88db71b8a15dc674819314e202441b88505127236ac242807914fa13543b78df508ae16343c68e37078629cc763895f06be0afc0438c8517fe0a24247848708260dc428289391b56370416f8a6d06560224041841b12b232ac45b8dff126e3a1c70d888f0ace38bc2a987cd0aae1d442ae85ab1c560e5c7488ead1d7e12441aa829f04de0e1c1578ebb1d3e3a9a043c08708e629ba07ac0f511b6090c537408794e203dc26a8a73046e064c04a879b05d2129c29484a90806021c11e826681d7246c5068a2b13fe1c8c392843912be16cc07a83490dda236c07588028c5729f423a8a6e80ff01fc53e83cd07961e6a03fca6d00fe024453c819f14fa13e43158a71031a09c419d833d14de2b1404a818a8c57243c2dd859d0c561ecc2cf881f08720e44433c91f0e3a190432a8870903b1c2c421422b92b2233c40e85530db6223a03fca7314fa13e45368237032629bc23080ef08e62b1411589670b4a1e3416782b906761f7403f476981de236a389ce870ad11aee6698cdb093a25a2359ce1b1c5d13a651784e88b830ed42598768864f334c1d4888f115a1bc2190c8c10a610b3e26584a909350af640c83270641071615f82bd057216cc10081c50bb2062a070c0e101a20b3a2cec5c10b3918ae31586930b6608042e2859c87eb0ed44ad84b307ea126a34bc8591d7503de07b880a8bd33acc3898eb48b5f0a8c3598eab06ca3afc2d786ba8b4b235c3cd458786761a5a276c0b3014e13b22b9c1a9002221da1dcc7990bd1063e1dc818f0b490a762b9829c84b3096414e45758ae615d21a8c2590ae90a7e1a8829e852f0d4414b407980f2161a427c0791c09115e03c8e02810b021446342739a4209ca209ccb71171077e20c81df1516267c53d80c30826115a3feca510ff9191e3238a7e89d72ad4275480b8312257238ac86711611a9e42e88fc899b133453f4235846a29b222dc45b0d4d10be053842e8dc302ac38a452b816614aa22cc1950dc108de22c82368afb15f4427479d8832202a34dc3b70d3514fe29f8a6e8087156c02140a3814622a2282c79d1151099628282648ee338643b8473394e2167c3994989896609aa4c3c8851be923e63d982a88a1f23e428746f18de20992499c5671c5e24ca4c2ca71031a06dc0f4498383c600e40f4497f9a0e140a051c0a30f390c86190842c884b382c70a4269884a09a242bc22d10ad01fe539863f00fe21e22e3c23111b5170e2e185c7034525f607581a291b708b40c982268a67165429941158896236c08a497b87a61272282c4bf078614124bbc3310fb5191e406864691b323cc2de88d8919f376446740a392ea341a03fc0a300fd0fae53d83eb157a0f924bac4d719d125c64b8826486e32ffc6428a6d18261b3c1b8497385463aaa4b8c8df0a0921366e68dcf103a21324b6c54b0d691bce5378c990ce60ea22afc8cf0abe1bca4b5cdc112b118ae4af8995083218aa4b4c8a90786341a4b3c3cd07961e6a4b2c1d90349258e492834911da095a016ca6d08aa00b2120ca710482099a411cd1f04e513ae53f8383012602542ec821287833acc4118eb487231a8c22583c0846f13ac1c882368ef308042288998806700cc3bc4961996a22e24afc995167626421afc41908aa0d7c4cc465194fe246c328462b94f60ed4315493d927a09924aec0b50dd5256e22a88b692b3375c4674321864220624a7c71f11d9252e4cb8b1f133525261e98cdc928f1f7431f49458b0a14ca46fc3d30949164e2c988de89bf0abc1c3c4df070d22464488556928736b46e049419bae233c6ff477b94da08b4077877a927f23740028252927b339c5388bff182624dc36786f10a0a135c66948a999ba22a2016c02d14d922a6673877719e2)))) (q (q (ReplayFast.packedGroup 6 0x22c53d82bd14fe283403a80c7079e0d5c2d38295032a1364538866514f229f406c8241049e289c51085bb0f320bb4539806508de1b9c06681f103e60b0417081f700561e642dd891914f607dc30b86a50b9e26a438184690fc6192c33e402b8d4a101c0ee82910fba10b428e82db007610a4015816285c3150c17082db071a112209fc4c3027d0d5e15e8a7f10be29e2063c683057a29fc53c846f00ea022c26684cf09f6289c5108a7b14fa0a4450685bb095a108c53880d90f320bb42e580c704861c9c39487e10fc61b9c0d181f1085a14f401d81f70cfa0d5c35289a906f513ee2358a7a899f0af453d807514f2133453f846f093e11aa266c2bd14fe217c53c44af869e0a52256c423030e29c2227c4cf03d110c61cd858a857b13d415e42ed9356143a15eca7b14e6022c53c82bd14e20634032846f14fa0f14341824f05e2135432989a504760c243b787df05da10c42a182e105b6110c21e838d1032090c37242bd94f61a0c53c80750f6617c4048871f0e3a10e43d987d9057a154448243d791860ec208ec10f02390d5e07985d502c50b0e33b8707034d084e32586ff0a45039e12880e6811f19d448586c480eb01d45288a7e80eb295403a40418082069203aca5100ea0f1453e4075858e13ec539846f00ea10fc084843a80eb022c27d8a7300ea262c4c0846f058e29ec4d2879914f208ec3418213031a133431382c306761ec419e843b088610f41ab846f058e1ec421d843d0886063431384cd14f626943cc85bb123229e411d8683011e113c53e435785d2179c0ea809b0a2614f41eb81a3129e113c53e42c3831a0bd453e4213858e29ec4d287990b76246453c823b0d06019453881930c4e0b0c04782e90426243c53c859f0f6629ec2dd879906ae181a161c5bb0f3229c40c9862714f2167453d8919054e1bb43ef87e1086214f40d18a7d03aa0b0c3cd43d787ae1b82227c18d14f6019432984d5049e03643ef82410862150c257408f858e29e42ce859f0f6629ec4d285bb0f3208ec341890f035629ec53c808f0c96191416b81a30a161f84177890d0dd9023e53d846906ae023c35044318b761e641bd867c842711a404d85ef14f906662cf8a7082e70444455407582e60cfc03a417389f60cfc109817314e2135453e41739302024453c82c709f629cc11d833f04260bbc430885d14f6269434184ad0f3216ec0c982a702e61f8c43f887d0bf217b4225864b0da105ce2dd879914f2167c53d870308621db432281a30a7a07dc227867d0c3618740c2817312a201140cc8a4515151b4629a8518895b29e42cf84fb04260bbc16384ad06fe175c0228219106d19f63cc891480cb0b1c032460b8c222c4c30545f18f321fb2211ca7f0e421f42032c06508460ecc53e442394e6019456e846f021b0424211403d821a066c01e8312884713f421d4065884601942f88a7d0116097c1e380c68c6705bc0d240c794fe090c2dd8799123229e453d8a7d01b2283442f85cb032a1c84319866513ca1b9c06381e30e0607d412885cf1182185c4a2463394fe29e442f846b14f517c60328a5114fd16864d2891b086112166d584851b8e115c2bb8e1900f21684499446b8f9229fa127c4db049e11aa211ca7100ca0ee453f43d78fd220221ddca7d1d3e0d9433e43a181b61cca086c10d0da10d1606d815680ff0f1403f42d9832e17c2102c205051b1ae44b04261819e058a089c54103ee044c227408d8f6a3aca032c4f507ae019403a83bb08de0b1c3d8843b15ba29ca03ac4b3077613d40c9826a80cb0b641a2833f00ca022c2dd879912320f5c3d8807514fa0b6453c833f0116253c3d984f514f6269416385bb0f3224641eb825f078a1a0c0c98a7304761e54228890f14f2167c303863280eb29c403a83c514f901d60c684f508de29e4163843b099a29ec12f8a7d0956194c03a808d075a098446082d7051a173c0ec83a108451e560d5853d05d2228c289460794f2230430383ab106d18ce53d83570e0611a4143864b0936069c26e815486af18cc0d3864b0a690b6627a808b05b20f5c1ab8a71031a0bd453e435794f2216c47985bb0f3224643d9859f14fa29ec12f83c5134a084c0c982ef09aa0d5c153879511d50b6616c83c514f90d1e29e834685b329f41eb84f5042611bc16384d509ba29c453987fd06fe0e2416c810908751ff653c859f0f660b1c2378045021210ec16c88b3106e188a3caca7b0c9605442724777821e045c2e74151826a05442a2403f8ab600fc304435786ae0d14135475d94e2135406c81e28dcb29c426a86e48477111411d4205891e081420942198f660862366c7e90a110f5e1eb83c514f90f5e27a82c708de1b34198833f0f620f5c21d46cd877229c404584f50bae1e6412f89190d9a13d40c684b30d1629f2366ca7b141a269448d876d0d990f5e20c8a7901161e6412f85bb12321d741dc8a7108de0f5c255475d94f6283448d86ed875a1db416b46d1820a066a366ca79031a097c42f82d7075a0d5c3458a7c8d9308c409946a792361cfa27dc4fb14a229fa315cd0704e5081e3b38749040d184e3ac847c8b8b1954320865c857b218442e82d30f660af22d9cddb00f116965ff8c13126e1b3c2c145878b7e164a2c1c88f09ae0c9a123c349024e091a2abc84b0eb9141635286128973167c28542c38586) (q (ReplayFast.packedGroup 6 0x1e9417642078ed6081a1b9c7bf09d10dbe2e08a7e86db21842ce42cd90c20b32006c00d0ae502860508e208037006c00b8344861b008400e8344861729bc07786c085b70a1c509840914ee2bc444642bd8c360fba141c57b06f504fe117813e80d701ac53b427d861629fa11fc1d909c5085e5038848841f12bc53f420d82be181c43241ab94ee0a141f8417584f21e6a0b1ca7d081e2b1c2054033806629ca093c2390d950496093897c81f30a0c1f540f184be0d62029c645068100ce019805314dd028671181cf0c75014e76384451d8e0aec07c403390e621d40198a6d034606ac23d403390e6217c3f28b3710ea014c538812503aa29bc48d8ec7057629dc1c7879b0212090c13c80f114a2080439387d70a86012c019844500f629f2019cec714da269432283a50f321454050851301b6109c01a815f05b605bc01940f19d8e29bc084805314e221d443980f104660fd453640f190be29dc4378ec70fca07543cd827905760e3c43c837f00a629c45378243021213f459b80f1024a16fc0b1891b030e1f5c36583f5047229b44d286450a26044412a80350f7a0b6c213842b00ee178c3f4820d01b604c430383f302ea07aa106ca7d1036201436089db0ab61bfc0bc817082eb094429741718896069c2ca861082c729bc763843f057601ec53e41258fca217c53b8a7b098a29dc53d80951d8e024c1de8285087e0aec1c7804b0df103e6763807b14f903c64378ec70576217c53b838f0fca13f445940a194da1e643de851280a729bc7638a7310be29dc02988750fca21cc05083c714f9028676382bb09fa024c04a87e90bc61e6c0ea8a7d08ce03e4536847a80f7042427e83c70d3d01ae13c8358807700ec0ad406390ea21cc2e2834080a729bc078834103aa3b1c3b9805280b701ec035840a80a7217c53b87e510de03c41a0887510e629f459b86651d8e0f1c233810d04ae0d2402986550c7a29b42228a7280a70dfc53b8ec7078e07543cd8467021a02442cf80970212058c1b98ec7078e07543cd805b000a0dcc1bf8ec708ce0f1c08684190122167c0ea879b021208c4126820f042e08fc3fb830d0c46036c093811f0ab605741b6806314ee12f410682bd03a2014c0ba406386de1124539405b81be0dfc7638467021a167c084805b024a047c0318a7704fa18a43eb406394f60e8c5368ec7088a29ca02dc0050832167c763846706de0ff420c8ec701b6049c303815f02e2147c06d837f14ee02843a38743063a018c02d868f0fad147e28f82bd0baa05d40b782548a3f3b1c2248a7287fb147c1198a6d088a29ca0b1c44b0c1e1844118855b02ae058c1fe8ec7088a29ca1feca6d0466206c28f8a7b0136131413e83fd0bb9199643c838f14e518ce32a863c87fb0ff41f2427784ee1742314c3f3063905c60b3817104a90dbe1bf8a7700fa1f5c18e825f04fa05f428d436d86da29b43a985b686db11145394175834a17540ba8254857b29dc25e836d0de903c60488ec701e20aec53940f190de217c53b87e506de21cc53e887501e2067c15e436f90f20e3c53942bd9d8e13f40d580a908f629bc5398a6d021211141e3843a81e319b407888731d8e29f443a898f046622d453682bd14e503c61bf885f14ee1f9476384fd035629f41cf887b01e229f476382bd14e503c653683b90a7a18cc42f87e510de29dc76384fd10e602a42368a6d08ca09242cf81ab0462188c350810f01e229bc084823f14e60e3c04983c7108e043453d84190892246c1b7899d0fae274c31446338cf625bc5398a6f021218cc334879b044e19942f7467b9d8e1f94217855b0a7e1e6c162827914e519b640b88b48ccb08e4490463384f20b12314c25f06350af627e83c705790c3611882430619181e0af802702ad05660b1809f9592056204ec733013a027c06d81568847108c53f45f79236229a2e7c04b00660d822dbca7b0c9e283c0bc41eb83d629c22d7c86f0847108c59e86d28b4f283c27945918c9e283c28c451194de29c423a80d902ae00ec01f842d04a20b42160cef305810a4e14984f086371db418d85108a870a1c25b84ee89f726b434e44f783ee17f42fb806107320d62081c187020602ec2ed4147829e051c12a44cf9192234454540c7818e28ac24b44cd85be37da261c2750ba10a0653d81a505020c5a25cc0a312710eae53c8903075512b6716839686c7283c2db89fe80af012c02b404d80be01341b1435b94ee1d2c1ad4205892a29bc64c8ca1040911be66d86df19ee19b20b7c16f14dd10a621c85cc865b02a42e2413d82d2009409e40a385121254650896119ba0cb40518268882f29bc0af84050ba90ffe53f84b3076a09aa1e9ca710f6619821ddc3a907fd0e3667486f086f7164410f435794f2241c25c4345995632b4537867b0c650c2e39084e685df08cc4ce42e18662201a163ca7f09ee18a2160ce9f0b5e29f2134c289092a32844b0848707a61aec66983a904d222b428142bd888a1aba08eca79018e1354538859f02390a461dd87131d7903e607c8445087500ae163802a8183030420b83e483bb29fc50681dc805700ac2378a7d076629cc21f810c84830e7418541dd8b6e0a520b9c6e714f1058e1188344818f0bbc53c407594f605cc234406594fe0a5426c81950dcd00ae53d82bd14fe283403a80c7079e0d5c2d38a710486) (ReplayFast.packedGroup 6 0xa1c05e804c80ef29ec53f8a51082a29b405e804d121e29fc52882870376165c03282950c6621d43c28727069e0b4407383ea809b29dc539838f00531f5c20a8a6d0c7e01dc53b804d0b9e069401483a6862f29b44d2853d09d10b7620c89a508990b3630e88ff0c1d07e60fc871714fe29f41e683cb0f3509ae2ad819f02ad083e25f83c30a0507e601781f90126025453d80d70bb229f20fcc093012a294453f85d914f9035e18f8a7e817f133c711402f812600bc04a860114f902ee339826880d3030c374402380d2008c0cd40b783f2134c36d402f816e29cc01782230442024c36a8a7d017e29b41dc80bb14e102fe45780d514dd02de017822504420e0422440b38a4a176c1d040a78ab614fa012ca6f02d2189401283a6806b10fc356402f805e29dc1128221006a2252036c875099100d65378637005e29dc528808b01ae00d440b8811069e29e4262890f042a175c110822314e629bc166838f012a2cb414282c90f3617743f4806b0096018402f85b50a3a09ac0368617017e168c341883f0c061e4a02fc92704ae0d042644035805e29dc539828514a20e3c02f85b505ba00d405380b30e4e1c841f58a7100021e6c0818a6e816729e410a85d70442088c017808b14e6035c53780a700be025452880b714ee29440598a73050a0e3c2da82dd006a14743fc877d0f6629c410781030591083e4878a77071e0d8427b804b00ee186430b860312ca168c3188844816f02dc421820f0f250b363cb820e816f0884341820114da000405b879a81670a1c2588294814f00bc048809514e6175c05780a701661ca45378a790682243c2cd82cd0bbe164202fc02f14ee08541108223012a29cc1c78927124a0c5c53e891b00be00bc53b809514e60e3c4938925062e1ca42eb83b914e229bc1668a7880bf29b422a805f06f229e2166c0a714ee0e3c1a084c900c2040c166431794e60fac23d8a6d006a174a166c2c90355083e53b879914da115406186e9041e29f2135c4bd113103fe40a880681f31a6c3cd403b94de05a401d405f90621314061805f0dd203e205bc0b7069a29f206bc0ff005e29dc111822114f2035c3cd869b14f9035e05b88af0dee036c13580d714f909ae53887210e65083e22a828510621314061805f086e0fb207fc02f14ee29b41dc8a7114fa088c110869b01761e6a017c20f044a03fc04a802f0446088453e88530a3d07de30b88c10a6503fe07f802f041e29c41128221096629e42548a710e161e5c04a822504460884166873301b622bc3cd82e900020ff413540ff812a0894107802f0446088425980ff14a21e3c224854d14f20ba421481f681ff088410a802f0966083c06181cb00c2103c53887b301220254112808b0446175c07f85d7062e29e207fca790b3e117c25480ff14e229e422f859f117a29e43f8890f0a6103fe07f80db115e0ba4135872107a61d94225837f07120e5420840ff94e2167c3d987330a8a1e043b58767034e045422580fe83ef0e8445740ff81fe07da254c4291456153222fc85f10c61122208c3e708aa29ca1f3c5fb14e50c5e42d8664841f29bc01784b3041e063c53e420f812a29b41108225005e129c174826b077229c426a8a7c805f088453f84a914da0ee45378a7114fa036410e8a510cda040c3cd8001069e175c2bf892708be10a40f4822314e6083c13d8287141a10442da81f114de036418b83e70c0e11cc017457f8db2068c2bf84c914f1083e2eb80b9041e29e2336c4a914da029c04a80ab015211ea254c4a914e519ae53f8a5110be258c369414580620512254c45514fe030c11182210bae085453c84a90cd629ba254c79b000209ec254820f0152029c1f5813b8a7a00d409d420f94fe217c528834f041e095c2cd80808cd70d3453e466591e6241c40988ee817702ec375414d826e053439546599136256231ec1fb0c7919564878218898f0cc4263463d89ae1b6c538800303f206920b0ca6f02be2a840b0463b8cee23541a24637831e29f2319c7210f5d0c7e48d831e8c5329e43f8804487ab0f5453c460589c6000c05040cf841a033c0d245fd94da29ec32789a50b3a08cc36843ab94f20b5c3f8885b075517162148a2b0561077653f885f03b90c7e507829481f30c7c07c45c1935e26d432c410d857604322ceca7b0c9e26940bc45978f221e2c14a459194f229c41a48a2b0ec915ee1438a0d0d160cc453b402b805608ec536457394f21b9c284454f861a0c920ccc23104860664304451f85d20fba28ac19f107903ae1cb80eb1c590abe53c8597118228ac42f82af0f85120653f891b0901114e51584ee846f204411b423d94fe08f422944ef90be246c49d40f994f6069421b80f8896b036c06c84b489d329b4302851289bb29bc23386be897b17f425cc03514e512be079869e818329ec4208add018111264c48a7e8853137453e4427878619ac538440f8966064c2a743bb877609a201ec03d14dd044e0898a6c8813216c46c43fd8e421fd21f7c18d0c6d0fae1008428854302bc31940a38542028a1dec2a10971023e0478a76824f1e6409343a58b2229ea09ec13d14d90e4e13c8a728183030453d407f80fe29fa11dc2b5047502260448a7e86f71ecc40e42cf859e29fa070c0e301c10d7e222835e856329fc1c98496852b29fc2778b3705290a4e158829285db))) (q (ReplayFast.packedGroup 6 0x171409987210c4d02be53b823705a61ea404081a2815329bc06a806d88ea055a027c2df0ccd00de53e8a6f004600bc53d82250446088410e8095017a008c0178a7b0446088410e80370dd604e44058a6c806f00bc53d891b14a204bc2eb8221044a008c0488095012629bc0ec8223043a08543cd8001006e246c52887970e2e0de450780d707fa1adc37281bf094d00de03680a9015e1a4c393832d10e2072c0988135021e00dc53d891b14de03642bd84d50eba1b9408d85190a6e00e453b89a504be105c178804e806f0a540ee828714ee0b2413b803702d213741d384150276050a036c0011236294453781d900da246c528865514561c842a884ef01fe0d0453b87ff0f7609f2036c06d027229b40698a6f09ba0b2c09084ae81a7072c09d878b0e520d3c23f84390aa21f3c20c899114e61134290819f02d6059c53989a3000229444878a6f01b2055c2ad860d01a607343c28729001218b430484390b9a187412881df03c607ac26d8275020101b648d8a5114de01b420a81cb08ce074205eca7f017a03d426a86eb14ee126c11b81d501ee06ec53686e506da11ea09dca6d14a229bc06c813b08522cdc37380d304ce07cc0dc81bb08e611842538a730b961f740e98a76827729b448d8a5114de03640ec81cd09de05a43038a77074e046c09e813b0f39074e164806a81a729bc21486e701a6078a0e6c91b09de03fc53b82770a8600da09cc91b14a229bc20a84dd0052048c087412f8bae08841128023012a07640178a7b0446087410a809b0c9a04bc325864102721bac05e879b00da28ac39087b30d1901b600086eb017a29440e6878b0d2a08042bf834100da29dc3ff8882839b000437580bd1236294453781cb03a2067c233879d132229cc2268439102e0734394857f14ed074637580bd1236294453780d90c0e073453b82f10ca6238c0e881e303d20a3c01c820c83a3294424f830908d50736164827703a5072e15c8a72827729443c586930d2a0f6208dc4d50edd043e53689a50d061e643f540f594fe135415840d38072105a062c2c90ebd02f607a8a7e80cf034c08d402982da1bfc536402381220c7c53f8a51005e29ec03380230bee0f1c53e402380ce02f418f8a7f14a229bc1e7802f14f6088c10e85d700461e143c587210e4e29c453e83c701b2264c4c889a3133e09ac316861b0c3a17ac19180c5069e0d0426c89310b01008e0fc8cd301162ffc1448495010a337c60986cf040a11bc1b886bb04e6368c3d38a6f14e600742b6856f053a29b43398c85005238dc18f8a7f14a20f3c0178a7b0442085414a8287141a008c03b804901420f04705810f078e29f2087ca7f14f60f3c5288295141a37dc6d18ef31d0e3b1c64c82691d3e1212033ca730bae08840178a7b079e07e4537831f0276043c0118a77057e02f41cc809514fe294410a81cd03aa1c9c3cd82c9052a019c1438361082a29b400e8077039507361e78a7f039a1ca421c41cd94fe294414a882d00c201b421c41cb839a18fa09dc3c714f902f618f8a7f079e294405e8287052a1c9c3948439063e29fc1e78a51017a0a1c14a872114e229cc39387850b2e29bc0178a7b044608742eb821503a204ec1e38a7c8277264c4c889a3133e29f406c826b0c5a186c30e832309b2217c1a080230276031205ec0bd063e29fc5288a6f079e00bc53d8223044208742eb8a7d078e072c011885f141a108c2e5846b0b2e29c43c284291442289c4c8899301b2078c4d1899f04d6094428241cb83f229cc0178a7b017a0f3c18f8a7f14a229f41e388a714da022c11182210bae08540e58061057a081c3c587830d261a542cb83390bf20d04503845b0c3a139c4a58323135d081e0fc8a73005e29ec05e83cf063e29fc5288a7d078e229c10a82210116175c0e5806114da088c0e8899307ce267c22d85f50efa1e0414a8217001107461e7842b114102f653e831f005e29ec05e810f94fe294442f85cb0e4e1ca421c40bd921e0afc05e831f14fe29440178a7b084608845378a7103f2334c2b6808b17fe0a2424a808519be15bc102846f19d21dd4139829d042a008c0e881ef0786012474f8029078e3b1c71b831f14fe294477983cf005e29ec6d187a7021e2694341847e821f368c5398df71d0e0dc403b84a501420f042818e0b090902f618f8a7f166e08840fc82150046074453785d714e602f453887b30b3e0ee43908547021e01dc10340bd94ee29cc18f8a7f0fca088410a81f90046072c03081d100920f1c52883cf005e29ec111821d03de013418f8a7f011629bc033827f0f3606940ea8077068e0d02014c31f14fe29442eb886f120e02f418f8a7f14a200bc53d85af14e2241c4378a6f079e088c110821d0bae23cc4708a7700520a1c1df859709b21e142148a7d078e03644c881e304d617fa014c8f3004629dc1c18377070a0c7c53f8a7314a200bc53d85af14e229bc0fc83cf0446088410e8215091607440f78a7d078e105401480770e9902f64778812803b008400e8a6d017a17543bd431f812a024c2ec8a7c83ef10644d2844081cf16140fb40778ef605a453640518f0e1e244cc82dd14e5008e04a80930046176453e4023812201443cd80670002024c0118a77012a0b2453781f9079e00bc53d8223044208742eb821514fe294453e83c700ee1e043cc829514da) (q (ReplayFast.packedGroup 6 0x112111c5570c69086e67388de84130fa456e83e4824b04942098c990435059e0fd894902ce320a069c56d01a5077600582050ade1b7c0ee41d983b20822110cddd08ad08766ee884e80f3377403c42199bb6213a059c7c1016508563e08dc6841f1e9c059420d9a1209ca103cd09127102160428cde840b0214670400b810a002a0ffc6c3093907f636184a483f71b0c66e41f98512123a0fbc289092904960fe848e8147028c107410f821e29fa062c37f024900960128a6c802b005406241f585b629ea0f9c0a307750416391832c806300c453840b1820a02c20b5c16b14f1050e0c9814283e303941d54199849606620f7c0b9054106ee1da83ee81db03b40dd41e190a229fa097c86b025d077e483876311dd034e2b780d283bb208c12c40d381a609620e9c81703a507660fe849483a71544217405594e233a41e1805483a329c467384d700a902de0fd801b0e0e02da0e6c75901cd072e42f8a788377035428640c9875203220dcc37514f105be380870506f90566537823101b60562064c583071900c653782430342042401840b1816203241e8852482d7167c483850882d33acc75a89570e8200dc53681678ce629ba0a7c55f12b1050e0ca81870d5229c20a0c137029e11a209ec4b709ea0f14251413b92b2233c44d8552827311c40ff4135911e006c383893e826309ec1f14011802600443cd412f8e4a23b2092c59f0a5d017653b805d07e104861f98a7882370aec27a843a822b0dfc4848878821f28ac1a484e6806329bc5388a7d08ce00c2080c29709fe09ba07fca6d134a095204fc09f02ad03d64928257124e245a069c46f1045033e30e89010c2102fe538818703ea07a2038c23f014100c65378a7d09560c240388030817b02fc71040bb879a0b62059c5770af2226c6e240af8512121a04ec59f121e1852036c0d900d901ce42d877e80df32844b04067876a1eea02cc1950e42089a01ac2b500690136250804c80ab33d46854051929a254c545404d8cb208aa01cc00514f100de383863a804732645378a6d190a02ea002c04d14e2008c1128223044208745378a7d000a29fc13884d50dca15340dd86eb06761e6a018ca7101b2181c372875d0072033a002c09114a229f4537804d14e200dc0178a7b0446088410e85d7121e00c43c2878b0e521c9c1548439000a1fc4028825105a229c40f880d9013a144428a820c80a302741a540318122243c0178a7b123629440268a7114de29f406c8023044a088c110821d042a019c002805500ce00140488093012a00bc53d891b14a201345388a6f14fa036401182250446088410e85d7042a0bc443a8873166e29dc100805100b21eac3dc806f002e181c0cf84670f3a264420a8a73057e29b41c7803100e501be0378251000a243c48d8a7101b202bc0cf89af04d61b0430885d5042e00e43728294815f246c539835f015e0aec34f40af84a21fc423f852f1196231436e406f94da269423d84150b6e075432282cb09ba1e6c12a816f03990166048890f0bae08741108223005e29ec0268a6f14fa019c002805104a221cc43a8201166e294453880d9004608543c985f110860d2c0378a6d0ab609ac2a8809d0f3629cc27083130ef20afc16e81cc80ab02bc12880b30dce00e41068467082a29b402a85d50f0e0e9c2ad834a80ab29b43ce805514e6069401881690a41015602a8059028102ce273857b13fd014643988750402246c5288a7101b20b440f8842d00a217c453685d5041a0e9c3ce813c80cf02440178a7b123629440268a7114de29f406c8037004608941118221043a0854154844b0f0e1eac3dc8067121e246c52880d904a2182c2ad826b0a9602741898999034e20ac4d1899f06a60c72033c2d10eba078c05780d708520bc43f28a7703de07c4033879b039609dc0e68051841a067c2338050815f29c406c875d03c610a4273409d81b2156c135831312bd019e439887503aa176c39780670682026c18b406f8e5e02ca026c5d70442088c112802f14f6008c01b80af009a0254048809d017a1ecc53b836d00de03fc2a881d50fbe19ac17482a6817b1ecc2cf82cd14ee0db410c862d022a1f9c48887df117a02f414382a7141a286406984a914fe153407a82e90a4a080436e872f016903d606d81e10e6501b60368a6e813b08940268a7710c6008c110885f14fe031c2cf80ff121e18a2026c023044a088431385d7044208940178a7b004602bc2e280f514fa024410e8223121e027432a855b14de1ecc2cf84b502ae119c08083350aa21ccc049821514a2114c48d887510e60d0453981250ef2075436a884303ee1e6c2a18393009904063d9859f121e1d9204ec73301b6175c0cf826b013a086207fc037012223e207ac0f50442089401185c5015e008c0178a7b044a088c110821d0bae085404a8093012219542ad855114de29441dc8a7d14da0e9c270816914e603fc43a887306820ff40ea879703361b540e640ff92362944273857b14a21a9a07bc79707f903d611082250046189a057c5d7006e1e1405780910e3a1c7c03740b5813602d428940d38bd6179421a40bd94ee1fbc45e87df050e12a41d7406f8b3e29dc32a8391121e154403788bd05a614c2057c721004608941108626806f00dc5388023005e29ec11282210bae219c04886550f66167c2a880af14e2) (ReplayFast.packedGroup 6 0x339a10dc62b0436083226dc2a509561562160c2df0dde0b0226bc3250905134e1568897095d126e744849a899f3a441f084a707760a5c36383aa899312dc26a8331113d12f61a486a887b33a2453d8a791c160b7c2c586571c2a159c3e686ef07b112e6367828a896b334c0b486c511be109c44744b18f9a1bbc1f344af8dde0f9c4b98e8708260fa21f3ce9107c2129c12c83e6817b138c05e864b01fd0b4e0728959111e03440718252827b0b4c09e43f585460fd2255cda30515129e74f85ac89170ecc75d848a88270d9453e43339d1237dc74f841280bb29dc199805c894b0f446fb841d07da37fc32b8959002e01c224ece3707d9104e70584128937163414d82ab07d5107670583d11c2a0f4c1f643fd94fa3a7c20e83fc85df269417743e59d4e09bc76083e4880712b47488ea71d820ecc13783ab05ca3aec1f1840307810fae74f8a7d14f63a241b283ea892b0e1c208448f846611fa245c2e5075604021f8c58d12b2159c2d48dff07761acc1f841e183c229fa200ce0b14f20c3433b83250c0a10021dfcdb71c160efc53c4487907220d4343448585ca0eaa0f0ca4f10de0782200c18b080111f612f828514f6193c50785a0877f36ac1cc8dc107a20efc2b38dff0b5225641dd801701a209bc03883de8803162c20044738f8a29fa238c3bb0cae0fc613787cd07e1105e1dd841688d310a4344446386f203d201fc231007d1186195839880df01bc0fc445b9d8e124222bc21f1d7e0b92226c7ad0f7e2a2a131ca7b123a098a220c43b05c9076617281d8887f1b3c125443b925e01c434b41d9869e076221bc1ef034d103e74f8a7d1c160e6432b87cd055a37fc70a840e886b0c34140442f94960dce4da8372885b15440cc41b994f222f40dc43559c2a0d52215c7b704fd10463db8078881f103c3778e8712e60d9420843558dde0d52210c7d50ae1103e7058a791d3e38541e987cd112616b412c840e80af269427d8056882316a420842599d3e29f475f8ec11d663ad433a8ea7084209621aace8906a910062b38400816b29ec22a80b484c3175413081a48847382c1df43fd8b520ff21fac3bb07e9105e1f2826e882b163435983ec88270f442ac829b06ce0faa037c6b900dd103e1b8840e83b3087c14b4125824a1ae40ec43559d220d5215bc58b0cae159c15b441186e23afc207c40f052d0fa62d683e887b33a4415183d90d020f9e1dd83e687e3224c1f8440f8922087a200c65708010f7e3b883aa86ab3a2453d83d90d02124410f829706aa16b41ef83651d3910366d1820e880f1fcc34343bf87a238542b383bf080316a43e683fd8776224c1fac26f07e33afc1f243ef8b16195c1f6c5670f9a0fae2d4889307d30eec75f83e7852e0f9624883aa87c715a475e42a3854616aa1f0c2a31d590f7e3a885aa87b31d4475643d39c3638c21e8ce190b1d0efe70c8e308017002c2b743bb9de616c21d9cef30ac90eae779856286e33bd42d8434f9dea159210fcef50ac50626030821e815b062405640db87be036a19ac125069d01b60368a6e84130cd45374015801e005201ac3b3006907d650781f4820b02e408241ff865e0dc20cbc20914f502c60cb80b083e307ec0ff40df81be07c20fdc1f903f50ea653b804b0126198a0adc15b08190e9e36a82a086430c841f042898766119c14443958f6616ec04e41d983b225821c6c39b0b190c2620f89570ad60c220aec0d112b102f627186fb0179056e21486cd02c5036e0ae815b01b608c435841a98cee0c7a04ec54b0c320272076c1a901d90a2621f810c84b71bf4291408d811a0a2412d83948627156c189438184ca0392146c1f719420a34246838d07010e5e33b8707072d0e8600b896a84ff086413f821c86ef13e41bb40e59b5a37040a740dd9b461c3a010c83b1b6d007e010801f0501034606880dd1099038e07180e51099005e00b801905010e666d18352851b0a340fc43978e920d121caceb31d6a023436289550c410ade3e68ef5056d046e23383c501e703cc08d439385d206ea1bbc3b506ed0136447804d1bfd04ee09d8dfe871b07ec35c894886eb18d41ba438199e20b6a1bbc33109621eea1bac47d034d0dc615c85e286130c9418440bd817a138a1afc6fd0a710d4e6d58220869f1b3c0fd4347824214ba19cc4a102750b8e25c82e2817b1bf405e433581b211d404f40b7925a0a92051c0b70145088610a8220816f02dc436432d94ee0a14258835882e729c4216817286430f3c215841908fd0c7e0fe888f1b4629cc387854f05150c5e0e589fe861318f444842f194e233a41e1897084b3096474842db878621b216cccd3040d0b4e26884cb151107460e88cd308dd0b2e53c890f0d0d0afe084869e857b36b425042b194fa101c57a840a8543066c16485d0851f151c0ac854885133acc4aa8eb48237111408d428188c629ca03cc5b304fe01e2110c18b044209fe44d8dc083d710b40f582510ae501a6536822d00d109f653781090d82009c40242778fe214ba13ac8fb0dc507e60fc8413193202ba139ca790b3e011205ac4010501027e04f8a6e815b02d405642698d32066a133c79f1515081e4bd886d040e086e1e1821a84b30e5c3028e2a84af304c367848c8497237c35c81fc847f03bc1fa422b94f216541904225840a1b7a0c6c4d5031a04f2022ca79121e))))) (q (q (q (ReplayFast.packedGroup 6 0x6ae3d0864f05a906960c583f082ef344c1de823f1905054e7438a7b1c02030470a87cd07ce1bbc26680ea829737040ae41499c2a12c209ac17702a60eba098c5c70cc1040e100837a81f7104c74340eb8aba03aa060c42507a5020e70583d080ef0a6453c406786920d04141405799a6320c67381fd14e229b409a83268093002453f8193001229fc27c8a7d14f629bc0048a7f07fe0cec0c7879a805f0c7423483ae801329ec0178008805b2ffc60981910495002653d8a7d14de063c00483b70f35004e53883c319d2334c5ff8c13111607f4041803680132ffc0fb8cd309ee368c689835100ae29ec5378a7314fa0a2438a8e371d8e0d947448085005a024c53d8a6f14fa29cc02b828900260024538805f1d121c5471b8e0b14f20b7c5ff81f719a613dc6d18d1306a2021402a8823041e0f0c674823f190607e466d8cf110da36ac10a80790b16159c0c3824301b2217c4878ec7031e0d9474f85a9077609bc1d584911d7e224c3e6865706a610ac6fa82850092003c0ff869b074e1fa46db83a103d5012653d8a6f14fa063c3cd402d94da321400e80c308aa08fc1c5822d01de07e41368077005a1dec5388ce71bea08d466d846f11ba01240d28cf11046073c436820f06a60e6c2c6856714f2382c487885f0262195c74f868701f61b8c24987cd077e1fa425d84c1049a052c0a483fd05660c3c120405f896613e40818066801329e442f890f03a604bc1648a2b0b3e258c40f83490466068c1ea831708fe07bc45f88bb1412220444389a105ae112c22685410be60024133401397fe07dc66984f71b46344c1a8805714f629bc5398a7d05123b1c0c783651d1202142808a791c160b7c02f8a7119d201541e1823f1046320c10781f919b633c44368dab042a01e42c580c1001e0e4c0d58a7b14de29cc53e8057031e29c4007839304f60ae40098bff03ee334c27b8da31a260d4404280551046083c1e18ce9047e320c0fc8cdb19e221b46d5821500f2061c12180d914f2217c48782890e2a38dc763836503fe024434d82a10fd2304c4458db703d610fc00b80e50e1e10ac12b41ab9bea0d4c32b8e9f0925030653d818f0f35017e02b8a7910be243c59f8a41148e074c09782af059228ac2cf881f03460d241ea81ef117e22ec317844b07f2152c2a0852710aa1134048834a80af145453d8a6f14fa063c02b83b70f35015e6fb8da317fe07dc66984f7010a29f45398a770716320c0fc846f0aea344c411820f0736382c02b83c319b629bc199805f19d233c4436835307a236ac53d837705123b1c02e818f0daa0e3c26283651d120304170800f0d360cbc26183a91b6e0d141408dc112b237fc70a83d305363a7c2d483bb04de32641d580af09220bc475f870f03550b8653d8a7d14de063c3cd41ab912615641b3405f94ee29ec1bb824314f20e3c02e838b14da074c14284c5059228ac1a4805f079e2bc41db82e1021e041c0d58875035e08cc190405f859229dc1c58a6d03a60d2453c859f145629ec02e818f0daa243c1c78285098a030402f800f065e14a403584c307521f5c3f48061034a1a1c297842700060d0407a81ef07e5017e2908a7a80af29ec53e8a6f00ae0edc290405794fa29cc53b838b066629ec5378289031e29b4538805d0daa29dc1c78285098a1e6c197805700bd0cce53d8a6f14e629f41448ec71bee368c5ff81f719a613dc0428a770716320c0fc846f0aea344c411820f073601740c786d51c1629e41c78285098a0d9436785010122304c445820706a6148c1bb879b001e0edc34d832f07520a8406085111b6e0d1414082f10e1e0394199452394f629c428883b70a41144653d818f14f229dc1c58a6d050a131406085108a43063c3cd451f8b761e6448c403799a625640a7801f01c600da28ac02f14f514363f481ea835f07040d786e2880f066437142698d3609a2164ca79121e21cc203405d94ee0a1402e405f94ee0e3c0e98a790b7e02543cd850d0592000423f806b0692017a20dc79f0835144653b838f03a614443f481ff0f3514462cf8a2b121e2cfc165852f0fca27a41a087d7009607bc108870907e5143653b867f06820b2c3f481ff0f3510fe6698a7119d20f0c21f450597fe1412284c8370fb114163678206889f206422787ca88bb0a7c22e443f887e223a281c7690462161a276c5bb09d913fe30c896c89db1ecc2c944a583ee334c0428c8303f211bc31586cf03e107ae0f58a70893b29c406c824309aa260a149c0950f360ba4149405f80c2017a249c501149e127214cc86f14560d5a01bc03705e1081e6698c8303f2336c53681f10532081a213c87509d9081e43686d719a6081c4368427072d040e2498103102a1e6a0aec4ef02ba129221ac919034d0f7e387843507b1086e669897b0435086616f8e9f1c6e0c5410c858d0ace16a41ef44f7810a002a1efc3bb04de382c1ef449b8326022202ec38f00b90cce7008e1507a60ccc16f849a89df09fc027c3d107da1074027865689730a2c2ae4319863229fa024ca7b076a064c25980c3045a0122098c143050e04c21f7c3531c160fba1eccbff182612e212bce0107b106465ff8256826329ec0c886690c0204c21c5ca7b098a0e2a05ac5b300f20c5435e4049809202d2274c90b034d02de37782591d220764753843b07c6005c05b44e186de) (q (ReplayFast.packedGroup 6 0x1b8a00aca7f0042012448d8a79121e29bc00a8a6d047e08b40778a711456016c53c8021009229cc53e8a7714fe246c537801514da0d5411f8a71008238dc6fb8d1317fe07dc60986cf024a0814669846f1046034c66d8c9903220bc4059839b03be36b41108083059228ac10a8ec701de08b400e8c851c163a7c3f280a504621b8c0ca8543004a08fc6738bff18261b3c0928cd319b6344c0c882f11b5a19cc53b8a73071e053c122809519fa19a40d6806a804b37fc0608e1505420b1474386ef004a0282052ca7914e2010471b859f14fe28ac763891b121e3a7c53986230d2215441a48247052a04cc23f832509c624d416e8da31d0e24bc0d2405b80b60ae42a885b9032a101a020ca7f1456246c487886f102616f421788ef0622079c47888f504f500566fb8d1317fe07dc60986cf024a08140108cd308de208c0698cdb14de32640c882f101660e6c53f80491236382c53c8a7714e60e3c74f8a7d03a6269407e8a6f14fe00840248e0b14f2243c53b8a73071e29f427e82bb051204fc23381091d0e0d54641801514e60aec0e98a7f123629e44878a77071e29f4515859f05920d240878543100e21d41a0823303aa04142df83c70f3613fc2f182790fd20d1c1b0401594e233a41e18187048603643658805012a0f1c13e85bf04520c4c0868093087a010471b810b049e005417e82fb007a08bc2f388790816127c06580a5036a1f9416882510c220f5430f868f0761042e6fb8d1317fe07dc60986cf024a0814669846f1046034c66d8a6f1932064417880b307360c3c4478dad0442020c2b3804914f23a7c6db80e51bfe030470a87cd112616b412c84030766156408084ab07561c1c22040fd9d8e11fc33f834100b629c467483c3047e0c3c4478c831b5a0884041812314de29fc48d81d3134a11fc33f834100b629c406c82430406243c40985bd11de266c23c81e711e223d44da826b0c0e03f4210859b0c22186c10b810a824738dc6d183391bfe030470a82a1058a3a1c37780eb03ca073c6db83de82170c8c26c40fd94e2090c0c3890f14ee1fcc29581eb005e0dac1c187d680b729fc164810e808329c40c384fd012629f41e380950d960364121810908ce0aec53b838f10de0e0c07e879b0bce032c0e181af036a0d7402d804105a103f653880d90bc6130c28640d781fa111415d84fd078e1ab2010c02114da0c0c538823f14dd019653982bb088a01ea010c0211c6e29fc53c84631a262ffc60986cf024a07dc1818225104607746748a711bee3a7c53e8a7314de326414680b30736048c1818a7114de090c0e98a7f14f2118c1bc8a0f01ae269438c83410872019408581b708b1048e53d8e8906ca0a2476381570246320c0f081e594de29dc02e818f033d07866fb8bff18261b3c09281f7044a208c0ee80b3073633a45388a731b6e0e641c3842308020dea0cfca6f048609a20abcec71d3e29f423a8da3077d00864098a79121e29fc43785bd11de23d423181e1144e288447881e51bee344c5ff81f718261b3c092830303ba08944118da3041e0e6c2148ce914e2382c74f8a7d14e629bc64c828d1b560d4c041815714f63a241b282891d8e1fec0cf89af0d4a048c6418265067237fc0608e15053616a41dd826f0756124475f889305560d9c7108e23039e156446988a510d21c3c0108610824729bc53f80ef08aa0c2c094812308b207d414a415794e229bc06c82430f42035c32789a5032a11e408586e303c61b040ab825102520fdc2ad85170bd61842181ca7714e60e3c53c8a7d14fe28ac2408a6f14f60a241d08a7914e629dc53f8a2b090229ec1428a7d05921c441bc84630466201c14a847f060610640e481f487430e2c53643938dde0b12184ceb31d6a19d41844125824a29ba026c65701f60fb43778eb31d6a05a470a8957126e01321c0ceb31d6a1d047598eb502d2255c22e437b870237fa190cd13064100d6084803486ef1b3c6098d13193229bc5ff8eb31d6a05a44ab80c9053e320c447823f19ce0c3a1aac2bb088a01ea1a5cdb7092905de53781f7193201bc0b38d1302ee0caa199c6850c710c8611f832a81f71f3415684cf01f6099a151c1cf0ddd077e5368a6f0ce632646428d13047e24f2081c2a3091502e66d58dc112b237fc207835481571d8452a810301721d8452a85c9020602ac0ef419d95a21a640ce4317846200ea0fecbff18261b3c0fe430f993229bc367802c85e30b643398206857329fc15c84e685c301441af42c58f9a099c15684131d0e0b1216bc3d102960fb416f8656834b12840d242c59d220f8425383bb1d3e0f92100ce230142181444e86c90075075e6fb8e0b14f205747598eb50cea0f042b581d7040108be117844e85732cf424c4257865e0b12108ca710786334c5ff81f919b633a4678886d03ee021423788231b56085427b8351041e01e41a9808300921b3c0098dff018238543e682ad095e388471181cf0422234c1a285e907b2095a07cc18f01f1095e07582568543385404180c10ace1f3444985ad04b2105a056c4fd024e0f1c056879a84f7280410b844d1251019e03381a284db283439186a884cf1f34156825792e60fa428083f4848f29c44398247068109060fd8cf0829722246fb8dab06a6052a11ac2ad1bfe38542574201909a18144ac8dff0cae38543e682ad095d) (ReplayFast.packedGroup 6 0x19d433b824502b901367438c8319d21b3c5ff8c13024a32640c8816719e229c453e8a6f01b2090c7058df71a2607dc112882303ba005453f8a4f1c6e2cfc2808e9f014602cc1cd859d1b4636ac1a9821501060134001870703ae0994250404d9906326400a8a7f149e38dc5238a410a02344c53c8e9f0db6013403880370406181a010ca6f01b2090c23a838f05660084185809f033a04b409582f705cd00fe53f8a79002a00bc5388a7700523b1c53e8a6f048632645398a4f1c160e3c6fb82b31c6e14046898e9f0fca21cc43a887905fa0bcc10480551906368c1084029921e269453e8a6f0486036423a8a73149e2cfc280898d0512035c020880504fa0424093819d0ab60bf417d879b09ba0f1c3ed849f081617bc3f2809b0a0e04440148171115614b428d402f94f229fc017803f0f8e002201fc02f14f229fc5068a2b10be197c0ca80150a0229bc0368a6d012208b407782270462217c01f406d94f200bc53f8a0d1456217c32f87230e4a012a02cccd314de2ffc0fb8c9900de336c609819105e1012e11b81ec805f29f40178a7b14ee03e4537403b94fe1c442d3402f812200ba01bc0bd14d900be017803714da005453f8a47148229e42df89a50b3e29fc515890f0592121c165803f03a613fc0aa8837104e1eb425e86b5019e05c4028835f042d00be537803714da29cc53b801514fe293c59f838f056629e453e87e510e621d44e989e910f2025c07c837f012a08cc4d2802f08f613fc0f783a3023e05e40b8882f1076265a01bc01514fe00dc4e98287149e29e453e8a6f01de11d41168a7314ee167c1c782b314560f5401f8231007609d4197827910f20d8402582fd06d6098201bca79006e29fc00a8b3f145613cc116850114de03bc02c8231007f14241654037802a29fc5278a7714e60e3c15987e510f20dfc04a809713d229e443a803310e6382c6898bff03ee00dc669808518261b3c092846f1046034c66d859f1bee28ac74f8a7d14de326423a80ef0ce608fc07c8191007e0b6410080b30736162c7438a6f01de0dfc53f8b3f09fe0bf4147806d134a11ec0e9823303de191432e817902b20e42036c1df1b5a088432b84931d663ad449783170eed00de0488a77006d00fe537847502ca00fc244405b836606c41ac403794fe246c53e8a7914de11d4487859f14fe0de4507871114e60e3c1598a2b002a13cc18087e510e621e404b82fd05e613fc5208a4700aa03bc01b824300d901565398a6d134a1e84327847d04660b8c289403794de0a3c077875b0eaa18d411180db0fe205b429788c502fa1b7454585c10a7100be04a809314e6010406b819b124629b200ac02f00b629bc6db801514fe01245068bff03ee334c27b808514f2217c16f8d1314fa194448d846b028608dc5388ce900aa238c1e1824301b208fc41180cd130602fc5368c83053a103414089a503f2336c678886d06960e1c01b8a7d141a217c0a18467016900de763847f0cfe326407e80af1c6e368c6d58dc1006e09fc2c6809114f20b7c74f8bff182607f436780e7111e0e5c3878e010d66120c1c9405b812229e400a82df1a2600bc5ff81f719a602140248a7f10be194402a882314e20f0c6748c130d9e049466d8cf110da016c64181fd111e36b410a84f7053a02cc03c81051bea08842c680cb1d8e222c5368a0d14fa246c471814314de326412180d9130602fc0738397048a00dc6ff86b3021629e453f885f0f19042e71b87cd055a1094160410581963b1c689802f17fe07dc6698085002a012453c8a7f10be194402a882314e20f0c6748c130d9e049466d8cf110da016c64181fd111e36b410a84f7053a02cc03c888b14da283453e891b11c6050c5378c99048603644c180bf01ce0e5c1228037020a03e4743410594fe29e442f8049141a29f43288a711236238c121814301b2260c05f80e70bd229cc10c878c819700bc00a804914f229fc42f865114e2283453e891b11c6050c2358465016b29c453e8a6f04fa090c06c8173078e101202dc02f002a012453c8a7f10be1944538823f14dd00be0488d1317fe07dc00a8a790f8e032c64181f903ba0894411802f081a36dc5368ce914e229fc42f830714fa016c53d83651d12284c74f8a7318260de4204890f08c6074c19a84391c6e368c14a88e3034633c444481950fe60b6c208853b14de090c06c828903c63b1c12883bf130e14c2017c09114e6344c00a8a790f8e2ffc0fb80cb190607e4112882303ba33a45388a7f10be0c1c53e805b14f60d9474482df1d3e304c44586cf06f210240b38e371b4633c410782db1b56085405a8105002a29e40658a6d14fe0de453780f514fe284c53c8295032a0de442f83070f8e29c453e824301b2243c0e98439101a1fcc29d8885005d04166fa83530b1a159c2d48a6f14fa29ec1b28e891d3e0a247638e0b08e103f647989031026170c47740cb802a29e43e38a71047e29ba02dc01514f2016c53f885f0b96019411b880c80cb29b43d0833280b729e453f801510be016c53e83070b9611ac048871b046e068c21c8a21144e11b42a88a6f121e217c5098a711236238c0ca824301b203bc032845903c6079c11c82510c22033c30d86a50dba143a00ac091002902964d2848e80b729fc51587110571010613c8256804b23742aa402194de090c077830b0252))) (q (ReplayFast.packedGroup 6 0xa143cd86d505920cbc278809706921f5c3f484ff05960c741a081ef0241009e53f8a79002a14040108003149e009c6fb8bff03ee304c3678125040a32640c881670416002c6898823053a10341cd8a6f047e00dc02c83990106320c71b8db70ace382c01d8eb31d6a05a433a856b064e1814031403b9a262ffc0fb8c130d9e04941028a79004232640c881670416208c53f8015149e38dc6db85011d3e368c16b402794fa29bc06c82430b3e28ac4878ec70066042426e880508ce0c4c1e385bf004e056c3ec815509fe05c445587450e6e084a01bca790b3e074c4878a7f06f200ea017c2891d8d000e53c8a7114fe000c01287c70011009653c8a7f141a217c0e982370979000e5ff8c130d9e04940fb820503a2002c6898823053a00842068df7073629dc0178c8314f229c464c819102ce29bc6738db714fe00542808e9f14e6293c71b806d19a6012402c8057073203940418dff01821f3415680251a262ffc60986cf024a07dc10281d1104600846fb8a7914e229bc64c819102ce00bc005829d081a0e6c0368059073229cc6db805701ca37fc0608083002a29fc5278e370f9a0ab40248cd3148e2904641859f1456339c48785011d3e29f47638033131a0a2428581551d0e382c4498e150b5a09641d9829707560b940018e911d4e040c1f18eb31d6a05a433a856b083e181414f84da804b03ec0758e0b1c2a12bc7108e23039e234c1b588cd10d20d1414f8554800737dc53b8c831932339c3678c1314e62ffc37780eb1c42073c01b88d306d621a41a28003004901b600a8a7f149e38dc01081d314f237dc538859f121e36dc2808d131d3e29f4539837906560e6401d8a7b1d120d941448e0b1d8e368c16b403b94fe29cc53b847d0f421c4453c838f002a2cfc515864f141e00ec4d287e510e60d0407487d703de048413b8374805f29c453f8a79005e0124036885f025e09b4025406d9a262ffc60986cf024a07dc10281d110460084005829d081a29e4538802f00b20d2c6fb8399010629fc00a8501009e339c669830f009229bc077822d193206446db8e9f14e6293c71b806d14de29f41aa8a7280db3b1c705804d1d0e1154061814500e224fc32b888f0f9a039411a404d802a29fc5278e37010601240108db70a02344c53c8567009a19d425a84e300c7039402dc6571bfe0522027c90f0b7e13fa026c01514fe293c71b80210a02344c53c8e9f009e36dc1698dc11b4636aa017ca790f8e29fc53c83790e2229bc077822d1456243c53e8a7314ee0e2c48d8a0f00760c043f28873071e074c23e82330fae068c02d806303aa1b8c11885bf0126027435186d502421fc4062887880430244689802f17fe07dc60986cf024a089441181dd14f2013416f801514fe008453d8a4f1c6e3a246748a710a02368c107806d1bea0e6c0378ec714fa0d9474f8a6f19320a341f7406f94e629f40108a7b051229ba036c02114fa29ec07c8a6e809b29cc53e802114f600bc53881e4804316fc010403d97fe368c1454021812229e453f802105be344c0178bff03ee304c3678125044a208c0ee8015149e38dc6748a7114e6140474f8a7d14de01345368c83007a37d403682891c163b1c0378a6d14e2090c53f8a0d14f2005459f858900ca1e843278187046e0102037ccd3040e0f0c18780b3111e0e6c6d6858b0442195c3e682ad095e38546ff8da3002501b601e8df5009a320c5368c9914de29e401082df1a2600bc5ff81f718261b3c09282251046077400a8a7f149e38dc59f8ce914e2140474f8e8700aa334c10383c3061e02cc447839b1b5a08842c6856700da005453f8a4f1c6e3a1c53c802105be00f46fa8d13005e2ffc0fb8c130d9e0494112882303ba01345388b3f14de015410380b307360f0c6748cd3061e223c6d682210b1a159c5368c8314fa11d42808e9f04fa049c70589190cae24bc6d187cd0b52004c4498dff1d7e38541d9843b090a0a5a036cec71b46004c6ff86b3082a1f340b484b9095d015653689a5048629fc506858900ca1e84327818704c60106323880d05aa1b9a01ec04d190629b464c8a6f14f2008416f8d13005e2ffc0fb8c130d9e0494112882303ba005453f8a4f1c6e2cfc6748a710a023a7c53e80931c1601545398501012629b44d28a6f04862cfc4c68289024e010401e8919033a17bc04d85070fa61e8c0a088f680ab3b1c0368a73071e29b44d28a7d14de090c34c8475141a0acc1bc864f08fa061c02a869b033e180408380a9069a0f741ed851d05d6058a036ccd3040e0f0c07c830f0166223c7438dad042a01e42c585671b46004c21584ef02a605a4145405594da1e8413187a30bda17f2026c02f14e208fc537403f9126096401b86ef1d223a9c08180299d663ad433a895702e100860178a7114de01b464c8a7314fe00542808a4f14ee382c6fb8d13005e2ffc0fb8c130d9e0494112882303ba38dc5238a4119d229c453c8e9f14fa00a401f80211d8e320c0268a7d03ca29ca026ce87009a283c4e68cd30a0a0152026ca7d005e29c453f8a7914e600545278a770042320c0148ec7193229bc23a8e0b1bee344c71b85011d3e01346d1821080db08fc5364055878607f4059888f073636b410a822101060154036890f1c16138c32b83ed1d6a1b1404681190b2a20dc308406d80061c1c12281d680ab) (q (ReplayFast.packedGroup 6 0x216c04786cf1a2601646fa8bff03ee304c0928205193212340b3820b10460e6466980d3081a0d2c16f858d09f23b1c6db8e9f047a0ffc1438e870fbe0b0c06480e51bfe1acc14d85a906e20a5c10f84911d7e224c1558e0b1c2900ce42d85bd0b3e242427c80bb045a1da40438967038a08c40cc8497054e11241c2879b018e24a4166811d06ae09cc30d8151117e1fa4419882506fa1b74294853904be04dc272402f8b7a24244098a7700e629e2012ca01144227fa010c76114ee216c4798a6d0f42162450e8065134a00843ef845101c21c340d180e9086d008653b8a1d0865007e444818b1c16162c0078e9f14fa24bc49f82b710da3a1c2708cf0803b3a7c7498ea71d820a440ec40198692114a00bca7d06ca3a7c18c8461056d00562748a768027072c48d8a0d14a21cfa007ce0b1112062c32b87cd055a02e2000c001000a29e2004c7070cee05c2000c0910001000e38887570c91000653f8a79121e0004536800310be00240248a6f045a283411b80ef047e050c53886e3097a16fc216400994f2000c0008a6d0f8e29c411f8a6e8007344c5ff81f718261b3c0928205000232140fd820b104600846fb888b14da000c011839914e636dc537867319320c9c0728dff0182334c379800b053a10341cd8083009229fc00a850114f23a7c53e823f149e29c46738e37009e1f3415680091d0e003c53982bb088a01ea007cec71c160132001c01514fe29f4539800114da293c71b8bff03ee304c3678125040a32140fd820b0016344c411829d004210346fb839b1b6e140453781df064203941cc8dff010603043e682ad001e344c5ff81f718261b3c0928205000232140fd820b104600846fb8a6d14de0c841cc8a731b6e077c0728dff0182002c14e840d0736020c00a8a7f14fa293c71b87cd055a140453c8e9f00123a1c53f8a0f1a262ffc0fb8c130d9e04941028001190a07ec1058823004237dc5368a6f06420e645398db703be03946ff800b053a10341cd8673193200545278e370a0229e411f8a7119ce11cc25f80331b46000a007ca7b005e0faa004c2891d8e29b422a80ef1c6e007403480a1006d000e06080831d3e006453e4001800229fc00780091b4629e47448a7b0006005459f8a4f03a61f1c71b8a6f004236dc6898bff18261b3c09281f7044a208c444820500160d442068ce914fa0d9453c8a7f10be0f0c0c3890f002a140474f8a7304860364144823f1d8e320c70581fb19e221b41a58dab05ae370410e8959003e005c0b981eb0fe6191a007ca6f001e005453f8a4f1c6e00840008a79046e074c59f8d1317fe07dc60986cf024a00940ee82251046103467482df00060f0c0c38db70a023a7c53e8a7304860a2411f8ec71906222c0fd8cf110da0d2c1c3801319a6092c4478dad01ca09fc70586570f9a00ec6748027193100ee2c684d2804f1b3c6098db717fe12ac33b831e802729fc50687a10c9e1624020400f9a262ffc60986cf024a07dc0008025044a208c0108db714fe29e46d1888900060054537823f19062cfc02a82071b56004c6e0821d03ba10341a58cd31d0e293c71b8ce9141a0b7c1e185011932003c76380271c0206a425540278106159c3678c13004236dc00a85011a2629e474f8a7317fe030420e87cd1d663ad40b48675095e15ac26b400f94fa036412189a5121e26344bc898b0212119c09385bf078e0c4c13e883d022605ec3f481710816192c03a400194de29cc0008a7b14f229fc010805d14ee0e3c00a8a4f1c6e37dc5ff81f718261b3c092820514fa0e2c64181fb0416002c6898823053a10341cd888b001213141b28e891b6e140474f8289031e1e6c7058ec70daa003c19783b709860ea41a28da3029605da00cc41d01f60c24075400194de37dc6898bff03ee304c3678125004e07740108225104610341cd8ce914ee29cc53c8a7f071e00545278e3703a6000c1e18187121e36dc2808e9f14fa090c11f8c83111607ec678886d0732020c00c8365031e0174262828505121e6c36a8e0b1d8e0004007832f09e201ac1d487d70fd200ec03089a506f21e843278a0f101a03a40de823301fe0b440a6825102420c7201dc43f01ca37fc0608e150f9a099c15684af01d6388c469886901b900666fb8d1317fe07dc60986cf024a009c0ee8021044a208c206839b00060f0c6748a7f047e320c0fd8cf110da0e64041888b002a293c71b8db70a023a7c5398e870032334c125888f01ca37fc060803b002a29fc5278e3714ee344c5ff8c130d9e04940fb8027044a208c0108df700060f0c6748a79047e320c0fd8cf110da0e645398db711160064669824b111e03946ff80c10f9a0774206839b01063a1c2b38243134a291c520890f1d3e29f44c689791316042418983c70b7e20f470587e91c2a07fc01f8541015900ee763841d01f63acc75a867501d615ac1928da30e1d00de21284ae803337dc6898bff03ee304c3678125004e07740108225104610341cd8003078633a453c8a7f047e320c0fd8cf110da0e640418015149e38dc74385671b6e0e1c4d28b3f0a023a7c53e87a10c9e283c2ce83a51b4636ac6e080371d8e382c0eb82d70032005c33a860512b2016a01bc243121e263408483130b7e04440a38170804f29dc5398a7914fe0e3c0e98015167e243c53e859f14de009c743818f00ba) (ReplayFast.packedGroup 6 0xaec15f843d0212119c00b82310f66025411485bf09fe009c19f82e9037214fc05380b101aa05c40af86070dfe010c0bf8183008d009e74f8a7714fa00345398a6f0002046c1448a7b14f20b7c6fa8e0b012200fc2188e8709ea0f1415d82bf002a38dc2b38bff03ee1b3c6098125040a320c00d80170f66344c41180590732195c3e688930b5a243c0c981090b7e13fc114807f088632646db82f5092e015c26889430652250470a8da3016d007622885fc802f29dc53e800d14e629bc000811b14da0a2453d8a7905be37d47058091007e10c474384f5078a0aec15f80151c6e159c3678c1317fe334c00b890f0b3e064c0fb8125040a320c00d8c991b6e3a7c3ec86910ab62014673830f041a016c063833f0372094c4bf83990cae1f3444985ad003a08dc0e9836d0f520aa422881ef009500766898057004e250c2ac82a5003a12b470a8da30275016e5ff81f701221b3c6098125040a006c1068a79121e29dc16f859f1c1637d40068db71d3e0114314882504a6373c4bf8da3073219e432b89410f9a385444986ef0b5a19bc05b805b0702040475d8456802b29e44878a6d09f629dc53985bd01be204c479885b09fe01cc00a898d1302192c0a3882080ab38541e987cd1126129c0198297043e013c02a85e9054619ba02fc1f3019236b4122405d80be0dba02dcec1069d0156760845a809f3afc22d404d9b5a0852020cec709bd00ce7638370805b3b1c2b0401b83f6082a007c02d14dd0036537800f001a29e40118a73071e000419884f914fa064c25b801b008200cc048837914561c4453e8a7314a216ec1dc865501ee29b42a8887306c60e2a019c01b000212dc048819314e60e3c19884f906f2167c48787111236283c16480330b7e025453684ff08f61e8423e864f006e07bc30985fd0fae27ac09082fe808329ec1da832d098e07240cb852107f607fa00dc09100360002011c00f14f202440068a6f000229dc00dc1cb06f2243c5158711059203dc00d8a6d03a603d400181a30ce2190c18286910e6a0972006c00f14de02440008a7d14e6012448d8a791456243c2cf800509f2064c0178331096e0e3c01182c9006629b40e989a5069216fc049809509fe1764264804113ae27ac165850b0eca1fa411881ff0f36041c0ea818f001a1b8c03381c101e20c6a020c091121e13fc16481d3069226942cf8a2b12360004539803710ea0624141850b02aa27fc3b2880106b20cb40d38a070f5a1efc464825f0c96014428d403b8592074c1a4890f1456246c2de8a4f102621bc217829902d61cf43fd803703ce23bc0128181140e085c419844d0b3100ce04882c914e60e3c000833109f2167c4878a2b14fa013c05d876901de08fc11889670fb216fc049879b0aa2164436a827903fe0d2443788790fae1fa409881210189008e048859f121e28ac48d8001039604bc11b801b14da074c02589a5006e08cc1a481ef0c8a2904523802304a900be048859f121e28ac48d800114ee072c0978237003629b40e9804b134a00dc119834903de19145208a4704aa008e3e182af02de18ba00fca6d0c8a1f7c53b8343022214d447580e70bc21cd408b401b839613e42cf890f1456013c3b48503047e196c11886610fb215441a4400f801e29e4000802f0122008c27c8e3717fe07dc60986cf024a081464c848d02ce082c5378ec71b6e002c53e8a73032600140448d13064205dc53b8df510460cac536801b061a1c1c33b82df00820c64192839b14f6368c00f4017824a32642468167006629ba007ca79000200bc048802309f238dc5ff81f718261b3c0928205193212340b3820b1d8e002c53e8193011229dc6fa82df000a344c41180410696382c00b8a7d000200bc011809114f200145ff81f718261b3c0928205193212340b3820b1a26208c0058041069613e40c9808914ee0b7c6fa83990b1a162471b8ec71b6e08dc50e8da3081e003c07280d101c6077c31a81d30f42193c386872a802f29ec7448016804700040118a7d007613e4000403b83260222011c09114f200fc024802f1c6e2ffc0fb8c130d9e04941028c99091a059c1058a6f1b6e000474f8a7d14ee37d411b84f90736015402c80231a26074c28f84ed06da064c01d81a310ce21346d188890316013202ac001012200bc53c8a77009213e46fa8e3717fe07dc60986cf024a081464c848d02ce082c5378e9f14fa064c02a8d13072a00ec1cc804c80ab00040c98091005e29e453b804909f20b7c6fa8e3717fe07dc60986cf024a081464c848d02ce082c5378ec71b6e3a7c53e882307321634705840f01ca013402a82b71d0e063c0e283fe807f334c5ff81f718261b3c0928205193212340b3820b14de002c01f80411a260e5401d40558092334c0488a7d1d663ad420f8376809b382c16f8237121e3b1c1ca85bb09da1ecc32a836d0d8a15440d182b710ce3a1c15483b508be207a020c29d081900fe41180d3081900ee10d801b0ce624fc252402f8002064c017803b14fa29ec1c183fe807713e4000402f8002064c01d802f011229f201dc4f9000100de0e98451014900ce4bd86b903e100be0008193005e29dc4798813012224242de8a6f000229f453c842f00e602ac0108a43006500be1c18a7711e602442de8a7d000229bc0178a551486292c53c803314da0f24641890909fe)))) (q (q (ReplayFast.packedGroup 5 0x74c1a4823303de191400c80ff10362084523801f030a106a001c7a1000610d2009ca4105d9002e53b800714de29e4009802e800f000453e801d093629dc53c890f14fa29bc0008007078a002c0c982cf14e6007400b82b5057e10f4004802b021208a43ee844315120e741c4809505d203542f7833f0b7e024453c859f002a08c43a786e30ab6070c35a84a90c3e0f5c1ea40158002002c53e8007078a064c1678a73003a005c15a82bf087a0024015810904521f742218a89073a0e2419f85bf012229e42cf86230c1e187c1d88837118614c2005ca7d0002002c00e849a801702440038a73003a005c53e8001078a29bc11d82b5006a0afc53d8014800f29f40008007003a126a004c24d09a20e7c09c4007800e29bc53d800114e6005c53e818f0525001e2df800114fa001c1e683cb0f35001e0038e3717fe07dc04886cf1826049410280271906006c00580471a26208c14e8a7714da00040c98e0b14f20b7c00b8a6f193237d400e8e9f121e00fc27f8e8700120cec19f879b03aa012c2be8059016610c42b38da306a6195c3e688930b5a00cc14b821f009e1b14014883704550026048890f09fe2ffc0fb86cf18260494102801b0016208c14e8e0b14ee0b7c2cf8df5003a29cc00b831500023a7c53e8271018e339c31480450482094c41b886d0d6a00240598da30c2e16942188353057a010a003ca7714f20b7c7058df517fe07dc04886cf1826049410280271906006c00580471a26208c14e802100b202cc21885bd14da23cc1e4800711d2239400b8a6f1932007453983151d3e037c01f84ff05863a1c0478327009a062c32b829b0b5200cc14b821f009e224c1558e151282368c15e4047800a29e2021c9410ace0152013c017012229dc53c8a7d14de007400080bb00721da404a81930462259c17480c7004d001e0038a7b14de00fe0008a7d002e29cc0c78292800f16fc048803f14da005c53b8a79000d00de11b8036800f0bb44d2859f06e608dc48784ff006e2184040881f00861cec5128731059a1f6449486a30d4a001c41d882905c1010e487859f004e142c33887ad0e5a1ce445d837d0c96014412d403f94ee29e45378017012a024453e801d000202ec0c982e90072259c3b480c70462009e2cf87d9106e011200ec4f90001005e00080170662003453e83c5058d005e53e800d14de29dc00083c5012229cc27a811b14da042414481d314f6064c53c8237002e162432787a1000a1c3450e81cd0e56009c19f857d0039009e53c890f0b3e031c11e8629038e18d437182310d21005e0488a7d001a29dc5398a6f0002046c5368a79121e167c0c984f5078a) (q (ReplayFast.packedGroup 4 0x2c0038001001213d453e846714e60aec1e2809101e629b40e9800306620e3c08a83b90026246c15f843d088604242de8a4f102606340c9876f045229e41648077085204f42cf886f0692076c1b486ab004a16444008a07031211344d782ee80170e242df84b7031a064c3b7822914f20b2409e859f069201f40058231001a29cc1c7885f06821f5c0ea8174801b1a1c3f481ff0f3607542f781a3035e11dc1ad400b885229e400880530b210026000800314e629f4006833700120f343cd4009800629f40068a6f001203e453d4009800e246c5398001001a29bc53c8a2b0122167c27c800314fa002423a833705660cc425b81930f76128c2658015000229f4001800714e6003453c8091066e002c536803a802b25dc124809306fe16fc01c879b01f2041c05d80d5069a29b404d89a5002208c4054827502c20be43e5809905610046307801113be27c428c8151023900463308765089627740bc400b812a02ec008819a8007002c0018a6f002729cc53d828914f9000e005804914ee001c50981cb14de008c53c8a2b039a004c536800314ee22f409a83ac800716fc001401394e6000453e800b14f603b4149400b94de29dc005800114fa119c1e28a7301e629b40038013134a246c0868a79145602442cf8a0d025e072c48782370096) (ReplayFast.packedGroup 3 0x4940fb8d1303ba081436f8823000e000427c8a6f14e2068453e849d048638dc06c8c9909aa33a474f8cd300b20f0c05f80cd0ed2017400780b3111e039c1408a6d19063a1c02685e9072e062c02f838d1282159c35985a90f9a224c027802d052e010401e8ebb0aba2162005c00114fa000c53884f909aa06843b783cd07961e6a004c1a1037e08f2003c003000e00045388a7d09aa13aa003c00709f20002003c001000629c453e8007096e0cc43dd83cd07961e6a003ca770e29000e53780070002002427a8a7d08ce29cc15d83c5012203cc53683b90026246c15f843d088e110c084828900060cc41c7811503a6))) (q (ReplayFast.packedGroup 2 0x40018a71034229f4537824301b213540f484f90022000c005800714ee000427c8a6f14e2090c1bc803714da03bc46d401180120cf4407800c801f29dc50e8589000629c400081a114fa036426a824303d213e44f681ab14da03bc46d400d820e26143714007801629dc16f8df500062ffc04886cf1826) (q (ReplayFast.packedGroup 1 0x453e8a7b000629c40dd88150a41001653c800514fa000c5388a6f01b2000426a81a1048613e40f4800b000e00440078009067a0cec0064011800e) (ReplayFast.packedGroup 0 0x22c0028001000629f41e28030800b000427c8a6f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400000900000004000a000000000000000084000000820000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400000900000004000a000000000000000084000000820000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400000900000004000a000000000000000084000000820000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 59, 86, 91, 157, 159, 174, 204, 207, 230, 235] 0x8400000900000004000a000000000000000084000000820000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
