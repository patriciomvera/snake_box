import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1a214427811) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21d432835) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1a632c61883)) (.fork (leaf 0xd619c32863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x4f01e)) (.fork (leaf 0x1422644b889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19623c45883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822844f821) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e62d459893)) (.fork (leaf 0x1aa1642a845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x104a07) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744681d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d81d) (leaf 0x128820))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16625449883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f63ac5d8ab)) (leaf 0x1762bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e22c4578a9)) (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d236464889)) (.fork (leaf 0xea19431825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f22e45b839)) (.fork (leaf 0x109159) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4888f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b435865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da394668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc217c2d81f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1aa2744c895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb1d5c2b6)) (leaf 0x1622b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xb615429843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf21642b819) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2b44688b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61b43582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1b235c2c857)) (.fork (leaf 0x14e29451883) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043f879) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e234466851)) (.fork (leaf 0xde1a433847) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15a29416825)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c437851) (leaf 0x1378be))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1b235c6a8d3)) (leaf 0x1d62bc558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1622b448831)) (.fork (leaf 0xaa14c22815) (leaf 0xc658523e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d638c658ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3346584d)) (.fork (leaf 0xea1a432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1341680d)) (.fork (leaf 0x17a2844e88d) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1762cc5583b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224446889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1942682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1be35c4f897)) (leaf 0x1722a453889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16e2cc53837)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c4768b1)) (.fork (leaf 0x19224444809) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3646a895)) (.fork (leaf 0xd219c32849) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822844f89d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xbe15c2781f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb5d64234)) (leaf 0x17e2c4578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xb615c2a853) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea39452865)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac32863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x6a054)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b819) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15a2444688b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a432829) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1c22844e891) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1aa1d42e855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233464851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d84d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1a625c49883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b23544c859)) (.fork (leaf 0x10a16f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63cc5d8b3)) (leaf 0x1d62b4558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e22c457891)) (.fork (leaf 0x1a61cc2d853) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1021e43a859) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a2334658c5)) (.fork (leaf 0xea1b434865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x13a26c4681d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf61742d84b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21b43282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1da3345688d)) (leaf 0x16e2bc548a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x123896))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de3ac5786f)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235469895)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe17c2d857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11a804)) (leaf 0x17a2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1622bc56891)) (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1181e9)) (.fork (leaf 0xfe1dc33837) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10613f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17627c4e89b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642a849) (leaf 0x12689c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xde1ac33863)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122814))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x2022043c871) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c31827) (leaf 0x131832))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x620bc1682b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2744a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc728e3)) (leaf 0x1d62bc5582b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1aa15429815) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7a0d40e815)) (.fork (leaf 0x13a2544681d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2dc578a7)) (leaf 0x1722c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x16e29c4b837)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63d4798e3)) (.fork (leaf 0x11e23445883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021842e821) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x85)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb7d68236)) (leaf 0x1de2fc588af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de2fc5782f)) (.fork (leaf 0x2a0340380600a213024010) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da39452865)) (.fork (leaf 0xfa1d432835) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xce19431843) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6604c)) (.fork (leaf 0x1b22644b889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b855) (leaf 0x12581a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844e899) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1762dc59893)) (.fork (leaf 0x1aa1642a815) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c2344668c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13625c49883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23646a899)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822c457891)) (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021e43b839) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d63346588b)) (.fork (leaf 0xca18c22825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a81d) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722d44c839)) (.fork (leaf 0xba16c2984b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e23c4580f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee35c63857)) (.fork (leaf 0xda1ac3282d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2b44e88d)) (leaf 0x15e2a4538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1ae15c29847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc217c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb2d5e2ba)) (leaf 0x1622b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc568a9)) (.fork (leaf 0xb615429813) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239454869)) (.fork (leaf 0xee1cc33837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1aa33462845)) (.fork (leaf 0xe619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b21642b819) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2744888d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c63857)) (.fork (leaf 0x1d61ec3786b) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd219c32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2d459835)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2022043e879) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1bc33863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xde19c17827)) (.fork (leaf 0x14227c4d88f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c436851) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16e2d4598a3)) (.fork (leaf 0xea15429815) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d638c5586b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3746688d)) (.fork (leaf 0x1ca1d434865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10a139) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1a224446889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x14227c4e89b)) (leaf 0x1622a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19226444809) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235462895)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e821) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x2023045e8b9)) (.fork (leaf 0x10aa13) (leaf 0x12b826))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238460881)) (.fork (leaf 0x16e27c4b893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6d66234)) (leaf 0x1622bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xe615c2a853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21dc33857) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619431823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x79072)) (.fork (leaf 0x1722844c889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61b435863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844e821) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1aa15422815) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c234466851)) (.fork (leaf 0xde1a433863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7a0d416825)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1a626c49883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c43786d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3946a8c5)) (leaf 0x1d62b45588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1642a853) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e434859) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1a432825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744d81d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf616c2984b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b43284d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x17a2d44e895)) (leaf 0x16e2bc53827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c4778d1)) (.fork (leaf 0x13224444809) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4e899) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f460881)) (.fork (leaf 0x16e2644b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1622bc56831)) (.fork (leaf 0xb615c29813) (leaf 0x11e80c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b234464889)) (.fork (leaf 0xda19431845) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d88b) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc54839)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2444788b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110619430))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xb215c29817) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x20220438841) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635469893)) (.fork (leaf 0xde19c23827) (leaf 0x105603262))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc217c2d857) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1aa25449815) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec5588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xba1642a815) (leaf 0x120810))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2744a81d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21742d855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da3ac568ab)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63d4798b3)) (.fork (leaf 0x13623c45883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea35462855)) (.fork (leaf 0x1d21e434867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842c821) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x87)) (.fork (leaf 0x16e27c4b817) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39471865)) (.fork (leaf 0x1ea1d439865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb8d6a236)) (leaf 0x1de2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2bc4782f)) (.fork (leaf 0xc214426849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d432855) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c32863) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5b036)) (.fork (leaf 0x1722644b889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xb215c2a819) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19626c45883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1c22844f821) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1762dc598a3)) (.fork (leaf 0x1aa1d42c855) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021f43685d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x130830))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a625449883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1722dc5a8b3)) (leaf 0x15e2b45588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622bc54831)) (.fork (leaf 0xe615c29813) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x106a0b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12222408809)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722d454839)) (.fork (leaf 0xf617c2e85b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd259d338))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14622c41803) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc217c2b84f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb255d2b8)) (leaf 0x17a2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xe616c2a853) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239464869)) (.fork (leaf 0xee1cc33857) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21e42c857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x20238440861)) (.fork (leaf 0x16629451883) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1171b3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043f841) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233448851)) (.fork (leaf 0xde1a433827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1941a825)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba1542681d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x16a2644a893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c437831) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762bc5588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 24 1 5 (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa15429845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3346288d)) (.fork (leaf 0xea1a432825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2844e81d) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x105139) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224446889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1da1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee35c5b897)) (leaf 0x1d22a453889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15226444809) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xd219c32829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f89d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x118a2f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c460881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb6565234)) (leaf 0x1622bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xae15429843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ea1d432835) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x19a31461845)) (.fork (leaf 0xd619431843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x6d05a)) (.fork (leaf 0x1b22644a889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21842c857) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19a2444688b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227448821) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62dc59893)) (.fork (leaf 0x1aa1742a815) (leaf 0x121812))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c234466891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xba16c2681d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16626c49883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x10c16f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ba354668c5)) (leaf 0x1d62ec568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1622bc48831)) (.fork (leaf 0xb215429815) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021e43a839) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba344668cb)) (.fork (leaf 0xda1a432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f62f45d83b)) (.fork (leaf 0xf617c2d84b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14224447889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x17e2bc4f88f)) (leaf 0x16e2bc538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722dc53897)) (.fork (leaf 0x1ae15c29817) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023c4778e9)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba35469855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17e2dc5783f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2644b893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb4561234)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e22c4578ad)) (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x104131) (leaf 0x1de3b4758e3)) (.fork (leaf 0xee19c2b837) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b232462889)) (.fork (leaf 0xea1b432863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x10b13f) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d893) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642a849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744680d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17a2e45a835)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2022043c861) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1bc33827) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13e26c4781f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1822fc5b8af)) (.fork (leaf 0x10815d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc758e3)) (leaf 0x1d62ec558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1762d459893)) (.fork (leaf 0xea1742c855) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1b432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xba1540e815)) (.fork (leaf 0x17a2744a81d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1622bc568ab)) (leaf 0x1d22e454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63d4798d3)) (.fork (leaf 0x19623445883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea35462895)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xee19c2b847)) (.fork (leaf 0x14227c4c821) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x202304588a1)) (.fork (leaf 0x1021842c851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e63ac71863)) (.fork (leaf 0xea1cc32835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb8569236)) (leaf 0x1de2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de2bc4782f)) (.fork (leaf 0x107151) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0xea1942a835) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xce19431823) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6704e)) (.fork (leaf 0x1422644a889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x13a2444688b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba16c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1aa1742a845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e2344668c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646a859)) (.fork (leaf 0x108a0f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762b4558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(bitC h 39 0 3 (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822c457831)) (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021e43a869) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca19431825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x15222414809)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2ec5983b)) (.fork (leaf 0xf61742d853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ba3344e88d)) (leaf 0x16e2a4538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xee15c29817) (leaf 0x123816))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b2354698c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17e2dc5789f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744a815) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846f8a1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb355f2bc)) (leaf 0x17a2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822c4578ad)) (.fork (leaf 0x1a616c2a853) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0xfe1dc33857) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae324638c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d88b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1822e45b899)) (.fork (leaf 0xc21642a849) (leaf 0x12681c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2022043e841) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde19c31847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x103145) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4b81f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16a2744a893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c436831) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1da3ac728e3)) (leaf 0x1d62bc5588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63ac658ab)) (.fork (leaf 0xf61cc2d83b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd219422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2744a88d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16228448889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x17e2ec4f89b)) (leaf 0x1722a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x124818))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1922a444809) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f899) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023045e8b1)) (.fork (leaf 0x1021842e859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11b806)) (leaf 0x1de2c4578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xae15429813) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf21dc33837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2744688b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61b43584b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1b23542c855)) (.fork (leaf 0x1c22844e821) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62ec59893)) (.fork (leaf 0x1aa1d42a815) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e234466891)) (.fork (leaf 0xee1bc34867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742d81d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1a62cc49883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23746689d)) (.fork (leaf 0x1021c437869) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1da3ac668cb)) (leaf 0x1762bc558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1622b454831)) (.fork (leaf 0xea1742a853) (leaf 0x11f88e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1021e42c839) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca1b434865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744a88d) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224447889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ba3544e895)) (leaf 0x1622a453889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2dc59837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023c4768d1)) (.fork (leaf 0x15224444809) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21a433865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xbe16c2781f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023e470881)) (.fork (leaf 0x16e27c4c897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5563234)) (leaf 0x1622bc558a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822c4578a9)) (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1b432863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722dc4c839)) (.fork (leaf 0x102159) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2444788b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21b435865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea2e45a895)) (.fork (leaf 0xee1642b817) (leaf 0xd159b244))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x20220430841) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635469853)) (.fork (leaf 0xee19c23827) (leaf 0x105e04262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822fc5789f)) (.fork (leaf 0xc217c2d84f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16a2744c895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61dc39863) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb155b2b4)) (leaf 0x17a2b45582d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1742c855) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x102a03) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda19422825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742d84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13625449883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646a859)) (.fork (leaf 0xde19c2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de3ac578ab)) (leaf 0x15e2b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15623c45883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba16c2684b)) (.fork (leaf 0x14227c48821) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x18e31461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4e01c)) (.fork (leaf 0x13225c4a889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239462865)) (.fork (leaf 0xf21d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb956b236)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f2454f4333961612cc5c384ae86633a0c74c432d9dde06a4778432b9eda0caa18bc3171eed0cae18b8f74863f0c7c584432989e62c1a193c5f116ce179a192c76517561d9a191c7150da10c862588b0a863f11545bb8456863b290c5ed8a4086373c842ba8f2286333d843048f62862f3dc40d88f72861b2c043fd87f906190c46427884d03150bf64b182fc861f2b5c573430d8ebe2ed43b042f785ee2bfa180cb8909610bf64b0818a85f712bc58542f78e922ed43a342f189662c2a177cabf15862c6214acd95052a365a16fc409096d0abe1578b0885972c1c1618b7907bd0b0e1f18b06858306c431842bf89de2c1a15ec38b070a062204bc0970dd22c2215dc197107e1e6c3ca42b9961a20fc5598a96856f087416d42b5890611fc0c642b38a0617ca158c74d15fd0a964d682a4855f06144c282a59362063a151c75115fd0a8608d811d031909de4aa8959031509d6581828316ae09fa0c2cb09130206144c24273882a10440c4427187d20fbc0c6426b9f263e8a0f6c1ed1bed09a60f68df484cf07b46f9426583da37c2130c1ed1bdd06fe0df8d0e84bb06fc6864259837e342a125c1bf1a1109260df8d06839b07346804245839a33fa121c1cd19f909060e68cfa847f073467c41dd83ba338a11ec1dd19c108ee0ee8cde8473077466e423783ba336a116c00b19a5079e0f38c808437079c63f421983ce31f2102c1e718f5051e0a38c6083c30784628420183c2313a0f1c1e31885072e0f18c40838330cc0e081cb184907ee0e08c2083f3133458541f7960202b4278810e83eb10740c441f386d60f6a0f8c079031107be0888b0083db37ac0008dec83d72c04087802b022507a64fb89f90315079662c8c5b01331b9c04c8b0883bf02c458141dd99ae065c66c41cd99ea33dc0bcc179160507166728b5119cd069e68881a71a2506fe68181a11a0906d66618cc1192e2d2464c400b990a002c0ea81e7197a06d46388c811922002c0f38147197a06d465f8ca5194e325c64c8c8d18fe07a463741b5995e32b46338b4518d1002e0f581ed03ce320c0ea8c7503ca31940f08c5703be06fc0e281cd03ba06d40058fa11f3e2f9a005c00b17e906d60da8c0283bb077460641cd839a306a0e2c1c5185506fe0df8c3a83bf077c62441ed990a32520f5c1e703aa051c6548cab192e32646428c91190231cc0f4cc6118b22cf462d41c18382303c0c88c108383070460941e798ee067463c41d5828e0794631414783ce07a40ea81cb038230d461b8c2f1846309460f8c13028e30420f4c1e31889079e0f08c5283cb07940f181df188d07960f08c5483c730f40018c3e83c3312c0c98c4c83bf06fc0ea8c38837f07140df8c28838b07340e28c18839b07740e68c0a83bb07740ef8f9f1f3a2f920efc00b17e507760da8c0083ab06fc0e58c26837f07140df8c16838b07340e28c08839b07340ea8f9d1f362f8a0eac00b17e107360da8bfe839706fc0e08c14837f07140df8c06838b07140e58f9b1f322f820e5c00b17dd07160da8bfc838306fc60281c1038a3e5c7ca8bdc838b002c5f541c1836a2fe20dfc1bf03823e647cb8bde8383002c5f641bf97f606d657d8bf680172bdc5f4400980122e8c00541b380122e8400541b180122e7c00541af80122e7400541a980122e4c005400780122dcc0054005800a2ca400341a1800a2c9c003419d800a2c940034003800a2c8c003400180022c84001419780022c7c001419380022c74001419180022c6c001418f95fa2be458a418d95f62bdc589418b95f22bf4588418995ee2bec5874187923a001a0c2c91b000d060e47f8002830323ec005417f8f6a001a0bec7af000d05ee3c9800282e71c2c003416b8e02001a0abc6cb00050556363800282a31b04001414f8d6e001a0a6c6b5000d052e356800682931aac00341478cf2000a0a2c0070cee00120a1c0070cea00120a0c0070ce60012094c0070ce20012086c0070cde0012085c0070cda0012084c0030cd60002082c0030cd20002081c0030cce0002080c0030cca000207fc0030cc6000207ec0030cc2000207dc0090cbe002a07cc0090cba002a07bc0090cb2002a07ac0090cae002a073c0090caa002a072c0090ca6002a071c0090ca2002a070c64b0011037e323800881b718bc00440d98c4e002206bc5d3001103562e7800881a7173400440cf89fa0022066c4f70011032e1c0800481930dfc00240c786fa0012062c37b0009030e1bc800481830ddc00240bf86e6001205ec371000902ee1b7800481730cf400040b78646002205ac321001102ce0c88004815f063c00240a3831a001204dc1890009020e0c3800480fb0614002407b8306001203cc14f000101de0a5800080eb033c0024073819a0012038c0cb000901be064800480db031c002406b818a0012034c0c30009019e060800480cb02fc0024063817a0012030c0790001017e038800480bb01bc002405b80da001202cc06b0009015e0348004809b019c002404780ca0012016c063000900ae03080048053017c0024027805a0002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10b427245f583261b5436845f19616107c27584da8bdf2c2c26184de88bb29142e08b0682a7065c283815d02a50f260c9845c878f064c38a845c82c30a240b083c9078d117e0c8845e870329a41c0856a8bdb064c055807e8bd7064c1d945e983260224207807e861f0024187437b95fe1c6c1bd45d985ce0ada2bbc823041a330c660877b0eea13dc09a8afe835f16dc0d7857707ea17622f3c47516f611da239c06500e611ca151caff0e962ebc1514115818203242a3411182220452068c19d01a1178e2f78b0c8bc3179c58645dd8be22c32229c4531611176e0008904836306c456841b383661912076c0ed15fd12de25b8b0a896b12d458545d78e922bfa2eac74715fd174e3a58afe8ba3067438945cf930e2c222e6c98316110d0600083408b97261458445c980061af22e3c9411609171649f8b048b87065c0a9445588aa2c2222cc459161113fe0d484fe8b77064c03f40f181e22bfa074c0e915fd03ae0758afe81df03bc57f43bb87762c122d9c191005d0ee61dc8b04870700141c14195834206522d5c1af0bb10cbe0cb879484fb09f4581427f84fe2c0a13dc27b1605001e003832e85030a0458143dd87ba2c1a1e1c3c316090f061e08b04877b0ef458245a7926e2c122d0c9391609167e0d98ae287cb0f9458343db87b62c1a2ccca991619165654e8b0c8b270024573458d952a2c322c4ca9f1619161e54d8b0c8b072a5c586410f821e2c022c0c5e9161915fe3b28b008af7064c36845798ed22c022aec75f1601156e3b38b008a7b1d84580423b8ec62c0210cc0090c9d078e11d8219199633346618cc1036a14f410c8ccb036a33046618ccd0eea32bc6598c9d190a078a29ecaff024632b46598c9d190a078a10cc2190a7a156c10c8c8503c6327c643820508da079410081cb094607ec60e8b2f183d156e10c8c99193a32140f1453d992e327464281e28a730874299c30505b914c626882f08a5f350c40e8d448227044c580452d95fe0484075452b937a271458c4529948a2f3c51e44a3894630c218cc3191ecd146618c8f648433086465c41e583ca3172236c46d18d51456582803d00be0ef2289c387160d14467a185c11e89143e1298b5304ad14362de85b7162d142e48989888a13397c1f88e6088cb064c20a846489fb3ac44d98eb289f707ac0c644f9960a0eec06083bc89ef20ac10a818f09eb00140c644f39ba20c246e744e99b4a36246c044e5937e2c62257c4af16150efe1df8b0489c32c141e18b2d077d137e20484b489b712d45bf84ae88272c1c1c384ef082513661a786070a8513364d789ab163112f61a585710a8d12e657f80f1165a03b2259cb03015a186c13c44b192ae2c22203cb03050e0a02184c3091605100617482d4864f0c9c58643e1834a0b52116c3e1160d07763ed87dd031507562df8406839b064434241c58fae1f440c541bf890211f458b41479cbe1004730400b838a12c40df81cd03c233cc0ee800b190a051c646822d036a3282005c22d036a07546528cbb00163352258c1a71a3907166978d2d0962071468f44b183c233bc122825d047b069c68d41e1847a12c410c8cbb03c2075465344b199a2086465b8cad195e333c6618b4b198108660f08ca3190a078e0e08c8883c307040a38c8e8383086425884b303c2078c25181c08967079462f44b188da31b2251c4a3160230bc3538c2c894730b402a8c2e894337740038dde893f385c0028e18893b2c1c7128b0b0732389a194cee306523b9224dcf39071e3cea18cc3191ec617f47b0431986322c3210dcf8303663e120f3cf8b00123e320eac1471926079c23681d518e1051e10d849b03ca051a24dc46d18dd079662c81e515fe025462d436d9c160db4704427984f22c0a236cc6703be31a2234ccc11986119e3c58787031d1196045807e88c727444e58b1888c300041c683450681117e38b868d0d0911764ae86d90da1116e0bc81df04f1115e38a87170315114679085791e45113e584844917a6261a224c97f1611111e10b8b1682fb20240be880c887f2c0c30d83a708772c0c1d2842f814a06321d3cb0302e20e9a216ceb11d660cf44e38b0888532c244ae815114fe2602213cb0d152a2f4c54e41f5883207d2141c2831605109651f8bbf148d108e2f68b0c884323943af4413960e09c40c6840d80920b2a05fc46f017e11d2203c36b0ac110164f789f103150f9e58384f1009e0f6a0b5cb010ec605ac1f1c76f031d0f7e58584ef09650f663a78afe87932cfc12a43c78512058412b43b582ea09e21d9c22100fd0ec62828545075f15c42b9818c875b25244a9818e87572c244c28bcd130d05ae580876302d61d7a1d4c98116110e9e1448280874b09e413f807d07470a2c0c643a1812603a21cfc9c31392063a1ceca51124628fa1cdc251167209521c7c5b314b62c121c2c57302c6151a1c0c36b160d0dfe0d0857302c608340ca405580aa2c1a1bec363091e11c214fcd95053e365a1bdc6d90e910c667b08f6306322ad4584437990222eac4074377924627dc51f437587be2c1a1b9cd491abd0dc66ca828f1b2d045608a8b0086df2624584435d82a205ec0c543578c02095219dc94506750d567a681af1e9d0cfe5b482d4867b3ac42428eb286771dcc4f54117822e2c0219cc18f066f243c4c4411196022d0408843359532)) (q (ReplayFast.packedGroup 6 0x1c4e5858395095f139c257471187ee0632387c815031d1c3618d8f268deb024c37a46038b5e2c5a0f2c603036507067488ea51d7106d60e081b503c91c2e10d804103951c2673487079c7a394a239c0ed01d211cc026818c811f2c240478483063d081e6a182071a891c1675884951d651c0e01c86968e03186c1b5846f172211ea364c1e90d911bfe0bc85688c3f187c30a83368ad315945bc85688dfb2c04056810e8df702341d746f99a8620ac6a246f582ce093a376c9f70dd90e7e758839f1d651bce09b818c8b5716a42d546ef94b228fa0b9c36f02e60ea2376c9070bb51bae306856f0ac91ba61cb839303111b9e117823103111b7e112822703111b7605080d08daf350c4118d448d7f3c5418d86591e323c9c35f46d39bf20d4c6fd46cf9dae135c76c46cd9bf20d446fd46bd8ade1af219bc58717b6166209dc9c3066d025e04b86e501d104d66618cc1026a04ec0c646cb865e062a364c18b0f2e0cba363cea91d791b1604085ba833701440cd46c381aa2c5a360c4c706411afe1968269062e146411e832b04b91af62b68b168d772c2c25a8b8106411ae66b98d888d6f1b6c2bd46b58dae15ea345c2d316b60b620e6c68b039908ee2bc8bb1047505365828a51122616840a685c686732c2415782a50dc60ce21ecc6950ede0f62359c2a5031e243c2e746b196021db4378857e8d5f2c244898abd07511ab657f89d30d322bfc37288d10bad1aae3ec840085c70b8c17c82d88d3b231434e46a996020c14087467983161a340e64233846619e2352c8c10d3b1f0445d469783a62d3c0ec445996120d3423f8458827b04fc09e8b168d231a3c0e6468d8fa61f3c0c5468986060b72343c5070a0a062228bc9fb0a2e2c322f5c41d0bd50ef61de8b7507811a16581828b014a09f22fac6eb0be9026604c8afe87432bfc17983a089b3059c2d8834f09b22e542a0419b8066066c2d9468386d20d02340caff05e6021c074467f960a00dc33d467d868e0d020ffc1ff0406063233dcb05069e16c41dd467986060ba40cc82dc8bd702ac04385ea8cef2c3455789ed0b0519d638f857a89af135c4ea8b088ce7024c584467193e627d40c5435186a22454582466f9d7a3afc19e8ea50cdb3a1c748466b92920fc61f88b048cd315bc306856a8ccf2bfc0788b3b01d5199630d81750ac1198e7468ea68cc33a3475046279cca39ea311ce391c9d128671c8e54893b128424e46099b3636ba2ffcd9b1b6917f62368d8489e735bc6c2449f9ade362a124c2491abd069e0d38d3a86db348c69d4261834e34d2120cd231a69080610084f31ccd0806100849f1ca108061b6820104820984700436d86da38ea100c4f70402188c6e344f7894618246d844a3893617fc6ce449b88da17f46c3446d88da128c6b8446d8492126c6b04249847e09246a5423f834e08fc69b41a7846e069c692402f801e00340c8804f057a00ba19dc9cf03520cea03fc193011208c403f43559046083427b432392c61b5c0c988410dee0c8a135c8f310a507060e0862683cb070465981e508da332211bc1c1046e09ac65a431986aa0c62196c32d0631197e78f8f2c8cbb3c74796465b9e3e3caa32ccf1d1e55195e7828f128cab3c1478846539da6099a328ceaf1d85193e7568ec28c9b3abc760464b9d5a3b02324ce831d35191e72d8e708c8b397473846439cba39ca320c2591c8907b66dd81ec8c7f36f40f646319b22369a317cd931b5118b66b38d7a8c5735a46be400b8016355a314c00b1aa9189e65982368383189c0e08c8a8c4f321c64f41e79ef6079a12ecf7903cd09167bd8f7e847b3de47bf41e183c234fa0fdc1e11a79002e0f0800b1a81078e0fd8d2683c3189c11e825d048a078c0f08cf08c4f07ec695462583f634a20f3cf7d03cd0c5e7b7831686333d7418c45199eb214621aacf3706a90cb679a835484d33ccc13442679dc2099a132cedf04c90ca676e832d06523ba2196c32d1de913ce726849f86da38da12cce0704b1092e702824a8487380c121449d9bfe09021b6c261093a127c6fe836d1c19127e24f8e1a893b127471441ed9b9a07b211ccdcb047108166e482048943371410042618c4609842508dc309e6374a250c4a11bc1188e6d686099b3217fe6c185fd9ada128e6ae849b9a8e0926699823f834e348211bccc703c9069e23681a7049208fc6748cc5046d069e0d38d1488db32c4135cc871935072e60f81ca843730740e541e784d6079c10d8f8883cf079c7c8426b84d611b410d8f8688db079c7c7435586aa3d2c24d8f4086ab0d547aa426984d23d2424d8f3e84d30d547a9426784ce0ca47764267865a3be2132c26506523baa132c32d1ded096612c826506da3852132c49f1c45096624e8e308497092c12c836d1c25096624f8e208497127471742438486092c1b68e108497127c70f4243893a38b2120c24104860db47074243893e3872120c49d1c5507b60f6824109e6376a120c4a11bd108e6134823909e6376211cc4a11bcd0816133820509e6375a102c4a11bc90806132820109e63752100c4a11bc507ee0fd825903c633b412141fb834e34620f2c1e50496090411c8cea83cb069c68b41cb840a11b40f28201039607ec25145f99db207e476b42bf924e0afc17d43a5874a2c0a1d9c193014e0eca2fbc2e502ce0952272ceb11d66) (q (ReplayFast.packedGroup 6 0x90a0f1c1e31aa11b360f08d528caf1e9c32b43298f4e3c3a12cc3291d6a3b32125c24b0d9a096472347a98496390a2edc24b1c810ca619487a884cb3b4413244e5867a2c241cf8829104a13922e0c5c1160d041608285da8dbb008436e47958e321e52422c4e716150d1e1c98411068d0c3e533830e82d704340b54843960e0dac2e085608e2f2c2c2738387096d1bb649186ec8d571f5435542338c6e08ca33ac83b0db619d233ec50506d219f22bec9250e2d117e351845e88a33c8479184510af91e0e3c18b08907308c420e85ec88c3141420c836908c10ef61de8b0486db18941b64337866e2c32089cb010142044a41bc4090e5d203e4078b02906b2acc2c34833907a160a418cecf04c920be58689f90571014602885b2903727b45578588902f255c586479f8f3e0cba38bc6a30e2d204e19b8b0c901f0c1413a480b96020c1427781128bf317e432a480787f60ffc58b423f847e1b3c1b982071a61045e5808113166a045a129c06300ce094a402ceb910071ea47658328900301bc03a82528fff01ac03882528ff7008400c8b03060a0e92387c8190e1d178e010801f1986330409a812515fe1dcc580459f9572167a1ffce5f07fe39822edc405121a176a1fdce611cbe0fec58343ff87fe2c1a2c0cb0d0b022e2c2f146398c722c2a3fcc1d91662075a3fac57302e215a23f7cb01060a044a3f5c19f03460622077c0ef15fd0e661cc8b068fd31af40998139075d1f9e063818c8fcb093c03682548fc736246cf46bf95fe326435f47e1805603aa187c8f1061d0a7e14b818c852b0a7c14a8b168dbb0a8436e43a385120e8a3efca6514ce1332192c32516011f0e2d981888afb15f458b445f8f86117a1dacb030c360ed23c6cd950f1a365a109c20f04262c5a28ac4f90a2a06323e7c7a71e191f36370818e8f9324340c547c1869a06323dfc0490221026646186e50bad025604a80988f7b2c0c1408b4104f91eee0ad87b985e6093a3dbc20f042606fa2e3c1ef00ca043a20bcb01022604440508049075d061e58584c7082e1aea0a6cb05122629442e3814d030e063a339c4d705ce1d8c07989d30ce51cc6074806b01d5085620484e70e6108366a18d45041a08540c647b589e21ece056846e87c71db41f1409b83a2026c0e94747960a0d241e1411f823e048458b416d82da170a065c0cb03191a9647286a48bd302ac2f4421b9e2a1964196831704363c6479382690a320cac56e87468f6315c43d7c34b0a811eb6038806b04991ca60b38725806e1c2e0d181d08d7f06d411b81231959194e58582730afd0c8658584cb0a260c82320c1a1031d14465848ab30e51098658487250b9909262888d3115fe1c2c64c826106e61cdc124421b84361afa2fcc5f90ca50ca62fc83288c4b1444312449d8d9a1272121c6cd0485092e366824a83f71b3432041e38a2207ea0e5c51103c5069e0e58511034d078628881e08bfb14440e585fc893714440e5849a8403072c28886cd040239ea3d5c1cb0a22098227bc511039613da251c1cb0a22128c6d746cf8a22072c124423f8a22072c11f42378a22072c11b41b58a22072c0da446d8a22072c2368d8a8c5b002c316462b801618aa196c21b06590c6610d831884d3086c13446578d9e195a32ac6cf0ca909962fc826484cf17e476a82668f531b3c78047a78d9e3c0a1a9c9db0b3d0d461a8835316111e9657f811d007203c238dc71b0e3a07a23cec1750b851e6e18285d88b2316441c7831c8f2f06240fa836908dd1e564618784835b074402b81d6835706ac0d681888f2716441c7831c8f232c240c58781120e0ea238bc7170fae1a423c7c3711b4505ae58081290d4205aa3c6c8a51146063a3c4c4e705f51e1647287d5117503be0778b2b01d91e0e2e68bcb0b951e064ad895d03150c7e5848409056a0c7a3bccb05006a0ef2248c48909222c5a3bbcb0507de00ec1e04391871a0e440c444df9616131c26f4775833e100226dc4db16151dce6618775198107065848e89067a07023b5c8e510251da61f583ed162d1d9e138836107c91d96049809507511d8e57f80eb167203ba3b0c08d0516095a1d0caff007e134c1d046f58c0e1bd211ac83d160608d418182da8ebf392c5838e6d1cde1d6628487579ca61d467198e3c85bf2c2c26382de8e9f39a473585091c66188a3a6c21b1e361c3432f831904d21d2e18b851906561d1a369c4cb06030c04178462994a2291a005c5110c52002c1038d30801707ec00546cf9df6145c77e451199ca05a4673421b8a222c1a0e5c6cf03961c2c57f869b04351b3e582821b0086072a366c6cd0da62c222fcced91dae1d242fc86cf16091d2626a8afe8e8f3e040f346b38d662c223a2c5610aca038435e474183461b0239fc1a50b3b16e42ce473b95fe0ba401980e88e6f14bc68f47338346053a022cb090dc627242244031808a00c42d94459811e11640c641239986048c6604731898e12ea397c36b09ce11e2360c04f029d174e1b38b06829f00cc2d9414b8296053c29e457f8d822c2a0a4c57f029215721eccaff0ede1a541ec8bad0ba51cae3b8877316310f661ec8afe8e532c241a886e507511c965d7836e8d93139c5834347868e0d9a362c18b038a1e94364436786ce0d0226ac6c513ba135458246c593b22c2204fc09f0d891c8e3bc87771631) (ReplayFast.packedGroup 6 0x180414685f686cb0d941a043c983be0f2237dc70912210f0e1e18b31078113de27b849c85ff059c02b427b960602b4581888105fe09ea353c76315fe00e437d80ee86030c0458545199d263a9435385191d711bce09886f28beb1c7c2fa494f8836132c25d494d815a043a2d9c0350b65252e17385389293062c4a3c6f70ce9250e2848e329283133c58b46278c46189a49fc9b10f0524f658284cb077522be26e88ae90672c345598832910b2b6c442493b800a0f8a49cc0a103190a8e349876f054511264898448924f34c449347099c962c1c5828e350a121c22493c7ab124d1abe37286ae8b43274c48985a0926f1c140c689299d62123c759492786e61cdc11f474f9c962c1c71f8e530e9d164e4f085929057244c1d44621904620ac0c746158c4218542c442a99b2a0aa46cb416b87c605ac3508bb10af1170e0ad85c2864f106c1934185830a0f8a0cac171032924865198a390b05247e0b3862a923b07d417d478990aa1e2248dc9d30f21246641f88410f21245e2458782922b3ac42458eb290df2c1401b85b307a20efa28cc33d1d0d0cae28c832a8f1f0b8416d462b8c162abc2a1423f8f1e321411f421b8c56086a3a6c62b0e990926642878f0491189e43786268c9321bc324433190de0cc20d3cc85034d17f6642878f0bf9126e642878f09351eae64287aa89ef32143c784f6894732143c784a28d9f32143c786ce836b32140da43738f1e0dca236c78f190a11b2316c78f0c59002e3c7800b1ace35f218bc62b062d0cae315832a922321bc73f490d8f1e3592485c78f1ac524264378e808baf151c2eb80568d37182c2fd85828baf154c34240438bae2c1402183c28baf274c34d85d68d5f274c357474b8d462162021c4d500851b0e27782fa805f00dc01740d98a8e1b0c2a180d90a8d08063c7886f190a392c10043198c560c643a54905890e0632481caaf01262c222ffc5ff040924060bc880891ff00fc0ae88fd8b62074247dc15f111523e6039805d0fcd02ce13883bc814702cc05181d891ef2c142d883b891eb059c44548f38c362c0a315cf690c3a3daa2c0c78f1aca18aa274cd8f09d10ab60bc861d0ad10aa615682a9031908a611485808f1f35641158d5a8cd72c0c6c08d8d0f1d178672f866b1cc1108e58684230bc123be2a58b530a8d23b61d1850e89af135c58246bf80b6063211bcc850cae236435f8c97046d236658584cb11b123ae31e86370b1123a63e78f1891c70584471440f8c12127203fc0ab081e01fa021c0430bad239e3b483e491c70e8c0c6809104ad11de23b8b4708f11f8e6b583711ae61f8a470c3050d1523760b382f30ec1236e58584ef05e1236658584ef096d234e3c08b08919f0e8c14148cb990a08dc35f48c79aea362444348c18bb6395a45ecb0913a61b9422448b9924624940c548b7831222d6055846e88472e5c2114237846e06d43b98cae9163025404985cc82930a944c7899702911f6e31b8848865f1f6c19748af89820bc2455c34b097a2d4c2a5484b897e212a385c0330e15190624789c30c811ece30d87b28f831f0415a88ab03191ed61b5861b0f6922ae1d78382915308146cf8db2856f0b9415b489d913a1632453c305114b087416d47af82c615cc2a040af85ca059c2fb81ad03ae1f9405783af0f5e0632366cb090dca227a0a9c17502a508163668204893b1b3424e42398d9a08e231fc6cd0c7d07b636681ec84031b3410048a38c0e059c2a08b950a851f0e37487c2913f227c58448a19612025444fcab3075122765e2858891372a8c3954899876a08bc58146418c82063244bc7d511ca20321adc35b0681225658087ef815a1fba034c47900d211ba449c6130c3a1652448c4c3081212ea344c2e50d111d7e72c875e911f059c17286df0116093a446c4fd1d3917ce2fd8613083608a42f9488b8c0e093a444c6a30d21221e1b88d9e8e23397c73081470e211ace09481430d650abe1578b08910b20f4352407d96060c1413f807d04f1020e041856a8f9b0a2412a42af8f9a0aba429cb09135a214a441c07104fd1fee05087fa91030a341438b1690ff028408b487d96060a240b887bc90f716e422e422d960e0f9459a822c90f320fc420818a90ef397c1d68e6090eb2c1c2df805307b5162e2e0858b148921ce05684eb08dd173e48789bb0b9d1b366e082f51b7d078636681e110e234e20f0c1e11aa121c66a18d4516c234c2437ce7710aa39d2348c71d0d211dfe17281a50a7111563058aaf08a91dee3bd877f031d21b604982f310d7093c434cb630499219e016802903b1219638f872103152006583805309de0f6a3ffc6d90af5094e0ba856481a306341d180910ffe200412980d083d72c0427581ea83ab07542df836b10c72e542b148619a3e0db46a68d4f040e34c4120433f85d20b5e19f82d690bf172c3c181f983f22c1242ecb0b09de1ba4199485b85ca1b7c16a4859838a2022344c21d0d11215e38c88ba8d4f3ae475d84fd1d3a198202ac6a700aa2c0242ac41f1615214e48882609097132458b484985ce0b52423c255167e095a2c0cb0d0bf61602317c62f1b1a3602412c011002e07d41b284e708dd1e9e38f872103d1195e6568c850369195658584190f1113ee58081f509d602fc27d40578a8e075c0e88057075d099e13386568487099c32a4205840a)))) (q (q (ReplayFast.packedGroup 6 0x27b44ec88ef0aa2154c0a8819f034607d4581861b13da23bc2a888731602154c06a891f070a228c0b3856f13b2087417280df058a11cc203857d162e07a426e86d9122e11da0a8c68b05f21d1426e8477019a12d209fc0cd0969038630d8399160e139c1b340d9833e068c0fa8b03043a186c2e085170ab21534294863d01b2067c0d181f507322c1c27382fa81b30c743c98a5102ce1a1c06c8540816f21bc21180d316162c0c17285c1016e145c294863d05ad02de05b863d05ad02de581821d06e2347c0e581e10b0236043188dab03da243417288a70cae21844858d790cd636dc11c824b05b60be407085c10a5227b478389d9016e059c16a8e3301ae15bc2ed82ff100e2c5c32284ab160d034e58182e50fb22c2c069863d05ad034e58183711a3e072c0f085811b0218c46d581ed121a1f6417284231616229c32b8861121635e43358db70472092c10e82db06060be40708cad1e5e0544783831b02ce035c16a86370c663d5c0aa8aff11fa38cc2ed813f16062c2c0aa8aff0bd6059c172851701a61a1c212838f0e1504fe2b782ff100e2c5c3228f15027e092425588c71c9236cc72b82051d8e39b471e89091ca625fa09fccc3027e33020aac86f1606108c3ec8b0b043a0b946d588a716020b6c07082f90cae2184485815105aa18dc7ab863302ce035c18d8f0706e2347c0e581e10b02360431881ed121a35e43358db70472092c3e887d70c363a74797815516061f6417284231616229c5808773043a36ac65682db01c20be432b88611216054416a86371eae18cc0b380d702a60c6c78383711a3e072c0f085811b0218c40f6890d1af219ac6db82390496186c74e8f2f0a2e155c2a6850501a610941c788a30a8207447438601100e2c5c26e88b7006e1c2c7198c970bb608fc32288c7066236cc1028e3d0ebe242474a8ea90ca2245475e824304361f3c763883082ab15bc05b85d705fe201c58b8e33071e13742ed864502aa10944fb81e91e2a115c2558e491cae3b1c73689090c92254c32589110bf239a410d8e530f9e38f441882051d7a36cc75487e31d2a210435b8e8703be2712255c4dd0c6e3d5c319831b0c363a74797836b0d4e3a1c198864b1d8e17e410d87cf10623af47548e95121239b47258e5682af11dc034890482ab3d5c30d8e9d1e5e28c445c8ec7160e392c369836b1cae1f8c3538e6d1b663a1c484820506623a5471e864b1d52394c2fc8ebd1cd220c448887cf1d22258c3a640d39e2a155c28b886f16061f64585821d05ca36ac45382db01c20be432b88611216054416a86371eae18cc0b380d702a60c6c78383711a3e072c0f085811b0218c40f6890d1af219ac6db823904961f443eb861b1e5e248c1cc88b91d8e2c1c72580d30da6139c1fd87e30d4e25ac3238db31d0e38cc19882050bb638f43af8e5312f9054658187d905ca21bc2118b0b114e087416d87d101c20c2430d85c1122627b4557862902ce0e6445c80d7160e064c27389db15fe1f6c42486770da618cc16f815102aa055c1d484ab133a1ccc01980550ce615e4384813c93b7274c36c83a913162e3c41b42b7860a0ada211cb03043a186c5868b0b083618dc21149d982ce16bc30285428adf18042b785448c072b6c2e089ed0faa14a2114cb0d0a0608a217fceb11d661c1424584930c060bfa4e7ceb11d66271e2458493162d271620481bf0bcd23f601f88fc845308a45864327961a184c19346a7881206fc23c454f8cae232c3608c968957147c385868688e715c42a881f502ce037c57f84ab0d060624043809f08e60ebc26080390426073a255caff01be12a425586a70a9e270e09b87e88e830e5c3a049ad83d226360e285288a9f15442a7857301951c962d887248d032c1457f803f09961a044c349899b6e08e24bec90912f91a0634083908c8312543204987960a00fc49e48b580d2017c3f347f99a9a242a202c405038a291206cc0ab0bda091c13e40b78b62059c2a385530aa2150c30283850e52118436f898705ca0b6c0d687f91312038406580b709ba0362437cb07108a26345858b07160a0e1c581861b06d621bc0d1819f06ce07d423780ab0d0d21be5838b05070e2c0c10e861b06d621bc4ce81530d0e07d445a499f833e054a45bc1f5116d267630d815b06cd1d1e1f48746931b16c4582498988c207d42e1c6df0b85261e2aa854f11dd056e0ad879c86cf0dac0fa8367116d26161aa8d44930708243b4498189ba130425a497f8c9225f64a9897b9cd22442369cb0d156621042c14255870e1b4a069cb0d01a62c5c43c870881a7059c58685830d362acc12a85f701a622024bcc1a10ef521be582838b10dd12be2578b0a87330e6458549779d623acc49b84930916084a4bac3731ae925ce10e85f692e30dcc279496f881210be15a842e92db3ac475987050c8125ae58583b70b621c940fa84b684ab182c55982550a8203544404641939219024b4ce6912223a4206bc0d301ae075a1dbc5b1076e07421fbce5f07ee39823a7c74f122120ae557882a92cf0b0c47c847092cb350c6a2820d033a1882394c2e50e51254e74e8e9712a5258e7848ea5100910be23c847506be10ba4afcdb30409032e23c806901952556056807c92a73aa4328866f0bf220c432c87cf1e323c9c18cc269063125460978b1687870f0c5824709843a) (q (ReplayFast.packedGroup 6 0x24260fa87b2832b0ebc0c683a303292416273836b00d101ae245806b111d0936300824c8a33232c3128d390ff2146241dc83b0af523fe04a80890f05128e6c084a28ebb0d441b74749810e1ee2091cb01195e048c3d5437b95fe274c1bd44d189a21d22087c1df0eba043a35fc69701361afa0f2c5af03c923be3198635162d0c6678a83188e7f169439f48d98032006c00e8412820b22e4082818a91ab0ebc1b0856a8bab2bfc4e986990ba9231e0fa84b68ce32c345578670917b1804160469d91ca1a723dcc1670f7119c63388582916b0c442c1436588320d9212ec3e904b9167e198864a8a7f297c2cf453b87460fe444043f783fe07f212ec35f07c9051e4bd825d07ee051c154840e86732acc19c439b8a7e14ec1cd455b8ab62edc29e4857918a215a09cc3a30272220241ac04b06e904ce09981390319206e2778b0a8ed32c3441e8834854f206c586424d854e0932155c2910ed109de13b8948854f0aac153818c914f2c040298313114d22be09084fe82df05bc0fe487f86da14bc3fc411b9602046c43f48a585122292453cb0109e20812452c165073512ee27384ba9147215425746398c722b6c586471d9b3e08e22e2cadb13ee27e42e2409995fe1c7404c488f807e132c075488997a222f2443ce6d0c9121be31d8b0a86cb0e4c1b2486189821af242ec241036a232c657857d19312146265871690432084157482b833e07d206acb071c96142406a4829854a20a42664821921e0982366ca47063a1f5c0f4424593a61b320f3c24503cd1c0e49b89770e05207e104818c8dc71b8c49f46d593621b543c14129821a04a2166c48f0599099675c826486070c0c31447e3838209922ebc8e50bad1b2e3d48e568493092443b468d8d1a1b2a12ece4b160e38fc3bd8e531c6614244bd423d847a097236cc6d907511f6e40f88211631026657f89d30d1e02623dfc1b504811e3673686f0891700fc26580e8827b330c09e8cc0880f0be420342cd892a122c166475f9c661dea3abc75712f517866988d1f12f61dec2f083f70ebd1dfe7558ebc8423350c1088d448ef712842a68e4b0c451d7e4b2849b081d1d3601083a581420e9232fc9851a8518866a186211a890c661948f1906363c9c32f83188c7f01542ae4015802a003444745cf9612272c2e7424b8c7e092a0f6c1ed049507ee31f81fa862f07b40fd4245862e091211ec3170479192648486488e8b242474b46f192123a520f1c1e3121907860f0890c847336e411c46ed9a9e242a0f7c1ef16151b765e289188d8b21e436246038c062c2a2c0c5811619056e10f815a8da320ac58442a385462bfa35bc8af16151ace0a286b281bf140c06f46af8fa62222353c63b0efd120e241861b0812139c052836b08f5041608081048d3f007c36e46838456214233ec683161519163578b088b170e3c2c543478a0a0d1a2f9c95b0dd9102e205867c8a33191458141c18a320702017c1a3005d12762f9849c8b8b077445c8a4088cf2c0408e87be839b1a7c0e6421b9986330410d813486b32bfc2ea86b308cd07be2e2885c8257012409581ee86830d641a043b381160eca2cfc9d70b3d1a260cc86888947128c24e4683870e132c46c8b8d11b5010e0218afe8ce709e403382808087010c1df46579b3e17fa322cd81118d1716053846482d7280c500826082532c04094816a8133026457f45a78b8a2f3c2d3462985ca2292304c4c704e61aea2e8c6f10ba10f5610e88e087a70f4c1ea810e8b2723c42c9437386e6127a301c38707bd17ce2fe83710c11175e35188088b032b4c55585888adf1bdc1924557812e1e0a2a9c4e70e011546430890a8a9b39ac48840d78c6e035a2a5cb0d03d20a722a2c5170a060a7227ac7eb0a651376174819f11fd0d9e30d836b09ce0d9c1c988b6895722d423c447396161024211c4c3096d095612a8b0a86a72b4c52a88d506a50f261d782fe870b330c0958cc0864f330c660897902690bfe2a58b4f0a890b36109818c858f04b44a8429d961a2b6c41942998c7a18dc2c18ab3161909260d0871081a7034c24e421b800a1dea102c94d160107463f582d482ab13ac25b413f910e2c0a070cd951b2e1e3414e829909e903661948f1881af139c1c3894e81a725c430440b79c6a2c145838e4b0a12189a058c0b701620b3405880d30b8221bc05b8adb01b214a428b860316162c0c30d819f058e068c0fa80e10f2623bc2a9827901561fac34186e9160d02c6581821d10de02dc06986031606054c0b385c115b6036429485170ade27644fb89f91616186c17280d70bae0e3c5208925073222e40708b0706220dac27387f50062055458385bf09ce16f41b58b030c36219447280b105920be4178850d0982033409f8afe81632c0c30d8b070fea10ec2b8856902f2202402a82cb0e660fcc57f88810db2064c5818275016202b4368871f1601055658080ad009e259c40541518c362c1c3fa8111960202b4275861b160e0dac41288b7009e0e5c4b38110827f0f2423840df8c6e17ca06cc7d5016d0356729897a81a72c2c58685030c6e0c9a05bcb030c3621bc2e0821d0846034c58580b7033e068c0fa80d901c20c743c980d514a223bc31e89d90aa2154c34582f90e8a137409f847681ab170443780d3016e108c5818b0b033e068c06c80e10f2607d410e861b0a52) (ReplayFast.packedGroup 6 0x18c40fd8da31b1a35dc0f18d3110ea05dc08388d906c2233c05085bf00a613bc40080bd0abe0fda1c5c79b1605082e586879503372c0c18285d8806b00440cf8b0b03ea08da008c38b002218940d1854e802300341c58011006a34c40fd8b0b041634e40d1854f122e35e4335401196160e2c3dd820b001618bc6bc8011001a066c2ef87eb0aa11eee008800d0c4a1fac2a7420b83c6066c698420992ee082410589ce8b2f037c58544d78b82165c18e43b3882a0eca25ccaff0972135c07646198dde2c122d3c5a7160917a604987ba8b772144585427f84fe063216fcb0b09ce0b7c2f486e8810b021404e8415046216ea10cc619043127ee010801905ce0e8c046821d0a1d046e58083050235112655e84488567106c15949f596021a8c472823a93e70874581493f927e282a4f8c0931115188e58383f507c915362a68e4b0c4527ae58489570a2115462a785508adf15bc58049e982e215cc2b249e78dce054c0c44857909a239442b49e58b8201540f949e3873212da4eec28f160526fe75889bf1d65276658689570ed1250e7258b070c86191c4a185da938b011c3f383e492330e641c389191609249e3748046923f085c24848db823a012408c437587ea0a6a0f9cb0709ce07ca05ec801017a0dd2464c4cb070e236a45fcb09089e172c1a8891e88ff11fc06180b11611177e698852f1361074e335898883a30b940e840d19616134435d402d803200840684029805200b40e94475924e13ca13fcb03014a11d413f43358a2e18742ef8334887322fc4648b18886f10e421b824e8b1f0e641c7858f08490c4e023818c8197032c2b5427986c215c42b34107960605dc189821d0ff621f413c81071069190e3218e4b1cad09064658240827f04fc4af44798176030c23c49b19a721fe24aac95516050566283815892df2c241b781f913891a9e3538b02917b0be41838b1690c3133c43040f781ee220445e48ab891a242a3f7cb0109d61fba40cc0eb0e621afa1c4c8ab074505b61c4816c8b9320642e449519b1a368a49fca0d14222c6223ac06700ea11d240fcd431a8a209c4168b188f6f11fc3db881e89c7138c23e84768f2f10244a8425d89ce097227bcd6b06e213da229c60b1206114a101c3b50f2d07f61cc84248097012c10181fc8ff71fec581468f95b62c322d0c68f0b4120d658382710b7e20d43b3435b8dc20d6a2d0c5a116090f061f483c091fb22e405c47a3960e392c38886468bff1e8c3f645fd8bfa0dc42ff423b84762c02469c9d91619149e1f483ef01a1148e2918527049d219e0b381ac8f9b05943e6484989ce25ba3e5c7cb10ad168e0b388fc8b3b2a9c55f881282db168c2ce415982b205b23b6c32303d119ee58284d3007e19ea2e8cf57127d0d061a1834086b71db44d885d080bf0d0c1ad405990ce0b2c02f80588f3b20bc13b46ad82be1e722eac35106c90f061a483c08963186c3cb42b38c260aca157c1430216050430585fb0c0e0abc2588b0c8af71b7c424418795fe1ab446886e5176a1752028c957030e2c2201ac03500a10bb604a809311a615ea0d9c2ed0365276e0d1833e93b327b44ec431f9612131c18f4205860a0812338cb0d12ae19c24eccab111ad27560f48b0c938b1734130809501d11d9e3b3818c8b1b08ac2c6493f9d2224fa2f2c803067a3ae22c6c5e50b19270e1b584f108f526d656d81e90ddd161630d88b685830a342c282c08deb0bcc37a499d961a1e04419498586d619924bfcb030042006410e843e8ec3087417387608123181c048497d86d6258a1ddc85f06a20eea410c371160519e60c586a30cf1078e0f18d4303c2072c68f8b5f1a891b3e2ba8a168a332c244e9882088cb1b3c28c4051802201420a3c147160d088611084648f2b20f43ca41dd81fa077212ec25d160d1a7638c869c911f223c57f448b89162bfa36ac6d516111b8e3718b08848b091458448d7961a16545ea8582866b0cd4586410f8612043a2adc55b1601066e1cb819a8a7f235c29f4353955a0d4a4a3c959128d21fe43f855092f32c14261867e92d7007400c820c92cf008c00f820c92c7186c2384953808203a24a8c2b508ed1196055846491eb0d8c2b243db87260e5c37383930dd21fac0a941f194b21f1418e40b993da2462013c0b9004e07c217ac8bb05ea1fac0d6404787ca011c1ed41eb960202b40f54413960a00f447a43a590fa236458183a5082523d61f783bc91372aa444d48b58b8229123f4c8b516190cee4da89df06751e5656d879480b301640ec45678ad62d5c2b3473f80661cc2348c1670c0e21a447a442196021a8c39084208a671b9c29941318fd2270c09883ae8b8f2c0427780530b8d0946280863b072a1cfa048c09104a1077649281dd0d21253e58584ef096d25361508297023d2526528803f1609233e4678b0286333d5c18c46ef8f961bba49fceab0ca217e432c832d03ce0cac1348f271e321f3c418833d1d790fc610e82e502c10eb6085810d075a0fc2361c6c3161524665288424922f1fe429785508107020c2b048d591aa063234fc0c308f5124e75d88028087138402142cd960e21f40c6827106c208b214dc3f311010a4e24982cc85231c44148880683571a7c149829b162d01ce039806508e901460d5805092230e64199490d8dca274c4c541f993aa07e2485c61b08f5))) (q (ReplayFast.packedGroup 6 0x81c0d3470d8cba1f3a32dcf0906521784386832d0cb5193e474864e92ef1b1c4ac495f8a763a942fc850312b319644188951865a23a447fc1e70c9f3c9c32748a78bf220c443ac65911d21f3e1968f270cb708f4327c2690655096675c825886530ca432d462f8f9e196a2f0c7cf1e35170e7558ebe8a773aa432745039d523afa24fc49f0c5d002e005862e865b3d5c196432b9eae0caa280c5e1160d003e00785c2828b26ac29d40f78026194a073c14501ed038e07380e285db040c176442388462c2a1bac8ff16110d7e2818b0c853721d458440f586ea0a6a011c02306bd039607a80e482db14040b6446d86da11b23acc759160115de2bb8b00847f0db411f421f8a0e087a448c8a7160d0db611b836c8ff32c0c0cd8b06834f069c3fc4857866219321e2c5b10789108e1c38422863f024c18f42ab855609c23edc36b0b0919be74e866e873b27bc1ce478b89ce0e1c448466f8cde10b475446799d3a193c3258ea9067a3a1c432442d90ae19e21c6c42d137e0e32272ccc30f1633021c6c7db09c90d161c68344927b2c1c0cd8b02868b00fc2d883451279107e20d841f0ced05560aa8b0a927307744da491f806603aa48dce3f01a924666cb89dd1b2921b601180210e21042e085810d10d9245e0a1814510d9232e00c801b0e21200e586883d119507060e08802864f0c9c3d5467b960a00fc269834f0cf62df447b48ff8db625643c148d39566255c4c548cf86e6045a3dbcd390f6d232e56d88d28e4336043908b028f8f2c141c383ef0f8d23264bd867886732c244ab8338882b105427048a78d9619f2432ce3d0e991c864ba88a68a9b25d41b944a18942153230ccd730e41066e30d819a8c2706843884395872a18622eec6e9095d140e30985030bb91d3631288648e7b2c0c00c874c8b37145c3ec859b147916e62e085b90e7916961c785a508491bb669886ad0f561bb23acc6ad0aef34c46568aff192e1dcc3d5857681a72c0c6c0837101a519f63c687590cf9229e6c4811786e222a2050cb011606028408b43c5869e0f12328ce3f1c961d3c7298e910cf23aac32882431d7a3afc27e8e9d1d490ce619c8b08913b0ad4204847a9107350c6a28211123e083239ec7d51479175e02a85d6822f220c08b44b9812a1cf425c488989a2130c1d448859c7e12821e0c3c1160921fe27989710bc6197a43bcb031272233a43ac9d30da115de4ba8d451a862c0465685770dd9070674e81c090db21dc5828509160d1c463888b0690cf215c32445738ae6219a2efc2370bbe347a3e3c4cb0f8d219e0b8856288e711cc58546ad9a621ab2432c67d10af392c7294851917226d2233cb0109de119a414c2e510cd203e580804f03ed02f658283e901791b66584895d0db10efe58283e906960efa251c4a30c4d0b4e18488e505a520061288b0a8fdb1c0447f46ed92ea1cdc1b6438985160ebc1c4461987320e1c30c4237846e1fe4376887104811f4e4b886568f8f00ec1de45fd86e622a42fe874786e21d1a3ddcb01195a1dcc3d547b7840e1fe21afc4e7003a0d7c3cb47a981561ba23d0c399096d11ce273838708e50c0e0cc830284bb2c1c1c3825c8f37181c43644599612102422c45d780a6202229dc9af0fb620a21fec7d30bad0a6e14d83fd07450a6e14d853a8ecf157c33541b1836226e44db818e8e8f35fc4b84357962e22041ab4745960636041b887219b121c72378c91b161105060a087f90dda21c43df46ad806a34e437685df1a3e1efa316cb0912262af44448644820f18b408341d3893e157c317866b03a5069e01a81a68cfb39bc37846799cde1d12324ce6f0c91190e73687448c631ea432146258f5239622edc5db0c8508e66d082388bfb36844af41e383c635da2c6c1e31af1002e0f1800a83c307846bb455f83c235e224fc1e1001508fe11f849e89e708fc279436d847e35d211bc8cb06d906d64658624828306d41b640f7828208da071c0e301ed119623285fc85db03f417645518ece2c1a2a7c7c710ad13863f589e681cb03943db44d790ca19e2224c449161112f61ca891888a72c0c056880e805b007c01642c1955e114a10fc21f0d5909ee3a38b04840b180416040fb840a2c0207cc0f901f603d4072827a87ef0e6426b43a1913a2c321c5c5170b19077608081dc846f1c3c3d087ec846b1e0414c42338c7a2c2a0f6c097113d041e317810683ab1e9c44241d3931207b2083c1d303d9035e28b89ed097900d60da8624802300d40e581e1001608cc01a8b070022035c58681d510fe072c0f0810703f635e433542339ad635dc31781fb0cd5082e5818d8106e225420eac1b5119632bc3ca8c9881af035c585419b82ee075205ec34b09c1004601a81cb03c22c1c0088dab062e041c43f81b5195a066c05e819f161607d411b40bd870e2c2a01acb07006a0e1c58540359a3e00d431281e1001602f42ef8d790c5e07ec3354107801635e431740bd960600d405e8107160e18940f088a716160dc4119800b07162b6c0cc82e91a3e08d435287950e421c7c1d08b090416152a1c5cd6b1aee18bc0fd8da31b1a3602105c8550b75041e5838b0d01ae2c2a05ec0350c4a07840058d1f1b560c5c581862f1af2177c0cc8302806b2c2c58381b5195a232433e84ef006a232c64c8caf041635ac316838b059e0b245818d8106e2) (q (ReplayFast.packedGroup 6 0xf7c29c84d103720efc10688ed0fca1fec04a860b066a22fa0f7cb090c0e005427a801703dd0ace64b874715fd0abe6988c971a3e09040a142239b0235ac6988c9715fe347c0b385b1048225c40a1896b12ce32b400f818d0cbe0ebc1a582af0a8104be5858b03025e088c2fd82b2825f2c1c6b58c970bbe35cc0da81e10cd61d1424f824b0c62128c72586cb0ea204bc6d5852f16063cbc7838d311d8e0f540698e3f0e9e10b41e28b03160e11d474884d91d0d11d618d8f071d8e0a2c27e8f2f1e2a262a1e2cb091d123a4418d8f1512a1080664b820115fd00f601e83c484032c04656820087ab0f5420d42bf96062c0418281f7101e02b402a8899127207d415f412f89462c0c5838aff08ea2bfc25188c516062c1c585812f0d32153c1bd8b0110360b941828539033e068c37e81f500aa0afc49c447596120d7c5828b0b0a9e0d1c58083b313cd051e6b58c9715fe25ec0a3891708ea11a42f18612825f2c2c5818b05070e0874172870906d62114230830109b612fc264841d0fd60b7417c83070a1a239a096c6fb0e9e2c0c3848e4b160e2bfc3058605055e14046c08b03160e34c464b8aff070e236400f865f09ee330c66084e5025e04b428c850d03421542280ce331c7a394c4bd88cb0492007e5818305043a007c01087fb16ae21da26cc2e5043a13b2251cb0716162c0c27384d916122c1c6b58c970bbe35cc0da81e10cd61d1424f824b0c622c0c0b382e51616139c2518e331c7a18943a88f1501be186c7978e8710ca170c3af85011606087468f8d811a62325c57f886d122e233c4b288fe8a0325ec7258e5289db059c348843708961aea26ccb0b0c0e00541ed833289472c2c23084db0e4a1074270449392ca034a20dcc970f762bfa1afc60709b10a2e1458b0d0bf62c2c20d835e85172c0c1458dab15fe27743b98f2f160e35ac64b85df1ae634c410e84930a5e1f2c5838c97036a35ac0f0828b1b56041c33589891286392c36587511e5e2bfc4ee87730926087469888e1195a1eac2978b0b01be36ac6b580d309d9124e10e83711616037c18d836b036a35ac0f085df1b56041c33589891286139c7638e4b1d3a3c1c6b98d311a3e059c17288e10482273c6568b051c66045c4608e3d0ea2394c33c85010bf219bc21688310c5e0cb411e832b04d23c9c2f08f0910a22c247438e911d4a124c4028eb11d661c1449489c9041a0924251485185ca059c30d84e70c0e0d1c1f8801510920f6c3f580588f9717f43d588e119591d4644388670a121d42325c331110e3a1c43688cb11c50a2e581837113de32b457f89dd0ee62c1c7258d6b192e177c6b981b503c219ac24f8d810e8a362423a824b1286195c365864b0a9e2c1428488871c961b2c7978e350df63c54145464b9616037c7258d6b0bbe35cc6c4837108ea195c36581b503c219ac24f824b12860c6c1b584e71d8e3cbc7838d311a3e059c17289cf1c6638f478a88671ca6192c276897b123613da2a7c8e515b61f2c427854f0afa21424f7cb03160e0dac58584e7015a186c3d98825083a279a3e9cd6b10da232c48b82a912ca1f4a4f3c21d09e927765858203160d13b67838e9d1c961b2c71f874f085a14ec33782431d8e20c479784ec844f16c41134203960213c41b58b03043a186c3d98305015a10744078202939f118439289bf89c2004c2c249b78afa17cc0c5437f85120dfa39bce870661050e4b88737028513d617284f4919f21f4467491b90da245c4b248ff960232b43b984f68e8f2c04656877308e908e638e8747047118e64c5863912b1233e3fd8710863313f440283188cb735ac36385031d623acc3828ea51392197c74880d3123513ee2308188880f2c0c10e840688772c0c10e861b10fe255421d41eb83d62c0a113c225044e11843948188850b0c6c7978e9d1e2a257a039cb01060a087430d84eb112a21fc05681f500e602fc1d1828502e213ea2e1c31b1d8e3c1c748828b09fa262a249c31b0cc6170c41880df092613f44db44939d3a19e433085f90926196a43fcb01060a07aa28cc2a50a310ca6402832889e71184270428b9d8e2c2c18d8f0701be192a048c28b0121050e64b8aff028625c2194c0d9044108063b98200847f2c0c1b88d811ad6325c57f80d3081e050e36b84f310fe050c23440e38d7a038a110c32911fd074611081d0822f2c0c08b88cf0e6e08fa4dcca530f8a29121f0c2e507c1045e08b8b028bdf13ac2f749b78c9a20142fc865a92a30cf44c545df836a177a2c7c58f0319114678a845112a126d62c6866a8b8f1ba427384b686172c0418585c6872313741c8440388060e0a43ac60111dd08de68f8141046e32bc64c8521864615f40f441ff9d3a0cf40ff44598a421162276cf151e0e0c6c43a421989da18d410c4977832220e434347c1872e07d2327c64d12f617e4327409f8dbe06240fa809e8c9f1964748832d0efe193a2c7c3630f810ee62c783b8810b02140c6430f95860c3a453ca5911721092325ce3d0cf219bc45341ff8c9607fa327c1e71062193a46dc32b03cd18263048b0a89ff13c405688da87f30fe427f44999e5e09a214bc2970555125e24b8499162d07fe2fc897682df07fc0b7818c935f0cf44acc64d0efe090c4ac49518cb2254247fc32d11fd262e326877f114d081e10389b08f9f3a940858968834f) (ReplayFast.packedGroup 6 0x7be74e84731d0e1e340f78b0706d6139c6b58c970bbe35cc6c483711152195c6d582b305a200bc10f890883df1bec7488f1512bd070e76385090c86256474884731d0d050e1c48559059904be0168b07160a11cc58440d383c2127a057c145101900f61f7803c805b2c1c57f812f015e0494157823316062c2c06984e70c360dac3198635005a2c244e9857d02861f640d1819f0b0a07d400083930a0a2094482836713d20d040ef8351031a011c2e0852903de26b20a1ce4b192e06d46b581e10bbe19ac24f8125025e2c0c58380d306d6050c172816704662c2c27389cf1c6607ec30d8e9d0c6618d40168b091d0e34c468f82410e1218dc10e83711e5e0c6c7838d731b021d146c4894311820cc4148853b1e2a088c164897f074e1c4476385f912be1964748832d12f6079c729832b1c7a09a432b8f2712e2070c47442239e2a325c0da8d6b03c2177c335849f03f635cc3a289430662392c4608d811b123a74698824106e236ac15b8629115232b417c8e3d057e08fc403866f1d2219443138ea50cc21f8c22888e9122a096411041ef88520f1a0e1cd431062082436341bd8b82218c42140d3992e06d46b581e10bbe19ac24f8d7315fe04bc092823316062c1c5858637028618cc31a802d16121d141258d811b123b1c27e89d31d0e34c468f82410e120dc4797831b1e0e392c4a18331038606f41688dab1e2a22a406941bd824a04bc05781ef1b563c541648b03043e2c1c58586330c6a050c0168e87192e06d46b581e10bbe19ac24f8d730c6e2c243a2824b12860cc47258d811b123b1c27e8d311a3e09041728167043a0dc4797831b1e0e18e4748861b09ce25fc1d3871112f6394c0de86571c7a38cc1c38725076e231a0f7cb0715fe04940978b0304662c2c3198635028600b47438c97036a35ac0f085df0cd6127c6b9863716121d1412589430662392c6c08d891d8e13f44e98d311a3e090438483711e5e0c6c78388a911223c5406941c39ad6325c2ef8d731b0236240da81e10cd61d146988d1f04820a4444888c10cae088c71941bd9b0208746b58aff12e20acc32f8453051e0d6a069c9591d221d3c069840f0422088c4038756835f158c5ca8560805b0b940b3821d0c0e0d1c0ff8015005a211c1ed84e1050e03d401888e3075e0d841a68541070616a424b4143824a2bfc583812f015e0abc1198b03161618dc10e83711e5e0c6c7838d6b192e177c6b981b503c219ac698852f0a9e392c6d58f15020e26244a1814302ce0b94121870905ca059c6d58e4b0c6a18cc31b821d06e208cc18d8f071ad613f47638d811b1222a4365864b03de0b140d181c303fe067c0de8e8711222564748874f01a6106c30d81f508a6233c143897b1ca638f47198717074a06bc42541ef8e1236ac725831b1e0e35ac15b862908360be406988071c7e1d3c21689591d223a4c74381ef0c4d090e6c08d8911521b2c3258243034607fc0cf828b1d0e106c44880d30e9e3a44763828484873a746d5863704663cbc15b841b01a638fc3a7842d0cde14ec1218659065a079c19582691e4e23a47638830828704bc0928aff015e0abc1198f150a9e36ac2978b0716062c2c31b8f2f06363c1c6988b0903fe0adc1af8cad083638cc6c08ec702850abe5868637161507fe303834703fd0a4644887d30f1902be09280af161a18dc58541ff802a1faa057cb07015e2c0c0ff81a3033e01cc58541ff96020c1410f8b0b101e0a2a0fec05b039d04b62e0838107ce1a1a057cb07160207f458581250c6618d458181ff1d0e325c0da8d6b03c2177c335849f1ae61d14125894306622c2427e8e4b06e236046c48caf055e195c448895715fe274c2778637025e08cc6988d1f04823cbc18d8f071e2a02bc0968e911d8e2562057c6330c6a07fc7438e4b0e12087431b82e502ce347c797831b1e0e25cc3f282911d8e2564748874f12f608fc7298dab1c7a0b4471985b1015d08b63ec87d5056d07fe10e84ef05ca059c3038347002a07fc42341fd960e2c0c384812f1616049431a863304662c04182821d14b20dac3f7861b015a203c229843b11320a1c07a81f51386033c2868279045a145c0fe4335843a13bc172816707661a4421b83db089612da129c50704a50816246820485bb0d841c141ff89c20f6c07a804f0595050e6b58c97036a07842ef866b1ae60dcc11c8e4b11823a2424f824b12860cc45848b070bfa0afc0a185d0825f049431d8b0a825710b40ff866d12bd044e089812b031904960978801160d044e580812502250afe71e81479c96394c0a3428b89de0dac48442299ad61d7c4bd886d122e124a097c229025d07be1af8e3282871e3433e886d11960aa4454412f992e35ac6c08b0306e2177c6b98d89025e195c159821d160e07bc14589571ad6325c2ef8d731b0236245818371025e22a46d58b070cae2bfc58582dd0286231434c854f06f60afa0a1cb03043a36045838d6b1a62325c57f8d1f09b209044b8814312d61be436b8caf195a007c28c865f0c160d6c14785f685bb2c2c1458b031ad6325c2ef8d731b0236241b8812f115208745838dab0cae34c45828387066a14bc4b8841b060a1b0c01782e505ba067c0fa4335960e2c2c582838712ae2c0c10e8d811ad634c464b8d1f02ce0b942d8824109da25c40a18d4312d61be436b8cad054a))))) (q (q (q (ReplayFast.packedGroup 6 0x29444f68b01195a106c3b9871508ae045c0e28e3d08ba36040a382b3085a103c0a881671616294458689ed05ca274c4ab8671155e244c153817b0c2a282c2ba813f0c0e0d1c0ff8847002a18a4270825b0062158c1b088e282a32c24744816101220a4474887110546189c41882af03a104fe5868aaf12ae26641b741279616139c48e41098c760f8206dc36b1616139c74e8aff1e2a3b1c6d58e33192e06d40228d6b01a60c5c0f0802d0b2e2c345828f2f017227b452883991246392c58183030c3634c42ef866b1ae626242ed88c100a62c04656841b0ee61c5408b81c51c7a1d4418d845d1ca619e411480470ae619bc3cb893710623a1c1338e911d4a0ca2029c2b70f6a068c415404b8f1a2194436891712ca1c82022cb0716062c2c0228aff160a165c58680db0a422c0427785170096234434c87c514b2039c0848b0d160a2bfc58486e513a6255c1ac889480972c2c02285170b2e2c3457f8b0501b61484581804b1602238431a863304a232bc78a89ed17b63b1c6d58d1f046e014c084cb0109de0dac30d887f015a27a444e40539c66325c0da855f093e0c5c698824106be13a44c485db1e5e0c6c7838b0d160a2bfc5848e870dca274c27e8ab312ae0cc44f586b30dc61e0c6c0862113661c8471e886512b23a443bd849d198633042f1838508d20ebc0d082ff031a18041b0838307ea0b1a025cb01060a16fc0cc8053061605dc13c804b02dd036e2cb8b0d008a2c1458185171616054c4cf810902a22c245598aff13a61b9427389f713f2145c2be845703d221e43c083d90ffe064c3c1851103be0f6c1b2836712fa1fac0188640808b011458340af9b02325c656836d06b501160578233161608d4581804501b6186c5808305014207ac0eb81f712aa04661e8858e81b7165c5868b0515fe2c243728ab312ae0e844cc878280931c8438340458b2e02bc1198b0b0c7608d457f8b0504862c240228f07160618d43198ec71b56139c1b5819b0c361024241813f060a02b422989551216227406d847d0092084c08c812711f21af40df850d0b5504fe57f8b0504863a2464b81b50bbe074c7198d31136a26242ed83310c362c2419e831b1e2a360458683231e5e32b43ac8d89027e38f44328625135e3a443bd828b0a52263415c8961157e0e8215cccad15fe15f46c08b0d06461dcc1a98c970fa21f1417e88b91a3e0e84212849d158626a44d18a4d1a8a1cac3f887f30a790a2e18d8f150b8215cc72587111ca60cca121c57d161a0c8c37289d31566255c46b83a1057221e44db89071326234a11acb03161608d45818b0b015e165c5868b0515fe040c0848b08846b2c04182880f133e0a2a084c40909ce18cc1b5899f0c3620dc1a384e3090222dc1cb81a3006221242b985b706e61432081c57d0dca274c559861b020620fc43c86dd0f02241c12188368207186c1b584e70c7608cc11a82990206042442a898d0e5e241423785c1015615cc1ed89c48487121448640af815e2c1a0ebcb0109de0dac30d887f015a15cc44e40af960a165c0eb8b0311c202bc4cf80cc815f2c0457f857d161a0c8c58486e513a62acc4ab86dd11ae1e4435985990f062b5c084898f132e1b1419c83e3015e1a84169853c83af2c0c0a9c99f06d62c2c2738153034616141c9865482a70b9416b40459616165c582804502a62c3455882330c76235c42080e482a72c1c0228aff160a2c0c3168153033e03320a9cb05008a2bfc581862d02a60332072cb0d1562235c41f88fc819b2c2c20484e706d6090c1c486ba808b165c5868ab116162c1402282330c76294405c8399124a248c583887909ce160c2ca88550c3a278c581885509ce18cc31d823306d61cbc482846f019a02ac07288790c7608cc4ae8235038a10143cf817903790396584840b029a1fac240836b006210bc3fa816302e215cc28f81bd0a1a26e417080e503ad074606c82670441011657f8b0516162c1c02289d316121024068404595fe2c145858b0709ce01141cc82fa808b2bfc5828b0b16062384580857d0b2e2c3458384e705f60e4c0e88044829b0d1c270404589ce2ac45828b090c8a1b94489895b0f02257422486c5032e05343748045015625f21b9c8bd0f1d0cce3c6864e85f70bec19988550c890bde3e882fc815f06643ec8aff06a62c241b986e513a61a54350878305ee1a2c46683090fbe02ba1c4c839015610f448542eb925a24cc18e41e5898a0bac0f2437b88be062a1b9cb0913a60ce21afcc970bbe2bfc3768975198633042f187870cbd0d6e6c4813e857f1f744928a3e855f198c2f242a3867a1dfa148c33d0c990a1657f8b010ee632b464b8d73034e1d62134c5191611096657f8719118a0a8a121c4e70dd20cca026c04d0d2d08fe581861b0d09088e1398422805b00b4583819b160507be75288cb12d1050e2778422802704bc00984f2825f139c23087da824b2224209402d86363b1c58581250c763cbc31b863d160e00b45828e35192e06d46b580d303c2177c33581fb0a12392c3238d731e0e2c0c6c087451182221c0f78b07005a2c142848e35192e06d46b580d303c2177c33581fb1c96191c6b987451182221c6c08d89160608741b8831b025e2c2c092863b1e5e18dc31e83871e0e13f478a81c30df622a432b8dab05660b242d888d9003e114c259861b0285) (ReplayFast.packedGroup 6 0x2c22022c6a10089016e583838706d6139c24180470aa100de5858b0d002a2c0c01b823315b62c1c172812a806f2bfc5868037005a016c3ca8b01020a059c581861b002a16c4182808b053a035c21d408b96062c0405684eb10aa17c405f82cf0121016e00a8b0706d6016c017808a80b7005458385091c96325c0da8dab160600dc0cd85df03a6191c69889b513120c6c0168f0701c23cbc0828f15160215dc20d80db0d961d440818e4b0d96061c71a86fb1c7a3b1c02d41038b62089c394899f025d00de5858015006e2c1c1b5802f011502664ae86d2811713ac58180ad060a22644844037960e139c1b58aff16022c34070803713da2b6c00a87d50a2623cc472871905ca2c0c10e808b05a20b244bf83a7106a09c416183e500aa17042c589b9101205f4014845b087e24ec2bc408b992e06d46568aff16021dcc0a9855f161a038401b87951ad619ac24f8d730e8a092c4a18d811b122c0c1b88b0709ce392c56d80150a263cbc0828e9d1e2a1e243c586890cee3a1c159884f109a0cc432b88fd0d96224437d8e350a763a4471e8ea50cde3b1c26d8099083a045c40284f301163ac4759803104b21902045c5b10e5213ca01bcdab192e06d46568aff16021dcc0a9855f006e35ac3358989020e35cc0a386350c6603840828f2f1d3a3c5400a8b031b02186c1b8821d060636244548d31160e0acc318841b06d60e1c2738473081e3a1c71f83310e9a14ec3a7865b1d223a9476380b5100a059c230899f0e0a24a410488b70116065201bcb071b56325c6568aff16021dcc0a981b50ece26240e9803702a2250c39b403795fe041407081471606392c31a8633161a36ac5808773195a27b47978e9d1e2a005464b821d05ca0c0c69885df0dda106c4da874501b61b2c2398e87112214ec76384610b62059c081899f1c6a1bec0878e3d0cde3a440d18037016a3a940a681da82a7069c2ef415188e600520a6c2091009051e583801516060b94095c387022e0b5a094c213000d045e0d1819f024d043e1b584e70b0903865858b07034a005431d816c81b736046c48b030e4222a406d896b0df20382082cb07161211cc00a40db9ad62bfc5808773195a325c08b40cd815a12c204cc31b01b5022e0d1803080db1fac018405b9d3a04aa027c69911a229643e280e6809b016c02640239d3a0cf43634015802a08745814015802a008c2cb8b0b009e2c1c57f8b0d0f2a080a027cb0716162bfc00a80230b2e2c343ca8b0109de2c140298adb068e230c41e87d5160601b438d88bb133e013c0c881dd0312015405386a8809f27e427781e905fa064c35a804f029901b658280150116165c5868adb00462bfc3ea85290b822c0c3ca805303ae2c2a027c04f021d014e586883d15b62bfc5848ab30dca02644ec895711ae1e0c0f4871b132e1ad2011c597161a00540458adb005a27b45828a510faa11745858b0700a6139c05c839906d6011c1f282bf12460c44036801501161f545828597161a00b44f68adb14a202e4583845d1616014c273839906d6011c48882c9004501b65848677083e1e2447982c90e5e031c21f40239606008c21f40538116165c5868b05002a00b45838b0b15fe2b6c4f68a51057e02e4491831111ae033427780530faa11741cc8b0306d6186c056806c819b2a8c4f68adb0faa14a45338a6514a20afc05c892306222c0438c88e50f0a226c09484390476277c19d87fd0d6215bc346818f0f3223f205ac31b01b5024658184eb060a21fc4aa827e811720045834053960a2c3458489d312ae014c4898aaf0db2294433b82a7109a264c45c85a1020901b6023887d1139014e5848aaf0a1501163b783ad0b910056583801516122c2c02282e502ce222c1a381ff108e01b404582db016a2c0c270825b04be0f6c183803105ae238c1d78633069a0d842b180f50b6e125c1c14015960a01140168597161a27b40298b0b15fe274c4ab8aaf1226005458188e1066a04fc4754015808a00b42cb8b0d155e27b4582891302ce014c4ab8aff13a6005458582e51606267c06682330c6a18cc47584bd027e05843488091108e0d1c0ff8445089a022c07a84e1006206341d782dc819b2c0c580857d12262c34557895713a629444f680cd05360dbc42989ab1332266c4ca89910b0216642f9830f064a0d743b8893f07c5014e5858109028e2c2c0298b0281b720c413380da828f2c0c1818ec71c9636ac64b81b5008a35ac0f0828509d226246568aff16021dcc698841b022e38cc71e862501a60c5c2ed88670cf21c241b8831b1e5e3c542cb8e531b0208a4159866f081e20c413380db0382189c1fd83ff10da232c21f83a3117a18144b940db81b21c341198220802b036c582804516162bfc0168597161a0b9400a823305aa1a2c581816703fe2c244ab829b012a148c287824f04be096c29a856881b72c2c172801504660b540cf81a309ce0dac09383930b0a2c0a00acb05008a00b45858aff021229442cb8b0d13da0b9405c80db07322c0c00a82b711c213bc11681ff0c6a18cc22e8b0913a6255c55786d10c2a02543fd887d0a46143c46a80f5081900560228dab1c66325c0da8d6b01a60c5c0f08b0b0b2e3b1c78a8aff02123cbc06d8b05161a00b405c892512462c0c18185df0cd626242ed8e4b11820b940b3864b063635cc69883710732)) (q (ReplayFast.packedGroup 6 0x46c18286c311aa1ba405383d283a32c2c19f89db033e07d45858b07161a06fc0e08b09156601440e14041867201043c184d1012d07364fb87d50f4e073413b41c389ce12bc1ed823101561fb42f641c1960e069c58541bf960e095458241b5960e2c2c5828387099612ea0d3c4e709bd06963fa85730a2e22d20bbc2a50efa1332085c1d515b61bba071c0e3161902fe195831b017d038e41e8adb0d4a1e9c14e40d181a20ce2057cd81195a34c424e82111106038c00f404b8bf21b1c0d2404991823a1c74e8d3100921c84025810b0e0e02bc0bb81a6821b05ac086817680933a744da898911821e340578049034f17e40d2c83101ed06660bc81bc80933a7436385030e0a24a4752820d009103de78a831b01ed016e04a873900b506561a88172830f0c1427f417b8d7232642ef41779d3a3a1c58486c70a0607bc4b6416f903a20420b6cb01060a13c4150841682d73a1c43287071d0e2c2436385030f9e0e7a0b0c50d0acd054e3fa88d482a30c6c78a886510ae17e407b88310efe25a430d87f50e2103260648312829b0ba43fa81630a2e1a1c2d2870a827b04d409e85b704f1051e1f988ae824734c4027881519320de40914143814a25f209fc61d0741002e089800a8257078c00541258b1a002a089c0d50b19042643688cb0551040e3638102820f0c144074105852e0a02081c5f9106203da04cc0991619012602489688143028444680b481ef23a431780b7017e236a072cd811606119449e8d3081c305e442140159616037c00a40458d26011206dc5bd060e0862007c017033e003a06bc00d01ed03560da82070bbd034e35680350f6d02fe7938498816f3cbc19640b58c9214ea057c3310a750286324864c810b25d4274405b92a62bfa029c783015d010e0b8837e807b18cc0f24037845e267a017c9e1061d00b61a28b04802b2c340178adb0029007e6a18d450422111a00acb0b15fe2c3401b803d005a010c00a8b0912ae0a9c0178677109a213c5578b09134626644d4826108421f2200acb0d006e00bc01e802d00862c2455789570faa00544f685130cee08ac46c8b0709de2c0c30a887d115a007c18280bf04e2170416585d702f212ca021c01508e62c1a01ecb0b006e00bc01e805b161a08cc58489d90c3a255c4198053059e0b245838aff11861e5428b8b0316122acc37289570fea028400a8271070e2bfc38d85b102ce010c06b8351024a063202dcb0b160e00bc00a8b0d15fe1e545808085160500f601e8aff005e230c586883d006e00543ca805b1612255c3728ab30a8a0a74581861f0e3616c40b380d7160e2c2c182801515fe180c27787f509aa044c158405b802a016c01e408b8b3a2c3202dc5ef161500f657f802f16021e54586402f960e2c0c0178015161608cc172812a803f006400f402f96162c1c00a838701162c3401e802d155e00dc4ab89ed13e62c0c30a805b09de21f4182873d045a00bc46c855110f62c344ab82a715fe26640b5402f856e067c01784ef0445016e01e808b005a00dc58189f3002a0424797805b1a3e02d42398014816b3a1c2d8899f0e5202dc71a8dab007a2c0c1b88d811ad6325c6568aff16021dcc0a98d731b1222a418182b3081e38fc0da81e1041626243a68037011613f42508e910efe1c2431280d3049618c4433864d1a620b9478a80151d8e02d44028663040204ac0fa8d431a8a084431a8717042e212a05bc0db15fd016e00a803d006e022c01689f302123cbc6d58c97036a35ac0f0820b13122c0c1b88d81195a2bfc580877302a635cc6c488a906060acc2078e3f0c4a034c125863110ce13f405b8b0d007a00b44f68b030f8a294c43d801507e2016a05bce870e9a193406a8e910efe036c05b866304ca099c763831881b72c344ab82a713a6244c09f403d807a2c1a057c3bb0b9900f600a8037007a022c586895715662bfc3728b03010a00bc1c380ad09e610742a9885f129d00f607082511e5e0054284808b006e2c3418d8f0709fa36ac78a8c97036a2bfc5808cad0ee6054c3b381d3131200f42908e350bb6392c4608887015e066c58140af9a6215dc20d80db0df6070a01ecdab011600dc64b81b515fe2c043b98cad02a61d9c4c48b0d12ae3b1c0e980e104a23cbc00a850916060c6c7838ab309fa3c5446b8615048608ac71a899f0bb600f474383311c9623041998e531c7a02bc68f852f0e42106c0cd8d3081c32c1c58680370116255c5598b03002a27b430a8677108208ac1538aff0dca0e1c08184ef060a1a9c470802f01ca18cc31a80e109de0e1c58184c30286088c219817507861ef433983ef07d20a7c1554103802a00dc586808b12ae2acc33b89ed0a120a9c55f8ac3160618541158ec71b022bfc37284fd1b56325c0da8b01195a1dcc12181531c6a1d9c0e989890bb6392c4608887133e0944797803d1d0e1e343268103161a255c57f8b0113da0a9c55f8ac30dca14fc4688a530f8a26e4532872b134626a44cc8325061a0eac39385fe8207347c05786fb1d221dfc41882670632198c05b819b133234c41d5849d139a275c40f40e196060c140568999113207d442f84b6807b130c1c3803d069e25e41e18273096e0f341e58572817f1fec166409186460dea042c347005e10540a1403d8b62130c1c3834704f600f4042867f09c1022e00a8b0708e6) (q (ReplayFast.packedGroup 6 0xdc03f84e102a61ba4036400b9606018c03280131616000c31d82330ff21f1431b8b0d14b20ddc725852f160e139c1b58d310c3600dc0d280450a2e27b44fc8f071d8e020408881d51b56013c64c806b0bbe044c2e081f1124a1e040688e330016018c03280131616000c31b8b0d0ff208cc31d8b0706d6186c02289f909ce145c3e28a5906ee00dc0d280810222013c03585c103e222e436d8ab3124a1e043c188790b0e064c1fb8c9905d234c402484a7083207d43f58741006600c46568731075e1eac15681230435012630d84e706d612dc39787b309a201442478cad064d002e0058317010a26244a18048809f2acc4e986e50afa1a6402788d108ae1e040c2875281032c2c0018637161a08cc31d8013160e0dac032861b008a27e428b8a590f8a06940318ab306ee139c4ab807d03e217041c0827900d614840b6407d961a249445c887906ea26642c3406b806e186c17486350c6619a42b3856d026201ac1d780a500fa01bc2448075092203c445e81c9000d01f623d84a7123e07d2035c039008e12a407540639616000c31b8b0d002618ec1198b0700c62c0a032cb0b000618dc586863b00262c1c1198b0900c62c0a022c7c5161a011429481990575018e52c84e7098e102424187a103e210942e0851709ce0dac30d807f130a249c0a94053961a255c4178ab3064615f429089b703160e840c189931219011604c88a6805b13ac01b80cc80272c2c58284cb160e00b40094041892a11c4032806301e500b642a871680272c1417480130f8a1f642d1401396062c1c0018b0b0082004c580811b0e8200b43738090802701045818b0516162c1c1c3803f05d201ac26585b1077a261c022801306d6186c39287330a6e14941e8856a808b0ba45858b05099600fc04b867b000618dc58683870b62261c1a8889f077a0fac1f68ab300a62c0c31a8633136601140598193046207a435180910e62020404e87350e5a03cc0d5823b00e20c2413a404585d22c2c58284cb007e025c33d80030c6e2c341c385b1130e0d4444f8ab300a60ef458186350c660a64475861b0456263c4cb807d008a1cc439a872d06490246582803f09960e1c1de85b116060ba431a8633007a01140b1860f1306073a022cb0304e205c404d82c5020901065818b0516162c1c1c3803f0996000c31a8633014e2c0c035800304662c2c31b882f160a2c1c1c382e9099600fc04b8b0d1566038c33d85b1077a014c4c38351113e0dac273861b0152145c4fb89e9007a010424a80a511a201143a1897d054a024450f80e6814f2c0408d8741060a00b42d883bd017a00f437384e107da05c4053880b129a0a0a054c61b16162c1c273836b160a00fc2658387077a0fb42d880030c6e2c340358ab305d2025c33d80530c6a18cc14c88eb0456266400981a30e660b6c1e882f90ae6271c0a1803c80fb2c1401f84cb070e0ef41f685b1017a00b458182e90e820c1427080a904ea01f44a6803d010203ca059cb050b622c2c016803f05d2132c0018637161a0e4427087eb09f206443b6881880d72c1c58484731609012e2cf878d009501861c78a590e15014609d8b0880832c14035803c8007165c5818b0b160e139c1b5803700a2035c5858b07034e2c24059861b06d600dc028800309ce215445187a908dd000e0718b0b160e2c340d38b090006018405987f90faa00dc02088e51566186c17485450386106420e84a503ea1fac019814f0d2e0154411817d01c21daa06bcb010e822422028cb0d16162c1c0d38b09000601840598adb006e20f4559805113b2235c4cc89f706ea1b140c881f5038502ce5858b0705d2276c16b819f03ea02cc2578393021d02ce5868b0b160e01444ed82e905ae067c0fa81a71612018455981c280c32c345858b07000606841748b05099600fc1c384bb077a106420e82710fd6046c3988795067d00f658284cb007e0e1c0594003960e0ba458580030732195408b80d7161a2c2c5838003073208545848ab30f120184491892510f2204c30e89210caa045c18084e70a622f3c01e810b0faa2b6c14e80e30a96145c33a86db06d62c0c0ef885f075226fc4b181a506a200c424a80b111a9042e0018b070732045c17482d71605035e58087410a662c0a030cb0704aa2c1201ecb0700060e6401e8b03067e276c0cf8126807b200c5868b0700a22b6c3ea83990f2a2c0c0308923124a042c5e78b0b160e036c01b825107320ba4263857f1222035c2088653007a1fac0198031029e1cec333873107ae0f3c218842b086a04c41c182ff031a145c09f81a482171e745844061961a1e5458382e916162c14016867b036a132c01f85b1111e122c584873109f2018407187eb0d7d03464978b0905d22c2c265803f126207b2001c0031605010635d87c10601000e5838b0b000601043c48397072600dc0874041961a010400181bf03822c24559861b15b62c2c58384e705d220cc400851701b600dc3fa81c3083210740fa87eb07b606443a0803305e2152c58084cf0cea1b6c08581df0f061a5c149897c80832c2c19f819f13b62c1c09385eb0dd1000e58681bf03822c2458382e9161601440e88adb10661da4417861d006e000c020874103e901064fb8b0915662c2c58088e5128e1e9c0e684d702920102001cb070a2e1fd401b8b091616034400181cd1602) (ReplayFast.packedGroup 6 0x7f43b14029823a00e417987a50ec613443b24023937626f431040039062008c00140138b3e040a005c23d0466079a001c7071d3a0432000cb0b000618dc586863b0466004c583836b09ce002c1748049008a170400085170a0a02644c6804f12b6248c05885a50a4a2c0c38589be80032c0c015800316162c1c01b805116162c1c015846700161fe400182330c6e18ec0098049006e186c6988d1f039625ac4d881250b1a007400d81350072006402285b70b8200a474382e909ce0dac58686350c6600045858b070056119c30d800b007201142e087f9000608cc31b863b002601240148b0d15660ba41b586350c66255c029805d02f21bac2b4813101d603c426884c1012a084c3c183a90d2e154c1a881a301560d94270400190e611dc2378cad01561efc1ed8085000227b44fb89f91e0e018c4ae87811d8e16ec25b81c5117206442be8e3309821b341b38c9903f60a541c78a5508da1c742ed806502f201041bc83fd01ca23c41c68dab02a202bc442406586d61bac2b482130a6e073a031c00b00722c1c02285b700522c2c0018637161a012455982e909ce004c31a86330c7602c41a88063048a271c09b80eb01e2134445040018132263429480010fb200c44df402b80562c0a031c36f09a212da020c0fd0e9500ae02285c100062c2c31b863b002601240148b0d1566002c1748b0709ce0dac31a86330c3600dc4f4802b094e215420c841d03ea1fac0c8874100662c0404b86970f060a4c0208b0d156608cc027899913ee21e419b4041808225f41d781df0ad209b413782db053a1e9c41d854a8057000c1198b0b0c6e18ec00980490c362c1c1b589e9001600dc02285c109ce2c340328b0b000618cc31a8b0706d6139c02285b70ff208cc31b863b0026012430d89e900c6170401482e900d6000c1198b0b0c6e18ec0098049008a170402786350c6604c401583ae80d71bfc02e406580d211dc0c6847f08f225744ad8367032226b2031cb010fde02b415088ab023d01765868ab312ae20bc02789f700fa00bc02e802f12ae2acc115883d108221e436686a314aa0714273837910b20c2446f82db028a1e0c04a883907b61fac25b836509a21d7202ec08b0b0e26641ba878303d21b3404a81910d46293441c885909c2237c1b284630eb9013e5868099131a013c4d285f2809f2c3429483a10fae0bda022cb0b160e139c1b5804500ba013c1cc804680bb2c0c0018b0b160e0dac33480450c6a18cc30d80370ace158402e8b0b000618cc31a82330c6e004c02481310ada2c1c233803900522c3455982e912ae014c07580f1094e13044308095042622f43c1800704c6154a02ec0510262186c17484e706d611bc055826304de0f6c25b84c102522182028c4ad0832107403681f4808b000c1198b0b0c6e004c0248b0d15662c1c273836b008a145c5ca8099009e0e64492892311720f9443c882f11ae224c42a872f00d2158c063818d02e22c0a027cb0b000618dc02482330a2e02640098507172a14140148b0d1566002c1748b0709ce0dac2d28051094e215420e81f5105e151414c83a10fd606440198b030456187404b804f05b6158c3c186f104de0df440c40518a2e000c11985a51606000c1198b0b0c6e004c0248507172a141428b802900160ba458384e706d62c3430d856302f2013c087846f0322068c385826d04de05a416d883d065e2672027c517161a2acc4ab88d7074226644d287830be602544bb8878808b2c1c0228b0306d6186c13c856713d205b2022c0031616011402884a710aa106420e804f160501465858045160e0dac273804d1605013e0018b0b0c6e004c0248029161a2acc1748b0709ce0dac30d84e102a600cc0208556809b186c4f480ca808b000c1198b0b0c6e004c02482e9160e0dac31a863300a62c0c30d80370ace27a446a8131008a00ac253873f03e901160248b0b000618dc5818233161a255c417801300a600a455982e901320e844cc89a50f0617cc04a84b9031603bc41c836f0322129c25483510ba61382015c0491616000c31b8b03014a2c344ab801300522acc1748b0709ce0dac380890b06ea1e0c03781e9097220e40c8836f0baa1382014c00b16162c1c2738013000618ec11984c708121e841a3804d00561704014851700a22c0a015c04d00722c1c58584c709ce0ba41b580450a0e011c374808901e600ac02e83dc808b013400c8b0b160e0114581404d809a004c58580030c6e2c34119863b098e2c1c27384090f4202e402480650a2e141c2aa85a5009e018c3974065809a2c2c5838b0300a3120c028404d96162c1c02685170a0e013c581836b0c3615cc424404d96162c1c0268b0280c7110c22087af0569013e5838b0b000618dc586823300922acc46b8b0304560b7a026c61b0906054a014c039098e0ba42d285290fb201340d6802901e6057404487c280932c2c5848409098e2c1c047804900c601242e08b0b16121024263800304662c1c27387a1011e0d1c00585550b362c0c03f84e1029a0f6c0274063960601461a3836b0c3601fc27089e907b61fac027c73300620462024cb0b000608cc58484c7160e139c20487a10016013c28b85a500922c0a027cb0b161210242638b07011e0114581404996120d1c26382e906d6186c03f84e10ae60f6c3f5870b00621162022c3470c36)))) (q (q (ReplayFast.packedGroup 6 0x139c583400f833a083458580df161a00546a28d43104e20b40058b0505ce0024119803500a62c244898adb15a62b5c295806b00b6255c5838363072e0e4c2738b03001e1612035cb09160600240058b051226059c00a82e7000208cc10e824f160e228c458405b92de06e419f8b0280a700540298015001208cc02d81a30c122c1a02dcb0b01be2c340048adb002a08cc19f8b02806b06741068b0b01be2c3400a8aaf12062c242638409011d009e4e0881e80170054004823304aa2c1a004c0150a5e0b941088d451a86085c4b3896b0002059c0048027041a2c2c0058517075e0d8c58384e71606087438485eb0c3600dc06d83db0aca0214477848702ae0fcc4be81f50706098c1cd870a801714bc000800b013201f404086f51d0e02440138b0b007e3b1c10689670e22002474e81671e0e21c46b581e302561be436b839f0422347c6a28d43042e25ac1d7805b1c6601c4037805d084a01ac7258cad0cd607ec3d1804b118200d2037cb0b00de00dc581406f83ea009c585820d00dd01c60138b0b041a067c0d181f500df2c1c037868703121ba41a0406f810e20e4581405b86c62c2c0b382e50e4a16c426e87b1011207d430088ef064100fe582803f0996029202bc517075e23d2013c00102ce1d8458140098a5e002c000807d05ca026c0fc802701360264586807d12ae1be436b82a5001600041728d451a86209c416896b13a2272c5e58b0b05de028c04d807d13a607e41728009011a01c40764009813601f44e88d451a8620b44138099161a272c17789570122029c37c820d000a01bc02b80c51a8a350c1aa809b00fa2744416882701322c344e582ef03f2022c4ab86d7054a002c00082e50422085c4fb89f900b62c2c5868bcb12ae000417280970a2e274c0fc81670c162a942a484631606071c2d780090a5a220204bc9f30f0625bc45884b903721ee40908875012d016e580802f08c62a940d887830b0e1b54367805b1172286426b826b0d05015e04d807d13a235146a1882d104e026458689cb05de2f2c4e981f912ae1be436b82a500160244297896b00ae02344588247154a118c53385931602027429485170791015e586895702ce000417280ed01d201c40e381b900ae182c315838b0f71015e2c4851700ad029e2c48aa508c6299c2c98529013a2c02051c0a3011a22c4106860b154a17dc231838b14ce164c58083af05fe2c1c1a187410dbd009e582803f0b46009c05180a500e203ca052cb050b62259c6a1820d0a2a0d2c47b8b7d160d009e58285b1007e059c4b38d43011a021c10685150696009c08a88f68147143c4f9409d845a2c0a04dc08b01322c3403e89570df21b5c152800105ca026c4f985cb06de02541a887b90a1e1804302809d04d2243c4b28b0b0ae20b945818b0706c2036c00f80f509820e0c06780ec813b0264586807d12ae026c4f980010a5e0b9437c86d7054a022c2e580950a1e0dbc1a88b05007e16c426e8b0b09961a0407986e100e2197a04dcb0b0c16002c0b3809b013a0264586807d0c16022c37c86d7054a00041a8844f012a1ee410e8b02813b150c5ca85408137182c04586f900fa1b5c1528099161a000404d8351089e02543dc821d1605026e583800b0b5e350c0dd8099161a01f45558aa50c16059c00082e512d602043a485f70fca2c0c14683b1043e036c0c4801f0e8206a4580802f103d022e0b380010f362c0a005cb0b013601f404581f9001621544f184e7160d002e04d808b1d8e024404c8b0d13da01f45578871000235ac0f1812b0df21b5c1cf8d451a86209c416896712d60a9c5818d81041618741b8809d1262274c4958923124a27444e58e33160e392c64c8e610fd20bbc0fd864701aa36ac78a8e9d10921ae44c48e871152167c383816b0015027603e8099011607e404d8399161a27b44b38d43160a00fc04e852f160a0b943ec85a2813b027458180810002237204ec20d0a2a162c12e408b960e026c1cc809101322c344f6807d12ce350c045885512ba256c4518957038a18d431985bb09ce2c144f18a51098222d400f836b0c1a12ac1f2408b813201f45868081155e00046a28d431606022c48981670ec20d5437a8172811701f404c8b0301360e6458689ed01022abc0008b05007e132c04e8b051a8a350c01083e901160d540ca83c2813b2374106409b960e0264586809101722c1458584cb13da10944a485b5010200041728d4312ce25ac25e84f90a2a02344768b028133037c585409792962c0a048c801160d023e22a80c3058101f600a807d1615022e58283c106920fa41dc4089890e0d2c201408596160c0435b894081030874581407d92ce25ac18f8b0880f7171c585407990ca1e34084865680ef00043a487ea80df0a3c581406d899e06ca024c54d009101ae1cc86c1160d018639c85a680bb0b9c030403596060dc46c08d6b006a0784105805c80cb1dac0cc889680232c1471a85090022191a031c2e70fd6168a005c96910623a9413388050015003e1198adb0af601dc03c800e80772c1c1b5812c8033006458382710076132c3f082ca80bb050430c400b81b2197405b80bf0015000e78388c11d3a000a020c1010081014e00082250bd1014605181d900f6158a027c22511f5012638e882080071c1c46480b50bf2000c07b404595b619da015c2f30072) (q (ReplayFast.packedGroup 6 0x5dc1b74091802a061c5814017802e2c2a02ac19b16050026004817b0e3900d658580151606015418480350bd6203c3434035960600d430d87f4806b00545858b030136119c0c68279160600545858b0100aa16dc2de8309043a114c25980ad016a203c440817507a6133c01a405596162c0c00a809b08ce0ebc3ea8b0b1606005458084ef033617ac30d809101f61a1c02a8569003f0e04480401396060054585809b0c36004c00f803c816b2c2c00a84ef0982121c05a40bf802a2c0c173821d0a1d02f64358b02801f00540078b028177005458185eb09f502e6581861b06d615ca05bcb030c220812036c0150c0a16b403640b5828e0052059c2e700290026698871d0d72002435689b1195e072c34e8d1e8127027c0494081813e0202039c09f00e5014604f8050815f027c3474029813e00a202dc09f00b5002e04f800a808b027c022404b813e012a001c09f000500be04f802e80fb027c03e4079813e01e203ac09f00e902ae04f88d680e3027c038406f813e01ba054c09f053901ae04f806a80d3027c0344067813e019a031c09f00c5029e04f83c71619029604f84268047027c0114061813e0182051c09f13a9014e04f8052809b027c026402d813e00b2050c09f102d00ae015809f81be2c2a027cd6b160636041b8804e813b015416540838ad6020c06483e4813700540458b028133059c17988690f71024e02f80230089021e58581a3033e07d404c4033802a0b9c019808f03b61f140b7407f898204cc075404f8d72013a02fc0151612000437a808680af0054119868f13b5013e32b800912e100467838b07160a142400a8e4b002238d46b58b031b020dc44b886570e0e232405085f901ee20c43bf89691d0e024c303834f09a60874045807f009e229429382bd0eee163a028c05100be161a00cc01915fd0086010801d00ad00fe01f801481331774585409785ce03ca036c63300d9013e000804e8123041c580408f85ce1c2a046c0010bed022e00089fa811300043844087843a2c0a024cd6b0091006600d80188003000400a4081961a213c2fa400b80162c32022c045161900be0178b0c80fb153c586407987ee2c3203ac2ed161901ce0f88b0c80e31714586406f935a2c32035c7a7161901a63c08b0c80cf164458640638be62c32030c2ef1619017e55f8b0c80b727dc586405394fe2c32028caa5161901365558b0c805b213c586402b93da2c32014c9f91619007e016822b10fa2c0c00a85eb09d620f45e4884f109a22e400f836b160600542f587d5015a0e5c374868702ea0ed40af821f0cca15940de823f01f20c543c985b903e20ebc43081e908ce1abc015401f809a07a40c8884f109a2f2447e883d06d600542f584eb045629fc547801f0b8200ec02388dd075d007e0f489f7002a17ac34388b90faa13ac056831d071e23740b3801f08ce135c35782eb0051007e0c683af00ae151c0ba81f5003d013645c836b0faa005451e85b90076011c46e83ae805b00b45864035961607d40aa402d81be2c2a013c9a70ab9008e1888b0c803f02ec34f40178832017a009c22b10f9003e0b3879a8017002c583819b1605002e00a8855002e00d44ab8015000235ac698895b12ba002c58580230c6618d4119859710aa00240138d1f039626c40098b03043a186c02680ff0322007c47e818900e6153428283690afa1c2401689e9193232b40078b07027a126a026c2330c3600540008761043a2c2c319863505ce26b42e08b0709ce0dac03d86e90e5e0f9402380c701ea063421f8257058a03740284017960a16ec583400f802a00046b58d3103c6002468f866b0256007c11c824b161606440c484611c66176c18d8f071e2a08cc1738ec71d3a27c47438b071c96139c4608053001d004e4ab8015000235ac69881e30012009c68f81cb136219ac01182330016257478a803502562c2c319863505ce3b1c74e8597032e005c112819f0f0223f400f8f070a9a08e44f8831b00c600dc0ac824b1d0e38cc6bf87030bb625c400980791c962302013c95b004608cc005895d006a2c2c4ab8855004e170402d80ff114e145c0268b0280b7255c583836b1616139c00a800110aa1e040cb86e9008e0f9458187610c3611dc2b987e680a70054046825700ea019c2f3404d960e0dac2738985124e013201ac015161617ac5814027935a24940f8400f80f2004c758800f1d65008e00a8b0b160e228c58185eb07b5007e698885c801f24644e486570492000a005c85510de1c4c5834009802a0024119800b16161b2426f400b801600540008b0b01be2c340048ad715a6003c32f808d0c422c1417382331a862c2448780530346067c0dc81b7003e2c14584890f15ae2b4c6a28d43104e20b43058a7b154a1eb440f846301e2251403085ce803f007c0118026803f25bc42a8957013e0da432f808d0c420014585896b049a00d425a8069099e130430b801e80a7005458580df161a002456d8233067e2c0a007cb0b01be2c340048adb002a08cc029840103461dd417382d9001e18140b382111a8a350c10b800103ea2c0c183898106ad014e10e8b02801f003c58580df161a002456d819d041a0054119834300a6276c581400f9616037c586800915b60054119805b001e059c0ce896b0761016e02989db1605014e00a80090466216c36f8076806b) (ReplayFast.packedGroup 5 0x2e40d78153126e1e5c388818d0a2e1414743825d0a52043c719800d03220e5c01d83e5195a031c069896308ee049413188551b2a36044da80a903f635ac3d186b90e3a23040258f07073a024a00ccb031616186c1b5809b00060ebc00984e7160a0e1c00c8b0b002a2c0c582838709960024097877904aa0f4416885b2803302e42a8401384a62c0a001c01516062c2c00184e7016617ac0b383db00b20b44043400396062c2c00a8ec7003a006c09a87c7119625ac0048801015e01543ea809b006a139c698800114b201f46b58e4b193217ac0f1812b01aa19ac00f8517005602cc0c38cad0f5601241258943002601e400c8e330006013a00fc01516161f1c4008a59015e1f541b584e7072a22d4023401396062c2c1b5861b09ce26143748082802300545858b0306d61304267886102c1003e581861b003e1592004c01516162c0c40080350bd602bc02a87d501360dac30d80210a2e2e5428386e90026002401d875b0a520194021803c801300545818b0b1d8e200401a80011ad6017c05080af0042360402a8d3100261c6464c80d50d720dc40f1820b1166002402285eb0a0e1ba428b82f309fa1f5404d8cad001e1d544f28e4b198614a43d58e35007e230404f8010801f2c0c00a8b0b100200d400080af0042145c02f80a1002622cc34d8099012a02944d489a3134a02ac02680510e3e17ac3438191001e015401787d5013623941b5861b00ca156c021814b030200f4294806314ca1fdc34680610e4605fc2e7818e80272c0c5858015006a17ac01085070dd21a1c28b80af11ca017c0168b0b002a2c0c40085eb00421a1c0c8809b0c3608ac009802300822c0c00a8b0b100200d42f585070dd2145c05787d511ca017c294806313ca26840134041960a00f42658717051205c4235827c805b02943a08733134626a431f4021802a2c2c5818801006a000400781670bd602bc02a87d5013623941b5861b0fea00f4010839907261ba40ad81750cca06f42b485b900e6019c1d7806b05ea024401640219616005458188010136186c3fa803d006a00040b382f3015e01543ea88e506d6139c04185c10b7a14a402d806b004205e40208809004601bc04e86f700ea02fc05e860501e9008600a8b0b1606200401a80550faa02bc04d861b0fea00f4273836b01061704294806b005216dc2de8001001e059c179805f0ad200841d78039012200b401b805311721bdc03a80a7017e02f403f86051101014e00a8801015e1f545208073071e017441482d1024d00b63ea80af0a5201ac02d8029005e017c05088e5005a014c01180711172135c35189f5149a2954499893502fa))) (q (ReplayFast.packedGroup 4 0x17c0008167001618cc00e80db043a0b9c273850f011a025430587830036005400e86f3041e005458182e7000d006e4778011138e04cc1fc400785f2001a00cc0891605005e00a8b0b1606000c2f586e913b6049a007c01516162c0c2f585c11002145c3438529013e015a006cb0b160600542db85c1000600042f580db043a0b9c400861b02ca1fd43e685170d0e180428d8009011e08cc3e28528800b2c0c58580150006022c1d785eb0dd216dc06d821d05ce0dac30d818d016e002431980050fb21f1416d88bd02ce130424383f300f60e0c0fa800d16162c0c00a81790006000405b85b70b820874173836b00aa1f6435582db0c660c2412d88bd02ce00cc24383f307360e0a006c08f0a3a15a2002c01516062c2c00180db0b6e17ac37480b7001208cc2e088010a52145c00b800480130054581821d05c60212002cb0b1606005400185eb03121ba402a836b09ce00141e88732800b2c2c00a8b030bd6027400783090fd61762001c01516062c2c400805f06d6186c2738055006a239404d87d5015e002400183af0026006400685c10a52145c01487f50aca003c0c681790d46001440880a300d217ac04086e90e1e027406080b0801b2c2c5818ec70032186c1b588010136000c1d780131c96002474e80af00aa1f5402f84e71a62) (q (ReplayFast.packedGroup 3 0x54585861b06d60004173821d0116036c003801516162c0c00185eb01b6022c10e82e706d6186c2738005017206bc0ba86e900122c0c58580150bd6186c1b58005035e05d437484e7008d00260c68153016e1a1c1f281f30c460fcc012800911de0be416d4007960a1f1c265838700da0ebc00980bb0ef209c41f683eb02ca05c41ab8406800b2c0c01b801516162c0c00185eb01b6087417386e9001a001400387d905b600c417c868703ea0224008807a800f2c0c58580150b6e17ac374800d000a005c319801d043a0b7c06d800f003200e400382870272004404b807b048e10640fa80770061001e5818b0b002a) (ReplayFast.packedGroup 0 0xb071606))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840040040000040800000000000000000a0008000000820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840040040000040800000000000000000a0008000000820200004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840040040000040800000000000000000a0008000000820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 87, 101, 103, 175, 182, 206, 218, 230, 235] 0x840040040000040800000000000000000a0008000000820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
