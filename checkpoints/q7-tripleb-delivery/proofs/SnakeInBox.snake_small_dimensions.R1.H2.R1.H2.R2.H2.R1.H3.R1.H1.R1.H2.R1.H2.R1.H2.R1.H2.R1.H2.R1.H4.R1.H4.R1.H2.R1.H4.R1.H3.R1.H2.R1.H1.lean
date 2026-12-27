import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c638c3)) (.fork (leaf 0xb215c2a819) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x14620c11803)) (.fork (leaf 0x19e27c4788b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11e88c)) (leaf 0x1ca2d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1c61cc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021e43b875) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdedb624c)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1742a84d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de39c53867)) (.fork (leaf 0xf21d439865) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd159b244)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ce19c23827) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb155b2b4)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14622c41803) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1298a2)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3344684d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120890)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ca19422825) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac568ab)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x114a27)) (.fork (leaf 0x1021f43d85d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe3dc024e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021842e851) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1942a845)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc39857) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd85a9248)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb956b236)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x87)) (.fork (leaf 0x15626c45883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf05d9256)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d232462889)) (.fork (leaf 0x1b21e42c857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xda1341680d)) (.fork (leaf 0x11518f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1141df)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11f88e)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ca19431825) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ba3544e895)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe0dba372)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xbe16c2b84f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ea1d439865) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd4da2246)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d21e434865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xb5563234)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15226444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xecdd2254)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be344678c7)) (.fork (leaf 0xc21742d81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2644a893) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3a472865)) (.fork (leaf 0xf61cc29833) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcd593242)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ce1a433863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee39c6b8c7)) (leaf 0x14227c4781f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe65c5388)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c234466891)) (.fork (leaf 0xd619431843) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762744d88b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdbdb035e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xe21b43282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11d80a)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2744888d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf45e1258)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19231c62889)) (.fork (leaf 0x1b21842c857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x15222414809)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc3d802fe)) (leaf 0x1ce2dc53827)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b635c69893)) (.fork (leaf 0xda19431845) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3344e88d)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdfdb836e)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de37c6784f)) (.fork (leaf 0xc217c2d81f) (leaf 0x105603262))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd2d9e33a)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d21a433865) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x10ea1b)) (.fork (leaf 0x18628c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xeadce252)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x4207c0e81b)) (.fork (leaf 0x1a625c49883) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61dc39863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcb58f240)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be3646b857)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba354668c5)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x128820)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233c48851)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xa213c2684b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12581a)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbc5712e0)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5b036)) (.fork (leaf 0x15a2744688b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf25dd256)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da374688cd)) (.fork (leaf 0x1b617c2e85b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a224447889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021c43786d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc758730c)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd219422825) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17a2ec4e89b)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14585a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xbe15c2781f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644b889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1d432855) (leaf 0x141852))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd65a5348)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x102169) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11b806)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e470881)) (.fork (leaf 0x13623445883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xee5d53a8)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1742d84d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcf597242)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ce1dc34867) (leaf 0x13783e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c728e3)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2022043f861) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe75c738c)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233448851)) (.fork (leaf 0xe61ac33863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xea1cc32863)) (.fork (leaf 0x17627c4d893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc33857) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c237c6789f)) (.fork (leaf 0xda1942682d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc05792f0)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2744680d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12d82a)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc21642b849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x12222408809)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc357f23c)) (leaf 0x1ce2dc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635469853)) (.fork (leaf 0xd219431845) (leaf 0x110619268))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023fc4087f)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021e43a869) (leaf 0x146685508))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdf5b736c)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1742a81d) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2644b893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d439835) (leaf 0x140850))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xd1d9c336)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646a859)) (.fork (leaf 0xd219c32849) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb255d2b8)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14624c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe9dcc252)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x16625449883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61d439863) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xca58d240)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2ec5b8b3)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021f43685d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe45c124e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234467891)) (.fork (leaf 0x1021842c851) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde19c27847)) (.fork (leaf 0x13e2744d88b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a473869)) (.fork (leaf 0xf21dc33857) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd95ab248)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba56d236)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5602c)) (.fork (leaf 0x15a2444688b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xf15db256)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d234464889)) (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14224447889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023846f8d9)) (.fork (leaf 0x10116f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc6d8623e)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ca1b434865) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee35c5b897)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf61cc3585b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12789e)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xbe16c2781f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e27c4b817) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21d432855) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd5da4246)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a432829) (leaf 0x139842))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb6565234)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f470881)) (.fork (leaf 0x1922a444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xeddd4254)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1742d855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1422741081d)) (.fork (leaf 0x16a2744a893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da39462865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xce595242)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1a433847) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2844f81f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043f87d) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe6dc638a)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466891)) (.fork (leaf 0xe619431843) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ee1dc39857) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdc5b1360)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbf57723a)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf55e3258)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1b21642b849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x11218f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde19c2782f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc4d82302)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1111d3)) (.fork (leaf 0xca18c22825) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1be33c4f88f)) (leaf 0x13a26c4a88d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe05b9370)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xc217c2b81f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x720dc1a833)) (.fork (leaf 0x16e27c4b893) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xea1cc32855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x123896)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21a432849) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb4561234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15224444809) (leaf 0x149862))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12a824)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xc21742d855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121812)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee35c69857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be35c678c7)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e2344668c9)) (.fork (leaf 0xce19431823) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3ac7186b)) (.fork (leaf 0xee1cc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdb5af24a)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbd5732e4)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x6a054)) (.fork (leaf 0x19a2b44688b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12c8a8)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3446684d)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x1a224446889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021c437831) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc8589310)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1b432845) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c4f89b)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x102a03) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe35bf24e)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c66851)) (.fork (leaf 0x1be17c2b81f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba15426845)) (.fork (leaf 0x1b22644a889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ea1d432835) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x124898)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61b435863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb8569236)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x85)) (.fork (leaf 0x13623c45883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x12b826)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3446784f)) (.fork (leaf 0xc21742a84d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x15a29416825)) (.fork (leaf 0x16a2744c895) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x122894)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce19c31827) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de3ac738e3)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2022043c871) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe7dc838e)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619c31823) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xf61cc35863)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3582f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc157b2f4)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11620c05803)) (.fork (leaf 0x13e2444788b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf75e725a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b21642b855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x18620c21803)) (.fork (leaf 0x19e27c4780f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc2d7e23c)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469893)) (.fork (leaf 0xda1a432863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f44087d)) (leaf 0x17627c4d81b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e43b869) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdf5b724c)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be33c6384f)) (.fork (leaf 0xba1542681d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2744a815) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd1d9c244)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235464859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb1d5c2b6)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x112a23)) (.fork (leaf 0x18622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe95cb252)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1b617c2d81b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xbe15c0f817)) (.fork (leaf 0x12e25449883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc9d8c240)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1722dc5a8b3)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021f43a85d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c64851)) (.fork (leaf 0x1021842e821) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe15c27847)) (.fork (leaf 0x13e2744d893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf21dc39837) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd8daa248)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ec35863) (leaf 0x13a844))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb9d6c236)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x4f01e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xf0dda256)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 18 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b234464889)) (.fork (leaf 0x1b21642b819) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x12223c46889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x116a2b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc658523e)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa34c62855)) (.fork (leaf 0xda1a432845) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x17e2dc4f897)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12781e)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xbe16c2b81f) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23a4738e5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xd55a3246)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d21a432849) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb5d64234)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19226444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xed5d3254)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 17 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a233c6388f)) (.fork (leaf 0xba16c2a84d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf616c1d81b)) (.fork (leaf 0x1aa2644a893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239462865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcdd94242)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1bc34867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1b235c6a8d3)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe6dc6250)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234466851)) (.fork (leaf 0xd619431823) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc2b837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21b42682d) (leaf 0x13b846))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11d88a)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2b44888d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf4de2258)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232463889)) (.fork (leaf 0xf21642b849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x19222424809)) (.fork (leaf 0x10d18f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc4581300)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1ca1b432863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da3345688d)) (leaf 0x1422744d895))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1ec3985b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe05b924c)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be33c4784f)) (.fork (leaf 0xc217c2b84f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x123816)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1d21c434865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11a804)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13224444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1a62cc49883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61dc39833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcbd9031e)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae34c63857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4b81f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1288a0)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe619c32863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xbe16c2784b)) (.fork (leaf 0x13e2744d81b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfe1dc39837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12589a)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0xda1ac3284d) (leaf 0x125643484))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbcd722e2)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x6704e)) (.fork (leaf 0x19a2744688b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12c828)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3446688d)) (.fork (leaf 0x1b61742d84b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba1540e815)) (.fork (leaf 0x14224446889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021c437869) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc7d8830e)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ca1d436865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba36c4e89b)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c66891)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x20230440841)) (.fork (leaf 0x1422644a889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0xea1942a835) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde14427847) (leaf 0x124818)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb7d68236)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5)) (.fork (leaf 0x15623445883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xeedd63aa)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1742d81d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xda19416825)) (.fork (leaf 0x1aa25449815) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x122814)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce1a433827) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3ac728e3)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x2022043f841) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe7dc8250)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe619c31843) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xee1cc33863)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xee19c2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdd5b324a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b42682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc0d7a2f2)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44680d) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12d8aa)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c63847)) (.fork (leaf 0xc21642b819) (leaf 0x12e82c))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be36c4f85f)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xc357f2fc)) (leaf 0x1ce2dc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1a432863) (leaf 0x110619430))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17a2b44e88d)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021e434839) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdfdb824c)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de37c6788f)) (.fork (leaf 0xc217c2d84f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e27c4c897) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d439865) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xd259d338)) (leaf 0x3603c0588ae1582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b23544c859)) (.fork (leaf 0xd219c32829) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb2d5e2ba)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x18624c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea5cd252)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 9 6 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1b616c2581b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xee15c1b817)) (.fork (leaf 0x1a625449883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61d439853) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcad8e240)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1a2334648c5)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021f42e83d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe45c1380)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e234467891)) (.fork (leaf 0x1021842c821) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee19c2b847)) (.fork (leaf 0x17627c4e89b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd9dac248)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbbd702de)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x5702e)) (.fork (leaf 0x19a2444688b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf1ddc256)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da344668c5)) (.fork (leaf 0xf21642a849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xde13c1780f)) (.fork (leaf 0x16224447889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023846f8d1)) (.fork (leaf 0x10616f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc758723e)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa3144a855)) (.fork (leaf 0xea1a432825) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x14227c4e89b)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc3583b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe25bd24e)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe17c2b84f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf61cc1d833)) (.fork (leaf 0x1422644b889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21d42a835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd5da4346)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb6d66234)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023f460881)) (.fork (leaf 0x11e23445883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xee5d5254)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3446788f)) (.fork (leaf 0xba16c2a81d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2744a893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xced96242)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ce1bc34867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be36c6b8d3)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x2022043f879) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe75c7250)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e234466851)) (.fork (leaf 0xe619431823) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x20238440861)) (.fork (leaf 0x1b62744d81b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b43282d) (leaf 0x128649276))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbfd782ee)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2744680d) (leaf 0x14c868))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf5de4258)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 4 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a232462889)) (.fork (leaf 0xf21642b819) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a2340e80d)) (.fork (leaf 0x11318f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11f80e)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ca19431845) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x17a2d44e895)) (leaf 0x13a26c4681d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe0dba24c)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xc217c2781f) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc32835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd45a1246)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21a432829) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb4d62234)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc778df)) (.fork (leaf 0x19224444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12a8a4)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xc21742d84d) (leaf 0x130830))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a2644a893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da39471865)) (.fork (leaf 0xf61cc31853) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x121892)) (leaf 0x1622b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be35c63857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c678c7)) (leaf 0x1be2844f88f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe65c5250)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233464851)) (.fork (leaf 0xe61ac32863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb215c2a853)) (.fork (leaf 0x1b62744d893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d638c5586b)) (.fork (leaf 0xee1cc33837) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fa3746689d)) (.fork (leaf 0xda1ac2682d) (leaf 0x126645274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbdd742e6)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x79072)) (.fork (leaf 0x15a2744888d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf3de0258)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0x1b61742d81b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xea1541a815)) (.fork (leaf 0x1a228448889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021c436851) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x120810)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca1d432825) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c5b8a7)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021f43d86d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe35bf37c)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe17c2781f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda19426845)) (.fork (leaf 0x1722844c889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc39867) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xd7da8248)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61bc35863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb8d6a236)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7)) (.fork (leaf 0x15623c45883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12b8a6)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de37c678c7)) (.fork (leaf 0xc21742a81d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2744c895) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda13425845) (leaf 0xd0d9a244)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646a859)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb0d5a2b2)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x12622c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x129822)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xe61ac31823) (leaf 0x134838))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4758e5)) (.fork (leaf 0x106a0b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12681c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11e80c)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12620c09803)) (.fork (leaf 0x19e27c4888f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf7de825a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ac821c4590219410647d88cca07f0ea47eb503d8dba1b7c4fd503b9fc218e4441862ca07304444f1503799e633d481ac807061627aa819ccd51fca335a818c77f0f021e0c3c28fdd10e221d44fd502f839a279a816c9df2016059a754c9e3021a3aa4089502b9336279c02f89eaa05327943a08a870e7d409e4cd894ca04b0e441fe82fb07e9408e59d8b3d1ebf190c04c89eca003195405789e89ff72efc7f18bc09ffb2f745ef900b93ce059438489e8a00f2f3451e8bcea0072fe45fd8fff833a279a806cbeb1fd62fb280fcbab175228d45bf50199726040c5ca5021a0422e945c98b952026408480b9009174a40645aa8b6516ee40848049015174a40645d38b8b171a2dfc5b98b63203e2d4a809cb6914622daa80ccb9517262d2c5128b4ca043408480c900916ce405c5ac90131692403c59c900d1ffe400c803900b1ffa3fec73f8e7d15913fee7fd8ad69ffb3ff4572500ba0162bba803d00715f9400e8018b0c9fff3ffc58e500da01a2caa80cd009202e4054807901116f62df45b48b6b16ca2d545ab8b4b169a2d145998b25203240148008b05160e2c0457a8f5f15e5406658a8b0f1622041480c5021a012405c80a8b8f17222dfc80e8b7716ca2d5c80fcb431676287459e501d96fe2da45168b6aa037406c5788fdf15e5406e8008af4a0331ae44f1500996b63fa45ae5017a02a404c5a35015a02a405c804900520022c5c58c8b11160a2c1c5808af51eba2bca80bd011164d40568078b34a027404c808900d1651404e8078b36a0232c7c7f38b20a01f2cb47f08b2ea01b3ffc8048b1a9fff400c7ff8b0aa007401c8018afaa00f402c8038aeca017402c8068e7d1cf62b1a806cffb15a9402e7fe8ae2a0133ffc8028b089fff400c7ff8af8a007401c8018aeaa00f401c8048e7b1cf22b12804cffb15a5401e7fe8ae0a00b3ffc8008af69fff400c7ff8ae8a007400c8028e791cee2b0a802cffb15a1400e7fe8adea0033ffc5739001200639d47398abea0073fec56650019ffa2b6a7ffcfff200239dc73a8ac0a0033fec5674fff95ba3ff64ef8ad89ff7276c5654ff980122a140054ff780122a0c0054ff580122a040054ff3801229fc0054ff1801229dc0054fef8012296c0054fed800a282c0034feb800a28240034fe9800a281c0034fe7800a28140034fe58002280c0014fe3800228040014fe1800227fc0014fdf800227f40014fdd93c227744fb4fdb93be276c4fa4fd993ba27844f94fd793b6277c4f84fd5801627640044fd38016275c0044fd1801627540044fcf93a2002a7e6c9cf00153f2e4e6800a9f9327140054fc7934a002a7e2c9a300153f0e48d800a9f8324640054fbf922e002a7dec91500153eee40a80069f73204c0034fb79022001a7dac80f000d3ece40680069f63202c0034faf9012001a7d6c7e100053eae3ef80029f531f740014fa78fb6000a7d2c7d700153e8e38d80069f431c640034f9f8e2e001a7cec715000d3e6e38980069f331c440034f978e1e001a7cac70d000d3e4e38580069f231bd40014f8f8de6000a7c6c6f100053e2e32f80069f1319740034f878cb6001a7c2c659000d3e0e32b80069f0318ac0014f7f8c52000a7bec62700053dee31280029ef3188c0014f778c42001a7bac61f000d3dce30e80069ee3186c0034f6f8c32001a7b6c617000d3dae30a80069ed3184c0034f678bc2000a7b2c5df00053d8e2ee80029ec3176c0014f5f8bb2000a7aec5d700053d6e00385d500093d6600385d300093d5e00385d100093d5600385cf00093d4e00385cd00093d4600385cb00093d3e00185c900013d3600185c700013d2e00185c500013d2600185c300013d1e00185c100013d1600185bf00013d0e00485bd00153d0600485bb00153cfe00485b900153cf600485b700153cee00485b500153ce62d880089e6f16bc0044f358b5a0022799c5ab00113cc62d380089e5f16940044f2d8b460022795c5a100113ca62cf80089e4f161c0044f258b0a0022791c58300113c862c080089e3f147c0044f1d8a3a002278dc51b00113c6628c80089e2f119c0044f1588ca0022789c46300113c4623080089e1f0c7c0024f0d863a0012785c31b00093c2618c80049e0f0c5c0024f05862a0012781c31300093c0618880049dff0c3c0024efd861a001277dc2e500013be617180009def0b7c0044ef585ba0022779c17d00093bc60bd80049ddf05e40024eed82ee0012775c17500093ba60b980049dcf05c40024ee582de0012771c16d00093b860b580049dbf05040004edd827e000276dc13d00013b6609d80009daf04e40004ed581860012769c0c100093b4605f80049d9f02f40024ecd81760012765c0b900093b2605b80049d8f02d40024ec581660012761c0b100093b0604080009d7f01fc0004ebd80fa000275dc07b00013ae603c80009d6f01d40024eb580e60012759c07100093ac603780049d5f01b40024ead80d60012755c06900093aa603380049d4f01940024ea5805e0002751c02d00013a8601580009d3f00a40004e9d804e000274dc02500013a660028023000d3a5e0028021000d3a56002801f000d3a4e002801d000d3a46002801b000d3a3e0028019000d3a36000801700053a2e000801500053a26000801300053a1e000801100053a16000800f00053a0e000800d0005) (ReplayFast.packedGroup 6 0x450e4a38aaf12953e7e7cf89e4a283278c1668116a17f27a44f28f931f3e1de289cce2b1fe638b2863c7af0f82431c529829a9f5f432c01a80371d5a00e474f8e9b1d3a3f7c7d789e7227227947f3898b11ca279c16389ef2232435c333912513da44142b9913a9f5f3a7474f8033006a27944f391071d363ab48659139007223948644fb1a27e279c4f28fb11f0e0b1c4f789e721aa427480581630a22440c7ee8faf222244744a2892d0aee42fa89fc2c721ad44f6237853ca27744944f690f513dd44161cd83a311a944be6c384031b1143a66fb8df912ce25a47ee51078f5e0b1c863513993c60b5c08b50cf8f5e433a7c5c3930a6d44ce1c98538a263278c5108110a00302b480089e2a1ef358c6b951359b823fc46e1510d9c964432865d0cb006a279489a898b13de279c87b8ead1d623a8474d8e9d0b32295c89088e521a627ac85d836b0a220f6c1f2897b125a43fe2a78536a19727bc87b8eb11d423a6c86590bb07b60f9410490fea243278c1668110a1973a74019803721ee239401a89e5131627bc4f38ead1d5e00e474f8e9b1fce3f7c86591372242433c89882cd05a2278c800890321c24424334869b1f0e27a44f2898b104a27bc8998fa11f2608247cd8f8b0ef61dcc7bd8fd91f4e42cc89488d513da15c41cd846b0a6544c67f38e9d006600e401b803521ee27bc74d8e9f1d5a279c8659131226f27944c588e5104e21643d791031fba3e1c33a869aa26b27bc2cb8e9b1d423ac487b89e7223e27bc01a89e5006e00cc7568eaf00723a7c74e8fe71fbe432c89a9001226e27944f7898b11ca279c3d78fb1224a3e1c4f68903104e3e2c84c913905a21f1c35a90d5213a27a48698a410a12092c1cd9106a27327944f7898b0f5e3e6438f8f931f42209c481912513da199c80088252272042487090e9107644bc08489e50f5e40044f789e7047e091c12281d30a06449c8828481225944be4f487730ef60e4c2ba8759225e441289cc9ef13ce435484e8a410a1244a47ec8f7b1efa23542a9839b225627bc101824b0a7144de89090cf226204241688903226e1b4433486caa26f23944f2898b120644cc7c989e5131623948998f9913d227944c588250cd21a6c7c5877b1ef63e3c7ec8fa711b144d64f182cd022144ce84c8826a2633a7474f910ea25f11e4299512d94e214ea895c77b13d1430623785349f17209c42c8f8b218144a64008fa9129144964f287af104a42cc3f8863f0c6e4492865c9e521f2432c16689e2a24f3e847c98948a24b3f647ee871f1f31448e7c39116a243279c16390d504820a6288fc9eb0a0e0daa88ecfaf222225227cacf951ca944367ca8e52a1df43bc4f650f7a1ee44347ce89eea237254c4a889faa233243422d89eaa22f19a434d51158a9a14f2889c53d14a214ca888cfb71f76208a887c29d149e0a627d8c7af0cce1a6a7d7cfaf1f62208a886c3d913de0f84104853914f214ca881c9e50f5e440a885c7810ef544164f287af0f9a3e4c7d090e121d244144a491099076209a883d00b13de40044f287af1f423e6438f9105129220048748fd921c218dc3e389ed13d2154c1208538a20b27bc240853314a214f2881c7231f33279439e8f990e753e867d089e4a2031c143c087729f37279439086f90e753e7e7cf8f9b0e7143fe4f7853914f214ca7c9cf9313c943f6331862ca1f7153429b4f9d8b32439a7d0cfa11f3a1ce287cc8e521be433c86450f79446278a87ac55321e7080c29c50f18aa614e2877c3c114c20f0a876c9e70a0e4272875cdf7099237e2874c833104d3e567278ff51ca1438687089e29f273e4c7ca8738a1cf2394334890711a1439647290d2a1c7262c3918974a1c31b1454b86c6a1bf1ebc3338698a1bb1c8c4bc50db8cde1a6286cc3930a79435e1098298a197239486587af216143560eb89e6a1a719a4868c90311a1433e3e090cd84120a6a7c5cf8b1f363f72865c29d20721f04864c699152e1a5a863c7c1214942fe4f78203217d431642689eaa1871ebc85850c193ca1ce44138f9f213142fe2a7853aa17b27ac85d8a6506d542ee1b789eaa1733fd42c450b7859a0a8a857c9e50f5e1c8c85750b58a6e27ba859c7eb104942c647286750d3142be4f285f513161cea856c32906463f5a855c9e902b60962854c2af04120a7a853cfe30df61c8437b50a583fa0a8a851c2a314ae0a72850c21713d1427e20083fd1fb542760e889e6a137213c5578852a133216c42c8fdca12f27ac4cd884ca12b11ac29f5091916e4242849c3b107663f5a848c8bb1fb9423e08d811d1fb542362b98532a11721f443f8fd8a1130eb41d58fd6a10f21444f55085873a0e647eb508387420e7c7eb504190f64102840c37506f63f6a83fce711d0140ce8198ce0a0fb40cc66f507ba066337283cd03319b541de8198cd8a01b40345fb5075a01a2fd2839d00d17e541c68068bf0a0df40345f74ffd9ffa2fa2836cffd17cd41ae7fe8be4a0d33ff45f150679ffa2f827fdcffb179541967fd8bc8a0c73fec5e350619ff62f1282fcffb178541768108bbaa0b740245b25059a0122d8a82bd00916c141568048b5ea0a740545a1500fa01e2cca828d00f166140468088b24a00b4044591501b962a406c8028b06a09f406c581504d93c21822825c9e10c0d41264f08604a08f20144a1504593c6)) (q (ReplayFast.packedGroup 6 0x86c10c8fd6a037194c3625113a22627ba82ec1910535406601d81aca03b0db44f550098e4e1ca47ec501788de13ac25250159fbe178a810c985105941664f487050f021dd282dc88311023f627fdc9e32072288c08b4ffd87fe0fec4fc500d9a8a0e246a3500791a22ad446651b9a372401c8068ffd20ca2f6c7fd905b20b2408480a901720122eec5d48bbd16d2407480c8b6b17561a2c59e501996862d5c80c8b6b16d22eac5d48b4b169a03fc35289e2a0332d945a98b6316f22e2c80c8ba0a0b341645b9905d203e2e1a82dd05d203e416c5c58ba320422ef2803d003180946e660c8c172372301c8038c08a37341945eb906d20ea40468018c02a0cb4194808900f174646e482d8b8ca0232ee48078b9d17262e545db8bab146e2ea2807d1b917122e1c80e91bda0ae2dba8dcd05720b22dd282bd057237246f480790112376406a8ded023168146e68d18b50a37746ec8dc89e3161e180c58851bb93d6279c5888063161d46e658790c5162146de6638fef199146d66808fed1a0546ce8d989e31b6e11746da51b39b6a44646db51b19c2e263470c51af93de39042a88e3ea0a739847fb8e62a35b39a47fc8e6aa0b741645bc905b2346405c5aa5059a0b246b48119052a35b468c5a951ab812a23844f651a984a227a28d3c9e703be014c84e51a598fe09d464051a3969640045a651a197522eac37586e51fb9467e69f8d511aa635146a38d3914da34ba8cec08f0105466e2f48698a33323942f588249dc7279c0e68ee303a1465e7f48fdaa32b23942fa8824a3270c0419982e6a3231fc4416518f8f061e0484c518d90ce27ea8c5c9eb109a21542ff91851fba21844fd518590be46128c4c9671299461e6fb84cb1bf146164328fdca30719942f485e2a303198c3328fd8a2ff22644f6517d871a0e2c7ed517b93d244948bcc0a31fb545de6c38d89225e23144f6503f874a40fa8bac25913d145ce7618ec7045d45c676a8ecf045d45be29c89ee9e030fb478083f2a2db278c4cd902b208627aa8b5c925124e3f6286cc73d13c93e0e4f186c91f06448e3698fdca22307fc1008fd6a23b287c1194fb193ca061c893c9e5029e076c0d950bf84be053c11a4f918402020a862c06113cd453e26284c71fb53e3e06880d51fad458e4f5836d06e2285488c89e2a2ab21bc43c8fdca27727b444e8aab113d3e0e4f186c91f061b12882c89b13d9431e12f8256a24b094412a8ee522a709847ed51578dce1ba44fd4fa192ae254c4a889551fba1b848b2c6e313f545666fb89591bf1450646188c71fb9441e49689709f0308bc50c8232a1970b347d7c183214543ee1c990fa9d371bb437789fa9d433b8c7ed4e9f9d3e3a8474d8e9d1fbe3f9c01980391d6200dc01a8faf219627944f785971316279c2cc8a571f3a2394334913721a6209441388cf11a227ac7da836b0a220ebc4ba897b0e4224b47ec8f7d1f023dfc44190c90d3e27b488386d10d6615344f48fdd0a6e1c144e08770a1973ab474d8e9d13ce432c8a04f9b9c8e15f47245137a292233a8a5c66911b142f684c8fdd0fca20aa8b4c55b0779433e51f81d2a1f3256c4b089fa9f5f3a747508e9f006600e401b803513ca3a6c75690cb1f5e45344f790f9219e262c4728eb11d5e3f9c7ef89e722d242f48a2914b05a244dc7c98f9f1f3644fc4f4915922c945a64f38e9d1d423a7c0198039006e00d44f28e9b1d5a432c7d7914d13de43e4867898b11ca3ac47578fe71fbe45a474e8e9f006600e401b80351d363ab48658faf229a3abc7f38fdf133627944f7898b219e43e48a58f9311ca20947d091571f3e240c4f3915313ca27bc4c590f911ca240c89290c713da2a5c882913f0ae644ea8a9c9e922a645548b186690d363e3c1688a930d5a42748a789c107da0d9440390c49f1f27a47cf8f9322ca27a47cc8f8f1f2242fc89389c1206a0fb28b4c9eb21760dac288903522d2279c7d889eea2d327a48b487051f3e449c8818f9b12523f647bd8f790ef60b44887516993d223948b48a9f0e0e44744728929129a44448918fdca23b3f643178fdd104e3ed4412516993d245a416887c7221d45a647289e913de45a431786371ef63de47ee89ed0ee244744e08553125a43628b4c8e522463f7488e9167925624a47ec51659fb23dec7bc877aa2c70ebc1d3866911a9452e472914aa2c30dac4f5515f986a312a8aecc7f04ca3202891d1232191431e86386690d35442648188d8a24b4494163910ea253191c3bb5151951a1b3a8a6c11513c53ebe74e8e9f006600d44f289ef219e00dc472898b21963ab475780391fce3a6c7ef8faf229a45444f289ef1316433c7cf8f9313d2279c472914121f244a48a287d11f3645647ec864d1ef61dea894d15322520b44887512993ca27bc4c590cf1f263e84472882522ae3e7c7cc89e9225219347cd8fd8a253446441289e90ef608247c78f7b05323f640859129221243828a8c9eb08b6114422c89e30cd243e47cd9150a2b722844f6515993de15b485989ed072611ac88a5157933644a28aac9e90ca626fc8a7515393ca262c881515191aa3df48a48fd8a29f27a43b9877505a2087414c514d93ca27bc86788e513164534334869b0da2209c4128aa71fb945368a089e6a29719a4413869b0da242628a4cfa71049451e26889f8a28b279c86a8a412139) (q (ReplayFast.packedGroup 6 0x4b766d29004a5b736146cb52d99b06365a96bcd851b294b566c18d94a5a7358c6ba52d19a823552967cd431aa94b366a18d56a59741846955033994a40ca964cca720654b1e63e8c90a58b31ec64852c398fa324a960cc5318c946e68dc8c42a57f46e46205057973241ba832d06520ae2dc2832cb6d170941fe72c907ea0c7395c83f506d9cb2397283ace571cb94af695e8c2aa0234af461451b9a57a46e46165071a0e2304295ed2bd202241d4836906320ca2f6295ed07118294aee8388c12a0ff396c83f4f959c9a3e528d7ce3d235d4ae671d91aea3ef38e48fb52b79c6e47da89cce1522714ad67099138a37738448dd52b39c1e46ea827ce0d209d46ce705904ea00b36cc80250519b62414289acdaf226a46cc6dd5135a26a371a958cd33206f476c68e506199e24182834ccef20d141ae676906aa36b33a483951dba0ee476c8da8ce7206e33da8dad1b51a09476e6878d10a06732dc819507d996a41f283dccb320f546de6579078a0ef4abc83b91b7195a476c65e51b7a36e332a957cc97255b320c955cc6d2553315c8c6cc49230b30cc82fcc1f20cf400c605506f975e468a801d1b1200641bc8338bd1175a417a801d00317f946c65cb905396da2e0282acb0120a946b657f9054a0ff41fc8d690531ccd46b68d68e6ea0ff41fc8d890531cc946c68d68e6ca27344e471491b11c3d44e689c8e32a37746ec71391b11c3946ee89c8e30a09f413c71291b11c35413e89c8e2ea00b40148d98dbea00b44d46e55051a0a246cc6de5051a26a3722811d023236636e2811d1351b8941868309023206e33fa811d1b51a1941866878d18a0d341a4830903719f941868da8d0aa0d3343c68b506ba0d641a481b8cfaa0d346d4684506b9a1e3452839d07320d640dc67c506ba36a341a839cd0f1a2540ce819907323b63312839d1b719a541f683e907323b6330a839d1b719a141ee83d907323b63302839d1b7199d41e683c907323b632fa839d1b7199941c6838907320c62f548355071a00630028d1d1a320e241a48308bd2a347400c5ff5055a0aa468c8119051200a413c8dd5119a23211744f1518b8efe27ac3c187850f02462c3fe8fdd0bfe213c8c2918ca24b44944f44f919fc202947c852a7855a055411951d59b0e36248bb91d4a3131ff48c452a59fca20043f152a39fc218cc31652a19fc218ec316529f9fc2022c04151939fca464a85fcfe1018e0294041511d84be053c88e90bea27b27bc2a6913ca1f727bc1c9854d21f6295c29e529da1f627ba8c1cfdf23054a6e7f080a901053e867f08f90a18f27a40ad90c6a2af25444a991571f414a667f1819502c2050a87ecfe121f9409e1828301060e409c4f55297a38a1f4a846c9ef075e423294ac3f314ce0fd28cec0dd1fc2029c1ca820723394a4e343875320754a461fb8a2307e14a3e34d8a910d414a364678a9d11ad4a2e14d8a47053d4a267828f0d09514a1e4f281af147206c2942c9ef0a7629d429b528393de14f452b8536a26344c48a652819fd2031293fc53b13dd49f629989eea4f714f44f752798ef227a293bc77513d149d63bb89e8a4e71dcc4f452719fde1f62937c3bd13d949b67f287e29fe73fcc4d34ff59fea271a935c84d13d53fde7fb85a8a4d33fa43305267913e27b2932cfe505cd498e7f8891ca137426c4f5526190aa27aa92fc84f13d549767f18142a4b70eec4f65259877e27b292bc3c113d949561e289eca4a73fc42345251878627b2927cfeb0e3949367f08082a4973f7c018524983a6279a923cfed064149167f5817ea4873fcc2905241839e279a91fc1b513c948f60d789e4a4773f9c03b52398356279291bc1b113c948d60d989e4a4673f8c37b523184a627a2917c25513d148b67f782e0a457095c4f4522986d227aa913c73b13c948967fb89caa4470dc44f5522186ce27aa7fccff913a5487e08789e2a43b04344f1521b8a6a27ba90cc6cb13c5485e7f0862ca42b1b3c4f152138d8a278a908c6cd13c5404e36489e2a37b3fe42d951f5809217ec4f25063a0c647d45d9901f17522eac5da86d913c62e545cc8b83237a2da40738b6aa01f2da43428b6aa3eb47d48078b951726404c8078b9323ea48448de8b8516da41548d1902320a240148dd904f15fe283c580501396fe2e0c80991bca4232da40678b6aa41f0b24152520d835a2792905c8e10cea233a904c33306723f5a903c0e301be3f5a902c7ab0c821a72901c9e702b6076c86a520193c60b5c02c810ca3ff0e3c84f83c6a3fb11cc7eb51fb8226278a8fcc9eb06ce0dac17e8eb59d6a3f6a8ddd1bb1625403e8078b9ca35f46bc72251f7a35e390a8fad00f173d408e8118b3ea347468c5a751f393d202ac16b91a8a3e3142c27f89f8a3df38844ce8e22a3db054c7798232a3d735141be8d46a3d33f841ce919ca3cf31fc3c38c80a3cb361c45e8d88a3c731fc3c48c80a3c3471422e86c3021d477e47f89e2a3bb3fb47ed51db9976471465c51d9991a323c63f8c8118e6296463551d79a8a21746a351d5917e27ea76bc77113d13b6676c8ed7205d4316862860313c5464684c91911fb9474e0728599054947460ea89e6a39f0bd42ad84a4a39b22e445a89faa3970bd42a684a4a393141c0c384e8a38f1c843928fd8a38b0b2c16a89e90fa2278a8e1c2b305354706159829b237f) (ReplayFast.packedGroup 6 0x51be0aa920ca8db014474f924aa8d710fc22289f8a8d3066c0ce8972a677076c99d546791ce10dc94653b381964ecaa32d40526e23f6aa31d11911fe0fdaa30c2ff07fa4a42a2fc7e50ff649b2a17d42f1295517621b842aa8b7036c06c88cea8b3278ca2bc67b0cfe3f62853cfd922ce1c1c85353a3a74627a2a2ac03b2495514e90c8f6b2425514636985f1272e513e547869aa89b1b5436b89faa8973d7c32090ee9f07278c7ee85ff1f0551264f186d10c8e4862a23ce9f009e492a9fbc98527ed5116415882d0bf2263490650fd8c9a43f2a21c7b90bea4322a20c805129d50fe0cd943d859a443aa1dc98d104d3ed64138fb5104950e62fc85f52496063c4f2543793ce01744f3850d02c60664817543586064992870c9e30bfe4382a19c03f249543864f1865321c150c604e93c8a85f3ecc4a1542d859a278aa15cef11fb54ef66af8d711afe4ef2a14d0991fba1fcc41653d7a7ae20b2a13c6530ef950961c08fdaa7870b1c9e154239c02380c8758de91bd950863f3926ca83f025c9f8541d985e07c4618541b98fe1e2c6405419983a41e2a0bc4f5282550562aa90b8a82715647fb54119ad6468e6bd8d8ca25327a484c918f2251407e3268ed6a0cb419480f91a2a81f024c990540d86960d34906540b9a4634e2a04cc2f0e8630c2a03c9e503064ffaa02c9ed012610048775403985e078c61854019b0e104c6c453ff93ca3f6c99093fd80824dca9dbd3b713d54fee6ee8deca7f3278c055921ca7ef262c4c693eb13c94fd683a9062a7e7315462e53f182aa08b29f7c54f0a7d4fb663f878d190145066c391411b114fae0aa84aaa7d3262c4b94f89a2b63e2488253e78fd649b29f2c33706623f5a9f1c205040e3f5a92fc9eb24be2ab484353e18566060c14e53df99c60bdc67253dd85da3f5a9edcce30ff233929ecc2b7055627e29ded2db26164b746d092df20a24ef29e7c77f279d4f5e545882aa7ab27a43c09376a0431fdc81053d1a7a2278a9e9c1ef24854f46166921ca79f1e144fd53cd9ade4f2e6bf8d90a793021492653c79fc23f5a9e2c2cd2787066c14c53c180ba4cfa86bc2c921ad4efe8e38972a77b4b8c6ea93b5277737849dccdef1c014ede402899b24c14ed695a92b31f2a4adc83a910d20c54ece15990caa7631e0c7ee53af8f0649a29d6c2cf13f14eae62e8c72a753262c9d3c827155220a29d2c639242d4e8e3c1864b24e94e8631a9216a73f0a64522829ea1b317cc4138f7721b14e762f390149f473e8c7cb9278a73726149ccc7f71ee720947b9882ca72f17c4369869ea72b278c368864924314e4e4f782092723154c90d51c989da47229c7c9ed0fee26d4882538d8bea264c412538b91d64e262fa93878c821ee434c538585560b0c851538393d215ec0b191f2a703278c07282c924394dfe7ba8f730d354df6368863d0d394d369a689e8a6f7034c06b8fd6a6f3265c4bf897aa46348c451f922ea6ef1c1493c531784264c5a9bac98112f53f267e489faa6e7279491e8a3b247d4dc64f682f307fa49529b7c137026a27e29b6c9ef0ae643d29b5c5eb20294da64f4825f02b645d29b3c18d1fad4d968ab93470bde4a3a9b1c2c705494d862f69014a2233f5c888935ca6bf05240b0925ca62b0ea40699314a6bb05240c0925ca6b727a413080a324614d6631f86d10d39442e4f4870522154d5e7ee90990ffa49829aac8db11c6446a9a9c92112463f629a8c7ed24d94d3e3d487230f454d363238783269744ac54f9274a54b2484952531781b24c5a9a4c1e503d6427a9a3c95512ae3f729a2c9e503be0114943517593d248ac5139174a19f279c867909ca6871c8c4c3897ca54b1fbc95251fd88e247f29a0c9ed265a4c8404990eea67f00ec06b818524954cf64f2932d213e4cee0a89234a67327b42a9808f24dd43d687a89eea66f1e8c10993358f8e27a2999c217042a3f5a998c9ef0a9e083490d532f85da4992996c1db03be427a995c15f24b94ca623e847b1fad4c9e4f284f9264b0554991d23914864832990c1db03be3f6a98fc09724dd4c76072845308554c6e23b93198a9a14fa98bc2c70566060c15253158152022c7d0531393ca01140ef9236a62319e490b530f86760cf47eb530d812e27b2985cd911b2644bc6bd8d651ad5413e6fd904ea613376c6f550239ba236b481153079b16366a982cd691af94c0e6b48d78a60335246ae52ffa3b634d297ecd1f1a6946d668f8d3aa36f46dc8da52fb990a326297ccc85193d4bde8c28c6ea31b316463752af98b231d282fd05f1895400e8018c26a0ef30346135073a006308283ccc0d18414ac681b92b11a9540de8ed90371a6d476e8ed907920e641dc67551dba3b6348283cd2ad20f24abc65852ada5564ab464d52aba5524aac64352a9a30a4aa46385185a30a463462d5185a0be461462652f59fca27ac4008855102e1f8a82fd06720be30da833d00320ce308a801d06f2006303a979ce851d063f7c02d90ad00614bc688c890ea5df3f84068808d0422020a976c9130c214bae4d0860ea35f270c446505393921d228d8c57f02d1415e2ce84d8a0cb419482b51a3a0ca2e648d191b1176141be832906f20a62e6a89cd139235d4ae689c92b8a56b4ad495c52e99bea381a973cdf31c0d4b966fa8e04a5c737cc70252e19bae379a96fcdd71bc9)))) (q (q (ReplayFast.packedGroup 6 0x2332ac9cecb2b2556c6acd88cf11be565aad6c9af244956be293853122e629d4acd95af0a4e14c48b98a752b363b44766822d04fe09dc33495acab5f08cc1178ecb0cee19a413b95ada3f64464ab155ab9a8a408c6a355a99a6221246975353a6a61fa493655a7a2d61fbc93655a59a8e35141c195a3a3ae27aaad0cd4514da351aacfc383070e27e2811c85d070e27aa983d3072045566e442959aab3b401cacdc39313d956664fc850103c24272acbc39313d9565602f921eab273b44117559193de486c539927eab1f1a243439166ab1b1c9c4958970ab17240cac4c8e111b1561e4c6897aa12f27ac4029096ab0b279491f8a112469560eab088ccab031d3c32893a0aaff19dc5b59065172a2e4ca5380cb16fe41baabec9e3059247ea823c99b208d55ee33786350e9e5572abcc18b031e3f5a9d2d08b274955de1c989ed110a482aabac9e50bea1f0491355739e163f6aab8c22d1d9a08caab7c9e918d2479cab6cc731911527e4f285f5293d55ae2ad8097046d55a693b8a9324f14eee95994d32775559e70092b2a33f467ca4955038cee540aab2c1df036d558e46b8a9b1199454e12f9152aac3221c4448fd8aabf221c467555d9112194490b51e398fe32048f1878f13f550d61cf82e9064650d28eccc8f23b231a4639555b854228ac14c555993d640745319160aaaf0c041c8932eaaab1ee4aa6555393d20b241318567015648baaa8c5e92029553ea0d93ed1fb9553647285f50d35552e47088ceaa9305240db5547852e32528a3cdf71bf2461c8a3554593ca0acc91e554383f207ec4fc5541814e4932a9fc0c701923f5aa87c4d31fb6259ca87553d9b2238046d08def20a254eea698de0aa730c2494855378f5a263c9125535a002548a986c8df261a549aa99d4cd2a3d54c61778fdaaa5f297492b552d8d121a1c7ec552b93da0bcca8f5529a43a28a490f552791ce237c92b5525a06a4a42a91c3f314c60fc2a90d2351d5e3a82a8fc9ed24aa286c92c551d8f8e3b5aa8dc45913d5447e02f911eaa33278ca8bc0ab07e5545605589e2aa271eac3208698aa233f9c2068fdaaa1f3f9c7ee550d900649b2a85c05f13c554264f3924914264742a83c2bb0459541633a950391ca233aa80c14d094953fe0fc81fb1ff93c7e7538ffa9e2b3c5478f89f8a9fb239c46f926ea9f70b5c81754f98d02278a861c5f5218553de0ab9236a9eb02ac90f54f3a4ae495404782e91fad45c64f69171012a495aa78d0391d8a4872a77c9eb23ae35327dcc82d1ee63ee47ee521188b202ac1f651238da2448a774d20d1dd248f2809c9e320262a4c90854ed91ca2342a75c22d1dd608c2a74c11f024227e2a73cf0f1fb553964f28703130e489a860c9ef0a9a4302862c063218a27aaa71c66b0d39538617884a2a9bf27940aa94dd807e536e0c7920ca4b7088c11084a4a3b727b48ed925aa95b27b404b94ad0ab6476e537926ea0e327b41c993bd8aa649ba9efc9030d022332a3bcfeb1fb947be8f7947727be354c6b08d4d277946b68d68c1d13ce2794604940320e2309461c53b5a3de4ed296ed47725b9408e9ef94772045413e8f7904ea36747bc8d95135a8ee44d295dd1ad257546de9ed91b6a0ab46b49ed905523b634ea835d3db20d54aae8d690552556327a834d3db20d14b2e9ed92caa02346b480854d9a35a41c2801d055235a400a95ed1ad257940de8d693db20aa40da97fd055235a4f6c97f52f7a35a415497b52a9a35a415495452b1a0aa46b49ed92b11ab941ce82a91ad20e54ab68d690552559535e82a91ad2556326282fd1ad20aa417a833d1ad20aa419a837d1ad20aa41ba832d1ad20aa41928c2d1ad20aa461463a52c1a57e4b0295ad1ef256944e68f79138a57347bc95c51bba3de46ea959d1ef25654b869ef92e0a5bf4f7c96f5051a8ee4142802d4771b4e4012a6ad3df1ba5534e9ef8dd4a9a319b43388fd8a99f23bc91254cd8ff20bdc4f654cb860a0fb2757d20d1d5e48d2a64c19503323f5aa63c2a114660a8aa62c1a103463f5aa61c9e509f24834023804b219153068ae8c8ca97f446448188ff13d60c241f654bd9fba4d1c3fe8948a977526c92989f8a7cf20049f354b9a482292486a54b793ca011c15d9326a96b27b41c7909f21dd52ce63f8273190152c6203840f13f152be195832f1fad52b64f680970ab6496aa55c2af251543ce4f7857321e552a64f6843721dd529e5d586d9175150464f68d67225e5042a52c7ef126d528e0cd94a1858e0a82a4fc7b9244d527682a91ad183a417aa4dc37706f227e2a4cc8fb11b1525e2fe85e5202952564f382c702c64742a0fc55b283d524e69889eb1aa2354ca48d1eb1a72523e68d8d22a91b4f7ca3b8dd91a6227ac6928d391aa635846b78d7f1b2236848288dd51bc252246ee8dd3226a36746c68d7b1ad6357ca45cd4d1a9e47ac68d92fca91347bc6f8942325d24ae495994879f2a4adc8869474a90b49cc5518ed6a03f1f1c3ab901ea90740244b8548193164efaa3fc7830c8e49daa3ec0d9055e166494551b9a232240c91054738a0e1444a3dc98512f54afe8d692bf28f6306ca3c9473237151ee80891b8a8f3500c60353df9b9a24b46e751ad979a055c5e75055a0aa17e48d653dba7b64f7c4f654779b5623c46d454759cbe41faa39d071257951c633d864d242d) (ReplayFast.packedGroup 6 0x5bbe4f282ad02aa4a9c75792352ae23bbc8a794e11fb55bb60a584a49d9f49bc7679254a0f759dc83d51b7acee46da83ed67720f94b26b3b92c8a06759dc8195037acee40da97fd67725fd4ac6b3b92b0add7153423584acab1719a4ac556e98cd2239446c56e78af6028c1f85477a8ee3f6ab72c2fb24c95b8e4cd897aadc311340958118adbf0b1c14c56dd81c60164925540fa4aa495c177940eadb7150c2a4965cadb30824157962cadaf15247fb54a38b2e528ab6ad089216955f64f180ab2af95b4e1cb888513d95b461268249205d5b3e0b184c2ad9b3afc76083ecad970fdc76483ecad9310cc1c7842aad8f0174a1c5363855a4d8ab62c5f513c95b0e47585f50d31467e69f919ead83278c02f93d0ad7f055415693e3011e08b2b5ec6670f561e8ab5dc20f075a029c94f54759ad6360496d95d525c64ad47ca9475221a4adc9598e011bde54ecafe8d9126165ae68f28d76a7e732348ec91e727e55ade2b9870713d15ad64f1805f1ff53c867918f2109555ace2a7856d074e082429f56b18ab608b2b57c98d125e24b425253c3a2de138c85a54a3a94628ac9e156ad985e1d1461856aba2ba3222b54c54b1fed5a9e4a18ab912895a966fe8dff22b2376498456739bee37e44b49672ad4735146a3900d28495a867f68fdcad3f27a4164922f1dca46a2b4ed2e120f15a6e8e69262ad33097c1195697846608bcb0e96959ebe1a62b49ceed09595a4616491a8ad1f0ab4ab8568d84c609744fc568b91be4a328aacd4522aa351ab44c9eb0a1a017c91056878e0e48cab42c98d12e55a0e8e3900913ca279c156928aad031a1c804567fac6e2a1c9ac567d8156114c1f6567b8dc21b9c874567993d226e43c29276acef32acb0e8ca8a57b4af460e8c24aceb356c6ac8397110a27b2b39cdf72a1e37e2b11d6232ce3266c4f5566f8ce24daa785c9eb05fa0fdc78590baacdb0bcc251566b90ba0e044f55669949a08aab33c9e523ea0aec91f56659d563a9c91f5335a38a0a9488781fd2669514e3299452acc710ac21d843113f159864f790832721597e33c867d1fb159760f081dd13f1596e31b9216acb33f6c8a980951da256f4ae59280acaf25ec5508970acab166c0cd82a4aca746fcaee925caca335bc7008d7f1bde3644afe953aaa97416caa5564f8726566caa589ecac9b26f47fc564b938215b44a156498fd6416c936564787263ff41fa536383fa4d8ab22c7c70cce4862b21d1c5058e49d2b20cd8d1b1e47946bb9302ac7f40ac817563d812e08b28c1cf49230558ee15780d9053558e63f6938cabdf3e1caf756378c7e1b4434f56358466287c11a5633a13e4942b18c1e703de427a8c1d1c7230558be63f826f190149464f69251143e4952b16c29b145e0a82b15c9ef0a9e56429dfc987277d4b0e4d58ff4a58f4b1c9618c7f190231dc6358a5918d158a6aee854d25053e1e34d8f870d31589e1578fc984120a927e5cfcb1f91418688c890307da0c044f55299829a4a62970c9e31726403c832506b9a8a21dc6a354d393da3ff44fc855724b15796af289eea5bb4b74a695005a00a534a96fd00525bd41ee83d906aa023404461e52bda57a30faa69d4d325c14f6ea698de2a26b44d46c58d9ea0d341a49ed90611a5958968348d28a9ab41a46935135a26a5352828cda320a157c607495f0ac4714444f3562181ce19ac4f1561f81ce1a144f1561d857e1f044f2561b81ce1a0c4f15459aa5a036c14e82cd28b14d5e9ab89eaa6a71fec9a955a79e9a569a9d2cf4b27495866228911908b258444f1560391d6580aaf5cf4d2bd555de1d39576a63f27b42ad931ea6774cec4f2547fa8fe27a298bc599262d585e3a9863926214d7e0c0935ea22b27bc4969114a14f3d3c853545580b25152a1ac47b286945f6431917d10d251daa87c4d52a1d464e238839105da464aa5cd4b913cd58563a786310c8a485a80fd01f13d1505e2209416a54b22049525077a57641dab09d1c50f8e428ab08c8e10cd2234aaaec74f2ab9583e88d91570f6a1a72a42d48513d158364f1914d145e487aacac9e3059a5652b05c98b1f6958263fb89851049581e9328fd6ac0b27bc2cb921aac071904aff56018be220aaaffc7f7136a228aafecda120a157ee496921aabf3017492555f785620a9c4fc55f5931617d441255f3a65e3f5aaf8c0eb1fad57be7da8fdca9cb27942f494e4abdb1bfc91955eb9e9221f440195a6abd327bc2cc916eabcf26cc91255e5a4364934aee55e3894e12b40ab898d244d57862cc9562abbf429c7ec55dd88ea576e23b8fd6a6334c6498d84751fad557631c955cabb3115421550a79e963d1c3a690a6ab9f03740708fd6ab5f56e4ad785270a62446454e89e313ce573c02c814d2111575e3fb938ca3f7278c8fd8a132299575696e92deaba710f44fc545581920614a2a55d1ab4a56ac4fc55cfab9e09fc13b94f0ab9f3b44ae5921f050e4532862d0c513cd57360a49082ab973b0c7638230a687247c4cd9342ab933634ae3d4d51b3a44d2918ce971d1e27a48a9809f2461571661781f31861570e09386d913c557064f1805f224156fe91889e8ab7b3b3c76a82309da33b2c7688230ab771a74543869eab7329d4acd88e5119d56de3ab87551fb156d65d58ba9024e529c4f155af94ea56bcacbd59b119e2384acb55b39206)) (q (ReplayFast.packedGroup 6 0x60ce8f58d1ab063151493f582fa5fa4c02c16c7eb2a1960ae4608ff4b0531eec91257cd90c65f32b1dc2092c75609e3a6874f1fb160963fa8936b04754a44f15821a9e23f6ac0fc9ef07365c7a77ac2991dea0a6ac0ed36922f5606e7f69122b033053492e5691ad2227a2947c5ef0da64a3aa10c7fb2841603e31b91c6afeb5fd4c074f9993ca17d44c58f98b02f0b0c15382a0b02b1fdc8bf58078eae601ac09cfe9268d6046c08820913dd604626f84e12c55593e1d3964ea1af19d433490d713c53e0e54f8f82b01f3e0ca24580d9ee21a72c05cf01224960264708698b00f1944b2d5805a0125fdac01c2cd23a56006848863f22754e3e320938eafff17e4bfec8eb0fee2092988c6370c9e4c429fad13923ee4fd2bfdd4011fb65fe66c3840d1b115fde4c2897ca91734c44f58d251a72522a7fcc90b1ff15e6e43d979a9f073d547ac97e8a89351247c155119b0e3624a00951122815fd67a98f572fd143f631b90fcafe705247eb4fb39f665f32bf8d61d0f5e5e5abf7cf591eae448c90a8a8d28915fb663f976f19015fae47f88d8afd34d1c4a691430ffa5f9e3828fdcafcb052492e57e3874e444abf0c9bf208d5f7e3829142a72327bc1cd9390afbb3fa47ee57db8f7a1ed44fd57d9ab761a7c2fc920caf6f5edc7ee57ad9d3e5eb2bebd2ff26015f566c384091b115f4e4af896513f55ecebd98fd8afa319cc2f58698af9f4f5489457cd93d6421c5469260af970aa416182a0af9318049b557c790f623ec46a5055a25e3592813d03512922a7c81353f59f2a44349fa56a59bd237b4b5252b7a56e4432a4ec66911fe2352807c87b11fe58428f7c64127165eec90654759fb64c8402281b69f373e6ca3a54899f365222b3ad6751f3647baa46cf9b2cea5232bb3d767201e52729dacf9b27694c06b3a9300acef5d9c807967720a94aae807976725554b4eb3a92d2a1ef59d487b5003a01e400a97fd00f2ece4bfa97bd00f2ece4bda954d00f2ece4aa2839d00f20e54ab680797672559535e807976729ad417e807976720bd419e8079066a0cb403c832515faece457a8c2d767201e4612960d76725814afebb392bf18a6319a7cacf9b1f2944367cd910caf8b59d46af57c3aece3142be0d767189d5efeb3a8d60af7b0ae40ee9234af7723ac2fc8698a71f23ac9c757b982aa153c25757b793d61ff49ab8a8d210d5ed635686b324d545468a89218af67459c3838942af6327ac484860124d55ebe4f785410ac249eabd6c04d24955eae4f7927b14aa486abd4c66722461a8a9d8c78127615e9e4708675119d4bce01f92f2af4b027c90f57a382964972bd0c03f01c64bcabcfc03f2db95e760aa854f09495e6e47086752931521e33a87a2a72b278c3338909272a3e0a958d09324353c962528f2509513c8e4f7854124f63c8c2565037aece59d4807903726025dd495852b99f364ae4a435799a2ba31a2bcbc9e5029e56147778232af2b322c62a918caf27261c3918972af23240c468578f84d627e2bc6c5650af259729cec5fd27394be697c907aaf1727940239782af1326344b9578782ba130abc2d0c5205d5e0e4f2814b2f0313e490656b1829a5ac2bbfc98712f15df67878ef31fb54d3e3e3874b269d5dee22b91bcaef33bc4776923eaeef0554b5857759a5e56846984f9b9f36391c4e08e489f373e6c4f4563198f2476288fd11f13d54d269a496311ff95dce34e8a890d415dc67ba882aaedf09cc1378fdaaedb0824b15576b8312279abb4c14b26555d9e622820b188d53064f48c6b18ee5302bb2c9ef0a9a0e6c90d576393de0e9cbb0c5732e295d7e4f7859507364302baec9ef041258aab8ac9ef2e2a49f2badc12d243d5d669ed93b8aeaf3acc7ed57559b1a5be2ba9c3011fad5d4623b84752be14fbe2b993eeae9f0e3c4f7859926d95d36a9d8deeae9727bc237974993de15cc94e5747a13e4962aa6c7b72a995d1617a9016a6cf064c9b35739a23a5ce2ba1d2fd2e834bec8db573d85ea5cf2b9fc5f700962792977c0a9072a4bbab9ec54d09595cee33988e511a15ce68a98fdb012a08d2b9bc3f5144e0fdab9acc5522ba3174ab65733859203949cf57318a9e08ca9f5c46f0a9e4faaa56c44329595cbe0a89236ae5b3f64ab0926cae5715cc8f95729a01e278c5c994a720cd5c664c6898b13ca4a9c0aa82ad03065c62837d06f201f2da45b5900f01ce278ab55cc5f18e65aaa899c57322655c9e46f9725a0b64a32b48c0ab2d215c8ea6a8d3cae4327b4475864122fd5c7e2a6846f2182295493d571d910e49b2b8dd5fd27754fae27693eaae333abc8a950f58ae60e4c2a990b514fa43d2b8bc0a907d94fbe2378595074e4fbab8aca7922dd5c4e3a887531fb15c46237962aae1f4204134949aa0df41bc83294a717295c3632988b2ae1757c422896c8a2e327b41c98553012a45c42008a5d24b148ce3939232ae132524558894aa0bb0ab4104905ca95b27b417a94aca9b7279401d94daa8ef10344619476ae0f47d4023882aae0b0c242bd9210a52b10040509294ae0741ec6448c9ca2fb35148be8d46ae033bbc7ed56ff87265bc2b7ec2090b3258b2b7dc9e504fe16342c9954324795be6ae38ddcab67515cad956f787da29bc1f750a5855a4292b7ad4112b8d5bce0929252ade3427ca3083f301423f6aa63c1fd298d) (q (ReplayFast.packedGroup 6 0x9bc9225315808248fab03d60713dd4e9e25a84b3098e539abbcc9e509f25372b03c9e511be0ab42cc928d119e278cb0f90cb13cd5a2ea3d984d12f5520e4c6897aa8ab328483e51ff812a47fa79bd49b217551de2099476ad53162c21c96a8af7311ac8a797b8ae630554b9854cb8ada3f5c84494caaae75b2c75b9572a22730e4be0533192ea2aec4b857e5a7c65f92c5fc3ad317d3e2e2a98f8ab10757c414d5717875a5c5aa2cc4f92f7151c631c9470ac7758ec4f750199a9a5f12c60c0472a89617e16b9044ac7758ec4f2985f3182588cac693e7308e05542a798ad2012279c15d8fe1203224b4bce8f1928b20e9cc419331222613dc79b945506c66114a4189e2a8ab4f9c7f09459074e237ca96984511b2278c88c80cd28aa5a2cb03501993ca62b4bb598ab2b0e4064aee5883b18258ec9f396232b1a51642c58f33074e617cc2389e502aa153c4f394b7315a40247f0976b0576237ca969845084a10a421088d913c65154aee98832f3a129c4b58f192ef247d402093a710b620c498a8757254646447f598413086270478194e6a62b27a4c1ec2030ae643fa951c6452545610e4f193ff211e610ab45c9e30ac20f94a7491faaef3278c9b99779038a070c81c94e9099a423aa2cc8df2a5a233a81ed03d268d613e83c915eac772794b11963b2ed6613ab1dc9eb3182617cb11963b06be0d84a2c96230a9e27940aa98ad2c46617c4f282bb318227acb1d81552d16153c1b0958d23de237c212983d310551664f281550a9e279c15d968b11be51641d3842706624c5449695fb2662576a98ac3a713ca47bc0aa854f13ce0aec4bd98ab131a57748938eaf0946083c0459315253e5aeca73822d046e27a480089e30e961e1c4e0961324e9598e10695db841e3f5ab45c9e500760cdc906898d11be60f44bd563b93d663044f2985f0576588cb1d88df02aa279c2878a170a025b64a2c968b08a22794c2789e702aa1ca42b08a732bb63f8406991672cc625ec4c697bcad170e9caed820f2e29576eaee986326623f5aa2cc54f2b1a233c946961f28b2563c4f18fe531565aecaed501f9d8e3b54a91563b93ca617cc6089eb13ce285cb6c85011e660aecb1188df23de5634c27872902aa153cb1d9883125a459cac7979d1fc2233c79483a70852618c7eb820d2ed24d7485a89e9201607242b089c1203e278ca7496b4b1071ca44bd98ab131a14bcaee8eaf246a620c7f090352c924022b1dd1190842235ab6cd33f28aa278c46f928cb0b74c84c2d965cb1836304c2f89e52db2060c4f356d9adb258ecb4589e2b18747d40238824b1832794c2f82bb0b32237c946945b13c6432c4f35883894a128c2949882b0ff19bcaa554718e9e51c281dc74f207552366c38d892ff610442049542a9170dd492354939bb2524cbdf8d6f1aee35fc96d95d51bd2522ca4697c51b0e3624a00987f118e59cac5fc0a707d962f6b0e9772b177057c8f958b9aeba37e2c5bcf032641493e38289570e021e049275541a40e5502c5ac22f147208c2c59c149311962c68af8c5eb15f4c8486a58ad92e25abeb578974b15751ec4bd898d094962a6adf98a79e02454ac52d15f2319628e1c798a1a13e45e2835cd451a8e41ac43989fab13f361c6c4940128ed6276382896922855fbe32397eea60347dc8865743ae864c02c4dcd251a7151de4639476b1334634ba058979a9a5f146b54f1d9e323c7491a589593ca13e41ac920cb12735141c08d46b123522cbe2588f807e4a1ac46c9e5055a060cac25889a68a0974131812b09f627e2bd3c9eb05fa0dd485d585fb0be5e9cc44588bafda3fb4aa7588993ca279c4f7985f11c20ab4c43c8cf251a278cb1090cab10b537caee579598be5e52c41cef129cd537e4f282ad29bd62067f691a0b0db54ec71a986ca9bb53744f2579598d255bc6399794b0ff35dc6b8986eb0fb35ac6ee8d7b2b9145e61fb83f305fa45e2c3dcc9d20f561e68af8c5f18e561de043924ca9cf0fdcb6594e6b0eb0c041f6587381565a7ac38cb7f13c62e4ca5392f6b0df35fc96d930b2baa57f4971953b30db37bcc35ce0130d34acc95c5867826227e2c32c0ab240143fe49690feb0bf617c2cc89eeb0bf617c4f74eb193ca077c7589286b0c70c0493251ef923e51eac2cc5610a8a45bab54c2bd2d51617ec2f867530b22794b1182ad0412612c4b8897b0f2e26342a7815523de08b49068f5f2f756186af882a4b0bf61644f282ad04120a6c07480eb20a961762a7815509f25774252585b8ac25b2a956d2ad236d61664f2818313cd615e496891f30ab13e4bce585381be029c90e5851a5c654ec9dcd3b92769613e4b88975220e247cc26c98d2f39612e496976cb0070ab41049802aebb134c26a8fdaa87b0394a1e548393ca520c0c189e6a9070e9c4f593e708a62794b7e8675308a153c87989e92906037c07195dd2eb9520ebae89e713ca0554b11892d2906561c7f087572cb657748008059243a070c1569234b09317c44135847923e266ca3d56fd855a5bf282ac9ef2bba58aab20cd6d1af6590482a8d8cb08b1a044819838abdb1c1caf65843814247ea9f3c92927cd5da610a9768b0831c144b48944b07f02aca94583dab1e233ac1dd82f260554062a79500b073237c46c5837936626b44fd5835a4e227eab0bc64f2c2d4bfe97f90372602) (ReplayFast.packedGroup 6 0x3d148c155a79e92569a830c8ff20c151c64419470b1d311dcc7455ed924657b2b54c4fb2d514e3e9c789ec9ee33dc4bb8504ba18a412a824d0c5209163dec7b9794ac835904a08577d9daa5df2b55d6ab2f294bce0c792f2b10f6104b1198872c2e560297dd2fb236d64ae8b3992aac2f563c34486872b1a64aa950cf191e366352ac0d581315a61028a5d5dd2295483e109920eb15b237ca4c5581ab0227bc49696bb315a153c1018573250962b64f589e7142e56044f7891f125224b4c4396bb315a61044f2962313d24a844f489eb13ce14042878a172b0227bc48f8929125a621cb5d98ad30822794b11874b2c2e3fdcc9789e3019a11549d2900922ce0acc4ba8fdf131a3c8c8498181029648d479281c3321d4a8615d979d02aa153c4c694e91fc21d5c32892a1045a08349f296d91fae424cc3154e9a01225d2791c9e308aa3c8ca74561793de1664b5d53a59e8a4e92a8ec7072a395a2e107808b04595606b119841310e27bc4b8958113ca279c7f089eb2d765a2cc5653a5a74a585c800865113c64e044f4568b942e588cc88968aa7031154c7355818e4e1ca4c9558adb10e19d4c5698872f366102be9d7d31bf154764f486532a39596e2a7921aaed3455c9a3863f2ee562b64f598873082588c4f38a1713de5aec4f281550a9e62b43949769125a459cc0389e9040615cc942576993ca27acbb481550a9e62b4394976b2b1a5aecc95968b1fc218dc23b95dd27ca596c3c997bb2dba64bc4f15769ad7623ac3d586412a264814bdd85eb2ed224a48b395812e264e84b0b89e92002278c22a9380aed35634b5d8971305a64acbb597131fc2601c9d0961713d240044f197692f49596e2a789e502aa601c4f482030c6e3f84b2d93112002278c22a82d7243a480c90f80e332a2577499595931fae499417c8fdb26423ab409698bd26e55e9616384552dba480c90f97a532a2577409698e91fb63f5c17c9264af3f0cbcbcf4f91811e3e42caed8b91c0161de04d9876ab5b23b4ad6536383064d8acadc18503023f5aa6bd4d7236d57aeaf59008b2b334f46a8579f830a5e7acabc4cf099a3f6ac5cd8b91bed65564af8df8af4b278cae197a4b0d3380471a9868b2a30eccca859538e961e8a915d1a91d8e48aaca8d0932bba63a2c59d8b313c941ee64492f8a2cb37dc6fc89651bf243a4b3d895f22c963dec7b96aaaca34b8c6a893b52f7e5942955d2ab20f5653e10982c923a5653646f994b91fe234a8a5c54d21065eaac43d88713dd5606ac086990bd6459ac43d887308223ac4f289e703065bf48a589e2b29327a4383874d24ed651e2a79945abba486ac43c9e713ca23ac1569886a98f0ab4a6353b791f64edabd8c9eb100a5ec2ca1c9e5030664c40aa81c3311965062b9981cb27f19bcc9ec6731fb164ee4f590811fb60be485d593993d252149098707326f3d947ec59358a9a5642c99c8fb2ac564c61568209054164be47f9838b25b192493453f18a9e4fc29dcd2e3277164aec168fd8abcf23ac4c495e6b2535774bce5927a2be4abac92c2c904264e7a97dd2f722ba4beaaf3c7bd2bcd648e46f88d6a29723fc8a557338b325ccac90c8ff28ae234a9fad53b1bba37bc6f68e011bfa4acc8d993f4afd7238433497eab23f4acc8fb573384265cca9e6d7bf279a57f28d1d1a320a14a6e7af929ab23b48d45069236b23758749b951ada35a5f02be2cd4f2f8964669909236a41f55e4907578b93ca0acc0c5978ab1ef63dc6445573aae60fda8c0d12323021a7a886cbab025a2ea28fbd13923663e548fb906d221a41fac5fc459317d61fe7a5987eb22f12b451d84a6a5e7038497951058aba153488259159fe25972a74c9e3019a143c2808a1729d244827fbc4f70a8e3fdac89c2cd05493fde21d82c11fed644623b95dd27ca4cfac87d4e920715da619b976927c964360ef923ab2172ea4c33c12f30cd64269d8876b0ed250bac83d16712e164169a693d51fb9640e5499058b2033764b3a58ff938263f64f783a72e2963ee7f596a2b1f35134bb9585fb0be278ac7bd1e718d563d64c298f3923e25e2c6cd8d9236d465e6fb8df921d213542699196b1e30d8cc3158ef81ba0384ae7814b2ca563b68d092feaed35774bb45529aa52278ac1fd83f13c53eee3fe8fbb129963ae805894aaf9b1ff4be658e983025da2c73c2d7243963964f782130b325c52a94c0ab05ae54a27e0cfc11f9e1acc97854bd9eb63d547ac94bcb1c7134c25658e1ab8e4f6cc35cdef29124ba46ee8dd922b261aac6fd3db1bdd4136862904cb1bb4f3c47c918ab1b75774bb258d9b14a4beac6bc213226557b63a695ecb1ab12a453c84a2b1a717fc80958d19bde4144a9d58cf92ba5132c06d80d0d3163362b090b4aa1f25a4a8758cb93ce3074a0192a8a5c34b8483793b316fd613e60489e513ce3074a01984ea9df27941599780a3873e3c8e155a1af8a5684a7758c981b2470ab59c5992d65631e69c9018afc74f8c152563baf2a45746445841b08258ec4f7846b2fc627bcc208599318d5f8ebf19504b18f19d4b5d58c5a6424dcab5dc8df119d576e4f7846b2ed9581e6c38d89081210444fc578193ca011cbc05841b082581cbb6d76d13dd5f8e4f7856d2fc53ece74f966524953eee7dd8fb2b107082423e847b31056106b1d846b13dd46467f58fdaa547))))) (q (q (q (ReplayFast.packedGroup 6 0x553c4f282ad0306587c7b382a322ce070cac39988aa9f401c481883913c6432c06e80e12bba5e74c55943b1ec2459aa49c9eb1a6234e4a49954f1a36348c6988d3913d6279452b858d055a13847048f3313ce060cc3790191a8a5694c49835d06b6616ccc49373131a25ec87f85612ba203c49c2586f8a9e27940aa8dd914ae35dc156979530de35fc6fb8df925b64c2c269896909aa5754afe94072a2254ec74780912912465c11b8ddd203e571c2948d8d2f3a35ec4c68d6b1ee6224c6b2554f8cd2439c803954f32c640646a295a531260d6c8d2985b2e824dcc8c698710bf2315435b86410d3d553e704979530de35fc6fb8df925b64c2c4b3896909aa5754afe91232a2254eca448ddd2b8e36346bd8d6b1aca2254bec869f131a3d848b3897aa927221443d89ef0a9e650c4f281551812536495e940311063074612911318c64b84c278c5f18f24764b55907d192a61ecb128d1b1a46467c95f92c7259634fc96697bf1c6a0ab446f8e0913c62e549d990cb01ba2dfcb0f80e12bba5e7485a98ab131a15848b3990b1ec2466497b8fb52876224c4488d650d3e524c7ba954eb28727bc235856d21693c766f491d71bb2366464a89e5280630246978d3920325e54c378d7f1bee37e496d930b12ce134c4b484d52baa57f4a9d94891bba571cb20942f1e3a2dfc86991a1172a6676bc792f733393c764f293b3280e278c7f4890326ad3afe2709886aaff279cccc957f10f6221455a89ef1d7e27942cc8a570b1a0ab42708f33030627a427c815529be4c9c8939989268a3c74bde81bf0386594c85199432c3e27bc2a7900721a644644f195cf08ea5164c7890b5274e144c2b0851513f2615c4ac9057204e135c93284051e1a0d1cbbe83f4b28727acc2b9472aefb03fc9294ebf94ae16644f282ad0306615427c81550a9e537c29495dd33124d14c6a81c32146037475d8ebf13c608dcbbe952321a627aaabfc4e1310d66664f398111c126664440888313de0824b41957f13de650c4f3557faafe366407580e920a955fe64a89e528063024abf9077222627a463494d9257a318c63b93f328aa613cb55987b2c4a4afc96392c913de060cc9881c305863ce4aed8d1b1a46467c69f92cd2f7e21ec44289ef0412616444188812d0635dc6f491c3333e5db28e1c9ef041227941568e35192a31a44f48dd902aa5db42a7998926e611dc23a848309ee3a748e193e11bee5744aee96751d7646d4cce822cb33f122ccc4599da3ce5d02ccdc9850fee51ec4128f6122d56666c089886b32f1fdcbce557fa0ca55fc1668b92b31327941569988b18363044f2584d925a6132b57d6af12e166562cb89eeb3271fdc4175991a81659d27c2ced71f0a49e2cc7c33130c5663610d80dd273d662ebe8905aa85f27ac69791d7305d3e167c2942eb313055491a5987ad463fa48aa598591d617ac41259839f5649aacc0c54f0412486acbfc9eb1a6247acc634fa3b0ee3f5aa37c2bb28dd50be4a5942f1f463f72aa7d54f2e8165f615693e32c5941fe7f397ec9f2b3e5483f597b8f56521acbcc681325d4536050914cacab0cec21391bf2ca94ed696f8d7b25c64ed29fec9e52ff652349fe5975874e65d2cbbc64d2425642ec858baab2eb114ca8b597392061f1c9a69356a2131a04884535793d642649ab85ff213565c66c69050adb3032cb6c596f87264e4aa63c2c7298d65b6b209050b2d7506c8d059698f4e1a72aecc0cd2bb1659eb128d3ca79b35449e658fbb1f6455285fc217217d6596c61920ca2572a5489559639a6227ac69290691a72346c8f59018aa2f15cca8b505d832241745179930b2c3082487854bdb022621ac5dc9e90ae60854c5d50638fde543283ad07520c53e0e7c194bca7c327944f39403183a3024c899870aaff41bcabf93e116fd657e16b80ab08a6602ab8bc5732e2d644e10482ad2b9e644a878c39321e155beab7987ab17b23ac2f59512b2a34e4453d98d0a62329ec90d57a5864a57629c0d2f3286a46fab6cc2b30306644ac87d06520f13c9669e8f239aa25f0a9d2c3a7274963461cd90f0a943060ca5051d3a37e474a9b7cbab26de2ea2c18c55f30614ed69da8d8d31a23802b5ec74b2d794e962b6927c9fef060cc9858038306600a8d9cddf1bda380c95991391f2a41fc98091b321d637f28dbcd1b20d156061c98ffd07e5585ebd68fd6b0df5e54c37563b98aa3174957963aa5a736046c85069a36a4064be291d71a624bf28fbcdfd23ed5e3e62a92a92e825e64a6b570fae1e099ca4d58078cda601a8d2cc7f19024694bc7540f93da110ca0756539d1a3a24b2957efafde278ab5fce8b1d065afab24cf4f2c9161fe7a2987eaf931994be453539e923d349a9529988da081494c52c9a59241a2819d03320d14b2e96492caa0db40cc9654f959f2a41b283acf9520e95efebdf92d2af2b5efc6b857c3af7e35ba808d0112f854af695e97c2a0fb328c83e57c198765f02bb8c9c10afa27a2b7dc2912df55c2e192970aabc7645caf158dbb1b627ba7ddcfbb13d5409e1829026ac5358a44f7533784164cdabe6d7cd13d5614ec2989e2b0b361644f74f8b9f1627ba86bd61f21ad5caeb9589e8af7b5ef44f2571fae3e27ba87ad0f513dd44ce89989eea7df080c9f756b388d65acaa85c8fb13d6446447f950b22c15916b2289e2a307) (ReplayFast.packedGroup 6 0x58f61578553041258f2d07c2090aa653aaa98c7ed2a1965aecce996b2e8151464729450a09f40d440283f0a6134c248275185a30a61ea8bac15b23a23bbc8ba51c384be470a750cf5f24dd3a9e7568ea7243d3ade75b8ea0aa13279c7ed93211dca5422cf4c09533d262d28d5c8e713da427ca979255235654c2a31c3fd05fa518ad06c9e726423f6c0ae9508b417058c16b825ab4134d147ed5a079d9a67a2a07d32d281d68160ed815b23a145364f1811b2299680e0468fd6b403279c0c385072555647e15c8232ad4b37a46ef8ded2d4a380cc8f59cdb39a27bacffc573242167f64f5962320564884cfdca69245167e63fb99f7930a2092cfac97533e72af44b9503193de15b49949282b3e30ba4cf859d3b3a621ac81859f1a15a618acf7d61d05661a62762c18313cd6386be18d7f1b224b54afe90051ad635ec6c698e09da73b4c76283f29f5f0acc7d759ed9fae42b4cf5d4c92bf154be4f6952f24b167a64f68ed52a5e677a79cd2bb13ce30746128f38a7e73174a608c7927e5679e74a8e8f0142427c1f959e5b3ca58347698ecb24b167967618ec924b1678e32088e10d3967864f588fb100a49aacefced51d9a4962bbfcfff2efd652e334994aa6c33f64a2b9360b3bb066c0c1948113c9676e17a83c6b1ef26344c59234ad970c24b655185a0de4aec612911318be4614c7b915ea5734acc95c59d9930e25cacebc9e308aa0394b605755aa225d529e6ce0129aa4f346f757a99eaa17c4bd454d798d6535abe9d7d31bed639e4f180a531cd6476c8e89e4aa0f022ca83530f9fae4c3cb6e59d585e64c82a17cd1b285d66a61c29242a69f4d3c0c189e4a83b30bc61889e7283a66a2babd0010d7a48728f9c9e902b647ca774d3731dd25d5a97cd09f2a3d5e661f9911924d551bea3789e4a557077c02b90ceae5f279484f932d2e5d504e27b9412ac7727bc2cb9392b13331544f48c6b22ba62628afd06f25763094889907922be58ec62a92a925565e6497c59d3a79e21b481859d18d02654ace7cf03245167362b790b4b38b67144f759cb91d617d434b501f972641cac49d3693126407ac95c6372d85541e0aa9506a84b0e24a12508ba11664aa770cee71dc26352b49d6930949672610189e8b38f1c1c93c59c58b2e11bcbb651d3859a474ace1d1611dfe4882cd0d1c53341654e3e39952b3831a049a759bfa24656eacc7c3a5331d624e1ba9892b37b43dc96a59bb840656faad6c9912b5966e631b95baa2c70bf48b1570f86ea0decb8759b793763fe2cdac15b1fb566cea0496ad1fb9403616c98f0a75b0b0c9d6570fb33e5c3a8efc05f23bd624e17e9222b2c74064cb19893201a5fb4ba050639242418aaebc8eb2bad66c632989e8ad9f15ecb6759af8476090c11956cf86125b3acd6c8eb0bea2092cd5c19b0b3613a2cd4c1e91fb5669e0a381592ca549b681a926caabb1a1caae59a591fe1a0446652db833e4b6acd1cee71de25422cd0d00b205d59d626790b8a7c347149ea599f84e209b47ed51c382b6096a8d4c9e905ae46a29afc20d26bd3ce6a0c9479222560fe4f1805f05ae60fabbec849108652f2932d27324ee2a944f4529f841e4a7a813c65321221ffc4df88b29e0b3bf4782901ca92f525c7ec50578ad227e29d3c2030ae642d281ec95112a640f2c78c5692ef55166862805f24254826106820f241146a64f4856f02c646a2ca0d94113d155b6ab6987aa83341dca0c97c0a0371f1c80d56d58ae65b52b13c5970196589a8d2cefd1e0a48a2c1fc9e308b260fa80fd48922f56556caa8df6a913015c1bd9558a5b7065c7eb585b8bea262c412586f88a210aab13c19b059a589a7b3cfad12f5553e644907caedf1e2cb50976eb3334024c835811a5ee655e5d58ba9025a655ac43c92d12e163362a298ccb2af56d4cab990aa97b253454f8948aa3b27a44df951cb0836104a5e887b310d3c96a6a8f24a79b54ec69e93ccb08352f4c209811131a588cccc897b1f5a220c80489749e3b1e5c4b84f83923e3e0aa49c9e3059a614a950c88111064024883519f8be21b4c34d58bd8ce262f2c26d5711fb56046b11999930222204a5e8883201227944f7984d220e5e72c26c881110663d68049330b00b1e1c800934ba69627a2a5ec4db13de153c23789e502aa1294a5e96233332588c48f888111066012cc5c8eb331565ce4f589e90e9665cac25c5f10d3566664f7999913ca612c2cb897531ea61344b8584b93de2794156999913ce060cc9881c33096467c4bc898d3311467e4f284db02aa48d2b55ce912d555c865599720a5bb57f496e56ab9d1e3a4c9ff51d99aa25efaccdc8fb24d53afe5bf89e3172661c4a53957eafdf5884bf7557fae82479cbc75811b022621acccd9992afe16644f7557faafe237cccc84e11d7e220cccd8c0929b24af44f289e728066664abf88df1d7e220c60e8c252226318c4f792e1309e317c63c91d918d25aac83e8c9530f6589468d8d23233e4afc96392cb1a7e4b34bdf8a570b1a38d443d8d77110a366415684e11e66060c4f48dd902aa153c95099431bd2524c4f399992afe237c75f89ef0a9e27940aa8c0929b24af4a018883183a30948898c6325c2613c62f8c7923b231a4b55907d192a61ecb128d1b1a46467c95f92c7259634fc96697bf14ae38d443d8d77055a138470489e91e3a)) (q (ReplayFast.packedGroup 6 0x4832752cea32ab13bee77d8ea51fad5e064f281552f016bce4f284f935e62792d7bc9ed213e54bad7ac54d2c9e4952d79d33b265a427c0229372a16723ac8595af18c7a5dcad77c63d1fb95d6e4f180532eb56bb686c8fdcb26b64d44f75aeb93166adad74c9ef2b3a401c86089eca12b153484a5ae7ab6a5024c40941caf931ca4be45ae5a69266d2773c54d07263b9ad71c4eb0a0e13a2773c5730a7d3bc67788ee73571496e04a855b131a262c4c2942b05e6496ad70c9e703be690acefc9ed0ab6055404a99df046d663e176998eb5bf27b41c79370b5bb076c9b952278bea489ac96c6d1117664b2bddd7bb247d6b6e9909988a6ef27a43c59376b037606c7ed5ad9852e0a34b155ad791c21eaca8999531ec21c9cb925ad5af765b0c9065ad38bd65822ab2c0452ac96b46ab8942ab59f15348e582f512b212baa71c64129c56b36b11899b2ab1638e17998e2b59727b42a69464b5933f6c99080412a89503ea07923cb58f0adc152589993d2057cb95584fb09e6262d62d45711a16b0e4f3932d35716b060a68e8d2cc6153cab854ada95a27b28adc9e31212406a7c4cf8922b623047ee5abf8726427c1fc5abdabba3f5c844986385d6618a84ac56d212941762cb905cb57727941569322b3974e2c3dc8641152e672ac16c92930595ede4f5934d27aa44a4bdb597393d265cc3e393d4b3d7035401e99eab573279c8e88a1721a96ade39199f2b56b6acc8e399f2b56724a44bd5ab193c6194c47f87c70d024862beed4092fba5072a3ec20928f947c62c998f09e7f1c8c7ff96df13cd3d067a08f3f23e263c2d57d70102ba3f6ad56c9ed086e52d2d55c87b32456aa610c97a2b54f4e8c84c5747a9d65d1ad52c097341d6a8e4f791bf21815fde8b597f6b543022404d924cb53f15344f7545d80a63fea919d00b24655f8e15697e2a137216c84d5655859a0e4c2cb84532caa51728fecfd723fa5e8ad4ec1db02a206dad4dd76b2c464aaa909d4c9227d66c64f191c5058e66c49095a99933625c284bc325212d6a5e4f6838f34496a561eb9822b527587c3d082a2a62327bc988916eb49711acd255a9181e62dfad25cfdb229e692ad47c9e52ed64dcc99689e6b51b266c4f55a8b81da03bc937599391d617d44c99992b51317e41aa882ab50f27bc23785972ed95adebb8856d2d6e450ad42c9e30ae602ac16b8f01243e3b4c7ed5a83acf65f4ad40c675120253b27e4c2ad1f91650647589af131e1ec491259c9b3926502ccbd4cd332d69fe7838f0f094569f631a9772b47b68f4416541f8576507a82bc56120ad69ee2b99178b4f327940a881db323969dea238fd6b4eb238431b99beacb7596c4f75a73a2ba4fb44f45a718a9e08249535a6fac3a1eac14d5a6d88a65b22808d011185e4af4a6c8c09180e292c61856a593ce27940f18746a30b27b41cb888ab127624c4f557f18f565fc2cafd95f13d162a6c5489e8b36b66d44f35655867a5952c89c18332255fae43d97eaa88b4f5ca22530fa7ae5112cf5ce8733d54b6e96d930ea0bf417c8c257a99ea65ea286cd0d913c9658ecb189eab28f651c4f756d5adaa27bac97c87b325d47a610091e8a93f3d3ca4f566f9e8a59bad12da2513d94aae95589e6b40b68144f35531924254c2cfec99b33f95b3e28696ceb15b21ecc5653a7a74e27bac66d8cd13dd669e74299a6a037406c4f15489a91227aac68d8d113dd6546ca889eeb2c365844f750f1a1e227bac18d83113dd4e969d289eea36746ccb5256bd8f8e5af2c16c87d3059594e7429652a4fb588c289512d93de44b493e50bf874242faa18c3ad04360344a18512b93d244ac93c5757a38a5d5a9e0c337278156b63df95acaedf1e34bb7580790fe601ab24cf492c9169ae04a952eb4d33a4c747941cb4cf3a6474a941ca92b279c0c19494b4cb27b417783fd24a1698e0fe84252ec565a636a9968a6eb26549ba57d98d3a5874bec5865b0ca278ac22d05b308969864c6933ab4bf4c84c8e58a7b14e096a8f4c0a923d150ae255942b2469473e0aa84f9239d4c8e99189e4b4bb3ff49285a45b48a27b2d2dc99513f569664d489af13f5695e8409a54ae0347447559700b4ab27ac85d8a172445694e0948fdab4a35334c8b5a4f88de4722881c9e5131617d4881549f93ca471c4c5949eb26f3e34c9b5a4d886a10b4b2e5a4b85e6645ad24c81b213220647c35a4784be076c922566daeba59b47ed566982aa156cb349776b41318f435057f18f5e5fc4d04542b9d5e50aa98fc9ed05ea4c7ad22c2e924dd690e02b909cb483279c16691a6a93f1beca4f5a3f93da10dc046926eb47b2a24414566fa01259babd8c9eb13365ec2d1dc2ed094d68e62fa87bf0d3568de4f68553073649bacbcc87b32f166d686791d100ae66d2d1aced51d92096ad19c99b123e595a755d1d11d5640bad18c6811206401ad17c99b2b1e25c291cc9e505760554a378a43247167cecf98974b45b6684d15ca43248168a6496846f133625dad13c7ab0d361a742f8863d268d689604a840124ad5a264f5850d00be67ecb4450bf811a42fad11c9ef074e6392d10d0812e1e687e04a98b4b43b27a49e7874b26954fa639193e8b437278c055916cb4332224c995a179336595ad0ac1fd055a4472d09ce8d1d0e42242b983eca65707f40ca814d2655684688c845311a1) (q (ReplayFast.packedGroup 6 0x266cac592a11e73153c9d350619b3227a44f7969f0f56080cb0e839b0aa644748308595084a10842148f911e721eac6cc89ef0b2a108421282032c3a154c88e96592cd227bc6cc8595073610a47c89b111dbe11d47eb818513cd6c46bb5820333ea6c444f3898d2f3a4d740c293dcacd33bfcb344f39b2ea02ac2b993a7307a427cb7b8ef924b627acd7c89e703126264b0b506193d227bc6cc839b26d9496e4f398991fae0614a364effac46266c81590cf2442279c8b08eff264159a647f82032dd2221c44496692e62055480494e9220e496ad88c8ff1d4a5ba43939b10ad3f27bc4f497332c3a5a7c4f789e9042615cc055866901c2279cc4c95cf21124184a76569fa196279acffc0cb13d20b2410999ff015615cc22c82fd2d3e6d9479c8fdab29f653c4f786910d2a5e44c0189e6b29f27ac4f489ef01960b2410186912c3a653c0c189e6b29f653cdbf88ff29d96dfe22c80ab0ae63ce4acb980a9e73047402a8118a5c324b48e7541993de506460487af180e279c9708f38a48f5334412566bacd6491adbec183216d6dee39a872b12e55066a0c89ee9daf0fd494890012ee23b5aa0cd4d92832444c60e8c24a83330c48d694190e6a1caccf954198b2e50648378b7f20ca2e4c3d780cb287e279adbcd3f328a96c8e4f3818336456dde33a9808b6eb26143f68824b6e727ac2289892a50345bc53e90b49e8b3d247a29280b6e344644819822b5135334d444eeb93ca053c7758232b6df154c4f756599d1e3a5cb2c5a6ba13e69ac7ed5b6d8ae631a2db5c9ef07264bdc9b68c68b60b5aec441888136096da6d919b638ae66d8adb3c50f31e16d964f480a31d8e48badb1c39331416d86d9189e69ddf3bbc4f2517593ce45d44f45b5f8f4e1ec44fd5ac3a0166b0ab96c8032e595b5e15a858d09f65b5a99cc9ed07424ce29afc47d26bd4a8e0ed814f2545660e4f7921b125a11bcd4c52cf91c25c92966d2cd259e5dd469e56ff8ada5bfa9efc9e313d6240c9ef99832cbd601e402982d300d6d7647b9a1cb0eb3f5c8449874b4271164055830134255b9617d96e51e0e4a4283cd06f20f1612607d8ffaa7db162c2c889f8a8372394a0d93ed30916d6e02f845530456d66249849932396d5e33a88fb29d950a608d80a10231612684c9849285153ee4f3816329f5689e4f6905b271d455e8ab9a26ab1321ecac45977984a444ab2fc9e32cbe65dc7ec5b55890a37dada9c9ed1ffa547acdcc8e10cde66e2c39d87313d16d464f7839b2bd16d3e496976cb67327ac74b8e9936716d3644283a725196c9e74c8e93364d59c617e9670b4973a5c74c8e930a9a692a806c5912019445e8919116b697251c55e8944ac1717d4b055b4993de15b423590faabdf27944c595eeb68f31dc6465b4593de15b41c992829d474434c454ed5a2d6676277dd6212a062adca7656cd93d60c242b696cd1df540c64f783932061631e4f58d2f23ae631aaf7c8e50bea3e6486c95ee9d8f3b1c76a83f29df711f49948efb1d464882da1da4134196d064f590bb2452588cd925b3f8f861e8ad9ec33523dd5f76b5697dcb67727b41c985532a5d6ce62289a56b66f4c84c595b3582b24352d99c8e13663190435156118aa66c34d8191aab5b330744f389e518126b62a8dc99b2a3667f2b48c9e90ae65a42b69d6d307265842d97d001014659144f45b2da4a65972d95d34729796ca64cd897aac2358444f650dd930e43727e9cfd30db640f2d93d09f05de522ad92c327266165becb789eeb647056c0ed9ab8a1fb220c87e509b8bfe426ad90c05703be0762777c04503be48f2775ceeb1dde48d2d78c7ab35e16c4ed8989e6b63f25bcb5e54878f5e521a913d22713c96c7646e89fab6373dbc93054878e46521ad8cd57b201265ead8bc70512ae247c4a35b1593ce017c4f38161362714348175b118e525582a13c7c7284d4d760af935caf1324b426e9788b00f26fcc0397b2b61f572c7689594b61b3a6474a89e5029e4c84c46592d8c7e64b2d85d62335c16c26c4681df13c93aaeb118eaab60f143c8de5281a0126be2d03c9ed2b7a0254d039280b60b40247525b03931a261c9a25b0193d634c4b5192d0b2b327ac69896a332b16bfe8629623205d6bf64b89623205d6bee4688ab7119d3a964c299f2ab0723fcac14ec1aac264caaf6c7272bd93fe64dd87cb13323fe2788d2031fb558feb11963ea157097c8555ad9a806457ab0dd61b35b20a5c14682811e223b0475d89ef2e2a29e42b989e90e9608b40ab8155215d3c46b0d879f35b20a4c14089ef08de577474e9aeb13ca67cc4c6815524196bd60aa8eaead33054cb4c5af9933625c2b0ddad92c3603ac07495dd13dd628e22898a2a1bf17d486f5a5793d60c94d2b561bac36278c0709ad901ba57744f7588593ca13e453c96bf3109586ed6c89ef08ea11dc7c78a7908de0a5c149828d2c360a04a819aeb2c9e27948b7857313d26be4d6b8883110240240aa99f3045a263475d920d1d3a5772d7cdad913de11d423b846f35d624b453c828d052e586cb27916f0ae615a42b0977113ca279ca7688f7120a2394bc8937505260a044f69af913d21f1c7c7961b1d3a17e47eb96bf0f56432434d86a924ea68743b18989299d6be69b99af9265a12244c684f735ea49644bd965d1d76588c7888efb1d4a5772d7cc9e502aa) (ReplayFast.packedGroup 6 0x474484e815d00a6427ad88c8fb11122332cbacc6931493b2e2fa88e5104d52d64f6838f296a4dc47658fdaacfb12ac52f84a6acd30f241e990b4b6f327a4635915d18e6553aab6d8b12ad9419683297c1183a643ab90d72113d9568683b98b12b42301ab90c7f7136a5c849c752c1a5826de28f4d2af33e24b1cb2c91e89e2f4abccf892c7298247a2b08c3932c216da6db489e6a0075e2480157c39aa65f0abcacd532f295efe6a997bea59b3544bca5625ac4a4b327a0d6251a7d5356a6a92cca0fb322c83e587b991661ea808d01118c54afe80892bea57b4af463059f1a57a318a957d2bd257d5d9ebb392aea31b5d9c8c65077aece317a837d06f20ed4aee83792baa0cb419483b5747ae8e27b276bd7371dad5f8e0c197e2a07f481c81f5a6bb4d627b2d8cc74b36316b260c19ac8b51f1c8cd475aafb55e279a745ce8b33e13cee79d8f409f133e244f65abda15a6af2d3ac67b34e95a162769684ad8b13acb625815b02a27b2917c197245d618610d9860b1e7266cc795b5bb6b6278a806c50f20196cbe0509b2eb0c70c8cc31509587264252b69c3a72da5527e33a94ecaa6f26c4a9b5aa988ee6aa2b88d71113dd66c616699b0b527082cd4959eb865267aa8a8d15113c555061d49540a5034a044f757059d0e5c12b6bc4412dad6c9e17e9b26b5833a14d60566f9e9259ba7a5cf4b293d418e43e9062b34f0654cd35b1d91fe558446c525ba0b644228d4d561334954c64439530b6f34b1cdbc51e9a8aa40cadbcdb7920655e2683292baa9ff18048c159b793d231ac8ae9b46acb327a463491e7368d64b63c1992c9f431ca496759a989f26a72a46d48d03ea07dcb03542b9e1250aa9f6d61d26453b4e4f180a11da6487a866c2ad21995cc64cd91eeaaff4aa4abf4f9b93ca3e8c881960b1fb96566472867535f5535ed508fdaa48340acb1189e72482290cb1f5a2d93ce47148059a2cb60f0b6c22f9b06aa0311dca80557faafe535a779cef3094d613e4f1805f31cd3c667458e832cc6541ac8ec9e502960604b7699d532393e067798f80a6034c044f65543ab2645cc8fd58e3b4f2423ad25c54d3496638ca5e56c5931a13b4b628824a6030ff4a9551fd858a0b6cda951bd8a0a46f29b3d36723f9617e4f1805f30bd4c269849300adc327b41c79a64a4e31ecc9384fd39fa6446ac0ac9b5302948be0a2815908fe497297cc9ed07264be2aa9cd7728216cfe3a587a5367d6c6ed8d926a9f4717d47c3523793d21d2c3e3934cab43500c4f3597fb2fe568480c57ffaffe48da81fd03f1f453c7e4f180a11da647ea756cead1e3d566eacd89eea5fb587c33a8298abd327bc1d395e8af8b4064be2977525f96386ba09a692d5a622a98fc9ed08864c7aa7dc9e700be1434a7d5b0193de153cca1503193de154c81855bd9fae00fccf658619d163a242cc9860ae0b3a2c175985cae1b26fcb86516993da023c8b457e3859a5f8a9e1c417082a5972907c32d0b2a13a288ed61b30dd6b8e193819b35c555067458e892a81544e33a9512a89f513c34f54e38daa1ed4a714f9181ba3e42b84c995130225f2a0cd61b283159c684f8fdb2ce20fdac4cc78b04ca27a2830cd87117e3622814c9e5130e40a2b9ac8eb2c1550662cc9362a5c34cc49708970ad3f23c42199790b45768ac817594f93d227bc2b98203329e47cc4f3594fb29e2dfc837969f0f561ebc635941913d25cd495d92bd18c6530483e92bf258e4b2483098992e1244746b289ed1532587490789ef13d215cc101964f0a9e4f0a907cb7f20de483c4f789e90a9e5c12c19cd3113d64b34968983329a95c164f7857304064e9c94288852d75483e4f589e913de684c907892d1c1235dc4f5845913de27a42b980ab040638d4292852f2a465c1478095bd1bd23f6cd808fe700aa43dcc7089e90ae602ac101954705920a54aa9858d0b26046491796e12a865a34756923d1e326902c70d87b31c25894c278d892faa6564bca8411118e43a47cd8dd92e620554243848b04ba3abcbb59b0512e216442c593ed2c46550ccd4520f93de27a42b980ab04060b24b0d922f241e0eb47d0822322dd44764f589e913de35dc22c85730156080c71a961d0726154c88e965921ea43c47c595232e0a6284d808de9336e015422c89e901565874aa382c90f2e0a542c68593023253fc7569789247966de89789e9223a61ecb1299592f7e63846b383b52eed6386704987b2c4a613ccac98e0ae135a7c54c97092d3e62644f589ef13d215cc3d582032c3a0e9cd3199b723d25a7c54c992ea3d327b42a9911d2cb243c4214841d23d246a49b8925b1fb55c2647f94ecb36f27a44f785730406153c94251a988ea27bac27d84f31216266b4f87b10f4e2a64c4c890913de27a42b980ab04065e6c4f690f51f1624b44f391a92e56402c4cd9b29336e411cb8488ad136e3f1cd8e88d8b13327bc4f485732d3e080c54c98992d3e27bcd1883a713d23c5cb34589993da0e4c87a90f11f1624b448189e731326be4bb594ed13d259f4212842932be3be48f496169e2f27bc2ca8f16a0c336648308f1793de27a41019762a1570bc47ed59b7933e1f2ccdb5061a0c227a4b4f8d9913de27b42ca8a752cd227ac2148421084a162c2c88203015615cc4f382d7215648c402f95bf023247e4280968d32f23c5ccba566993de)))) (q (q (ReplayFast.packedGroup 6 0x499474d97710d3649ec2fc96dd2bb95c7e60e92bf21da43148e28183228a6bac8d69011258e427460490d537ce23c44f6912f280619d43d58d9929da6bec36089ef1c6a278c5ca990f316258c4c248b7f30965c7c7958f33332253b43609119238a4314b0d93f8b32327a463491e70f8631ccaa792c9332231a46bb962323de3764d758c09201637a47048d6713da475c42088f5109652e4697892d25a243dc96a95d530220d4478d58119a365c8c7918d7f1b2257f4c35953b2b8e37bcaa992e920324ae469c8e011a4637dc8c3981120f5664682492eb12223f0434d85f905064dcab8fc7ab0cea23c486291c529da1b04c24984b16fe30748a29aeb235a4044a018c09172a643cc589631213a588c71a9afb1aee3f3c6cc92bf258e47bc6ec8de921aa38244f68d672e3e4db44f6571f93d231a48f387c318e6553c964971f13da588c4f7854d29da402c42088f529720824afd571f9a6260cc87b971f1a365c8c82492eb12223f049788bab35e23f447ea9b6b21d241accc84ee1aee2577493d52db8bf2492acc8d07b332161260799848ae3f0d641ab9286a9734dd44bd8943129226247e550eda38a43140c3909d09c26f9c4f690ed0cea10dc21a841f0836106486291c5030e427427e850529725c7c4f487c713c6614c7fd92db243943b627690c5238a43b44f58ee1030e451484e96232972402cdf388f113da19d4a76902d108244f48609771128625b413d88271d966a0296dc9ef227a4304237856107ca3b6c997986737664b6ac25cf6b30956a062fc923c9dc343148e28187213a1384df389ed088610cc220843d06ae0d4486291c521da27ac0c39145213a13f4b1194b9201623c433a8ee1123e6a02770d00b13da19d48e290c521a253b44f19119108227bc89e8ee10a9a11bcbb890572e7a6d2c269961b33ca694c7fd5a81b50253b4a9b884122ae2522816c83711a15bb623b96ec9e3713e4770854d2e7a5bb478d902d2362145c93e544baaf64d42df3c9ef0f5619d4df381db28956f9e0c19be70bea17e49b98227377e43143ce9bf0b77f060cdf385f50bf213b49434f0593d646947829119377d512e4f6932d03be23948e290c521de512c2a69acb26e25dcc99086ad2b863b0c4f19a11243d6fce4f682f50a9a4952df8c9ed238a060c84e9623220e43bcb0d90fb0ae60f2c1e989e90f8e4872b44c9eb06121164b4452538896494adf7c8e50cea471486290b10d461ab44f1812301963feac71c6c1365d6fa61099132a1db061c87650f5840643d2df3c79d13de6f9c496818313da47143d590c537d229f4c715be9b5f225c4df489eab1c7060c8e2961b1f916f9e4f79be7030627b433a91c50f564314d7588e533e6586c87d854d131a15cc9b889e90f8e278c7fd98e3342242c49e883d328956fb61548eeeb7d727b417a854d24dd6fa6b11854d1dc64274d709465265a512c8585be7ac7627b2c32c4bf098268aa7c3d00127a162be7f6900b315d4cfebcf80591fbe4714229933f2dba17e4472869b1f0e1a647d286b50c6a61947fd8fd913d21bbc37588010f9227ec85e896329796f964cd89eb27ca6e92783cefd1e0e6f2a79ccf3913dd6f8e496976b09ca25c28cdc98d12e9676e2ad99da9e8f3d1c7a4919aaf4b0e6c21997a4af8727a4635915d31b1607e2ca981eb667048cd99567bacf643a437497d2a9233c8ca4897c2aa7b35fca9e92b8b7c331ccdefd15d2e056f7662a9b98b7b765fc8db51e5a3ca35dc6bd53bd812e4ef2decd2552a3e49647af88f10f561a62cf0c99b33c1545688c890311f654547805bd7a0ae4a42deac72712e569f63d59a7cb7a7077c02b923ab7a315842a19282b79f596462a93f2b79b586cae05aedac365702b9ac9e52e6a6bb2d98c7ab36614d467ec956110064d42de5c3ef14e60fd2b43cfd920125a1ade4c9e3059a5ad2d63c58d358d6e862cc9ba0b78f1b9431e8696a9332394a4c5bc59a4a46d2de1c4ed2f396f06473843311a96efe19a88d0b77b1434dca5829932626c44719828ac9b2664b26587781ba081cc3b5a2d93ca13b47575275a4ea68b493b55a393ca061c2779344a41f13bc90756419aee5902b65c56d2d955a8eb5195a2b7774764bba97beb43f0984d0f5bb99e465f0cbbad7751a71407680e8a6b24516edecf58fd6b5eb27941569af4b76b278c0558ea8b76717e4472944ea08b278c02d9044b76350847ec59ab866a141ccd55bafa1663f62dd6c9ef0ae6688aa4ec8e529396eae93a99a124c96ea60ab87030a9a5d12913c9e51326489aa2ec9e3023a5172dd3c83d10593c3699081a705e63c342515ba5ac463b8c8fc5675a9365c3cb3a5ba3b17204948a357c1874e27ba837d06f2f82307483c5ba181ca0b3414c5a2bb456279adcfd3c326416e76bb8856f12996e6e2b1856b293560967ee934730496b96d7289e6b733649cb81987b372f4574cba5b9593ce017c1668ee2b727301cd0a8c68b723278c5c994a720e56e3e889947920c961ae9ed986ab5cb10041fe9ae4b71b23dcdc5c8db11b16e26c529479231953d64f182d729e9531e0c194c6b70f077c0ed98a2b70b4c84202840b2cb962fe2b68309317d466ea6887af2335477e8ef9458b70727bc2b68f8aa98367c4a605b81a0b6482adbfd08936016abed1a9aaea087017c821535d8fee237c4164edf93ce) (ReplayFast.packedGroup 6 0x19d439199f3131a261cb4989ed05ea15341c991c51336441cb5790fb30a608a4a97569393d6116482194f1014e5a4c23b9107215a6e92b49c9eb08b227b417a854d07266f4487d96932cd20f948409bf32a5e547c91488f130cd6fbedf391032a2627b48e290c5350e1534df787c737d227a2df7c9e50e46586cdf7898733e56fbe4f2872313c667cc4c69bef13ca1c8c4f6854d07260824cc15bef93d6410cdf7892d27d16fbe4f180a713d61164a7889ed05ea1534b4990fb326a42041f28219215a69544f358679ebe1404c3395baa207279439187ab11ca440c2fa898b2c166fbc86c9aeea44f489c4f2585387960f4c90e55138cea544c3e386c113d26eb4803551393c66f9c4f291c5218a586c7fd85f53665489e3819226b37727a4055857333753e967ae9b32b7cf19d4df3964f13dd6f9edf3867511c23e9435687c70d8248144f4951313dd3e964f79be711c219d44f19a11218a47147d29853332a3da432096f1209a4bac48892ed0faa060c3d59bd71f9e2324dbb9297211643143d5867537ce23844f19a111ed21904b78904d25da1f548e299951f4a6f5c7e792970f866ddc46495e7315a211c42088f523de56349f38fd9207658548f0847508ee481c2298fe12bba1934800805927a147868008f870ede1db48f09b710852678c2a7812d24f615b4da5950f21f2645c7ee8f072321422e4f5908b13d6614c7f19be535d9422ed75908b13d65cfc27c979f064a5e9cc8c9abca117422c8e2903b2aba40047e09822a1173f648458fe50fd64bc47e091051f7e3ef49029267322268f4b0193c1131a64747eb5823b0464812debc8e10cea278cd0898530306236482d8fe32c363feca789be5b7ca5632876c99b2b193e96df399950cea23847b486412de24134975891113c668440c187ab218a5aecc3f88d135f622048048fa51f9e6ddcdf785f921da164c141858d26e66e140f081dd26426f5c423919b26496f5e4f592f105fa3fc4deb50eda38a586c7e45995b32a11bcbb656f18f5617acdf74fa58f5617d4df7529793d24a5ca948fa533c5544e4708675262e2342d99c8e10cea1eacd999512b233052cc8c4f699ed63da4d985b7793c64714050982323c2570ccf1573f808e5cfcdbb5be793da6f9cacd838f2a096f9e3d5867537ce23c44f696f1086e612c21a841f085a106487681dd03c2431478589ef20ae446c3e39a2313d13c2e4f69be72de210dc3d5867511e210d420f842d08361064876932d148607740f090c513de415c1f983f71e165e3417f89e326421ab4c714f0b9e161ab43e386c10d3627a4d9785f901524c8492582fb31d23f5a785c9ed265a10640ee81e1086a10b44f7905707ee40d420f841d0836290c0ed81df238a278cc2994f127f24c844f48f0b1dfa3c0c8de9847222a59c49ba96e32b1a561cd258989267e577288dd1c513c653c49fc8ffb2eae4c844f48fed137e446a8dec9ef13da10b48de9a4d2db642e41129258a2374164d788fdcade3366487681db03be6f9c47889ed225e359ca018675183a4afc8e287ab218a5bc468d89ef1c6a446ca76950535f644643608d77350a278c5ca984913d231a4b7f97893096479c61292c535d6444c6049011321e6d1cc5892cb18e6553ca6a90f725aa46bc795911913da076c0ef86c113c65bfc6f48d771f9e4cb40ee81e1225e359c8e290c50a9a465ca9e904925d624447e092f12ee63fc47af905724b23b4ccea51afb5d637a433a8d671a3631a460e92bf13d2479c96286c1172a5e24612911320226d1c9658c09321e62c4639954f29aa43dc3e18b7f1aee3f3c7048e3513de27b42a69197235e27bc104879d330546be69890492e46183497591af12223f049788bab34fa3f447ea8fbf36d64614835907b1f4e348cd1e8d39130a6402a9ece0923ae611c4258dd91a5e5754b9192e31e4654f2d78c6e535e1446edf388f10cea471486288d10d82446c789961b1ff5446edf390c5238a23c487696f113de19d4d7d88d10d823f3c0ef911903b66a144f487c322363cc47968f2f13da4cb45219519299a3c1433a902d02aa4c3a782c9eb0a0e3c14990961b29e1446e88c89ed03b6077c4f196ff350a27a499681dd03c2415c76983f72a4a59c49908f0305fa27ac47a93eb2a6e247c88d94bcaa334964dec85f90bea08a499156f193da43b499681dd03c2076c0ef9be711e219d48e290c506a20d5c21e844113de415cb7889ed265a19d4a8c56f193d21f1c4f196f135f668447699291264259c478191ef02aa6352b78c1dd03c227bc82b89ed03b6077c8e288d122325bc42c78a7d2db66bdc10f90b4ade307740f089ef20ae27b40ed81df237a5b6cd7b821f22dd5e360ed81df2f1a5bc2a8cdafb11a244643609518a1db6f9c47889ed0cea47143d590c521da060c84e914521aa588c80591ef2e3e106420d8437083a107c21a984b13de153474d89ef238a43149fc97ab2ec61ab423a933325b61a6a74dc9e90f8e3e1c4f198531ff64874a7896791d3627a43e389e313de153480587ab321224b488a95fb2ee20f9476d9277265e4ec48c78fd70ffa5eb492589452eba6a24c8b590993d21f1c4f189ef2b1a4dd44bd99091312499499f8ee09d3727ac280850f1d3624b4afd95572f5e3b6c7eb98673766492a74dc9e90f8e278c3e489ef0f564dd44bd99091312)) (q (ReplayFast.packedGroup 6 0x17e4774827b2bd13dae9d885f11ed552d64f6854d2ee215a42b09485201643540ed81df29694fe68e489e90e966e1c4f683932a261eac86288e527f253b487295050f4644644238f650b2e0a24141829727a26bac800934b221615343c198490c6a66648b393751f555a76b4e98b0a7f36a1cdc388e535d65e444f289e32c36060c1668fc8a39347242cc91c9370e4314a7690e522320a5c9fc51c993da15341099132b70f6e1c3a589e9041627b4ba591c923266e1c3a589e90ae627b4105929d125a4fa44f281830b324fa43a589e513d227accac90e705126bb4d859b68a20727a488189e2a393464cdc3874b13d227ac14b985ea3276e1c3a589e90ae6082c4f683932e296e1edc385972325535edca94d6b6bb2414dae519393d66e1ca8989ed290e27941c9919308de472419c9aa2b70f6e1c2cc9b8713d627b4a8987ab32b2527c33a88e532f6233c0ce961b05120a0c2c9858d299e6bac4f2911911ca19d486293f936d21abc0ef8faca99f27a4a89997b0f5619d4b0d819d35d6279488c88e513da0e4c2a694cf0c6a3dfc9a5910b0f0e1e0cc2486af34fa1a8c98085f926e66a3c0f081dd2682547c21f946b20ae3d9aa67c9ed0a9a27a4a89997b1eca1eac33a961b033a6bac4f288e507264314804916726ea3eac35786bb120a6d749a58989299e1e1cd5987632c466bfcbb98ee3213a6b848059acb265a07840ee92f9290a51acbb88f66b0973fc482b9670b09306744f290c5224253c4c24984b0d323f742fc8fcb9fda63127b3dbd1090a42e27d5cfab13d21eaca89819d13ca446486291211f0e53c4c24934b30964ec47f69321213a4dccb1185f91ece52f434d89890efe1bbc3758fcb276262bca424fadad564dcc2fc869ab70f27ac4f69b872bf26e1c33687ab2a26586c47288cf1efe27b4a4f9aeb13ca3eb49a589e9030618d488286af2f5269f435193b1056617e49b981e31fe64bc2afccfe1331e53242a6961b0cda1eacd7589e52bf211dcd548edb2b2157e67f08fd71d064f949e095f90c6a17e447286989f5b0e4c10985732e296e1e33a9b86aca337a48aa96732ca16e1e4f587ab2a266e1c8f7899513326fbc0c189851f5a3f3c22889ed072643144729aeb32f6480ca9b8f65201227a43f691911ede67dcd1e904b0bf2674c305934b20a64004df286bb0d4e23647d596a52ee263fca91827b351d5a964f499d32696191c9a38985362e64147dc96a510d64b0cc1a546db00661c2dc3c9eb1f5a27b42a68dd91f9e35dc3d595132c3638246988393225e359c6f490c511ca6bac4f28c090306500ca6c8c1d235a4abccf892c7370e27a4634965923ce464468d92cb28da48dc71a90511f5a6bacc0189e4a0a32e4cc8798b118e6553cc19972321ee4b547e48279050a63fcac893d522aa3c8c6bf8d9125be414421b99112d566b2cd1f848934f141466ec984b30e243a483d93b91a4654ec69c90512032554aa36daeb13ca600c4f15b87ac3611441c982130ae60b1c8069a63370e6da4152909d28da0aa415a850130a64c627e7c45113da0e4c2a687ab2a26586c86288e532f64f9c7b2900922ce5584d8e88d928be278cc2f912111620b347e093a330923f3a7d6d513293e19d4472997b119e40247d6937525e16d7635d9b5ca4070e4c2b982c73536480cc5052f1b5d6544ccbd89e50f56586c0ce89ed0a9a4bc488289050d7623dc9a59a1d13121d94a67510593c60b347e452f1842644cabe2d7c51ad56e3e6129b8eb0475b1c8644fc193d226fc9ea56018f3e67ca750c8211d4144ae9e7912a9edf3dbcb0053f993c60b5c9fc510385ae440adf0cc6b37c227a2823c805133625347cb9046b23341dca3c98b0b5db1e7c4b85be593c603947c351918b3210cc1cd832522393c1ecbd8f652a1f19d49f3954aa07740ec8f3954ea4f7266c8839748b6e327b44f296d737e60fec1ff9af305060aa4db39598b66319d480388e10d5e6cc47ae97249d170e4c74684751d154786a5698709d0f63a4d5e8e872b794046a6c92af20224b1c6bb94c125964b4487b92d52baa4b8c95c8e011bde54ecafe8d911afe3c8cb91903b321e41e45c999ff16fd40eec589b78a7cf1d44393997ab49f0cd42ca9a4eaa271e64a894ea193da207c21982f51d421a62b34c9ed086659a2845cf0f322d6e7edcf9254b20f266cc835ba9a0325e52c3ed01930f942be4f290af13166ea47655297b1f660badbbc8e536393f3ec258fdcb7af26148b58972add712ecb7552edb266686444398f4a5d76d2c8059240aeaf5d5c93a4ecf85ea1534767504db7d63ae490e5bb7b76e5bc64f68443011a6faa7b5cf6b11ca1a6accad96729216b9ed738c72b5df348cdf350d99336595ad73d8b135ce41dadf4d7dd3161619ea0498a4acd327b417a854d37e63b3cdcf5be1b1626f82dd2d8b1324d61264f6984901f203dc07a9a8f24ad6ab64f19a79023a278c0669aad01ea3feac29c0a92b015a4eada96a2b7df279438190aea96b6934a5a598f88ea663a881c9e308a627a4c5d920727f16a36d46897a9fe721b44c0899512b63fcaae1c9e30142570c90f5be79e826ee2d9ac1db3669544e4f7951313da6f9c4f28675238a43141c9872322066fbc2cc8597052e164c147858d052a5a4c3e386c113d223444789bf326924274b1191072e915a4e8e28ffb13c6) (q (ReplayFast.packedGroup 6 0x2794a018c1d321e62c4639903b29aa43dc96a89ef0b323664aea82830b1a164cda48de90a9a0e4ccb9961b13c6116402f82cd29e2060cde68e351c122dfcd7898fb2ce64b8c95c8e011bde54ecafe8d911afe3c8cd77972320f634c497b8839175605540978131261e5664a668f430ac20ffccab94d3044a42e2883cff120ad4a4607d80f726024d02d99c9ef13ca060cb0d89e3059a3f244f1997308b26f34d9985f90cea017cb0d93d120020b34a7889e5030627bc2c985990b1a0a0c9b99b8526423fb417e89e90be217acb2793b12a964a44bb89948b69f2eac3758ba8af3326149ae5b3193ca153c15d815527ee50acbce597393d665ccd989799366227accb99b4f13c6032ccb980ab36621c8c4f5899b13de084c2b99a23220e25c4d17927b13da401c88c92012656422487f5b4f8e4627bc1098573369e1664d17927b21da3d1c4f657998e4627bc1098573344668c493d89ecb66365cc4f7857313d66cc4d1193f921ca27bc2b98213344627acabb9715050643b4b0d89e50306266c16389e301565e64d4786752a961ca49b55a8f93da5d2493d892d351e561c756933cb4c7698c98e5b31b2e627bc109857313d6688c235974913da19d4d9890ed2a961ca49b552e1874e0e4cd1889ecb69f27bcabb97149f6f459cc5d8fdf211165cecb9872313d63edc4f78599369e6be2cb9c9eb13d23edc4f7859913ca266c3a58209300663fccb989e2a76b35dc6b5930b27696376c6e89ea9f6f6bac7db4f478c8223847a3954a9f6f27ac8768d9913d2479c6348d2f1c6a38246bb89e51812500ca6c92af258a060c7db912f25c2346cc2391d71bb26d24b0d8de921ca527ca8293f9183a46b45ca91192cde67c4c87905b2cb262c46b392cb18e64b44aa790f72e464b5479195d51afe3644afe953b30d637bcae392e928224ae480c8e011a7237dc6fc8d2309a625a426a896720f6468497b8b7f055a610a970cfb713ca27ac876899b13d227bc27c92e1335627aa970db4905ea4fe4970970529be5404394879d1fae46749ef56c593ca060c15992929f6f27ac87689ed0cea6cc4b37954ab357247c4c29b28a45b48b47fe5b1fa6ba20d48035aad80a645129e6cd2f13d6659c9e65b8781461004a9151c9b3d627b42218393357a44f6cd39acab4934aacb1189709f2f13dc278849d09366d4ade9db650db217e48409bd31fb56ce617e9b38af335e644f5508793d6421c4a689431f2e6922bccd04f2f3155f6c7490889f4b588cc7b897ab3170554c7b597f9a4a34e4cbf59a98566011ccd457d7a3ae5f5aa07c9ed13ca011ca075a7bb4f652c4dc2534193ca4d049b956f9a8225be2a94cc81313231fa9f7ce991d2e5a8a7a9cf511ea64552a0ccf591eb64552daece8f1d225a8a9e6d1d71e455a86b50941ca1fb51c49528fd8a36b346c8db91b52f295906b2095c6aa6f238ca9b529393da0e4c221804709f26fccb55972eac2b54b4b0a4f878726427ca915851abfa38d4c2851b9a0026d6acfdc9eb223267ec8dc53b7a76e27aa7b4c9ed0a9a2794c9a82b30916123c99d92f8b2336464639508d86fe48a29c1c9e9137e19449e79274b75727a43a5864b0f066eaa8a8d00122a15856ab096149ec73d947b187a2b6231a1cd8858adaa5a62b2907c187241d3c1e82d958ab7636ec49fc856d041263f2dd8dbb136634fe4a899b3113c63c1c105874b27053c1ea898f06b76327b49fc820921294fe633a951327f26ec4846860127ce6112846d51327f242344f4874b1e0e23ac7b490c513c603942298f8726964a4c9d85bb1a11a6ec44f589e90e964fe4a898f0713de670487e9a4f13c943f6af389e90e9643f49f3997b1eca459c9e6937536b96ec64f59bb1211a27a43a593f911d63da4a8999d720024d2c94993b0b76342344f4874b27f2544c7835293a5264f9ccbd8f6522ce416cdd8508d93de4234a0c93f92a2643149f788eb0c821eacd1888d12d764f9c88c952933154236a0c93f92a2627bc846859911d668c4468950f13c64464b0d8fa52af942369fc94191336084cbb196bb254242329e6d05b30715066ce289ef2a264fe44f59419307e6cc4d75931713c95066a8993f935d62794a0c89eeb6634f9cd985419b17a5064a8753f9a7f227ba95fd2bf258a4b2c96890f725aa57545bf919f20f243a4c5892e318e64ae4aa793cc9f0b17e49b953f98cea4fe42cc8f84ac2b58547ec4f8593da0e4c7c2913d1f0a11bca8991c913d21d2cdc39aad0bfe48dc54693f92ee24f54c8287fd13366c7c9ab94bd335623947db96c49f0b27b47c2854d27f20824af44f85a39227a4a899b8713366ab491b85ff0c024fe43a589ed07264314bb885690ac24f54bdb9905108a663cafc88e51fda521c8b397b313ca3e144bd818320162634d54970b217a17e491e932d349a4c84877911d01124f9291ed0d504f248f2d56daad2a2647244f4874b03364fe44f1845313da6e1c1c990c52c360b347fd8f872696463c89e82cd13da52d48575aada7f2278c22989ed0a9a47244f4874b0726544c862961b059a3fec7c39aad2bf6445414594b5290e2792d56db87239227a4a89874b218a4fe44f184532c363e1c9a5918f059a53c47fd899b13da15341c987ab12f626344c589e503066ab475094b51ed6266c4bd898b13ca060c4c68fed0ffa52f47db88e51056) (ReplayFast.packedGroup 6 0x234877529b887a6fca821c0a720853c9668d89eb1a5e475c7925be9b7d255bac63cd23318d688e0f1924eb1b331a4c6c57259e7255bacb9d04313c54f1ed7593c6ad435024b5696a0a78f4f1ccb982c713ca6c8c4f7972513da0e4c2b99b873446279415989ed0726153498094069d3f1664b645a238f564f1ccb982c713ca6c8cb0d985f030627bc109972513da0e4c2b99b8734465c5487385930b1a0a0cdb48fa126e617e474f90b1253658a2d6bc8f711b623429bec8e726f94c2e6bb930a9f43077c7d05725ae4a27bc9e38573344668c46988d9913ca060c10999732c366b5c3409403181238d470488df360a5aec94f9007369a376444188811d8e5c5480485930b1a0a0ccf9898d26765a8cc5e99ff35926b1cb5593fd17260bf4a318d1b3172539c8bc90652e2e3594dc2954500765774b678de9183a4042c5ed8bd240a1acca87514fa29e5b3a763c0a31d8e56fad63c9e5008e084c1639ac70ae63a1ccd496ab26e650c47d0db8522f16b5eb9293c713ca27bcd6b93171f416b5e34089ef0ae6688cd6b529fa23211448035725b2e64f1cb0d985ea78f27940c189ef278e0accb559725253e6f646ec82091ed16f66dec8d99253e27b48978d771ace65cc4f4874b36661f1c91b93c713ca27bc1c98f5303060acc9498d1b21ca34c463491e72e4a30748d68c0929b267c4b2c96d92e463c8c6bf8d912bfa4abc96292cb25a243dc96a9b491bd21534b558e351c1257541049715326a5dc49ea953b2ca24ee474a9b5525f15b664f2940318120824aa796d92d3a31ca94fc9e536664f1cdec89ef13d251c4b9286812c361f1c3a588df2d76401cda68881120a23dc80499d1367e67cc3d68981279e27ec4dc92790e0e5c9c7ef929eae4b6f646cc89e503064f1c15996ab32e6586cd99923713d21f1c60494d9255e479c63492c50e96500c71a89ef1c1235dc2c98289051e5c944f68d67252644bc1c99b490a9a346c6f49301183a46b4cf8965925966cd45c98f53321e62c4639954f29aa43dc96a997b11ca4394a828d312e463c8c6bf8d912bfa40140aa956b0f0e667c9a5864d20123e9c95c89ed230e59cca02826928d54ae697192b91c0237bca9d8dd9130a6dd4c61966728de07747cb4f539ea654d2d9ac54d2d56017c22c9b3528521ca47ed9a6133e95c96dec9b3313d251c434087c70e96237cb5d90071102241447b900933a26cfccfa87ad13024f3cc1b89fb137249e43839725273a641487c982ab7b327949e399732c366ccc4f487c70e9627bc1d3859927824a7a9e3c9e923ce31a44f2940318122dfc8378c1d20f262c463999732c366ccc9e39bd91c6a27bc4f68393369237a4a3692bf1d16478483d91eb1b325364cf89659255e4b14aa792c9225e359c3d58681246e1f1c7048d7711ca5144a7690e521d2241447b8d31306643dc96a99671e4635fc6c895fd200a4ee4a9d8dd9123e54dc9ba9a1d20021aa4bb9944f04123d7c2fc9935249a11dccf651e193ca500c60491e125e65f8aa36c9e923ce31a44f2940318122dfc8378c1d20f262c463989ef28da41ec9da8dd936661a049e39bd928a20ab44f789ed072627940c189e90f8e1d2c10498ff326a6414247848b35ea677c89391dca8db30244f2940328d94ed6d9993c713da44bc6bb8d67181253645bf906f33e2596495789e923ce31a496289e52806307483c98b118e6553c96499732c366f64b648d1b29aa43dc96a874b0f8e48dc4f783930d025144a9a90e911ca6d249fc8de932f61ca49f381831c6a38246919aef1afe4ed480c8d391a62266c481965f23a657e413d97cf1fb1474eb0d96c9331e48dc4f487c70e96474cafc83371fb25b1ca2797832179597e4f487c70e96597c10497cf900263fcbe78856af071aac8855bd9b6664f1c4f69b491bd227bc2a683930d0227940c199732c36500c6048e350b32163414192bf1d160bd4d79925537b254bc21e85f92f064dccade81e103ba3ae4d1d52bf9b3253645bf906f33e2596495789e923ce31a49628c1d20f262c4639954f25924f1c4f6912f1ace1eac34092370f8e1d2c7048d771a362394a2894ed21ca535448288f71a6243dcb9192d52a6a3c8c95f8d7f1bb2364448f95372bfa4dd4d0e86bf30e241ec6918d39200a61ac80c96f4aa6b50648aa98fb320a442c20097712a694a7e15989e913de08242a78155328e022c94f9805046d697e246848934bd3e863e396bd27ce3e82b64c451064a5b229e3c9e92d7a1ca43e393e70f561a043a5947133c6416c470900922ce1b4c46c942127625e56354934aa6174c2c9668d7eaeeb35dc96c92d51afe44bc6b29aeea59b4b34bba9794af0f37a428683090ada11ac8a79786b477415ca915b678b226d9a7a1cf430ac25602d9ac45900be2794a14932127fe4dcc84e8151366a3bc401d962331ee47bc4bd892d22ce68ec9e35b3393de27940c1961b13c60b347e489e332e61164b0d805f059a4f440539b3313de0a0c4f6839313ca060cde692f3357a6dc41ac9782b79b0a0c4f7858d0b326ccc4f6854d072665cc4f1845900be586c9e89001059a53c44f28183379a19d4472949f252240ec6ec891f2a6e47bc752947326ea26643ce9a41213a6e54d0e81e103ba612a81ddb3313da44bc6bb8d671812536495789e923ce31a49628b9520ca67c4b2c8d1b2596)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c5c47f86812e2e27b44f7854d32a624b4b2a89e52a7e56747fc99a52caa060c4f259a5b4be547ccd289ed0a9a4f04d1f95dcb34b6694d7d8889110e53f4804808d2d0a6804aee9a791fbe01747ed91a92e2669fc163815724666bf27fcc9ed262e1a049e389ef11fe59544f299532a7e567449693751ff227a43e38653269e477cd2f9a1d13da1534d1f9910b43b6b5cd7d88e3343954fe340892d13d65ec48769b29363a20649db531793de654c98b846b13c659ec23a84772a7e017c8a6995313de11ac4f184592cf54c5e4f789e313da4c5c85f983f278e27bcca995dd1fbe24b44f593b711f6266c8769b292ac24bd440c952d11b14c5e4f789ed072627b44f7854d26024f1c4f789e9262e59544f189e513da654c930892d2132697cb8e868900be26fc3a5854d29ee1c9c3cd96812ac23f049d1945f1fba3f9c7ed9a79131a13c44bd962309ee47f477154f78d0e1a2484c965513ca654c9e389ef262e49844f1805f13d226fc23a84772a7e24b4b42897134f253dcb119baaae3b27b49e389ef0a9a547cb2a995313ca6beca7e808d2bba00ec159932d26e54266b2a818313c9498693093c6a62f27a4ca993c713de11ac4f6854d125a59544f2839b262e697cd1f95dd278226fc4f593b7100a43b4d9490471e8a426440b971d2c29697ed2f89e4a62f59540c189e4b2a74f1cca988ff0d0253b4b2a89e513de4c5c8455953a11660fcca9508b93d2422c9e3874b2a3a4f1c7b19b76ab3b0e6cace508b93de59544f299532116693ccac93c6a9ef4f1c4f489bf0e9659544f28fdb26423f9c02094f72d0e221ca2f952b27c23f72845d71713da27bc2a6965513c64f1c84599e10d0e69448478e9305e64be2847c9e3278e5c5cb2a89ed13de1534ca9908b33c21a1cd28908f2c3e1164ae05465a99a5cb2cf0d08b33c25194cf093c72caa27944f6971732a66bec84589e913c627bc2a6805f137e1d2c0a881db34f22634cf987270e525584466911934a2194490b9ac724ca1e1c1c988e724de549c249924503926a52a32c9ed13de0e4c9e39afb2caa27944f688e713de153415996ab28c96946d3c898d33e61ca48b39a50a4cb49949a5900b238a6ae2845d65503062792cf0d65513ca27b4b8b995313de15344f189e90e964f1c22a839b33c2422c7b1957b0306459cd889a5193ca69e44c6897b37aa588cb9699a334a16c4615993fea11727b4179908aa4c327ac40288fb13364984aa29b11345d654e9e3954513de654cdd89959278d6ec62ca9bb0b2a74f1c4f5880511f6266c930954532a627bc2cc9bb0b2a768bcd88c9eb3622266cac688fb0e524024ab0916725ea6acad17da2f33e6206481653bb9f2a65c49dd5bb7b3d627b48419bb6a84730c4bee872d1f693b46768942325664adcca98f94a22759ccc365479a8f265da8c5d2b72ce6559a8dcc64b0f066522c36d2d91af65754d24986cacab5954cac93c6a0074194a3c9002aa634b8c7919530b03f4b5479195d5279661b697195fd30d959564f6965535d6607cce089e8acab278c06689ed13de6bacbaf827b2ca953466ee94d0b0a34b549e595d530a14d46700935120e94e8695a95fd277641d2a25d567256d54eea9d986ca6a34acc95b5531a56a4f2cb8dd71b1f294eee9dd92b6ae375c6c95b54d19bb23b44a1192b3256e41d4ca9d1392bd74b9ca9d90eb1bd1681e6ee8ed0a5cb34bc4f591d725a16fa6791949128326fa289acd8d22694f6e9ed92e4aa7754ec9724ed1aa7637c2d24cd811b254b666bf92d8a58b35fc6c952afa55e4b12963d2af258d4ad671a92b4a56f38d495b52179ebe485ab08c9872c21535e06e94d6ab3356644f35725ae4a6f72d00da0134913c360d48f0cb6ef19a4dbb572dae5a3f62b43d1672d0d5f9674297e4b58f433cd634ec79d8e27a2ae5d5cb1da2681acd4c1833351426e84d89eab3f7240ccfd4ecf9d9e27b2de8c39337a13cee23789eea77b4ef44f65bbdb77a279a79ecf3d1e756ce6d9c89eaa1eb43d44f7581fb03e27ba917c20d245d5d9e83b9766b553062cd5459eb9d0667aaccad995279941de8379076b3376c6c7dd8fdcaa57278c08e80531ff5697e1799a5ea117422ca9559e193c603344f6811b012647ec76494a8ae2f5c5c4f79bef33c2666c33a93c70f5627bcaf599533006278accdd31713d16786cf099c5123e5c5c9e3999b130a6f544b9872929a254c49a8866737aa6dda9a8d3512ac2512cb8993a113d20b1c8dc54d18d1e1a4cdba94d0b3375c5cdf789ef13da666c98b89ef2e2e16648c5599b93de5c5c4f689e30b324f1cb0d9bb1333567864f593c713de5c5ccf085993761400e8019112a3174f1cce289ef376227a43a586530f8e4d2c8c5971737de23fc340901b28b25762d9ec91f12fe26544bd518b9ff2247c4f5899b121225ec4c1918aabb327bc1cd843713d257b43a5891f2bb26cf49ba962313323a94a9895370e5254b48049561270623ccdc556cfa1ee4b5ac63cd1b318d5516cf089eab54f27a44df8fc1354d44ae4f4874b22555c5ecac93c6b58f492484e900b238a5212af5d55d2bd5406e4f18681203559ee4f593c727f267827b1c7ab2cde544c7b1599b8b325e944f5899b100a666ad83c5910ad66c1ad41da830dc659ead64d18d20f54f1ed4393c6b3ff19d439195eea853116402f9428b17b) (ReplayFast.packedGroup 6 0x429c1c990a9137e194cc569533358d50a6ca9847708ea3e3ca555977b71e65dc5c9941d059a50a2ad5d3011ace27b4b918f232b566d74ae89b531ffa1214ccf94149e9b34c4968983328325154bee965932ee67c2c56d6a70e4a23fcc56867b2e5960a64cd9059125a11bcb2b5b55a30e6d54da956f18b2e68caa96d05908de27ac4cd892d131625ea82cc9ed20b215cc87d5533a69254ca9ebc3cb21370f34d2a5059a0b2654c4f69bd12136164c9eb83930a9a4c04da48de921f616646cc85971c121634a96958f18d227a48f392af214e44bc6b390a9192a588c4cd8abd1a623074b788d1b20da65dc4c596a7305267c4c1f87251bb25964a2a98332e4643dc7a6874f304e51946bb92d52baa6fa485486690f7223942fa99a0b7d36fa44f6967321d250142f988e72292519adf4d2e3256a3e5495b92b31c025d34afe93cb1e466fa4ad598fb2ba24dbca02938501966a4480f5059b2a627b4de8909b0b264f5c87d9771369237a42cc8d990b2e38242c68a572a5a27a4853912f1ace563c8548c95131647bcc1f9ab51bb23f8433d864d0e9e307482c997733e247a4b2c9455239227b487d97710a9a27a41c990a90f0651fc9a6964320166ae49a4951f05da0abcc0c8f8f2c2547268e48d1b29aa43dcc81924725ae575497192b51f2a4adc9598e012e9a57f49e58d7711fe62b2923c9ed0a9a0e4c92359039a364554791972321ca34c28e4c9ed0a9a0e4c8e4844305ea015c1bd804337e64d24d63923b0a0204ccda959a18c7a1b44351546587aa51927a6cd6732a6563c63489e923ce4abc64a962313365bc468d906d183a4f5ccbb99f12cb25154c1990f71a625c8c4f6898b307e2af4bb89b491bd215346cc90a7072644bc8548f4d334235dc96a95d532063c8c9e595fd2e9a4b9c95a8f95256e4acc70092479bee37e4b3990e909aa3a3ca0285f325f2239c923590393d24554c818f52a7af30bc61881ed27ad6686b1189ed0726153498089e921523fa4323878328fe4d34b21900b33426ae4755805d26923f6ca8f99a703ce07941768fd728d662f2c14d09b0b2e27b4a9696a70e4a262c4f490fb2c46266cb788995157a16642c6859314ae42a4b2690a70e0660a4a2b925d215227a485389ed2a5a426c2cc90fb2c46266cb7889952c9a60a4a2b85970e065a9c392898b307e2af4bb8858d0b26191cbda98270fda1d7c49b8953127649cc8e299cf35ae0abcd4957b5a15227a43238fe92c4627b41c9854d26025dc4a3f97b52c86402c06a80d123a23aac9a48fdb2a3e669c9ee525da4ba609c3f6875f126e254c9a3903d0be63dcc41488db26aa3ddc938525dac4627b487d977113d242a492e893b2ad14976381983f13d227b487d90a924ba19349df87ed232949764f683930a9a4c04bb889e92152654cb21934b24ee6684805805700ba6ae49a4951f299a0bb4250893724ba26ac7eb8f8f339e50c49c29106a4e3673c93856f193da0e4cb7891c908866fcc02b837b07960f34914509bb2de27b2b26c7cf120a59329ebc9ed072669a4d3395c528d66b2a7a6c65307aa3d34a32d4652a3d515ece993cf35ae236ca2b87ed27ad5ed6bda90a8a20f3f6c0f39106ab67066cbbf552d93d2429c4f68393215227ac4cd952d0b2e16644819657125243ec2a694572b665dc4468909b13164d84bdb9ab515263df482c935724d2100c986552db2de27b2bdac9e9269a0abcb09526993d2191c3c1934d28fe49a449e97b4aa4f5924a4052178b1a15248b753bd93da4ef42218ecab4874d24d21909eaef70b3cbbd50b7819642dac90c87b32993d3633d8f4d2ac2648490b9526a4db2204936558fa9b25e2460393b3172551e6a3c906eaabb382495958398b3223fcd55531793d2587ca2b96130e0e5212c64c599319162b646696a70e4a5582ca2c54d328960fe0cd819d33e53cee33494ecb39f1f143e789faa6c31d3c3a69827238e18049b05289b4ce5a8acd8c9090cfe1804cd85497a8ae525aa98c19535795a9e4c599f4a153654c4f193b313ca0b3406590a90b2e262ccf98fff055e428a854d95313c60b3406590a8a743659c69197751a72575480c92e326164e829a8d2b52b924d42935d26b326e5a9ac9ed48b1f53105420b89f8ada3093cb6892832c4624b4b2b585b93ca3d2c472957b30b66bec7d4993cb0d357f4c6f900525ce61a29a8d8df26a153466ec94d0a2fb45f4b3995309da3376476851a5a34a4a24ce798d4b2a767149e3995332f24f1cca98f3b307e27ac87698ac9e773cec4f193c732a64c5c02f983913d226fcaae874b10f660b4d5596bb2012446447988fd2c3e563ca9699f312e25c2438389892c464f3cbab912ab0733cec98b93c713d226fcca9955d0e96278cc16900933e626244c0983911e623f446593cf059a6cfcdad9837239a27ec8008ff52cf224e449d8970b073654c9e389e92aba60b480499f3130226244df89e310f660e434499992c462664166995311be278c22a80cd00be27a43a593c736b640e4800812324ea1dfcce9969b279d4c5e9e3995313d643b4c56d82d31593ceed7589e4b2a7654c79d93c7262e1a0447f94ed13da4c5c34093c713de23fcb2a89e52cf65674b8b809332a611dc23a937b278252a4aee8ec911ca4f2485087c70e96199c9e393e71ec66c72b3dd95313de11acb3d5717a78e)) (q (ReplayFast.packedGroup 6 0xb3cd6e846b1bd211bc704818305665aac854978b11be563c60493b317264194cf892c7192a346c836965928aa5354a01972526e63a0c10d943123ea4704c6498b933f21634c1c8d991bb24a346bb93fd183a643cc58956f1a463d04ddd97752baa4b8c95a8f95256e4acc700974d2bfa4f2cddc8d651126662cc6156098922122c991572593ca4dcc01d95dcaf174bbca5b59c78a5a14a49455a7b83be076c0f081dd34f569e6d6e90a911be6d34d3c99c701e25e2c68d9add32a65db42cc88df0b2e42a4ce3961f2f2234c464a958f25de30244f293b317264194cf885732cb25154b9192c720da53542b68de90ac25dc49469b4d307235dc0c182b32d5636642c6859328064dcc0ee81e3291a57448ec92d52e4a27a446f928d110226d448f8985249e58249cd8ea51ec25c9cc1387070dfe51fcc1257259bb25754b92898d24715c966ec8d7711be346c7049065183a643cc5897251a4634e480c930b2bfa4c5ad3cc54f25054ff66c38d8927fa231c4478feb34f226347dc59c7b5ba42a446f9b4d338e654cac792ef181227949d98b9320ca67c49638c952f16346c8368faf058e5964a2a94d503064e14d6e90a92eda166446f928d369a165cc1c8d7731ba36642c6859328061584ae89ac51a625c8c8ec93d523ea67e4c3e898d3662112cb2e9988b663654cbb685991b326b742cb978b11be4f548fa99f9215260e46bb859325de27940c193850b1a1584ae8958f18124ecc5c9906533e24b1c64a8d1b20da3ebc163965928aa5354d628d312e464764a019b4d251a61f4c6e898d13ca00ec159818302aa665cd989989288a50c40dd81c30382567cd5497532451671e2a79282b0fb376446f8e0920ca630c449888f183a35946c4990f1e464b54c5897252796575469195fd1a7261f476853d5b2a65db42c992ef13ca060c9c2858d0ac25744ac78c0927662e4c83299f1258e3254bc58d1b20da3ebc163965928aa5354d628d312e4647642b68de92ee24714d6e90a90b32237cda68597307235dc15996ab1b32500c9b9948d25aa3074c8798b12e4a348c69c9019261657f480295e727aa263491c53d591be4a346cc8e0933ea4f544f4964d11be4a34440960926ba3d84ce99727304e671a9eacdd9262f3b44ba68ddd25ce572495a8d7b1f2a35ac95b8d652566224c7008f73232d6b162b09771215216642cb82c713d259348e29add11be4a34440858d0b264bbc4f282b30306240cbc89ac5262e1d3449587070d4a4f5489496e326ea49e44c493cf1fe2498cb2e888f2e0e4dcabc5d8dd32a64bbc4f2818305665aacbb685990b1a164cd6e90a92f1666a427c98c133d65b148448fe101a250c47d7940721026e140e181c105fa0bc4a4584cd33f653bcbae965d200e4a0c225867f24525c9c8b396b6b1bb654cbb685990b2e6b7497789e5215227ac4cd8903200e19ec33f961f22ce3ebcb7191c5058e27a4b26937511be5c9c4c498dd369a1d3438392792ee2153c941594d93d221ecca6982d0ca64c5ab62d78b357953be24b94eeb5bb6b74b6280d501a25772b62d9532d8a6b74292858d0b26561c97789e503064e14a0789ed07262794159818336b26d4cd2f848928d55b16d6e96c501a20354aee56c5b2a64bbc4f281832199561ed6e92ef13d6266cac396c501aa0344aee5587925a27b41c989e50566060c2cb85252b0e5aac9809a7925f23f6ca35c48d2862536caee56c5b2a64bbc4f2818321996b76d6e8a5713da3e2cca989ed37a26b7497785232d8a6b742cc90a921ca27aab62c9ed0726279415981832d565b14dac946b270a0774d45937305da03bc89e8f8ea8d727b41c9930113ca060c15996ab0b1a164cda9946b1ffa0bb49a09acb21de00eccd39a02b6b35aac4f6839313ca140427881e134f26d649b99acb25f2490c8fa88e7299a408c4155a8bad5627b41c99a8b13c96b76cb789ecb5176a2cd6e92f8a947057426384c2b6b35aacdac92f8a81f27b41c989e50566060cb6b940f06a613ccda95449920619a4a2452efb2a64bbc10994a3058e4164854898b307e556c2cc9828a7b75d3470092b325ae5724aea8ddd27b637b48fb5829b0521c84b53552db69237a2995d5dd26554bbed4389e9214e416485492ef0b3260a6b5387252e4d514e47f9452a5df0824ca992ef01aa60a2977d9532955409e47f887b204d60a6a5580d120a94166ca99059305242a44f68393125a0b1c2b9821329464bbca9689eb242e153423b847531ca5c5498095dd29923e3c2c9805d270a0a8cb5387212cae588cd72909d205e3b8ca8f94cd090a1224c569b872a463adc7ed823927a63acca0a93d928d6494aa96c99b2cad5dee287977ab05360a469889ed32a654b4ac789e923ce31a495790a720b224b41c9912f1ace42a464a846b08de153423b84751bd238249808f8f376e346c4c5906d183a0824a14905913da654ca96847708ea262c7c783930a9a24b4243848f0916547c1fd83ff36aa164c2c6983f28e64d249c289f92486408c9de5b55b2a6416423b847504123e3ca5554299bb250a42cc85930b1a14a4b53983f1b321c949c29b551e9a43dccbb99f12cb25154ad592d72baa4b8c95a8f95256e4acc700974d2bfa4f2c6bb9561315a54cca3394cd00ba476c0469628aa674164237892d2cae588c4c5983f0b1a164c2cc89ed0a9a) (q (ReplayFast.packedGroup 6 0x27bc02f8de91a62376464a9675059a6a1ca2a8e0930665c8c4c596a71f6a60fc39087251f5e523cbba95d51e1e6a1c70489ef041236644f189eb08b2153c698962104fe552cd8798249e1f53c4851961d304a64acdd7582593da359c897995caceb27bc4f182cd0412410c82a80e10332443a81cc9eb207227bc2a789e733ae08242cc980e9de7262ca34503993c627ac22c9038b72f3154dcb5b7d855a6df290ed4ed2d4e558c3378887238d59f61c99a6ab27754048565b97b24e6e5ab60c1832d81603e1f583df22dd6b8e2cb9ae2a07365644f5903913de08244f389e3059a153c02f980f29e245cc06e80e1029a6af2c07c9eb2072279c4f182cd13de153c02f980f065264ec4f7962101ba6becaee88e111e227b417a964f2cfa43eac9dd93b2439603e4f59039301e0dec4f389ef1de66954b3a89ef0a9e278c06e80e12bba6092b3ec3d524a160961ee83e72505603e4f5903913de279c4f182cd0a9e017cc078329064660944f789e72c42573cb3e9afb334e23844788fdb05e23c3cb279250b04b64ec90e580fa072279c4f189ef301e6094b3a593b93de410c1f583df2bba4a0ab3ac9e3059a27ac02f921d0b2616342a790432a6259d415390a2b04b08242a789eb00be0374070827f2bba6094c9d98dd2cf9603e4f590392cc2279a779d66113d55a5e4f399a702a608242a7962101ba0384ae796972bba0bac779532b81ba4cacae74fafa0ca31745bf8c732e0661eca948faeacc327bc10489e3059a410ca989819a0aa0384887567d8412153c06e80e12b9e5324aee967d303140e64f789e313ce40e41568efb219540e647289ef0412279c4f182cd0a9e27ac02f89e50bea40e4a789173361e588406e80e104fe0534b0e95dd1fae598434c95ef1fca603c4f6503993ca23944f789e713c60b344f5805f35f6587c3379039287e262cc1f8ecb356a588c771909d284a3acc91482fd1fb550fe2cb943eb58b0f9c1ee916eae4b11d4a649724a9c33f6ca7098dd93d642047ed8f0334a9564eac989ecad83153c27c815513c6586c15682092d824bccab2822d1d7261727dcc9eb08b2487ebd39a6aab2769fc1799254a2e745ccac9921eb0bb0ab40aa854f04125774c2e9571215760948554fa59f4a4272b3ac3eb2ce959f60a68edd2cf93ad6b118f60aa17542cce18eb4a62f3f6c759909caceb27ac1f483d734aa59d4840582582a647b4b3e4f619ec227aaa3fd043357954c60cc9530a087278c16680dd20853d86771908122c16b8e2379ae2a78b540c9e25ba3a56e2eac5d4910d256604bcdd18e00b31713e42a782f52d7e64a2ddcc9e3059227bcba4919d2bba41160709044a2bf2e544f18b7f20f66d3c8af544ba57a4b1a7f4cde91bb266549e595fd2e9a4b9c4f7854f32ba4ad47f48f9531da512ac64c6752d7563b6b3990e92ae258748cf558193de153c10485990cd2565cca15b7fb6fe27bacaecdd9332a348c9e58d392bfa3b44ba68ddd25ce572495a8d7b1f2a35ac95b901925666d74cae56998ae6153c4f282ad04125a64d38825d2d7e55e4db1958109e26bd283fd98720fe60baca8c20932a145a62199168b5a353347af889724b141feba0907f1d055a36095968cb78711bc4f29bc327d63c2427681550a9e08240c882ad35a15a4e8db90192d2655fa81bcc5516fe60bc81b94191fd658bcc76592b8cde64aad6ec9ef0412153cd6e96bf055a0384b169945073e55e2a18d02722454706158949aaf4b0394bd2503798aa60bc9f79b5d2d465fb481b594d9e4652449f79b5d2fda5c0a9fec12b13f13a8e1a88357094960e65bf89e3172660e281bd5b5206d6e465bf9b90a24b2eac5d495b50dca63eab7bd6f705fa4492a88d12f2a2227b2741cc55232e43a4d348e82a31737644f68d65332a35ac96c8d7b2baa6924afe94d12e9a57249738d871b12500495a88c7231641d2a47d1d9377647aca47596b98aa2dfc83c98a532d55446a94962f2a215bbe43d9932b00360047ee528193de15cc101854f2aee4a02dcbd54f372e41f29f1c12f374565fecbf8d6aa9bb53749f196eeb69f6d3c751578b9b325722cb5d96b1eaa5e2aa62c39f07425312cd6c98b33596b268d09ac8b073529c81b4e83b14a69ccba05725ab9e443abebcd2f2fae27aa7d7d1a123194e164f7859935ba5aae07480eb31b542a64f78393330545a64f6839d22d1563e88697eca3674b9c8d9578b98aa5d04751957eb5bb27bc104855b219a5afc0c7818b2bba5982d3cda7913dd6ab60ef82cd35594bbeab798c6b2ff65fcc635b15859a6c52ca9cc2f18625714a0e81ed1f5169e6d3c995325de2794159818335ba0b1c85180d501a25772d6edadd2f16237cca9958f25de30244f293b317264194cf892c7192a346c836965928aa53544f49a79125a0acc0c1940321525aac237846b08ee11d47048de91f1e59349c28faf2c26671c167972503c2076c60e990f316255bc6918f4137763a0c6cc983927fa27a44df994ca7fb4ff4bba858d0a5e4dd4946888123823764aea90d31a6234e4b8d943129625774a918fdf2002609c9a586692bce63229fec47708ea3e3c4f28183219960e674190a935ba237c86989eab1936b5c9e7571bb1725a8c9719019256a4c2cb8d51c193ca26143fb98c32c113a0eca9947cae4b654c97789e534f211dc23a8f8f1f5e) (ReplayFast.packedGroup 6 0x38246cc930335b26572cb8cdd91bd227b48978d772796359c6b58d7b32e25d3496a92df27b65bd4b3998b923663d44dae93071d0660eab74cfb513ce27942fa898b2dd242cc4f797112c56153c496996330fe5202b74cd311a3632545bf92bb18aa4af4603906f27e65154b91944b20da60cc62e921913ca262c2fa8d771f6a529c6f489eb13ce37644f68d670ab644bc87b89ef2e2244ccac890f1072638244f48c69125a15a4639994d26065aacb74928b11ca0ac44128ffd183a461c81b53039bb2366479d88e52c9a614447b954ca06f35dc4f6912f16fe4aec62a944b1a3641b495e8c0720de4fcca2a98331ace43dc96a89eb1a625c8c5c99767329a4f2c96f92e313ca27a4634918d281640dc6b5930332da35ec89a93f49ffb587415390c91ffa6b42aa6c6691bee37e4aa6896712d2448cd1c52199f6a64bc90c5add9d76415290cc9eb1f6a3e6c90c9add13da46ec4f7976508ee0e6c0aa86670a9e279cb0d936334e20ab40c196bf11ca27a49f89613328e4f943298f5f00ba3ecca1c939721925dbc3ca934aa377279c90c89eb13de3ed47cd9add349e27b4bb2892d27d16b767da921913ca1ebcd6e982d1f316b764f28fb524321c8c4c58f9b13da5d7ccf952199f6a279c7cd921935ba3ed44f389ef0a9e3e6cc169962add351a4a1e592f8cd264bad6ecfb513ce3e6c4f69add2ebe5d944f2892d37b723fcded88872dd16f6e47f96e9111252027cdc8ff1e75467e4f287af0cce467c7cd5363ac364d8adbccb7f25763154a2592bd336e4b2c8378c5d36f260cc87b8d312e4631ac639907913d65c0cca68d2325b234e4aea92e3279657f4ba68e0137b635ac6bd95c91bba37b46fe91bb22723e54984930726065d049445bdb98aa4064ded93ef283a5f0aa0cd01937b64fbca0c97dd2f1d40de68d8d3113d640dcd349a6728125ab4c4599872e8540de5c98d3113d63afc81b55119aee346c69889eb30a2361c6c494012a22231cc7d9898b1db23ac4f38df731da120cb1b93590bf24fb2c4cd703274148660c189ef0412433407480eb20a96b764f7854f2d7e69c40c182ad04126b74c9890cd29424e148e2962113d2514c4df865311ca23fca4e92192b36221c44499471fbe3a747ec870724e66264bb7912303be582c9b9596393ca27bcac895e908ea11dcaf88f992c3a1ebcce34f9991d627942fa90c90c6e18fc8e38f98a81734c4c3d940b32c53e664f2898b1f325cd2944d82f251260e2aa6da832a9a5f4ada7c9ed0726025420092589f6b279c4f189ef1f6a600cda7558fa576315495e93f3368e563c8015b4f93d6279c4f18459369e3ed44f796c113de08244f589e72d2e617c6348c55172a3ed4da795cb1812419462e8c731a62346c83e972316fe4aec95e93f328964b24c19815513c611644f7854f2a8640e48ec948f27de6d74a0c96a32fda3facd64503993ce27bc2a789e313d640e422c8fb502aa5a5caa193eb30be31a462a8b95369e27a4ae58c0920ca31746398d311a3641f4a018b7f055a060c8d28c1d20f262948af51a5aa0a3824b918d991aee37a46ec8d232eea34e4aea97c1304a63dcc3f8881201267d29f5c9eb13ce40e4b4b8fb5369e572c4f7815513c611642a7805f0a0e11bc9f5818709da54148d292092b36139c88f99a31d623f6caa1852b1e3d572ed439aeaad2f586cda7590b82aa27bc2a795d11a7237a46ec9019261657f4ba68ed125ce377495a96411f2a60bc95b92b31c02461cc5c990b1fce5a5aae8d6a32ba2099cc8f5697a0ce3a0a79bc03f32516d9ec5c981eb3af01141569326a41327bc2379711241213a2da7cfb5207227bc4f189eb13ce410c15690cb01c2524cda79a1326556d3e63489ef1f6a082415693f11ebe279c4f190cb2c4227ac02f854f02aa40e422c82cd22e641747049b4f1b32060c64a8d771bd234c46ec8b7f25763154a258d1b11ca41b4b308c0920fa3ebcc1997231a46523c69c97752baa6094be0937331ee17e441294cd33ad524e0c182ad02aa13e4ab2985cb3af610484e57c183be076cb8d566191ca5a9c2fa87310d313ed67da89e72cc227ac4f19b4f13de0c94be084590a9e017c166961b33ae08242cc94932a624474af49b67054a616421c83e5054e3cdab30c9eb1f6a27944f789e72cc26b8cd755b4f93de1664b3a581f93da359c897981ea0fb31545ca906518ba31a463989e916fe4aec95e93f313c6553c83e9b4f23194ff66fb8df9230e62e4268812927f93ad65bf92bb18aa4af45ca906527e651547d7995cacc33ed44f289ef13ce27acb3085930b1a278c8219ae32a620824166845900be17d44c596a70e421c9475a89e713d627bc472820908b2153cb10969701c209fcb27954b2bba6af4ae589ed2506053484091cb1d460d2c84d9bf29d6b53c4851961d054e3ad4c959ab522ce67f481a95269d6b27ac4f682f51d6a0d2cc9d4eb593da0e4c4f58eb51ec2595c280929b21fd3ebe62a8b9520ca317463989e316fe3ebcb81987b1fda5fb4886918ca5373ff494d90569f6b40e44f789e313d6279c7da9a132656617a7dac9eb13de279c7da859913ca59d43d799fea65703849954f0f93de037c0719663328d3ed663489e51f6a1ebccff4fb593ce40e44f288e51b322dfc95d8c55257a2e54603906527e6512c68d92cb0bea278c4f584591aee)))) (q (q (ReplayFast.packedGroup 6 0x5bd47419890ad433154dcc970334e65a82879d7710a9e27b41c990f313d227acd6288ff07c60f54d9d9bf3011e6f04d5e90ad110e22244558fdf00ba5eccb119220a4333ed433489e713d64864cb890f5260a3ed4ceec9ef0ae6080cd438599058e16342c98f9d2d76566c4408883305260f44f299dd02aa69ec1569a7135723e9411e823900ae602a982c9ef32e248647da8599201d43d64f792190b3243d463489e932e223ac4f792191a363ed469889eb13ce2dfc95d8c5528964af433493051e765934b5d88f730fe467c44094032b96402460482ad20de31749f98c732596165ccfa8c1d1312260483c91e3372e6294c19972320f6523c0aa89ef0a9e0a3c14a957123494c166cc90f51aee31a4cb889ef0a9e346c7da8de91a6227ac4f38dd916fe4aec62a944b257a3254d43820920da3824c1489e518120554a0182ad20de55c462e93f318e65154c199723260a34c468d8c9516fe4aec62a92bd13de65c4d438fb53052302483793f328aa5c8ca25906d306631742a7820913ca0554156957113ce060ca0186692d7638246cc88eb1bd227ac6ec8893183a41e4dcc8d23291e5dd469c95d52f824dccc7b9adea60b3594ca690f7183a41e4c5293052816361c6c48d6b118e444a87ad97113de48647da8599201d65c64f792190b3265c2982cc55314a502c6b59304b2e327bccb8820313da48647da89eb13ce3e6c8738f3b11ca19a4acb90f52e9215cc23a9463370e50748cf9aeb26420a54144858d0b2669c4d5c82392d3150767da866913de565c7cd997113d627b42b99b871e76518ca0e983d04065d2487a912f11ee24146bb88e521ce36648ae8d670a9e486468d94a71bd2279c6ec8c5516fe3254163858d0b265c644bd983f2c463074cda9ae534f6545c1f989e5180e2e4c054954d25525774dbc805d2da165c64f792190b3265c2982cde91a6227ac6ec92d72baa4b4cafe974d1da24b9c6ee92b52b923e5498292b7256641fc700597193de486452b89e71f6a48644f68f9b21ce19a44f7959732e231a46cc8d771fd227acae58fb11e7627a43e3866911ca279c156818334e25ddc9f8898d1ebe5804cfa93970f2e42c4bb985f90d524dcc9a581df2edd3ec64f784e714ae0ab47d84fe982aa27b48978fb50cd223946b389ef1a3637a46988dd916fe4aec62a944b257a32541569a87041241b49f88e091ebe4e5cb308c0920de31749f98c7328aa60ccb9190f725aa57547f497032a5269cc8aa90e9303d65c64728fb50cd2233c7cd8d9918d2359c4f7854f1a3634c45bf92bb18aa512c95e89e5180e467c2fa898b2c1657d48378c95226e6a1ca668c5d27e641b470496a7369e31cca2a8c1d0e42471cc19972320f23df487b997130ce4602d6fc5f91049647e12e991eb2e3359c69889eb329a65c2d12c9ed071e156cd129adf1fb55dde472866702aa156c4f3828f055a060cd5d9989254e55c4bbb85f9265a4c847af82fd28c642c4c0d97372ee21e44b74c79526ed41fe6fb8df909a613544b4907ea433486410489eea43348646ec8de91f6a35dcb7489e72942500cb8889ef0a9e58ac49698252826359433388eb27424fc47af996902aa437cc768c1d16fe302483c8c55257651e462e99271a62346c95e93f3372e5c8ca2592cb306643dc8ea976318d227a49cb95711c12529c0c1980317264dd4d6c8d232eea34e4dae930b1ad64b7c6bd92e32c9a4ad49dd97f920c245dc9909b5f2f756d7662a901931226d74c4592aca3ab38243338d3113d631546cc8f3b2d76241447b959b1102220c9ba90f3201227a463499f3314a26248ea91e330a241eca4853a1855a5282a09d82511d6346c5bf92bb18aa512c95e89e72dd24864b88962b125a3074a3c93f3259631744f7847708ea153ca50940302aa3ed43338de91a6227ac6ec8393226643c4c2c89e918d215a46399413055a5282a09d7772ae23d7c1db83b9011e437ca09984120aa656c60498ed2ba23f7c02e907925a26e5cc52972323b24e8422893e530de670c74e98c4a74338243338d991e765aecb2693a111ee416c9ba907b23c62624dea58259a362dfc4f396e924325c44b1589ef08ee11d42a794a102aa3ed46bb94a71bd227ac4f6913321e227a4bb887c7304a0ab4a505825aeee55c40479055304a4f9447297771ebe437c4f3805d2c363f2ca1c87952191609662a92bb183a51e462e89ed225e359ca2592bd27e64b2c70489ef280634c46ec8d9935d6302483c9b97306643dc96a95d5304a6b64c898b929f975ddc7af81552c6a156cab889e70cce060c9b188e526ee606c4c699f30f2e4324bb985f91f96448ac0dd5711dd63abcc0d97d8b2e3502ccb84fb18ab6061c276815513d655c47d89a2d264648d47ed8f0d05fa6952a50d6e913ca1ebccff56e9a432346c7da94a71bd234c44f589e71bb22dfc95d8c5528964af464a906d2dd20554a0182ad03065284945962d18d258845c9900318ba4fcc639945530665c8c98189ef2e2258ac2a78e09125a11d423b95f11b32540c440888329023074d6c8c0931da55fc691948f236a5442981cd311a3632545bf92bb18aa4af44f38fb5294e5ba40c182ad2c5a2e4c80193f328aa5c8ca25906d306652846348c5d18e627a49458155243235dc6f489eb1bb227b46b3855b225e43dcca6957125aa4f2c96f97112d56) (ReplayFast.packedGroup 6 0x49648d59694a87b46acd08516993da0bd48b45a299f4643a2ac7d58f34525604aed53638b324d8ad14d58f13de11ac2a79a290ada55dc9415a2993c6563cd7189e7253268a44f7943d04126a1ccd69b7d01c26dfacd6c9ef0412153c4f299ad2752262c3f59943110a61fcc9191c7106a25d2d14c9ed3692563ed7189e72b1e68a4d4393851f325f2487698449f3327bc2cc82091f324a2c07480eb20a93e66b0e82ad1f3227943f599aca70b563c4f7859913ce6b8cac79a87270a438c4cd89ef13da0e6c2a78209344a57eca415a2593ca27bc4f6839b0412060c156996135ea6624c2c933b0ad26892871c99b21c54e164f7958f0b3227b4104938513ca6a1c1cd854f2bf66b8c4cd9656afdf060c7fb90cd238a5fbac69c6d331a568a64f189ef2b1e279cc019ae313ce563c4f199ff287b27bc2a798030b3208244f2943d131606740cc819534524ac2d12da4d3449430ec4e8fdcab1f6b8c47290d32b1d642e47290d2ab1f27bc4729ae30412563c15693f11ebe642c33a950521866f0c876899b20fa61fc440905b254253a4b378f5d131a40b4c55507d93ce563c0aa82ad030627bc2a782092ae2642cb0d93f11ebe430c4f182cd1f9216342c99ae30cea53b488c907d13c662e49fe9665224141f668d8b7f25763154a2592bd181241bc9f992cb37863824cac8d772b625414d388d991bd2475c6ec89ed1ace5afc83e899b0cea586c4f7820913c60b342a788e51072212cddc99732d6a4c3cb3789e9200253347d395b72d5e1e5c3ce869d301a4d2c096976ea0fb34bc96890f7303e5c8c83e93a701564804aee58abb32e20aac85c9ef0412563c15693f11ebe153c0aa957113ce060c4f182cd172a2394d718d991bd2475c68d8dd916fe4aec62a944b192a4174865993120da3824b108efb01ba03842c68593133653b4ad896611aee57746048f39319a31a483e8faf29aa348c7a09bbb2eea5754c858d2f10724c3ca6698ab2f3a24aca1d85f90bd648fcaa581df36cd563e4f2958f350e6baaac7c9e535c63254ac7987f350e5de2ac7cd1b16fe4aec62a944b257a301c83793f325965154a6a89e513de08242a788e535c636646f48dd913da359c87b958f1c12266c4c592132bea595cd5a94cd125a19bcd0c88d11aee20e4ba4912f369e4b546978c692baa3ad2bbcc99b3103262cd5a558f93de165c4f7839321816d1e5ca89e316fe4aec62a92bd27e66d1cac790032a526202d71c9e735c65de4a519222aa0727bc235854f328656e4ac854a393d627bc10492990a9e14341849b7f32860174cfd96d2a4476b8c4f397792d12278ab0cc9eb06125864911522b93d2058c163856f2455470615391c0ad674d7cc5f8fd6a75317d49d45779b5c6279c94c977913d614344f7854f08d60824aed83092d666dfcca1856d00ba2214a5198c93246540cb0c92292b0256bc4f1942536fa3ed2bbcdae3369227b2d3bd0ad34ed585e85696169f6b2794909c98b1d9548fe1568183247d52ce184856d0985419e1a29338b3ff27943d799fea867060c192805d01d650cad71dae313dd5d9e62a8c0720de31744f2976720ce52caa0bc2b1282d4866ab897f0aa0317e49935ae3b5c6540490c921309f205542a78fb513d6279c10482ad030669c4bbc9b0d361262349f8957129263f6c0f08f5f1d7a3aec75c82f134fe61542518f271e066aecb54986134ae111c9d65abbb57617e40c182ad0412403c33488e13012548cc0d97710a5215ccce393352dd16b8ea8089eb2432484c7da88eb13ce262c2fa9ae304120ab49f88f5f21921cc4cf9550193ce3ed490c921313da13e417a95010a9e0554251970513d60824156818333165afcab891ed2aca0ca4ade94e101d6439a909d2132e1627944f592191f6a279cd7185990cd254c2ae2c9ed185e30c4ae2995303da574cdf9521393d648644f2921313ce6b8cd75521393d648648f58d3116fe31546038c952e1616644f39ae31f6a19a44f682f513ca153ca538de907266d3c90993a708ee5534163857313d627b474583930412153c02f80ab233a4cac8e194c9215a3f5cbd68fb8aa9b2e4cbb38f9b1aee53b4482954ca42748644f682f50a9e6d3c4f591eb1a622dfc62a8c0720de3254b85859913ce6b8c7da8c5d13ca37a44f48c692c9a31cc9098f9b1f69484e6bb954d9ace2dfc95d8c55257a41bc96092d121ee366470493f328aa19a462e8dd911ca6b5c60e954d20f2607cb509966af57153cbd58f9108ea484ab85cfb50cd22794b8587230f5e4cdcb889aeaae173ed42a7976d04122794b8589eb243211dc23a866913ce534419283a708a257a4af898590ad24a2cc37961d05620a9c217905729361404d2a955907ca0174af28f5f2d8553467da89e52e1627ac90c89e735c619a4a98c98b2d7661fccf98881238d5c2e4f5921923d634c45bf92bb18aa4af4603906f192a4b04968976d08ee11d449689e735c638249f9945504123ed43348c5d13ca153c4f68d6705ea6584899970b2a6243dcda78c691b325ca4a6890f31aed484e9959212ae176ce44f5832535c6153c17a8e8b08665c2cb2b99a72c4652248ff8fdab58b6b34b2b4e8386f669527a8c57336e552ceb8194b32d4154c6166919d2b9e54c488754d19bb227b489792d52baa31cc6b38de91a625a84cca93cb30a257f4b3994d11ea2)) (q (ReplayFast.packedGroup 6 0x122c7af981b2fb2582c8914fe7a7523f9c9cb93991ee63d7ca669746a6a367fc9a889e50bea4ea447299f913da67dc2359b82b3ef346c5bf92bb18aa512c95e8c0720de4fcc9658c9528aa53549d4859911ca27942fa99f91ace43dc4f699f70fe65334dba854f0b2e38246cc8c5d1bd25bc48ac96a7123e27ac6988c1d238e41e433788cf35f63df46bb86990d3e44bcda79b7b25aa30c4dcc8d2335de34e49e595fd200a4b8c95a8f95256e4acc70098df2dea4064b4998fb0da22e529a8d3a913ca17d49a889ed11d667e29a8d3510aa60e4c9885351b3fe4ea49a888eb13ca17d4cfc5351a7524d44b1089e5132617d447286730cde6dd48e38fd90dfa55d494589e6a6a323949a8961d2b6627b44f396ab251556ce9a8961d13da154c9d4891f13ca56cc9d489e50bea67dca668d991a362dfc95d8c5528964af4603906f27e64b2c64a945529aa359c87b89ed0aa645646f48c5d2d424ea44f285f533ee1fcc90989ed0aa64ea4c0790f122660e4c1ea977107c627a4d68869f1eea279caf79b1722463f743729594ad4335dc899912f369e31a463997111c12279c60e90792d426bbc9e592d71af65c94b3a8d6b1726529cc85918d312156ce4f589e713360e4cad9916f26b60a84bb889e3238a0b1c48197f513d157be45788ab11a54d46472935113ce27b4c68977113ca17d434c8f5f1f464ea4dba899333ee484caf794cd0fe64dfc7ff91c7346e3f747bd8f79083e3e4c7cf96df24ed4d464f285f50d324ea4dba95ef238e3df446752d7abfa4b5c80292e326a1506e68d91b5259a5d04a0d940a9d2f3a3c74b518d98aa301c634918d13d22794c70978ead27346c62a8b7f180e41bc62e90793732348c4f2969328323fac8d0535bac3a1ebcb1653a993de08249d44e9793d23a5c9ad8a3f30394ea69d489e735c6563c4f794933462405c4f2985d25c21644ceb90ab133616549509168a15727bc15690aaa02f279cd71958f2752524c4f7985d13364b84d18854f2e225644c7e856922d24a86950958aa2d32794b54970509f245a480b9669311d633e4b098ceb463617433389e52e0a13e40aa854f34625e4448189ed11e25b4c17a91712672564c9909929311f656cc47585d93ca5c1427c81550a9e0824a6f9b0d055a060cd84985d2ae24fc4a6e90ab1d763ae47ed8ebd125a671c15182f134fe266c16398d5209e27a426994bca92727bc10489e3275227bcac789e52e0a279cd719493241e540cb54979f074e114c80b91030b2a1644b9f892d08ee14a4aee903f2a82029c7af83f31e026e14bf8818935315cfeac789ef275227944f399d7055a42aabf8c9e509f2153c94397f12e7d440e4f789e72b1e540cd71920f13c64ea44f2979f13360e9c881901708a6524cb8284f902aa153cad1867531fa3c3cafd90552f563d147f09541014e1c9c0c488e120b640247af91fb1f6e2004bec86e50dd65f9cb255503a41e279cac789ef2752278ca4989e509f2153cd7186752a06266cb2798552502524c33a964f13362794ceb9745241661fc4409009055a42ac2379886ae8b266ca4989e509f205542a789ed22e20bd48e7974531aa615cb57852937c65d74a5e88012a4a4024b978fe11e6d4a064f499bb05ae4a042b993a7307a02ac12f90ed37c63d149a2954b287a602ac2ac9e72b1e27bc9d489e313ca5c142a7959108ee644a855c1550a9e55c48559854a41f279cac789ef2752278c4f294933006656280bc4f913da45a417a9928ab47278c4f2979f13de5aa4b8284f902aa153cad1846f202e061c907928524360bc4bde84fd0a0a3c841d9909313f24d9c91784490392072c8b98fdaa927279427c9b7d29be0374a4953a993de08244f7854f275211ac7f7856d32866e0c94289ed110a238446786730cde459a7f7c9ef0a9e4ea42359ae32b22165c4cd9656a207278c4f489ef0a9e15cc9d3995f08ea014c8814fb7a8423f62bd5c99b13de153c90d95fb08de25c29d4dae313de4ea44cd854f0b326a1c1d395fb2cad4ea64f79ae313ce4ea4bd59a87133623844f490d32cae61fc4f18fb730795eae9d489e913de6b8c4cd97ab2aee3fbcba589ec9fdf60f4b2b57abb5c6266c4f693a913d227bcbd589030cd20e4c7f789ef0b2e6ba27f7d83d2cad5eae9d49ae3133627b44f489ef13ce278c1c997ab0b2e60f4b2b53a9b5c64ea4481866929d9451e8a38fef2fa5633e8918963319d4ea6d7189ef275255dc2a787233306165cb5353a9b5c6266c4f793a918d26d1cd43987f2cae60f48b386732c9d6d1e9d48c6935c6266c4f189ef13ce27b41c997ab0b2e60f4b2b53a9b5c6266c4f793a9368e165cc3f898b35696d1e4f39ae313c60b344cd89ef350e5db4496847708ea573c8878fff131625e29d4c9ef13da6b8c4f3958f13c60e4c17a8c95133636642a79a87369e5c9470496570b1a164c4969857125643fcde88c072b8a4ea46bb8c1d1bb2359c4f39b4728aa2dfc95d8c5528964b247d7962521ee27b489792d52baa27bcac782f50a9e6d3c5ca89e31bd26b8ccb58d251e826f9c8be93cb1eae3d64d3995fd234259dc76894192df14ea676088fb07aa19cc46888f124a15c9616689ef2eda467423b9724b3372dfc5c99b913711411e823999aae7327940fe82ad36125ce2cd6c9e9058e07f49b458cfb19e448a92cc9ed213e) (q (ReplayFast.packedGroup 6 0x512c95e93511a366aac6bb913b192a16642c685930b2e41b46cc8e092332575cc3f8c0935a66f5c837947b13ce3074bb58c5d27e66e9ca01907928aa34c4c939b9929aa5c8cca68d2321ee4b64be190f11aca2dfc95d8c551a3644ec64a92bd275227b4c8985992bae302483793f328aa31749a88597130a1fdc8cc987f13ce500c60e907911d66b4ca3d9ba71a625c8cc93994d2c466f5cbb582ad273638246cc85930b1a6aacc4890f11aca346c9d4898513da1fdc47599132276165c2cc987f35a651ecdd38d31192a2dfc95d8c55257a575c604906f27e65154b9193512332279ca018c5d183a41e4c93994d2c466f5cbb5939b1c1236642c9858d355619a4ac098a533ba31a2c48c9e308b2432c166805f2c424274b279a7b18d26c04c5257c393d25f0c2b982c735364564c4890a533924c2c6b5962105fa5744b2792111bd256044f158a5a75245646f48b7f25763154a25906d257a41bc9f9945529aa43dc6bb92d918ba279ca018c1d20f26e646918d312e46649cc52940b261635acae88ebf2e826904c45513ba1e227b49d487f7130a644c89d8599322544eec6491991106416cd69859737a957466bb8d7b2bfa4014971854f256a3e5495b92b31c02637cae48d871b12500420895d0b55743c44f688eb32264ea42cc9aab33f221ec4549afb0d1a44ea878d9132752279c87889eb0b2e611a878d0f1275258ac48f83930aa6644c9a894732b520ab42c68597030651ec84693a9130a644cb15891f0b2e25cca3d83930aa64d447ce8fe7343e15ccd4d9a152ce13f9eb158b7f2576315468d95a9192a43c49d4891f3226165c60e94790cd22394bc88c5d26a251cc2c6859328f63e744c282ad0726154c7f3948f21e2644c4728f3b0cd25e447ce93a92c56247c2cb947b26a2060c15694730726154c2b696cb297e518c8009321292a6d1449f894113d20e4cb65856d097a5b3425892492c2659c49519272a91f523c0c1891f00be6df41669a41372a041c920909d34863e1cde5900b2ee240d417e894730264c82a47db91172645646f48f3b294e36646348c733336502c68d8c5516fe4aec9d499130b2e3074a3c8c5d26a2500cdcc8d23257a4fcca2a8d312e464c2c6bb912f289641b4a6a948f25aa529c70485930b1a0ab41c9855330d2575cbfe8155181217e4ab8978f247e4c84ae8856128c542364f1845900be6df41669a41372a6c3cb10909d2ce23f6ca7681e103ba0bf4424908d20ad56a6c8993a92c5643c49a88b7f293e5414ad490f1293e4464b15991326a24ea4dcb8597123e26144bd897335366854db15b97b226165c63489e921e2239433a97911a62529ca4f93a92c56247ca399351280636641c9912f1aee154c4c28b7f25763154a2592bd1a363824bc98973349e6f5460e8c09235a5dacaa5907918ba4fcc6b39b972596535487b92d536ba4d444f487c70cea23941c985530d6e1afc1569a410f2e1e7c7f3977326963d7cbb798b4b6bb2e4cd6c8d2335de34e49e595fd200a6d741c9855332856d766f4915925c64ad41568f951fce4adcdae92b32dea5d62ad4c597172a278c88c891f28e6500c6cc912f1aee261495d8c5528964af468d8e092f2625ec4b99a4f37aa30748d68c09109256a4bb5905b20f231749f98d67372e4b2ca6a972321ee4b54a308de922b2632cbb589e300be0e4c2a99547055a0a242c68593361e4f44d209b950f3e1e749209a432ce2402c1f28ed6b19761a4c5298cb18d2443416b9b68a8c3017c1c9856d0612518494a9539341a48a499083ff1dbe3ac479a82c51e523c52c34d9271aee6e64a058d2326165bd4c3450f18b32644aae8d5fd200a4b8c95a8f95256e4acc70098df2c820554ae8982eb49f1ca44b9562ba6a258ac2cc9912ac573e6ccac8efb13c66df44f35609a25e4b4ad23c14f348d576edea905ab227644c4f593a92e22611ac89d9132bb65d8c4f455dba752576c4f695d726a2261415697fd0bf2279cb04962aabb7576c9d49a4f1d4a43c44f18667130a4d44c89839b26da6344bb597712722154c3e3960126ed693ec8989e7349e4d42878d3513226600c4f357df92ae5f7a924d24913cd644eaed867526a24ea44c299132e223a94d82976b13da154c89990f12b2227a4bb887c72c024dde9a882ad34e24ddcc0d5913abb64ea44f393510cea278cb889b0513da154cac8847708ea644aaedd3511d8a576ad69c8eb124a249cd698fd8abb7576c9a890cd01d603a482a524983be015c924562dafde5fa2aedd5db2e2238244728d9927522dfc95d8c552896346c64a906d26a20ab495e8de922b23b14b1690cd13c62e4cb1094a7273258c4a2a94d51ee627b46b295d732424e6c87b8c091aee6b646919aef1e823d5ca9498cb2e8246dc9858d6b1af64b5cc4f976d09166bd27abd351055a3b14b1689e3219a58842a7981b2ed93dce9d48f7312ae54a47ab855316fe4aec62a944b1a36325483692bd26a20ab44c2891f1d8a58b49cc963128aa53544f194a7219a58848ac8de92e2238244728d9921e244bc1c9936d2ee227a46349b170e0a31ccaf791432e0635dc4f38c1d13d634c4691999b2e466eeca0d940b2e824f2c96b81551af655c494b8d6c9ee74d441568ec52c5a278c86696210aa6606ccb7539993c6529c5c98b7f18ba400c4f3581b91ca4d449d4815527e2) (ReplayFast.packedGroup 6 0x37a48db805f059a4b344f4964d35ae1adca2785eb304e459cbaa934aa59b2e5482192cd20d266745d58ba9026204bcdbe959901c25774c6652cd93ce0b346ec8b7f25764e2c604906f33e26f3ca2a89e52806307483c98b12ade346c63489e923ce4abc83694d51a463d04ddd97752baa060c70488eb259a4c2cc3695fd1aca5d3444992e71ee24ad47ca92b7256638046fb919735c261042499af4a36f6bec6cc8dd918d227a468d89e31d7e4344b269ad7236e34c498595fd1da25d346ee92e72c824ad4c178f952b4a4adc8a395669f7f4d44c2d91370b3261fc3398fbf375d5d569ba93ceb0db35dc6ec930b1ad657f46bd986d1da237dc6fc896909aa5d527dfc9e72c4219a4dbe89e2a26f616c4759351226e4e2c4f28fbf325e6bec4f180e5273e0b344f34fbfb0b644dc9cd91b5226e651cc2d51b5a6a24e2c4f289e7236a0b347fb51b598d22dfc95d935113d2479c9578d1b192a41b49c58c0920de67c4de7945529aa307483c89e513ce500cc58956f1a463d04ddd8d992c9e5c542b68de91aee579c7048dd911d6278c75f90d12c9a6b5c8db91b51a623efc8c594e3225e5f4cc285947ac9e3efc07480eb328d3efe9a8938b13ca279c0c190cca26f616c9a886730cde6ebc33489e32c424e7c16689e6b75f27947a585f513166eba9cdc9e9350e616c47593510c824e6c89b8fbf10f65c84d7d95892bfe0e6c2a685992122229c45293109f7f4d44c2d9137130a4d743fb91992bce26d447586411f7e4d44c2d913721e24a7c3fb88eb271a27944c2935d27364664af389b50c8216644f3818337425f2c4f1947135a625ec7e2899933a6689cc7e96ab2eca63fc2b0856934de4a2c24584910d3a5da4c7c82b52ffe1b647fa88c52b3e6934d964fbfa00e61fcaa58fbf35a61bfc4bd89371f9a583a988d311362d689e3fb89b511d61904d13917f0dfe3f0cb078936a26f1fdc475938d13ca588433a866913c66df44f34f718be23dc4a27585b93ce616c89b8597304623944f690c12b364a349e289e2a26f4d44c1189e732b24f1ac11c9ed2ebe616ab5ed0092d79616e4f6935130b627943dc85f5304644dc2b989e513160e4c2cc998f26363b9caf8892d1e7e25ca89bc8e521b623944c585f52e9224b44bd948113ce44dc16396210cd2686ac11d85b13ca17d49a887b913da608c1c98d77355632544f38c1d2c16279cc2d89e5131617d44f6839335564d442cc84510a9a5d94c7e96ab125a15842b488e51de625eca3495f5104e278cb11899b1dea5334a218f5f35a249bc1e984352bca567c19b805d22c1582e472960b21b6489c2a691253366502488b8fa2a44f27942fa87b9244e6dd48e350db8c6a436ab1cc2c92b9e4292c2dc9e730b64d44d5598232c726574c7489ed2e9224b423a921313da279c163818321ce6da4d009a9b12f6595c4c69af4b1f7684cae7521393c6573cc2f595d93da15344f39403183a0e4c6bb8c9522494d2e36186bf269544966b38d1b16fe4aeca3c99f1258e41b4de7945529aa43dc4728d991bb227b48978e09369237a48928dd91b32346c5bf92bb33e24b1c8369bcf28aa535487b92d52baa239479d866921a65144698995d2ade62c483c9b9118121adcaaa512593c62e5422c805f224a30244c592132bea67cca66872533ca3e8cc7d9673303e5c8c69896e31072459c33794ec9f4717d43dc8fa3378e5884de451259bb227b48978d671a362dfc95d99f1258e41b4de7945529aa43dc96a95d518d227a483c98b12ade348cd778f41279657f47688ddd2dea41a4cce8bab175256d489286e52ce6607acaecdd935de65749e58e8f2bfa465ca9d563993da6aac4f381830b325aac866585bb0b6247c6f489853556279c0c189ed30460e4c6bb8c951c124d44b1c89ed3556279c0c185992d564332b1ccd9911ca51ccb718ea51a6258e448f89e728e623946cc81831aee27b487399851812688c16392ab36d158e64f1845900be6e54d209a8534463024b1c93bf0c6a19bcb305a2393da44bc6b38d1b16fe4aec4f38c1d28f267c4963906d280641e4c58963128aa535487b92d522b2060c4f48c692ade348cd778d39279657f480292e3256a3e5495b92b31c02637cb7a906920323afc02f82cd372a4274d119986b0b76d244f65823b0463e6c77d985b30be279ac2dd82311ca6bec3398f9b13c63bec9a889e930b66aacc118f9b13c63becdbe89e6b0b727947a5985b24263b04ab093e52cae558c7ff89e72c46446402f82cd1dc64274ae094f11d6650947ed82fd2451608ed55859913da5d944969823375a279cd55935113da0e6c2cc97152ee25aac0ce9ba134de0a644f191c51fc227a44f18653290a3e3447f9b770cd23d24c9c5823a7ca27b44f396ab055a4a2a9f2c9e5131625ca779c599059a6e849cf8ef313c93f862cc976508ee0e6cb5588e51fc218d4ca293e5304566162fa944336ea18d48e35aaba6a26aac9e389e6a1e34f1c4f35aabb556279c878936332b16aae4f28723131667ca878c9e733fe4d44cac90f13006278a878c9e92d7a1c9c3949b76aa0b2204a825351a6a24ea487889ed355627ac4f399850b32644acc2c7f7130a6614475902121a661fc4f19ad3293e4174dbe947b2c426c7aa4fd87f293e6e0441a87272fed6aae87889ed11d64ea43fb8d65130a644c5bf92bb18aa))))) (q (q (q (ReplayFast.packedGroup 6 0x5bb49799082ae7723ec7a5973b1d816c860b1850d364140c68ce90309f232394d7d59cd8aa667347c89328ae1f5c3cd10814f0465569e1d08f90aaa319ccaa85801b00227b276ac9870b32165cc3f8ed5238e220449295632b4e20fc4bd4ed5b0fe3b542f4987f130e25d476a8673202a211c80356ef8b325bbabdcc2f12f715b86b709a6aa1c3279c0c182ad13c62424870933531a564f6177993cb28f31544f38b7f25763074a3c8c5d17266e44dee54e593ca1ee4a7253878bd24e1a9a8d3513311400e80189e6a6a35234ae456f3887a5bca8bcc9e703066c54ae795bca9cb1c94a7250db8f7217d447290daa9330bd41569af324a16c6633a9b19110e5262a20c705137e255c4cd891f2881616ec2d820913dd4ebe32393aea08b41144f153978cd24e5a997c393043646fcaee8301265d6c76abd96bd1e9e55ec33a96bd1e926c72c8dd6210cea432a874cd77225e4f2abb3d03534a96f76dee94032ecd4bae97594bca66b588499a5a4782b6691a788c0ab0af6682ac2dd85b13dd60263209808ab6b2ea4ada910d02023c42d41da83289e17c48745197ab9e0462874d44f0bf243a48cb863d03be646c34e52fda0ee31cac39c45930e66282a16c669285a4bf2c69d8d313c54ebe31e86d1275d509e3a587810e0a509ac78c2cf31e15f1e0c182cd37424bf4be35477a8ee45e2c2dd85b13d64d44ca3977936ae4f1c4f357798b325c44bbc994730b64d44abb97152ec615b4b3793f913cd59be4f5899b100a27a43a597152ee21eacb37925f300e6a9c4f69a9f330657ec3cd908712f55de6ca39351278e279aca3d94726a25de42378597326a5f444f65779b28e27942fa93510f72616c4f588e521b65de2be8c9e50f7217d447290db0c825f44dd75947b50e616c4f59947255e5bbcc999a1911f627b4b9d888713d622b44559b49133655148b39907326e250a957d2af369237a489790d70b1a164c6bb985b13d6651c8728b9513c6366470493512ebe32545bf92bb13ce3074a01818328f26f3cc2d8d2f13d6475c64a8d1b16fe4aec4f38c1d28f267c4963906d25a2500c9579b49133637a489790d70b1a164c6bb994721ca2e544f18d991c124d44baf8dd930fe62046049079316258c4a2a972323b24b54aea956f2e9263a423a95cf36f955be6ec8d1b13d231a4ab78d23318e4c2cafe8ed12e9a37749739641256a50bc7ca9ba333396f3ede7974931d211d4b1c5bcf9bb234bc4f591d71a364aeccf892c720da4b446b390f725aa5754de794552e463c94c0f93cb1bee461cafe99571da241cc6ee98b125de5bd2957d85b13d6651c87289e3255e0b244f3818331d2153c85280e101ba5774b6a52afa6a2616c4f5975f328e366487289e31aca34bc8eb8c951a3627a48f38b7f257631a4957906d25a243dc4f688e51c12279c60e940328f267c4de794552e463c94c3689e713d643944f19b0136fa5884ad8586d9bd261b4ab798b120f26df46049621271161b66ec8d7725b257546b289ed1a36348cc63986ca1af616c4f5994721ca278c86b854d326a42a423a84772ed6573c86650d793da616c4f5994721ae43944f193512ebe279c8da8183059a4bf2ca3c59930b627ac4cd99472eca5aacdf190ccb28f1664ca380e5273e0b344f3594793da16644f18669328d5d7eb98975f21ca41744f1575f88de165cbaf89ed271e2214b2d5aad83066ab2cacd5cf059a4e7a8d1cd77225e468ac2dd35130b665647df85992ec56566cac93c713cd616ec2d88eb26a21904cff89e50f7264acbe89baeb3ff3efcc2d99ff1e7221ecb5d924913cd3ce6cff8fbf30b65cccc9789e2b3ff3efc9a8985b0ae667fc79c91992716593c94f9b6533fe2dfc95d8c9530b64d447df8f390b2e1664c3f9ad323324e2c604906f1e2e346ca60945529aa53eccff8b7f25763254c2d93511f7e3ce42cb859930fe6b4c8cc938b181241bc78b8d1b29825154a6a929f2c9e37646cc858d0b2615cc475892d08d611d423b8de913ce3074a018ec734f641e4df08d231e826eecbba95d52426279c0c182c736c237646cc8e0921a234c469c971b2556588c4bd898d331153eeba48d6521ee4a7cb278dd91b3238242b988eb21a234c44f38c1d29f65c8ca018183058e3b1c83c8de937c26d84b518d2335de5dd469c95d5203261b2db2c9e3059202acc399b651e023f6cdda80551d4e0a4413f960d1d664dca8ccd24913cd6b4eaf387f7130a6b4c8cc935d12f625cc4f3962313325dacd4d82c724926814d13929f36c53ce686b8fbeb3ff3efccff90d726a2616c4f392491e72279c924929f271663a416381830b1a164c2cb95e70ae623ac496852f08ea4dd4d3d9ab9049a548ca59827f2b9e4dcc4f185f935ae5934a71944f279e27ecc1b89b9118a633c7fa4f39ac9e3ce2a59c2c703064292924d6210cd2617aa7dc9e703060b1cdb0857329f6058ca1b83090a1a11ac4f192492afa52cc87394e6a1af15ccb8a83ad0756593cabc90d6b3ff6eb47dfcfbf0b2e5c427dfd85b11d64d447df867533fe279c9e3992f35f6600c4f14fbf98d22dfc95d935113d2479c9578d1b192a41b4c2d8fbf2716302483799f1379e5154a6a91370b3223acd7d88cf1102221480389e530fe36642c9858d2bce38249cd8dd913ce30740c1940320f262c4ab78d231e826eecbba95d53602) (ReplayFast.packedGroup 6 0x635429194e6b7db4bec4f797510b3236642c6859314ae325460e8b7f181241e4a3c89e713ca500c4f688e10c8235944f596ef2f22593cbbc9a111aee2e54df68dd92d22479c9e689ef2ea2295cb27857321fe2dfc4f28c0913de5d4452b92fb13da23842cc89eb2f222e544f385930b1a5bbcb27977934225a442b9951520be545c05583ed1e2237a4df68dd91202266c166985b09f2060cb719a0b1f8e60229e6cc6930f25c0c9e689e530b613e40c1948d250e17e402299ef26765fea9e6d2e5360237a2972d2bb28f267c496390793162515497293cd21ee57549e595fd340e5d34ae492e71af64ad4cbf8f95333a4adc5d58ba9221a4f8c96c5809b012616cc4f8e911d5160264f589ef2ea227b4bbc890111ea1664b778d7716fe4aec60e947933e24b1c604907913ce2794a0198b1192a51549728d991aca616c9e690f72baa4f2cafe974d25ce4ad47ca92b725b237dc4b297db30120ab4a80505f93ce0b3460e81832806325482f95b536f93c464f382cd03066ab40b18f11097e6abab48c2cd13ca060c4f496910ae602aca8b815b2a2a3b1cdc28fdb2eb63e12df6d73113d54bee4f2985b09f227bcba885991b3216342c98a57183a2dfc604907928f24aeccf889e7280662c49638c9528aa4b244f688e11aca278c5c994a7201e5e4482f8d7713d634c4c1991eb32ce524487b92fb2c9a6fb45bf89ed1aca279c60e975113de295c2cc8d9913ca616c27c8b9313c6529c80788e12f2227ac69891eb1aee302483c9479257667c4a0198b1258e3254a2a92c93066417ccb3949121ee4beca00891f13da23844f785992f2227ac80789e713ca060c32082c70ae66d847ce9397302a51cc955959728ed50066348ebf3136625c6bd9a49280257f48029b8f2b0237a2df6cdd92baa6fb46bb89ef13ce27940c188e10c8250dcb038de935056fb66348ebf3136625c6bd9a49280257f4d035a83a79657f4ba692e7256a3e5495b92d92bce6a0ab03c9e7058e2794c2d84f90306581cdf690eaa86f15cc4f382c7030650dc235830902c66c848a7957d346a5b9a97dcc95181241e4a3c92bb33e22794a0198b128aa417ccb394911aee27bc0c189e918d60b1c97d989b312e35ecd2494012bfa4014d038dd9371e37a4915846b3642453a8bcc91f13ce060c470864130b65b8cb279779130623d4480960f2efa45e41919572b417279c2b980ab2a2e54541f69035297a058cd0584bf346a5c02ca7c45913de23844f3864130b627a4c5d994f0ae602acdb090892192678c7809bd2aea35d44496976caae715b4ab9575193de27944f381832ea2278c1669930aea327bc1048d652ea227b48078d77183a2dfc604907928f24aeccf889e713ca500cc5892c7192a515496489ef2f2a2214bb089e923ce31a4c3c97032c4a190447081830cd26b6ccde964d30b613e46cc97150ada37a4bfc91eb1fee0ab40aa82cd29865f6475f87bd0da645947a0921b1e46376481357f9aea25fe2d6dc9e530b613e4875804503be4a1a90dc9ef2e2a15b46f4977113ca616c27c921b2fb24c4c36986d121d6637c698899b2fd1486e248849f24355fe64f6866911c25e444f5576193de07f4bb055738612279c28682cd00be1164ab95795aea227b433489ef13ce238432088d313ca616c27c81831fee0ab40aa91c5058e530cbec875b0ec25e52ba8c9e713ca060c4f783a713de1664104965b2ea24332a00c9e503065724a0097f935b5581e4f394012ff25234b0385013369603685388e1327e4e1caef589f8c8245dc830989f2fb66032b7dc21904366af2754cd8913ca361cbea97fb08223aa402296faaabb625c6bd955d13ca35ec96295fd09f24d44dc7555da58a4b72d03da072bd64ad4aae8f94ace759cc7ad597f9a5e65fa875d89f2ff61b4c0a897d89f0b2384cf1944f2c3a3e12c7fc20b31fd557695b92d92aba43ac6f493faaf731ee4947522593624892d27c985349d646680199189dd7279427c854f02aa3bac75795712f723f6a813d5d5204d637e7a08f23279657f4802989b312e35ecae498df25ce4ad48ac9074abb721ec4f188ff11c219a446c5b77983a278c33494a717262dfcca3989b2f1e3024b5d888311025202d27da4f37aa6ddac64c9853192693caed53a593ce30749d25b8fb1be4b9c95a8f9522b34adc8ac92d8a74b500cbc758838b32060c10482ad31064e92813d2e327964ad4afe90752e9a3d6e96c92b6aa17446447d950a9eab3d547ad9026b62b279c0ca9b14afcb3a340c597e4a8f34aeca3c89e6af13279cbc49b8eaabb380caae52d99c0255727a0cd251e814ad670492b4af7f5efc96c50f7a1ee4b628ecd1d925a941de83b9630b16362c4b185019a03235b27d0c1db1f414bfe97f97d6b487690c4f35873b0e627a2cebd9d713c950c63699430ab435684dee5363a6c6531a8a5d14b13dd6516ca289eea89351244f14f3d8b263cf2a13c9bf284d666eccd89e6a47f48fc4f257a58b325e92b55ca332d55514ea2989e2b7136e244f3501da03a27aade8dbd113dd568680195a0ac2358444f65b578b326542972d2c925c95de62cc9006afe74bcc27c96ed1fad3cf61698f3cb55b6ab44f35877855a61dcbf99570a9d70ab4bcb94eb011e55e2ab9db95228a55cc1b95335a86a45e2912c8e913064892b0bd4c92c2d405617a854d09f2)) (q (ReplayFast.packedGroup 6 0x571475f54519bb25754d0b8d31332a43a4afe974d2bd65142c58d96137d93e0ed79985b32926fb42a683931f0657ecb7d8fdf21b6459a7c1cf831bb2279ca018b7f1726278ca539003257667c460e9b9131624b1c64a945525926eb48f39bed0a9a635c63498792e065894c2d99492d9236640c190951bd26bcc3dc91eb225e35dc3349a292ee24b9cc2d84f905ea266c0aa993131aa4714c4e918928914b9e698996723b25754a388d67332a43a4afe974d25ce5142d14d96137d9514695a8f95256e4b644729451345151c685387b90cd223849c39471301a678c82d88d528421aa4359910122453e0e4f389e3375a6fb42a6985b3292060c84a84f92dae6bcc17a83931f0665849c9820930b20ab40aa90cd302e15a4243949b2aca6c9c9129a6b353a00fcca28ebb26726cec1a393d6a44b1ee49128703130e247cb26866911c226d4a38980d2cfe4d94a525af3b7da27944f3985b030613e41c98209055a055486694df20aa6bccc4a8ebb33b5636e1568155312a5262b64c3252d9203a4075932f31b54256df6820921293e0e4c387b913c619a4dd6899b1206634cc798f830e661cbc9278fdd224668229d8da6b09626c9aca4dbed072665244969392b29327acca49a1713c94df64f186691206634c4cd891f2fd24df49d85949b7da616c17a985732924ebcc2d84f937da278cdd689e736920bd433489eb1206634c4cd8fbb02aa5fbc86198d4b2934ebcdd689e713c66fb433489eb1206634c4cd891f2fbd4ebedf6977132c15f7ecb097ef0ada5fa29d8c9e30cd2240cc69899b0726616c48f8f8327625f7cbf49123275e191c80984033292180487e9bf2af6327ac402899b2f6226fc8b3904713d564b6c2d992d275e100cdf959518b326544b165badb7da616c4f489e7058e6eb44f796ab357e262c86d97331e96698cca5921d1df65cecc40983f223227acb11902b1dc653c489898e71db1652e472994b309e460cab0584f8cd21ac4aaa4ed99db2542e856950ab4c7616c219839b0b32698ab99c2c703065cccc74921d1df662047cd911911f6613c4f55abfad5627a4dd689ef0426279c1639bed30b627940c196d72e666afc17a98e909f264942c98f911df6646cd0d92492c46266c81591a7213a27ac0d292f3309e4054c6a91cb089e5774b2e84cd29ad49264f49bad13de5aac4f289e72e663e44337867322ce616c4bd881d24924edad0dc9e9375a27bcb5589e513ce0b1cb999abf1df6686c8f7584fa056616ca78984f215a3bfac92d925331a03848a55abfb75a27a44f289e703066afcdf656ab91ca6eb4df689e311fe5aacce594431ebe48744f7985b08660e6cdf556ab93c66eb44f489ef13ce6fb44f28f9b0306084c2cc96ab227d6afe4f78f9b04261664b55913e9d07116406e95cf215a0c047419abe9db30b1c0ca815f1db2594add6c9ef375a17d43dc88e513ce27a497d92490d323d7c9c590db13166fb41c98213058e616cbe2983f3102588c8ba854d37d66bdc1a49488b75b279c4f2818313d215ccdf683930426616cdd692492f726e1c27c931b29da518c9909988b75b6fb44f289e7030627a410982c713d663a4dd6974921ca11d44f195cf21496c8e2b991ef1d4a6a6cd919b693146439a98dd86307261664b64931b2be14bee4f49bed13d65f164cd97c52cad5ee64f489e330be684cc5d95ceb40f10ccd03587393d2084c1c9857330e55f1649689ef04265d22d03c8e735f56e3edc79a06b78b6f14be2582db05a5202d03cdd9340d5d462cc954ab7db6fb4ba897b925f627a4853916d2c4219bc339993f22ce3f9486c516daea24e2c4f650d993ce0b34c2d90d92cae27acb11916d2056546c82196b501420bf4a649b95262d618e23a83ab30c54bee4f79bed2f725d444f382cd13da238497d9a11375a6bead08c2cd015627b432088e12b764e1c2b98213375a61fcb279a112a96459cbad90a70e4225c48f9902b35094beeb10866f0ce6686c8b39656af735d444f39bed13da238432086692f724bec9c395bb0db21adc35586b513de3f8c4f490a728e2416caf0980d22ce234ca1099bf2762442c38298ff24e53f8e1669bad0156234c441888120b6459c8e38fe3353227ac02f84593426465acdfc669337d6fb64f189ed33965d4297dd7eb13d95d464f7975114ae27944f392fb2c4219a4dbe89e2a5f727bcba8859913ca27b447089e70c82616c97d82cd37da017c97984592d22669c8078d7713ce4becc2d89ed13de5d44df696912d1237a460e8b7f181241e4a3c92bb33e22794a0198b1258e3254a2a92c9306634c4979805f059a13e42cc8d990b1a164c52b818311c219046b2994f23ce5934abe8c6930f25c0ccb3949121ee6a0c4f389e513da27bcba892fb37da060c52b985b25e60b34ca785930b1a55f42cc89b5123e593447086412bce1fdc4c29ad71e764dd4b0793cf126e1d749a55a839bb25754d418d871b1243acbea84111dde0aa4acc59a793ca616c27c818320866af4c7499a702965f6498995c31fb6420417e82f1308248a2d41c9e511c26a0aabec45913ca616c979805f059a060cc7480ab342655f4ae79a7b02321b647c2569188b22794c2d92f313ce017c16684f90b1a164c2cc8a570306238432096ef2f22593cbbc90432d226af48bc8e8d334e052cbec93132b863f6c17e82f12fe6) (q (ReplayFast.packedGroup 6 0x577485690832be56c6ecc489ef04126eb448f957b137e62c4df689eb2a8a23ec4028393353264dcd8d894f24d63d949a399cd23723f62a6bd62330b6546c18082fd29ae3f5a8dfd85b2a360c041f391bf1fae3b74896538193ce017cc2d92f303065b5c1669381286a6c5499a9bbd355a6194d89914532b2573c8419aa11fb612ec0ee81e10b2664f2cc4c9ef33126fac55e90db31016faedf58b7f183a51e410497bd34da3254dd691e72e0666245ca98b137da41e42a989e72086017c1668459072602ac2b99a13274e53d482298a730ea53247598edd357141e6634907916fe3074a3c89e700be0b3422c985b2dae3fdc762940336fa164cc3c907317562ea4097813101fe3d0cacc5079980e41e4d735bebb0b66fb4c5897bd2f4a36648f5998934da44bc6bb8c9516fe4aec2a9919d37d6376417a9b4930c637a4bf98c0720de67c44f3932b342e47a4b2c8d3128aa4b44cb391d92baa6d3ccc488e1270e617ada7cd67369e665487495fd2e9a57ac95a8f9511ca3e8cb3953878ce64e1adf5c20931626fb48ce985b2f7a6eb4cc487b934da279c16698632c525324a7298190b26617c47285f528e64364dca9beb2c425a52c2fd85b2f7a618cdf698b12f4a6eb4cc490a734da552cb1090d8a6574cacc2f5629b6920e4cc2d84f925e658a4aee9abd2ee26aa40a594bcaf7b6fb41c9998934da2e548978d7731626eb48f38c9530b62dfc4f38c1d28f2154c10497bd125a247c49490ff307a57ecde891cf370637642b48c690b3216346038de920620bd46cc90791ace6d3cae2956d25c95ef6cc49a1713d540c6c3f980cb31327bcc58985b13ca66249799bed0726467481882f509f20554d5e95dd2c52615cd679aa92ee2402c4a597bd128d629e1c98f8b30ea3b74c5354bda0166b3c975894b2f7b40d4a8d5989b1626eb4df689eb13ca279c0c182cd3692616c27c82f513365b5c1c9919d0412615ca6f81551fee6df4cc495dd2c525ef42c981e12e926b3cbb89057297a450c21e844d206a402ca4c964730820414d1551d793d6475c8ec598d93de0e4c979998d2df569b6c589a6d29fe460c86d9166a9ff6fb4dd69a6d29fe27bcc2d98b12f4a4b3cc31952f2c46279ca27919d2991513e4f382cd23e2616cbd28669372a6fac7af88e5289d54beb2b9a6cb7d715341c99beb2a5e1104d21544fab761adc46851838cd2460c2f486b1289d6516cc697f2a9ff69b44f594ff342e436c8b356fbadf66512d36c9ef37da1534c2d98b113ca69b44f596fd05ea618c8ce97f2b4db27bc3349bed30b65a7c48189e531620e4c4f3818334da401ca4c56fd93ca62c4df6985b13de0e4cb6b89e7059a060cb7e89eb08b2017c8f796232a366904dca909d23e20bf484f8fdb03ba0784cf3856120ae526cb7956fdb0b66fb44f289ef03060e4c334969f2dfa5262c5fc05f25e6116416696d7072615b428698bf1e7a50d4a9c9295370a3f5c0b081d8b4db0b342cc80e534da6e84cc68219295d5bf647089ef123e19a4c589a992f225dacb7e58b1b1626fb44f189ef072664b4334985b2fd6681cdf983d521f624b4ded549d8736566ca4e592db16227bcdf689e313ca6eb4c2d992d13d65b247cd592d93de0e4c4f188ff2af626fc334985b13362014b4f9589325a279cdf9818307aa100cb868887369243ecbd997b1125a66c4d6197e0ad931664b6458b1b16227baa27c8e5289d62c6dd689e331621664d7a92cf20ee6fb42a68a570b1a164c1c9866930b6279c4c588e52aaa510c86d90d131023e74c1f86d91ebe588cdf5952f06ae0d3c1a4934929125564d2a909f00ba0f341e79629249a0a1c13f9ab91de23b94921922ca59f429c33488e1270e4b3a83bc59913c643944f55af593c6529c5c99bad23ce6fb464a985b16fe279460484f92e526bd44f390772e06646463498e90ae6675cd868f86a0ef27944f3940330b66bd48f59bed369237a44f194a717262dfc95d900333e2302483b92c7192a515496498b10b3236648978d77375a5894caa8d67337a6d847a08f2321d257f48029b8f2b9235ecc4b989b21ca34c2caac9e3294e2e4c5bf92bb200667c46049077258e3254a2a92c92c4a27944f394030306616cd7a91eb37da6d246f498b10b3236642c68593225e35dcdd6964d0cd22384bc88d3132ce4764caa9b6131366ea487495fd200a4b8c95a8f95256e4b64ba68dd913c662c4334859935ae579c470864113ca279c0c1985b09f26eb4b26891f136a1fdc4c2960f126e055c156876735a96d8660e8c0936c26db475f595593ca19a46fb8df932aa259c4b4896509a2448ccf18f85322a5f6ad7adbed13c62794c5883930cd2616c4f589e712065a7c0c197792931636e4f2818331b56d864f289e72806060c60e985b09f2302475f8c6931d20b1cdb09af51f0f537c7c380a9357962c6df68393316224b49c958b1b1625dc44f194a717262dfc95d900333e23e0c6039077258e3254a2a92c9375a479cdf6854d31ae31a497e97032c4a616cca496c91b326d246f49af30f7244bc6bb866928e2359ccde945113c6529c5c98b7f2576400ccf88f83180e41dc9638c9528aa4b24dd691e737da1534c6b8c6925fa5c0cb12912f1aee359ccde98b10ac215a4bb8985b32925b246cc9b491bd26bcc3dc82f523d60e4c9be89e7183a34c4c6f9417369e) (ReplayFast.packedGroup 6 0x45746358b9313c6529c80193ab2a9e4b2464a970337225894dc497411e824764ba78d99316234c4c4d9ba921d257f48029b232a5a57246bd98973052359aa96d52d371d6c8e94f9b0737da27a44f193a913ce27940c182c736455d3e4f4974f253d6c1e4f589e3316227a4ba7929eb163240c94f9bed0aa627a4101866913ce4ea448f985b22665de4d0b9a992dc65e444f29847aed65842d23c9e90406691a94fc9ef13da279cdf693a930b64a7cc2398b135d619d44f29b07360962c6df693a9253e611c4f589e9040627b43fb88eb130a279c48f985b13c6199cd8298b12d523a94ca09979367a47bcdea872935365daca39899920b615cc8069b3908a20e9c7a89b8d1d2e69ecc5491c51fb6433c8008feb218a485436986d5289a69647c458b1b7da4ea44f2872331614a7e94f89eb13ce27a4df68203325e0b1c9d4898513da247c8f7983f2c7e6e840af987f305a3becc7d582db6fa2794c14982d2f714a7edf69731275164be4f189e913ce0b1cdf6820313da23ac9d48985123e616cb9889eb0cd264bca39983f23e215cc7a8964f253e3a5c946987f312622041a6834b29024a1c4f28fa10b1a3fdac75d5fd31d545eec2d9bed13ce48c44f589e905ae4da4840845900be4ea448f95592f4e6b34280850f038e45ec86e988932196c1e4f589e9360e5aa4db953438cea27a4df6820311c2279c9d4891f30b6266c9a195772f364cc4d948f4521da2794bb59b032a96416c2b9995f2212278a7a8c9eb064a27a41018f50ad1b588cb2b504193d26fb410188e113ce4ea448f985b2082233cb7197792b366c0c88c8573015662a2dc8cc1d37216dce02f832513d20b5c101857333766ce49b49b7322f61404b46990cb48f431cd23895937396fb6df693c726c61d2cabd89e737de6704391961b290e278ca8995512bbe459c7f290d8b7df6fb49e39bef26c6279cabd89ef0cea616c4f284f903066c64d8e82f50a9a5bb4ce887270e5240248b388032f4255844f389ef0cea616cbf59583293a50cc192932f37824c6abd0c9e3059a017c7c889e31fca616cbd090850866481c22a8fd72c924132ce8d3c713de6c74c2d9b1937da4d8c33a87ab33a2278cbd28f90b63b6c64df6936313ce4f1c4f7867513da1904bcd88e12b126c74d7d911913c60b344f1805f30b62794bcf99a6b6336fb49e3936313ce27acaa2951336314d8e9b189e535d66fb29b1d3c737da19d47c889e913de4d8c4f35befb7da4f1cc2d891f37de26fcabd95ed3562279c166979313ca3a9439490092ac25cb4401893512664bacd5996e3205627acc3299fd22321154ab15befb7da6fbcdf693c70cea3e444f489e726c627bad58d57b13c66ac4a1396bd2246221c9a9590d86f60114c8658b1930a67ca9e3dbed278e279adf6dbed13de0e4cdf698b133126eb44df89ef1eca615ccc68ee330b6221caf0911933fa23fc7f2938113ca2af44cd89eb2f4a153417a8f492c4243627a4cf491e9e5d44aaf88e707a24952771dbed316266244f79857331a221cc2d899b13d65e942a682f513ce558c47f8ee3032a0664a3f4ee3b0b6221cab1911933fa23fc4cd89eb2056588c4f382cd13de3b8cbd999452c4250b47fd94f12a1565167a48f4f2a96557c47383d124a9542e10c950aa703616c4cd89eb2f4a40acb11854d05ea279c166818327026904ca28ee3213a5784c5b82cd2482402cc2d82f50a9a13e4b76899b13d64054815911911fe67f4cf2903526426d2c17c966d2b9e0694865598db312615cdd6957b331a2af4a40598db0b627bcdf698b130ae266c4f596231eca153417a89e713ca060c27c9a4125e64054b76998d14ae535acc6c9e713ca266c4f582cd331a616ac5bd85b09f240ac470887b201e233c46b9621323644640d299fd29e262dcc6a5857b0ae24a4c8b965713c96f06a3f83d511fe6f04df95917b162279ccc489ef30ae3f940c19bad137e24a4c8b88031286402cc7782ad2195615ecc489ef37da6eb4abd985713ca471c49690a7327e60342a6985b05ea0e4cd03928307aa49528e3d989375a615c4f2957b238e5f844bc57b38436037414c57e193162792c2bdbed30b60bd44f7985737da3d94cc489ef322e62c4dd6957b2fc25ecc4f3985b05ea153427c96ed25e640d4af9821b01ba6df2bd9c9e700be616c80a97a503065b5c16689bf2f6619cc2a6985b05ea6bec47088e71d9e279cbd989430ce6402cd7d902f21aa239c2879b9eafc327acaa297e1326e25c2c8bcf65316266244f79bed322e27947ef89292cad3f7edd699892af66fb4c5889ef1eca645c4f287b908d61534c2d82f513ce0b348e395df1fbe17a4aa895e3218a12e425d84b7205e06548419282b22f11ac2a6985b05ea279c166818309f24e04c8b96eb2a8a12dcbc24f65b162279ccc49bad2af626fc48f8f6513ca539485395df2ac2200ca869629359e616c4cd968913cd6b3e4c3891f059a60fcb1f900b1266251ab14dbad331255ec7b289e529ca577c4c39ab29ecb6eb448f98b113ce27bcdf6820936fa03747b2899b2c5227aa7b2d98913de6fb4dd698b11eca0554c2d84f913ce0824dbe80e101ba5774d6782cd123e26fcd8d938125d66aa481a95f29ecb247c4f382cd137e221c401950d12666d249755629859a58a2c75d005371d6aa6c2d84f902966aa4d6798eaabe7)))) (q (q (ReplayFast.packedGroup 6 0x27aacb0c9ef2bb665846f4586393ca0ab4104986336023bac1d69578b2c36fb44f389e530b6082415681831dd5576e4f795db37da4ea448f979332c16b56c2d82ad03064fc40aa84f91ebe6b52cb0d5db32c2278cc2c88ff2439616610495db32c261644f6855336a2616c4f6843337da154c9d489e7123e6a5c1f383e3342e695ac2cdbed2752279cd83985b2cfe5104c2c89eaacff278c33488e12cfe6c1c7aa9bed2752279c47f859904123f74a189a7528a64a3c80991c52c3a3db47fb82a1033a418c8149496abb727bccb089e32bb63e6a976dbed2752266c976584793c619a48079bed2752247cc2d97912dc66a64c2389e6abb71664cb095db2d525fbc4f5839b30b610cc88e56a9b0b65fbc4f599612bb66fb44f296a90aa608242cc9b5113ce3fdc1679a2113d611441f39a54afdf6584aed839b37da154c4f189e5360e194c4df93a9123e266ca20890913ce5fbcca887c70cce456c9ca9645218a1b647f6899b30b610ccd4b96e126420114c8697cd247565464f399510b324382bf7db0713ce20144cd9bed2752247c2cc979b2fde620c8709b2aabb7576c4f6596193de2dfc95d9bed18aa4af45c989e3294e400c9f993a9123e65849bc98332f263254a2a9947289640ccb128c1d072644bcc2d91eb1aee685c698996723b23b146039ac537da278c9d499610cd26284cb0983337da4ea448f985b342e279c1c984333672595cb119489213e3f6c04a99dab1433a94b5d87250e42416ad62cd67332a43a4d628d992bfa4014a9695c91af6625cc4d918d2f1e15ccd3490e731416b161c9855330b610ccb70837b35893b16df693a932c2278c9bc983313ce247c76282ad342e154cc2d956537da4ea448f9a1713ce616c74f9433367203a4a3a556582aa13e4b47956521023f6c17e98dab58b6fb49d489e70726154c48f985b08665b8402b9ac4b1b7439cd2a5961b0666584c2d839331b6279acb0d37930662794cb09bed13c60ab410486690aa6616cbb882f5310a5afc745815509f2537cd5e97492fca55e4b4798412a4242048b19006aee35b24c2d5961b7da5cc49d458d3b7da6c1c4f186691206634c4cd93a9123e5de4cb097712fbe279ac19c9e3306627b4c149bed2752247cc19979326f263f6df693a913ce616cac5985984120e9c2cc985930c663f4b2d856908ee121c24595f130de4a2c21791c12bee14049219559038206e4887583393da6fb49d4891f306663244f698f537da2794c2d89e73672153c0aa99d71fb65a3e104968eb06735dc5bf92bb37da315495e8b9313c6529c80193f3192a5154a25903326f227b46b298f5306634c46049ad9332a43dc4f2985b23d64ea4d6e85990b1a164c6cc89e7274a060cc4d955cb5bb6fb44f2985b1d8a6b7486658f593c66fb49d4891f133663d47a2958d1e0d63d6df689e5055a08244f1866912065de4c2d9add2516279ab41d5c933ae5feaa3adbed30b60ab40c19abd02aa13e4d609474a54b675cd5e9ac11fb54de6df693a9123e27ac9bc89872dc5562edf693a9130e247cb715add8412279415684f929be6b749f8537993ca6fb44f389eb2752247cc2d96e335322634bb5934526f15846d329a6aa6f36fb49d4891f13d66a64bb596e313066c1c4f186691206634c9bc964f2c9a266c4f382092c22562c9529779200e220cb4198f508463fdcc4197ef238a6cacbf490352ee226e41f6944d22a1584633489eb2c9e6fb49d4891f2dc6279cc2d89ed2c22154cb4f96e121a56c1ed8389eea0531bf48145b07b60e279c9a1985b13d24a7cad39231335a279a918d231317642b2918c9e90ae6616c9a19b0713ce017c4f4820324624204d669b0737da279c9d499bb123e685cc2d9343253e5dfc4f4820324624204ad3805f05ae02ac22c98bb2f4e3e2cd2a8e8333923be4d3b5343b7da4ea4cdd891f342e27aacddd9bb13d24d0cb469369343e616c4f5867513de279494f89e735f6238447398e8b37727a44f7857326864da44f489ef04062794d8389e7337645ecb955a1fa68627ac94f9bed13de154c4f4820313ca279cd8382d72752247cc2d96a908aa0c94d0f815b029e431c920991f348e6e6cbb35a1fb0b64d0c4f58325360e11544f389e5253e27a4df6805f13de080c2a99a1f2752247c840947322c14d0e9b4867537da27944f489ef253e154cb4689e7360e0b5c9d4891f30b6266cd4c96e3100a0e4c9a18f4521da5dacd819a471d82681cb70536993ca27a44f78203253e279cd83985b26d2616c4f79bed13d2080c4f29b0713ce0b5c7fb94c736fa5a34b1081832752247cb7190412c226beac74c2f531d24ce4856536993d20b5c9b480ab0ae662ecd27568d93ce6c1c94f9bed2752247cc2d968d13de685c4f482d704064da48ce89eb13d202ac2b998bb342661cc7419616ad1b6c1cb4689eb08b26fb44f489e513ce02ac16b929f2752616c0fe919d055a4bcc2ad815536125ce4b7b9b27204a66bc2439110b49f27ac7419b7cad1b6fb4b9893a8b60f6c1c4f751d79aee44bc8eb91eb23b16c1e4f19b072d1a6fb49d4891f349d5a364f19b070cd23e44df689e913ce0b1cc2d93a9123e531c4f29a172d1a3d42d83dbed360e4ea4cdb8987356d66de4f49bed04064a7c2b98f8b310a616ad83d29f225e35dcc2d9b0723d66fb44f48b7f2576315495e99b72896) (q (ReplayFast.packedGroup 6 0x651c1c98e9506520c8cb31855333d20c943349a6506860d341a58349267255248565af9b4ca6bdac69d0ed13ce616c4f589e337da060c15688e11d2a0c949d4891f30fe4a3444093bf02aa5032876c9e725160e4cdf6855313c64ea448f90ed31a651ccd7c976b2c21634e94590ed13c6279c1c98553328e060cb08c66937da4ea448f985b2dc65a7cd819610a1db278cdf693a9123e238487698d2a5176fb474a93a9123e616c4f6928b13d60c94c64928b13d634c44f68d65192a279ca01985b23d62dfc4f194a71726400c95d9bed18aa4af496092d127e6515474a83251b3223846bb93a9123e6e44c3f928d2b422204dbb9967332a4efcbdf9897361a5a0cc318de8a51727b447089e337da4ea448f82ad21da27b44f389e30cd2240c74a977904124a2c21389e30cd227b44709790a1db43b47a2925ab5ef6bdcc5990acb4cb27b42a981e103be077499091ab34ca234421e905728c56bde4f68553011e6bdc9a2833f20cd3a564f78e952b8251cedf693a9123e616cbc99b0d13cd3a56ae08e9513ce6dbec2d9bed361a4ea4db78987123e51ccc1f9b949d2b278cae08e9513ce3facca39bed2752616cd86891f37b5651e64a9bed1726278ca539947183a5d04897985b192a2dfc95d9bed18aa4af480193f328aa3d04960962523ae35dc6b39b0d2752247cd0b89eb1a6247aca48989b21d2625c8d18d7b200a6e3ca968de92b926d5c6cc4febb0b657044f39b0d13c63a547f5967f37da4ea4c2d95c1361a56b447089870cd26c1cb268e951fd6247c1569a0f1ebe56eccdf86d50dae3f4c3fa99932d8621b439b9a59126d59fe603967f30b66e4c8f58c9516fe4aecdf68c55257a2e4c4f194a720064fcca2a9947183a5d047a092c12c4a475cac58d3131366ea48748d3130b647acdf693a9183a19a4a538209192a154cb179a6718aa2dfcda48de9371e406497f8ea518d21c94390975122656e3e8978d7730b6468c6bd9005371e5b24bc54e95ab82616c74a89e7361a6fb49d48987356d3a5674a89e713da6fb4c2d95c1361a3b544f593a9130e247c4bd983f2c466e5274adbed2b824ea448f985b13ce3a54bc99b0c9d2b279c4f189ed2b823facc2d9b0d1d2a59feb3f900e9d2b35dc5bf8b9313c6529c80192bb37da315495e8c9525824fcca2a93a913ce616cae09b0d328e58946b289ed2b1634c4cca90f7372647acd338e951d223fac48f906127965e1cae089e730b66c34c7e9b92af0f3664dbb98971af65724bc398eaa0c36fb49d495ad130e19a4d83964d1b0e362483091772282230c9479a750f6e696cd5a5b93b0b627ac4f3958b36195d064f194a7172658bcd338c5516fe5d04bc79b93333557064f795c125e6616ccb08f1d06f6279c02f9acd37da47bc9d452f3ab824bccb3e99611e3a1164bd395c130b6658496e8f1d13ce017c2a98393243d5e9ec2d99612b824b74df693a91e3a5e9480789e700be08242a982cd130e467422c97a71fb6511cae19b0f29e266e413e827f356a46fcb1f567dab82616ccb092dd1e3a5e944f3805f0aa60e4c22c909f25e65e9c7ed967d01420fd481a9bed2752247cc3f9526a5e75704df693a9123e685a78edbed2752247cd0b89eab6df6fb49d4891f342e27aaae0d5c113dd691604a99e9348a598aae0d85b37da658496e95c136de279c78e89eb00be1164bd3839313ca0ab4166818304125b5c8ce961b25e63f242c9970f21760c04d9b95bc9e3b6fb49d489e5123e6be4bb5985b133613e49a2839336de19d415698031e3a6e04d3582ef24b217e499355cd8412154ccf495cd2d1d5706c2d95c137da4b74cb089e713de27ac22c805f2f4e0b348ce89e525e6154c10496d71fee0e4c2c99a2134aa0c047eb9b37b0ee6cdadb1da6936c55706df6973127516086df6973127516e86df6973127514b76df693a925ba261cd5b9ba0a88f0b340708199288e6082dd0d96113da4b7476a89eb08b26fb49d489e700be0b344c39ba12c4219a4ae05ba1a5ba27b4dd09bdf0e4a1c84aa55bdfb7da3a949d45ba5b74a6f7aae0c66f29e25704d5a962323f13b56df693a913ce0b344f78209123e266c76a977f2f666062dd0dbed275227bc96e820913ce261ccb0891f30b66e84229819d2efe06540cc98f3205667f4d6689eb060240fc84052ddb0b66584cba9bed25ba27b4aed9b8113ce017c22c97a713ca19d44f78183055a0824c2d854f02aa13e490c9ad4b7036fb49d4891f1e8a43b4dc055dbb2c2279c4f2980313dd4b76cb089e513de0ab496e89e73236576c96e89e532c26fb415689ef13ce646c1049b7d01ba65d402f985b25e64a94cb084590306616c97989ef2d6614349af94cb265215b41d596e501426d0a952c45930f65e9c95255db93da2384d7d587bb7da4ea4d8389ed11c2247cb7188d112625df296ec9e513de6584c0189e6b2eb6fb49d489eb133647badefdbdf32e95a0e6bb8d7b2d06692496e56839aee35ecd2495fd2d066e3acbad97530f565864f799612bb637a4c2d89e71dd61434c2c9489368a616caed8de91dd6279c28699610ada6164df682092752247c4f197930cd20c24d80959b075a0eacb699619299267ec02e95b926525dec93f98173062526ad80db011bd16d164f68553368a0e4c9d8549b8a96526ac2cdbed2752247cd0b4eebb2c26fb49d4891f342e) (ReplayFast.packedGroup 6 0x237c88c4e8f93de3a3c4f5931f13ce596cc2d90e5354a278c166945ca63f27b4c2d8393263d3a3e4f78e8f13ce67acd5257ed98aa5fb48a998d8b54b27b4c2d9aa5283e27942ad95f5299a4be2747c9e7283e27944c589ed0ab6616c04b8e8f1d22015ccf58ecb2bea5094a66839320e263c4a8f844501f603f491d59ebb0b667ac84156b1855e5ac2841c9ed012e0abcb589083263d507e4f7957930b627b4104941ea9f3616c4c69238a233446422c94f911a151be24e946ea62b0aec0ef9314b1e3164c28798f0b54b0abcd3c9aa4ad6369e4b5854db855e536ab02c2092c094a9ed3c92a6b78769e4de15a71b4f269c2b1eda792c794b8e97192b525b24adc7ca5a79b4f25c42990c9e5264248fad33c9e5008248e2b82d70513c955e6d3c9710a8bb278c065945cb38b67144f357059e322794b829578b38b6714c2d940313ca699cd34998113da52b404b909f131667cca1199c530b666044f6855b34ce69a417992f913dd508ea1188e724ae27bacc0d981338a500c4f2983fb0b60abc4c59aeb11be67ccc1f87250e42416cb93945b13c60b3485189eea53327bc104929936fd6606b2d89eea4af27b42a9839324ad42de15790b6ac3f587c34094aaacb7596cd3c854f0b320824cc083a72bf651f44f281552a0e41544f393c1298a6a32a3ed47d33026baaa3ed65b28fa279acc0c46f0b320e9ccc0565b874e1664104965aa98b0abca625781b4f25c42abcc2af13ca55e4bc056b1840a5ac278cc54f1e313bb67768f80acb7616c237965ab4f369e44f354c5931a262ca6d5981b30227badd2d90f374958ee4f78597055e58ec10494c4abeb2394afa54c5a98a0a6a969d2d323ca6922b88c9ef30b6165c104971130b727bcc2d9975342e68ccbd29bed2752573474a832333d2247ccec87250e425584ab188ff1f22588486c4f91b42e68cccf4997530b65e947c85a33b7da4ea4ae69a3313d557364f28e9537da57344f3818330b665d4d0b9b072f4a67a433a9afb0412154c19194eb2f36593cd7b81df23555736c2d9bed04122794cba8e95360e0c8cbcd83292b9a685cbd296d7055a67a44f3818332366df4cbe9afb2b9e239cc5981dd03c24c847d482ef07264942d83d85b32ea2794b6b9bed055a5e6c1048553360e67a44df9a172752247c4f589e72a8a266c47d8805059a6c340c19803323643149769b7d1fee03842c995e107266becb719a993432573444388e7360649ac7ed935f228a4f0ca79579bb0b665d4df693a92f36261cd5b9a1733d23b544f597a5123e418cc3f579bb3d22384cba9a1730b62794156979b2f4a50344f3579b91c20824cf49a1713d6279cbcd96ef2f8d65d6df693a9123e3a544f699e920c665d4c2d9a17130e6adc76a89eb064a61fec3f93beb2eb67a44f688e1342e3a54c2d89e5055a65d419289e7281b646cd7d59e9b7da4ea4cf489e513ce685ca06919d30b63a54db78f1d0646532402f90ad08b20b34b5982090726154c48f96572c46546cb1f909d23e20bf476e9a6b03de07ac759996f0b1a4d247c59bd120ae10f4a5d596fb7da4ea4cf489e513ce685ca06919d30b63a5478e832329920b3448f9657215a58fc76e996eb3d35accd0b9bed281a467410483930aa63a549d4891f30b60ab4b6b99e930420ca419190ad2af20524b1a997d2f2e595cb11951b34820bf4a845821b04227aabcbd6352f2e56149068ef7067e0d142799a5cb2fb0b4c2c9997ca41b48347578341068e58cab59da172d66685c936940d0726685cdd0845937da0ab42a98209233a3a54c2d90ad029208b41da951707720c8cabc832930ee29a4d8393a9123e5614c2089e7059a62fcc8d805f264265f4bbc9b2705fa2564bbe9228ad6749b44f25ba1b74227aaa06c9ed342e50344f2926db0b63a54df693a9130e6adc76a89eb064a247cc3f9657277e546c3f7926ca81b6fb4d0b89e703060b34cba985b1d2a0ca4191997d0b261634a06985b1d2a279ccba8323342e0ca4b5982ad3236600cc3d540d80be116453489ed30060ab4c8d820911c24ea448f987f2c9e233c44093bf281a4024d929b412c460bf484e932103c20774c3b80a12962148c1f9540d83060ab486595cf02925032cbed97d2c363f22d0bd85b1d2a685c4f583252b12278cc69900f11fe6fb433493a9123e558c4448887277e0c94d7d88e70aa60ca44f188ff2b3a2794d2289e72dae27940c19b0d064a6be2d0bdbed2752634c4f3891f2dc6616cd4c9a1713ca5dacd8189e30cd2403cb4f88ff2b3a56242a99847361a5b82ac4c9e331a623fc3349588a01f23fc74a9b0737da4ea4c2d89ed11c2403c7aa887b064a425c4f585ff28826002c69cd7731a644bc5bf89e3294e2e4c80192bb37da315495e8e9527524a2c4f28987356e325496089e7180e5ca4ad093f328aa5894ac58d67337a651c60e891f30b65b8c4f58d3123d60c94cca8d9921d257f4802952d2b9235ecc4b989b231a5e3c8739b62ab176fb44f18e9527524a2c4f2891f30b6562c4f5832521d948ee9a4923ab1a7278cdf68e9527524a2c4f2891f30b627b4ac589eb064a43b6470987f251a22049df528b93c64a2c4f390ed13d6634cd329bed2752247cbc9985b07263a5419483232cc6154ccf483250cd25b5ca39818335f1699694598d330b643b44f589e337da279c0c182ad2dae))) (q (ReplayFast.packedGroup 4 0x46b446f906d03064c549d993f33172278c5c99455321e5e24a6a9aef21ee5754971974d2bfa4b4cde297ed251a3a6443d97faac136a1cb0489ed2cb660fc4f35609ac126a1c8045609ac12596cb58983f13cd5ac6b8880972d62153c23796052c760e7c7c756098a9e3a3c23783932c094b4e969960913d95e2660e978913ca30244f38c1d28066e92d3cda79055e69c476693f0a01327bc80489291fca279cbc0985b29f25414d7589e4a9f327ac4cd897b131653e42a789e5007628340aa8f192cc655c4cad95dd27ed541674790090fd624a44f3978130b60aeca828e891d0a08340c081490a9e5774bd19ac102b24fa49fb93ff296e25ec17e962313364f04c61882d26e650940de9229203a44629e0c8df1d1d54164f390091fca616cbc0950527823c647eb55059d1e541480457fb9aee5fec9e55009a0125aecb2d89eea7ef27944c6898527ee50acc94500993de279cbc0900933e6262cc2d898513ca53e401d81550576699c4c6854f1e3264a4aee93f71e1208247765a67b0b626344c59a669ddb3bb4c2650f7a1ee5ae4b675299a532279accbd85b13ca0aec747999732c94a6694c957708d6153c2b69282a5333a3c46f856d0a9e616c235929925066d344f15799af323a3ab5dce8f0d0e220cb5d529984124a640cc90b6a233) (q (ReplayFast.packedGroup 3 0x596ca5589e70412587c2cb867f29b219ec8b5973113d616342c9979911be60a44c299f913ca51a48fa815534f248fc91c5731ae625362a55d4ab2af2240cbbc5579acb66a1c15795790a9e5364ccb849109165a2caee982929b5665e4f59997350e596c4f39829296d665eb2d9a87295616342c994d913ce247c104979911be60a44c299f913ca51a48fa815534f2665c91fd23f28de4c8424a9b8505fa59aaa55da87201208244f394ab01a2035482a54d9a9b25824de154d9ac123024a6c965b2af2315495e92c713ca0554b88854f1bb236647479009253232546f499c504125c14b1e9a79254e346c6b289e7183a) (ReplayFast.packedGroup 1 0x27bcb889a871d1d5c46b88965b2956278c4f382af2c4e032c80490cb307e2792a55d65b13ce52ac104961f0b2e5364c1494b6a9b3)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404088008002400000040002000000000000020008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404088008002400000040002000000000000020008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404088008002400000040002000000000000020008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 157, 174, 202, 205, 219, 231, 235, 242, 250] 0x404088008002400000040002000000000000020008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
