import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63d479873)) (.fork (leaf 0xfe1dc39857) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x10914b) (leaf 0xeadce252)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb1d5c2b6)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x138840)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xee15c1b817)) (.fork (leaf 0x19e27c4780f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x105e04262)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd1d9c244)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x140850)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023c470881)) (.fork (leaf 0x18622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfadee25c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xc2d7e23c)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12c651278)) (leaf 0x3b83f0700dd1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x110619430)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xdedb624c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x10c16f) (leaf 0x144e82502)) (leaf 0x3d03e0780e91cc32054068))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 35 4 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 42 4 (by decide))⟩,(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0xf61ac2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf25dd256)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xb9d6c236)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x124e42274)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10ae0e41a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13e675282)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2444688b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xffdf83ee)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc9d8c240)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x133e6027c)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1b62744d893) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x115623444)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xe45c124e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x149e8c516)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 7 3 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e434859) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee5d53a8)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1398c2)) (leaf 0x3b03e0700d91ac3204c058)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x620bc1682b)) (.fork (leaf 0x1a228448889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x108e0a264)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd55a3246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x5a034)) (.fork (leaf 0x19226444809) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12f82e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xc658523e)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13065927a)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722644a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11361f26a)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xe0dba372)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1448d8)) (leaf 0x1f63ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12d82a)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11d88a)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xd219422825) (leaf 0x128649276)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xee1cc2b853)) (.fork (leaf 0x117195) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10de14266)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xdc5b124a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c4f6)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1322240c809)) (.fork (leaf 0x19a2744680d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x102dfe3fa)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcdd94242)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x136e6627e)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63ac6d8cb)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x118e2a26c)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xe75c738c)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14ce92522)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xee19c2b837) (leaf 0x1478de))) (.fork (.fork (leaf 0xda13425845) (leaf 0xecdd2254)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x11a804)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11ee36270)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xda19416825)) (.fork (leaf 0x1a224447889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x107607262)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x123816)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a66d4d8)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x87)) (.fork (leaf 0x13224444809) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfbdf03de)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xc4581300)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13d84a)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1422644b889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11161b434)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xdfdb836e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x145e84506)) (leaf 0x1f63bc7586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 42 6 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023e4748d9)) (.fork (leaf 0x1021f43a83d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xf45e1258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xbcd722e2)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x126645274)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xa213c2684b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10ce12266)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x12589a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x140e7a284)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x12620c09803)) (.fork (leaf 0x15a2744888d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x101dfc260)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xcbd9031e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x134e6227c)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3946a8c5)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xe65c5250)) (leaf 0x1161bd)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14be9051e)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 15 4 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 44 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf05d9256)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb7d68236)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x122e3e272)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x109e0c416)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x124818)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1418d2)) (leaf 0x1ee3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x79072)) (.fork (leaf 0x15623445883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xc7d8830e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13e8cc)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x13e2744d893) (leaf 0x2b9))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x114621440)) (leaf 0x3a43c86b0d41a630849052))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xe2dbe37a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x148e8a288)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 5 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x110a1f)) (.fork (leaf 0x2022043f841) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf85e925a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc0d7a2f2)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12a64d276)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xee1cc33863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x134838)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x142e7e4fa)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xda1341680d)) (.fork (leaf 0x13e2444788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea15422815) (leaf 0x103e003fe)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x122814)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x137e6827e)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac728e3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1468dc)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63cc59873)) (.fork (leaf 0xee1cc33837) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x12a824)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xb2d5e2ba)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11de34270)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14224447889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x106605262)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd259d338)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x139e6c280)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x85)) (.fork (leaf 0x18624c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xfb5ef3dc)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc357f2fc)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12d653278)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e27c4b817) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x110e1a432)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xdf5b736c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x145683504)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 39 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 42 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x112a23)) (.fork (leaf 0x104a07) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12c8a8)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xbbd702de)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x125643484)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2744c895) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1338b6)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd9dac248)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x10a16d) (leaf 0x13f677282)) (leaf 0x1ee39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2744688b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x130830)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xcad8e240)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13466127c)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba354668c5)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1368bc)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1288a0)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14b68f28a)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(conC h 8 (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 44 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23dc738b7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x148860))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12b826)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb6d66234)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x121e3c272)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x340580a012223846010) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xd5da4346)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13be704de)) (leaf 0x1de3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x6604c)) (.fork (leaf 0x11e23445883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfe5f525e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc758723e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13165b27a)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x14227c4e89b)) (.fork (leaf 0x1b22844c889) (leaf 0x2b5))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x113e2043e)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x148689288)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x2022043f879) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf75e725a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xbfd782ee)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12964b276)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x20238440861)) (.fork (leaf 0x16e2644b893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10e615266)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xdcdb224a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14267d4f8)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19222424809)) (.fork (leaf 0x11218d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1035ff3fc)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xced96242)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13766727e)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63cc6d8d3)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1378be)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xe7dc838e)) (leaf 0x2023045e8b1)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x14d693524)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 44 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021e43a869) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xeddd4254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xb4d62234)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11fe38270)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a224446889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x132834)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd45a1246)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13ae6e4da)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x4f01e)) (.fork (leaf 0x19224444809) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfcdf225c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x11f80e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12f65727a)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b22644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x111e1c436)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xe05b9370)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x146685508)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1021fc3785f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf55e3258)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xbdd742e6)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13b846)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2744a815) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10d613266)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14167b4f4)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x18620c21803)) (.fork (leaf 0x19a2b44888d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1025fd3f8)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x121892)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13f84e)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c668cb)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x117e2826c)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14c691520)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf15db256)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xb8d6a236)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a844)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2744a893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10a60d418)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xd7da8248)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13de74282)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x610a212422843084)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xff5f73ec)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x120810)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13365f27c)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x114e22442)) (leaf 0x1b235469855))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xe3dc024e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14968b288)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023fc78881)) (.fork (leaf 0x12622c41803) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf95eb25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x11e80c)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13c8c8)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023e440879)) (.fork (leaf 0x16e27c4b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10fe18268)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12681c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x144681286)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xba1540e815)) (.fork (leaf 0x19e27c4888f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd0d9a244)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x104169) (leaf 0x13866927e)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11be3026e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe9dcc252)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x14f69728c)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 45 4 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63dc79873)) (.fork (leaf 0xee1cc33857) (leaf 0x15069928c))) (.fork (.fork (leaf 0xa213425845) (leaf 0xeb5cf252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb255d2b8)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x10218428821) (leaf 0x1388c0)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x12223c46889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x105e04406)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd1d9c336)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1408d0)) (leaf 0x1d239462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x5)) (.fork (leaf 0x14624c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfb5ef25c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc357f23c)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12ce52278)) (leaf 0x1141dd)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x110e1a268)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xdf5b724c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x145683286)) (leaf 0x1101e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 5 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 35 5 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1101f7)) (.fork (leaf 0x102a03) (leaf 0x149862))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x12c828)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba56d236)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x125643274)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xea1942a845)) (.fork (leaf 0x16a25449815) (leaf 0x152874))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x133836)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd95ab248)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x13ee76282)) (leaf 0x1de39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2744688b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1005f93f0)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xca58d240)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x133e604be)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1722dc5a8b3)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13683c)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x128820)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14585a)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 7 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3945a875)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xeedd63aa)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb6565234)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12163b272)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a22c448889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd5da4246)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13be70280)) (leaf 0x1ee3bc748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x5b036)) (.fork (leaf 0x1922a444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12f8ae)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc6d8623e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x130e5a27a)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722844c889) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x113e2026a)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x12781e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x147e88288)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 17 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 32 3 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 43 3 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2022043f87d) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12d8aa)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xbf57723a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xea19422825) (leaf 0x128e4a276)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b23542c855)) (.fork (leaf 0x13e2644b893) (leaf 0x154878))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10de14426)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14267d284)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x15222414809)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xce595242)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x136e664ca)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13783e)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xe7dc8250)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14d69328a)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xed5d3254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xb4561234)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11f637270)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x15a29416825)) (.fork (leaf 0x14224446889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x10760740c)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x123896)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13ae6e280)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x4e01c)) (.fork (leaf 0x15224444809) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfc5f13e0)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc4d82302)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x13d8ca)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x111e1c268)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xe05b924c)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x146685286)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x159eac556))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf4de2258)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xbd5732e4)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x126e46274)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153876))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ce12422)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xdb5af24a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x14167b284)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x14620c11803)) (.fork (leaf 0x19a2744888d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1025fd260)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x121812)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x134e624c2)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de39c678c7)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11762744c)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xe65c5388)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14c69128a)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61cc3583b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf0dda256)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb8569236)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12363f272)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xf61cc1d833)) (.fork (leaf 0x16a2644a893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x124898)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13d673282)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2102202402803004)) (.fork (leaf 0x15623c45883) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc8589310)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x132e5e27c)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da394568a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x114e2226a)) (leaf 0x1141d3))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xe35bf24e)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148e8a512)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 6 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x20220438841) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf8dea25a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc157b2f4)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13c848)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023c440871)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1348b8)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xdd5b3364)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1438d6)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xde13c1780f)) (.fork (leaf 0x19e2444788b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x131832)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x122894)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x137e684ce)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63cc758e3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x10915f) (leaf 0x11b62f26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xe95cb252)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14ee9628c)) (leaf 0x2023c4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 45 3 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x14785e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xb355f2bc)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11e635270)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1422741081d)) (.fork (leaf 0x16224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x106e06262)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd2d9e33a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13a66d280)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x7)) (.fork (leaf 0x18628c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x109151) (leaf 0xfbdf025c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xc3d802fe)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12de54278)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3345688d)) (.fork (leaf 0x13225c4a889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11161b268)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xdfdb824c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x145e84286)) (leaf 0x1f63bc758ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 42 6 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021f43a86d) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf3de0258)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xbc5712e0)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xda19431845) (leaf 0x125e44274)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xee19c2b847)) (.fork (leaf 0x1aa2744c895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10c611266)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12581a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x10c16d) (leaf 0x1428d4)) (leaf 0x1ce31c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x11620c05803)) (.fork (leaf 0x19a2b44688b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1308b0)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xcb58f240)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1346614c0)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da394668c5)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x116e2626c)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe5dc4250)) (leaf 0x10e1bd)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14be9028a)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12b8a6)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11b806)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x12263d272)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1622b41882d)) (.fork (leaf 0x1a625449883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x109e0c264)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xd65a5348)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x141852)) (leaf 0x1ee3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x72064)) (.fork (leaf 0x13623445883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb615429813) (leaf 0xfedf625e)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc758730c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13e84c)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11462126a)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xe2dbe24e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x148689510)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x10ea1b)) (.fork (leaf 0x2022043f861) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf7de825a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc05792f0)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x129e4c276)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xea1cc32863)) (.fork (leaf 0x16e27c4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10e615428)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x142e7e284)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x11518d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xcf597242)) (leaf 0x3542e8570ac1562884502a)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1376674cc)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c728e3)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11a62d26e)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x129822)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14685c)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021e43a839) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xee5d5254)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb5563234)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x139842)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xde19c17827)) (.fork (leaf 0x16228448889) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1328b4)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd4da2246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13b66f280)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x5702e)) (.fork (leaf 0x15226444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfcdf23e2)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11f88e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12fe5827a)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3545a895)) (.fork (leaf 0x1422644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1358ba)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe0dba24c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x144858)) (leaf 0x1f63ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1021fc3783f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf5de4258)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11d80a)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13b8c6)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xea1cc2a853)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10d613424)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xdbdb035e)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x141e7c284)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x102dfe260)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcd593242)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13666527e)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac668cb)) (leaf 0x17a2744d88d)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11862926c)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14ce9228a)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [77, 70, 94] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf1ddc256)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xb956b236)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a8c4)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x20230440841)) (.fork (leaf 0x1aa2744a893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd85a9248)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13de744e6)) (leaf 0x1d239c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2444688b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xffdf825e)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x120890)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13365f4bc)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x13e2744d81b) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11562326a)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x149e8c288)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 40 4 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023f460881)) (.fork (leaf 0x14622c41803) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12e8ac)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11e88c)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12be50278)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023f44087d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x110619268)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x12689c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x144e82286)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13a2540e815)) (.fork (leaf 0x19e27c4788b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x105603262)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd159b244)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1386694d0)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11c63126e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0xea5cd252)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14f69752c)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(inc h 16 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 45 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a02242c30908b1120e4278133111e04b20e8c1d103aa144a148cc8f0522324223bc89902d9111e0c5844688eb2f3c1568bd088e709341f0407180e22132238cba5176d11be60a828d182d1196657846488db0c641ed43e3915e0f8a235c5bb10a5119e310825285470a8c65c4465854632da230c7ad0f56219222dc4dd09f911661f883e488af213c1a68349025d115626c849888a70fc41ef44518aa6094a227cc5b06d63172226cca307f23292225c70910c90a8e65982a319691126426850d11aa143a223c15102d504ce099884e888b0d6c453835c88270a8c209444383ce07841134441909e03541d88128884707c4211443f81aa0d5221ec2730a9a15cc2a3417582ea226c0b7443b85560a9c117412d825a213a21cc5d70bbe219221bc69511d61a6221ac6610fe21a42219c30907cd10be27f884a88531bf4214442d84d209ac11344298e02094a213c5031095108e0f582268843129412d441590a6101c037815a8823101c1ed440f8c1a1ebc3c4440d87b60fde1328263044d0fd61fa85a284b7212c1728067014108de12d8259044d08c61188237045d0f4e6688ce0862b0c5458d43cd862a2c621e4c315162d0f1e18a8b14878b0c5458942bd857a28ba1e1c2bd14590eb615e8a2a87530af451443a7857a289a174c2e914410e961748a1e87470ba450e439d85d2286a1ccc2e914310be617c8a02872b0be4500439185f227fa1c5c2f913f90e0617c89fa86e7002c4f9436f860a268a1b6c30513410d2e182899e86870c144ce433385be260217dc2fb12e10cc617d896e85ff0bfc4b1431185fe2582165c95306220b2c4a2432d86222502195c8490c550ca642284ae818b210c0624049908e0122130c261044d0c9e294852b10c90c5e023884e862b2c3c0008b10825304a4427430b92f225ec180c4ad10a101c6262807110a50be64fb827313f10ba650a8a1701af035c42742d7940a222c50342c9946228cc162c0ff109d0af6511827914490ace4f289e3137a221c4df400b8016274c4f0400b862a0b1418289a50606265c180898705f625dc17c82bd05920b5c17482b30016337c66e89068017002c48a42b38566248a174c2e912590b5e16b893a85930b244a542bd857a256a17cc2f912d10b16182830305be0bec17f89b9137626a44d18993132a262c4c1897112c60c2c16582c51286251449f8933034a24c2185c9530616253a18ac30506060b7c4e789d1137a26fc18989b5134626544c0897910fe25ea189c9bf137a269c44289a886230c44497825712610c461628932861714244264305933209d44cd430385be0c044c242df86060c1416f82cb058a25544ab894f1286251449f8933034624c2182c2ff12c90c0e17d897286030c0417f82f912cd0c0617d897485ff2574001895e85f725ac138896c85f30af416f8958857b0b2415e894885930b5c164893885af0ba416b892a85d30ba417c8cdd19b6241217cc00b12250ba6159892085bf0af41658946857b0b2415e893685930b5c164892885af0b5c16f8cdb19b2240a16fc00b12210b5e159891e85970af41628934857b0b2415e892685930b241658cd919ae2402165c00b121d0b26159891c858b0af449282c50592335466988fc8593002c48542c58566246215ec2bd058a335c66a88fe858b002c48642bd92360ace42389168017210c48440098012230400542af801222fc00542a3801222f40054291801222ec005428d801222d400540078012227c0054005800a21d40034279800a21cc0034275800a21c40034003800a21bc0034001800221b40014273800221ac0014271800221a400142578002219c001425390922114430422f908e210c42f422d908a212442e42279086211c42d4225904e002a111c7f90015084e3fb800a841f1d5c005420b8c7e001a103c63d000d080631d800683ff18e400341fd8c6e001a0fdc633000d07e62fe800283ef17ec00141f58bee002a0f9c56f000d07762b6800683b715ac00341d98ad2001a0ebc4d1000d0756267800683a7132400341d1898e001a0e0c497000506f62498006836f124400341b3891a001a0d8c489000d06be24280068357120c00341a588ae000a0d1c4550005068600384530009067e003845100090676003844f0009066e003844d00090666003844b000905a60038449000905660018447000105360018445000103be00184430001039600184410001038e001843f00010386001843d0001037e217800881bb10a400440db8822002206cc40f0011032e206800881770f1400440b987860022058c2ff0011029e0ed8004813b0764002409b83ae001204cc1d50009025e0e98004812b07440024083834a0002040c19d001101fe0cd800880fb038c002407b81c2001203cc0df000901de06e800480eb036c002407381760002035c0b9000101a6041800480bf0204002405d80fe001202cc07d0009015e03d800480ab01e4002405380ee0012028c05f0001013e02e8000809b0164002404380ae001201ec053000900ae02880048053013c002402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x29021c0c9e906210b2629982c9074e0e6450489e707010b261648a348a672754251c9ab13810c2e49f830a87a724f4185436f87a60dbc2a58cc686df0dbc66743d387a6128c2a58cc489470dbc6664291852232342a68c8285230a4464b4497892e322c2a68c80892f0a4464a446388c632242a68c7e88c70a4464943cd879a158460943cd88de30821e4c3c90ac230421e4c46f183d0f1e1e3856118190f1e2378c1a875b0eb41e3854516710f1e2b28b46875b158c5aa43a987520eb42a28b36875b15945a243a98ac62d4a1d1c3a30752151459a43a98aca2d0a1d1c56316a10e761ce83a30a8a2cca1d1c56516810e762b18b4e862b0c541ce850515fd0e762b38b0c87170f341c5850515f90e2e2b38b0a86870f241a1850515f50d0e2b38b0886630f1c198850515f10cc62b38b06865b0cb41d682ff141a0e8a196c2c914710c4618883a9073a0e2c5054311859228da185c3430a7e0c2c1988311065a15a2229c55910a110363a9884c84e716f42e085c30b7e14cc310825308fa1a54283853481a32164201840c817b09cc07c80d101790f9600086570c4a17fa1afc40306bd0c36139830d017e02f2138c859049a0fc4229889b07c9093e12b846280c71eac3d684a3092d01861388063049e01822dbc27301ee034c05e445584e211520c9c18f0325099e42c82670821014e02f80530535015602a8069053513f642584fd119a109a2d5c16d112a05c22d4c8510b56233c2d443df90b20f9444d83de83a3074442643db87b621622dac3e510b116ce2dc88528b6316d442945a78b4e21422d2c5a510a116be2d588508b5b16dc42945a38b66214a003c0070bf1168600085fe88571e2442b42af855e10aa052c0a5109513e627c884a8b3f13f442544d784ea135a0d3c001034d1676146875a8b3709cc05e457184f215c204fc09f109502a6054884a8143028442540a38146212a10bc21710a900b612b802c825f04bc4274215842a21520efc00503bd0cee19d885686730ce442b4337866e215a095c12b109d016e001805a8a8f09cc2a3415d82ba214a10fc21f10a9087610e88548433086442a458b8f16215a2c4c78d10ad16163c788568a2f201c42c45158b462142289c78510ad0f761ee88588a23144c426449984e21262287c51710991436286884c8863145442643918a1e21321a5c51110990026004843085ff0e441a589ed13de0acc42689d313ae270c17f848d934e13ac4d4434b93a60d2a204cbcf091a2f42181c40901aa0c0a2bec84f019a04dc09945798e1a1c3c43245698ad225421a5c34b13b511362268ca88aef1134653430b861625f229fc53f131915be42885c10b4d08e65c08239170515b655c85c51575154642885bf0aa216aa2b5cbcf0e062f42282caf5031e2bca276cac715922ae455d8aad113a2a92268c5b110a5086e10d885486bf07341af448181aa0d7222ec48110990ece12482d5051104c6098884e86e70ecc076838886db15cc2ba822c831f063c42985f110990cce0bd816c862705ec0b6830582ae055411343038772134217cc25708b90ba642885ab11ba169a16fc85110120b5e2a785a2857b214c2ae85bf0b690aa636486c50459024e15482a510c5002e16b856b057a0ba417d8a1305f20db4199800b05be0c0c18289f313ea0c4c1b989a9134e27944f1897912f6024c276884a86e726044ca8373135227944c5850510990dce4d18991134226dc4e589d313b90cce19989b106e60acc4e3436d86e60acc1b689cb13be002c4fa456b859228f216bca4f149a15ac16b8a3e8ad70bec50783a507860e561648a3a85f70e542b5834b13be0bec1b689cc8ad727c41a589d313b50d2e17d89c9138e0c4c17fc2cb13590bee165833313650b2e1a5856b0ada0bec17f8569059515b6185897e8ad714fc4c74569909a2534240894e8acf2c040038b028acb2cec0028b3c8ac72d243338b4a8ac3213460387531811153642a8c7b074231f2226c44d194a132c651444d889a215a2a5ccc1055e330a1b7ccc90012332a1b6c333136e0dbc29f830313250cce1b6854b06160cca2a5c53f13210c2e4bc897b0616019c4254545965e073c596415b82b6214a2a1c5570b4515060678137026114fe4c48071131514f65bd8b8f17222e045c18b7511562db229dc24b035a0a2229cc25304ea08ba0fdc85703fa07ec3c245358d622192299c6910d3611f428382530d522192294c69b0d2a07f423e82528a0f1a9c27a45038fda1f5c3e94501894a16b227fc5a910a113ee2ab85a889eb1ab412944f38fba1f4a26dc857041607fc3c4446389b6118c22e44d989b2136c116424184822152277cc5b06e2317226ac8570f1623a43c644d38b422142130c243047a08ba036c06d045d097612e826082bf057c42943f387e6132c42b43e187c22162268c1cd06a9133e3b387690459133642b80050f7a0dea265c81310a11326426851103a6131e28d8252898b140442544b38cb2197c11644af810a021c1134325864a0c8c11341d3909a14440e9850c87cf0fc418783e6895b1e1c42b44a38a7214ec43244978f621eb43d587af04a614cc29a8864892b316c3d98c5c8927235c394449181d205d21b3c1c506ce0d661af888f06b1114e1268452891f162c2c48864891b1c2c38382528917223409744898ee21dbc116448794d6)) (q (ReplayFast.packedGroup 6 0x1cd2136c26f04da0282242c859080612123a9c7bf0f7a094a054c2ef05a1014e029805501511d1603884c305351cfe3a7884c8e7b213439dc4e709d208b239bc22d0912157c21e4735806200b20d2c61705b21ca20d1c1a5034614320d7c511035e143228bc8591036145a2cfc8cb0b3d147628e851f10c9143e4268519096e143a399c7171196194a397c84d04a611f4264472b909a146425b8510805f00bc020802c8e4b0ec41c4471f824e04941ae471d897a1152329c8510b7e194a38bc8510b7e155427f47138c521ea226dc85708fa11fc129822d0a9e136a388c84f008e213c1dc80d501f604a2387c5e301d205ba0edc51503b6169a0e4c1c9034d0b9e17388548e17213423e87068e1300d401644f9836e06cc27c4707909a130c22445238a4a148c43241c586aa0d740e2807d045d1a7e0c5869e8e07315432286870baf113c632414b94ca052c53345bd90a2170425482ca8b5321442eb85bd0b511bfe5d7831197862f62165c8510b4a23642d342b385960acc18846fb80ca192a37acb6116e91bc6532858714cd1bbe62d87bf18b900f6052803d01411bb6532813f14cd0ae65e782b917a100de117864b006e02da375cc3d189d1b5e5478a968a930db42a446d583960d521ddc3bb109d1b4e0bd80e902dd1af6624844f0c7e314c63286868d0b0d9434245498a92151a28bc8fb0a2d1aee206843708fa2132352c5bd0d4919ce42985bf0ce51ae603384ab014102be4f289e3015e02cc11746b783960d620eec1dd09fd1a962e188648d472f1c5ee46a1963a06ec58f469f81fa05aa34ec54f04591a4e620868d98a63192345c6290fe21a6a161c2c3045d1a2664283bb190d1a1e2fc85f7054617ec1ca846506dd1a161b188628d0306c40db83908cff1704129467d8b82135a33dc19110c519e654b8aac82e305ac44981708cef213428c84b90a2105e60bc818902e9075e28a81d709fd19864258519094a10ba2e8c66110a5172e396873908c113d627a85cd0b9e19da27ac5cb0b9e17442e684f510c919de35882528ceb21541c9803b042d19ce2ae85b2816f0454444811a816b02dc05a88628ce3212c031865508d213f2337c0710a19186e300861b0b41171e25b85c70b450c863bc832110b119b613c843a8cd7155412946698b12080425646538aaa1692194c6530651198625b85c10b5b11ac46f85ac87cb1d841f2414f8282051c21d40bd829e02f232ac7af0f62094a329c06706030c04425415f90a60574440815e8917213c245812c87cb181c1f240eb835a069a044c031011203ac01646518396069a242c48510b101ae039806b07b5132e42a80350995193e09b813b0875193618f831d044d044608888910225192e09b813b045d132e42a81b90736085a1fcc4cb07f2215a324c033020200b2272c4e50931191e3b5862f8c46168230bc2e710a917d623a8bdc8be7212c054887d014517c603280a488c7317c23145e9987231421e3cc2917fa0f1a2f3cbd517cd179629a8bc48bb32eac5e245bb97562efa2dccb87173915a65ae8b708ac72d745bb43318662158a282c5050ac5159e55f8ad28acb2afc56c4561874e2aa22acca93155115365498aae87330e6454042c9859229722a5ca4314b915161648a568a7f290c52b45398a7217d462645398a7e14e42f88c2a8a7f158461d45398a720f1c2f48bfe8a7314e42f38be88a7314e42f28bd68a7314d42ec8bc08a6b14d42dd8bac8a6b14cc2dc8b9e8a670f142b38b88878b0e742b28b72873b14cc198839d078a2c92299c54516bd0cc625883310ad22baa258c4a30ab22b52251c44d0a9a2b02226c3a70a962aaa1d3c3a70a7e2a521d3c3990a6a2a0a1ccc381074e29b21c0c2c907322962164c38105922912212c2430d561ad411e8538874b17cc25842fd8fea185a0cbc8390c5d06560cb81948097065c025424785fa091a1bec42506f90b2e16583a486230b2c4eb83110a6627aa1c0c2cb0702128c4ec4291852211322fec2910bf917e62fc85fc8c8b3164635464398ae31aa320cc5918d118fe62b8c688c7b30c4623463b9862311231ccbf3079918de5e68be08c6b2f345ef463397962f7a318cba5177118b65bf8b928c572dfc5ca4627875a2da218acadf0629184657083148c1f2adc565460b956a2b2a304cab7159918165448a9e8c072a2c550400b801629e21e1c00b14ed0e964eb838085970e9416589ae874b26ac4e2436f99760dba1caccbb197d0bee17d8a60865b0bec52f400b85f6002c53142ff865a291a17dc603072a0f0c1d282ff05f62842301c32d149517fe1968a4886df32f41b742a399620a8a226cca1089917f664f844c8aef32742bb45fb993615da148cc79052117e663b8290892f31d424b45f798e6125a231cc7108c517d661b85618be2309a1e6cc0507990f2660183c888df30042378561181d11be2378c1c8be317a42f88bfb0ac2302a2f8c46f183117a65f285e797a617965de85d9975216ee5cd85b9970a159e5b785658a8a2d6a1d6cb2b07590ea659483a887472c9c1d1456396460e722a2c3c50ac615945908545166115962b28b3e8ac7158c5a6431595e20c521c5caef07150d0e57683428a0b2ba419843c58ad20f142b38ae70a0a2bda2b3c567160915a65688559957a1536553854b952214fe53f853594d20e9e52a83998592) (ReplayFast.packedGroup 6 0x14ce3f5853290370e8442a41bf837e069a40cc45d008e1cfc34a4789831605aa37dc289050a06d437d469f87d60fbc38242af87de0aba14cc41b0d3d014633481f304a5013e027805102b5016615080590531092616a824905a11b5e56384ed0ada1b5a23bc16f08ee1e223b5c37706f208ba34fc76b11061a7a2c6ca650b1a299a40bcb810d6a2e0a40acac5151a1562403cc3318791e4e1bc83770f251f0e17687c29003151c06b855f109e0ee41aa47ff905e21623f5cae5030a2b8a17dc2fb14a6296a3e5cb9904a22e5a3cdc51311ee12b2296c5270a5a094a3bdc6230e0f11fc116443f880a10fa382c13d0272218a350ca3f0a9629bc53886ed14a214fa23bc47702dd076e0ed825288971c14225424f81ca093a16dc2db10c5052642687510e0d050e0a181490875093e1b6824e8c1f2e2c11c87848c13183c3048ab915762ac4552889d1545089625682250b1518f642689d3091a0aca31dc1b7036210c22e3c79710a6118432a879b0b8d18e631c863c879b0f3431e43a3879a18ea1a1c34307450cb61968a7285f70bec53a463d8ef618f2237c77b18850eb62378bd517d90ea61d486a1075a2daa3bec3a916cd1dce1d48b6488df11bc3be43c997e20f222f1c08f100d137e26f884c89d713ac426418590a2178c0c2884a8edb06643ff4733829a1faa2d8c5b110a51c3e39988508da3175438746bb8baa178c079816e8c8f0bcc35d45998da2191a272c59909421392324c1f10c9111663b688590eba1dcc22c885689031014240440f881e215a39bc1590e6d072618e81c8863707ac18d86bc8c8b1aac13086b50c8913be62d8c5d09de1f2a137c08704dd12d62c8849b096a126204bc097014e0d5a1f2c6c507c90fce20f83f310020f82309c1bb108a184a2a5c5ff0a95198e0c785ed02e917c62f8884a89a3134442944e38cca198c116449388d21952046c729092605bc271808d1095204e5f783c88fff1ffc42b480b808e00b2361c39f055d145e42c86c31016164c28b48078122089a3ffc6550aaa10aa24fc54f0a8d115624f84548fc31cdc116451590a21f8428a47e38fc6215a39bc0ef01c6163c39b47fd8c7218ea3fdcb5916c1090611f824110c51fe65ec87f78efa2fac23747f58f6e317214ac295177510be425842f118613123f7c021003e02bc4258771109909065c0824117051fae26786070b4108fe5c18b81047e21522f3cb8111562e0a1e3c5e7078d1fa6426874f0a19138608d887902310966270849d0b2209623f3c0f101e6089a3f1c5570fba12b23f0c8e309a5027604e822e8fbf214c551856d155a2b0a3edc5f70d271dec34947d798ca17da2a0c541109d1b363a7884c8aa321442ee855089831b34367822c84b31b3c2608498839309640d681e103911dbe42b88090edd040e081800d03e200cc3e747d58066085a276cac909da2a8c55647d182e6220c0b547cf844e12bc01647cb86ea218a2e6cab90b9a2aea3e4c17b0229086642a821b114208623e1c2e110c51f063bd8c408f53228414247a387620d52229c85708a6144a3d0c29d114a0a6a0ddc1bb10a91e56144887d05051e3e146886486031e3c42b406780ce0c023c9c753000608ba3c7c42b11b616123c6c0d306a91e2e0dd860705011e260c785b28f0f045c061c0c308a6215a3c2cb6d171a2d642b4459590aa00ec1cb821682a716540a9885280bb028402e80a28ec321640a88410898f14642634075822601d408a4703909a0d2c46884308d7b092c0e580ea8d13274c159427f84fe22b41404687909e033c09b812e8c8b09e412945398cfa094a185c53906161c0a29cc8570616315432287610d0d0f4e18586bc85cf0c2c343403f85ce1a2401f86a107a614e231cc2e70c710f1e34482e7078d118e185846288df0b9c23745ff87a617fa282c6a10a090e761e986a1007e0e745bb43a38d420e8a251c3d3007e128c56c43a98d420ea2313c6a10c4d0cb61e9832c85ff0f4c17f42c9807e0f4c16442fb87a60bea29ac03f0d420f4c29a8bbe878b0f4c350803f07890cc601f86a107a60cc22b0c3d3007e1582226c3d3007e1132299c03f07a61a842998b9c8a8b00fc1e9854489630f4c01f84b08eff00fc1e984a315a50e661e9803f07310e061e9803f07010ace1e9803f05650e9e1e9803f074e2aba302c00b0c09180e00586028bcb0f4c350803f0bc917e618585f885230c2c14845fd861617f224bc30b092d17de18585f68c7b1a2431e463b8d1218ea1e4c2e707910f361738bf507991df63448c2c8ef71a24617477981ee03ec113477781aa05722e7c4ed151a2a5a2e6c5cf0b9a094a3bac5c105d107be5c08425170507a60f481ef044d1dc64f2852113c51bfe5d384750dfd1dbe3af86550b111dae07e8763831605ca3b0cc6518ce12546248c4e8eb71834129475998b61d4c62e4757807e0f4c5298398846b185c16e8728846708cc11a886288f311e422f82f88b47213c0c580d5026113462d188e309a116562ca88508b63170425b85b08eab13ac26e85f28787181c256400b87a60f0c00586ed14a1002e196800a8d13308c1908c2487a728141e98a050186281a1e9c85708a6281a185c689109d00fe42a83d3007e0c2a350c6a110a90b9e5fc8bf705cd0ebe27384bd09310e2607a83af07111cd6425808702f600c4050426f81e6))) (q (q (ReplayFast.packedGroup 6 0x19ac427882d1056054c0aa82730e1e23042d388df10e902c642b833507360fe41f483ed0672030c05f85151182061442783ab076e03a43f585ab119e02c219bc41d04be100c1ed815502ae23040f4870910fd027604e884c866b215c19d8889066d02764298a8d10a22eec25088e3083e23c4417809d0772213a04ec1c3137e0f4c1dd88530e9e213c4e980e90dda28fc17f82fb09da21b454d8609159e0c545518ab10ada2b1c56d838b07521a844358a970fbe2b5c1a1877d16da2de43158aad02f62f8c1a4840310aa2d6401d8b61104a21a4318809d04c61ba40c78121022a02dc08d881b10ae030c3ae881107ca13543ce879f0f321ec434b869109a212dc26d409d96b221545b68c9915462b3c51f8c6d07be294c2c885590ace14142b7856910de2ed45e386370bea204c29383cd11461fdc23787cb187a30cc61a83350139149e5ac88550b7214cc5c08b8313ca278c3f785270c89238e0e1884a8ce71744339825291bf063c36848db88ee06142d348d98ada2a9246bc75d0f190016002852c895b02dc08d80c309591ba63e88175010e0c12335c6210d2e081c0ff86e889eb2ae427a8aba878319ac26a404b80960f0246ac17b02e6062c427418182720602469c46f18a5228617981e31141233e0ab81e88e931a943a48272919b0544239480797022e0c40b880683871cc40e1456f96b215bc42a48cb88fa1c0a3c2c84f14a61bb42264591947e213c52986ed0b2102760bd809c8bcf12bc19942b790de179c3c242b181160cca105cb75117907f65e78bd105620adc431409d807602720c9c193077d03ce10581fc81e303cc078825d117e1f9a464cadb0715231e048825d1181231662d876b18b9230e537886a9183023c2f188bf83d21942250c4a1075d22f65c5886e917700ec3e448b784f214b245ac3270ca9164629f8486875f16441d745718aba1ec42aa85bf0ae122ce3fe88130d1922be2438a98915b121c2ac4845908a16e2455c5670a0a15a441085b891532d8c5ba48798ab20f1a42fcb8b10de2eba0e1c4dd1109065654c81c28327064c0ca83c083872a8c3ef8aad10bd01b6150829d038601b22b0cad70685087e4de884b109a274c3b88560843b087442a41a7838e069a06dc3fd01b60a8210ec21f10f20872258c4b10a091a3631f87c10d1a0b9a453c3b1109d229662d845318b9228e5d88bc308ea2f620c0c181022904662d385a5030a0462450c25f05ba022c168489f845a139625f84e4913b022c2758884913315a42dc48958b1e164411645778966219a2a1c8511022150a0b1cab902c62aea232c84d0ea2130c288446388ca118c2bb44fd88d2146c27e441184be1042449c18f0fa122362ab85149117137442648878c0e1612442c65b11071d3c394488190a212ac16f42d790220b5a29cc4290a7121fe42c84030ca221f618283da8c5f181c3b3862e90ef181c31742b5857208bc5e782b517a121d6395872e90e7066c397484790ae183442341fd83fa1a5a2ccc6070b31191e35a8646830f11fc381417782ee061c0b941198186046234bc69711921a6a438c8110e1d216e0bb818902e51c762c8871c900f1aac12947eb82ee06240b746a98d7e1d2c39440b190aa0b4c431821f01620b42344c5c10b7e1a9435482528bf717ec232448d91e2102e39886bf09ba1d3439443d3891a1a22185c40b08de0c2c1e988068f97102c185475790b612343ab42e788160b9a01fc85b091a1f2c3f5803e8b731f2c2dc439d90b612343f5839c8947123442d84a28c631f2c31844718f9611c2164c48d059114d63e5848d10b61fac29a433190b612341984561891a216c2b0444d891a216c2264533891a1f2c42d85328a8b12342a244b1891a216c258477f891a216c3bf4399891a216c1cc4381891a0e02159c48d0565121e42d8486874f216c24683a68c0b216c302400b90b6002c5448aa08bcb1f2c42d848d0fd61792151c40b05451196205846490df1f2c5d0486d90b62a1a435c85b150921a63e58ba290cf1d44430c47f0d2119fe2df867e878b216c3e5848d078a16e4301853288a71dac13a87528857030c21588f908a5217e5628a8f0ab1217640d81148e8b10ec3a245658ab20bde2b28342822722a410a409d8736044a034c7dd0f190136034804d0139002617b800882bf214c06a815e80f301f403c811a8c07179c5b6440b9956102c65644ed90b62a1c301414f956613b20a1c14f0286024a0eec1f303b9058e2e2816310a5216e53d815314f9173e4298aa51562173a41cc85910720f6a424c043045d19763e08c528caf195c32e822c8fab0b943ea484790ae1ebc2c248458ad20f1e2b38504853f16ec1e34161853e220415041179572058455d40c18182045a421c9e513c614c42978864908308b426085a0907f123442689d30ee20e0241ec689091b1234426481595322ab440a4473880e11ca41dc77316f120e645b83e0906f130c37c48298bc60bcc124478d91e21f4a2dbc64d039a1e3216dc64d0b6d0b4e16982da904f2e041308b82904b2e3c29e8b811706205c5b086ab0b9a208e1a18ac315ad20865c086451705207603d822e8dff1bfc3fb460f8e6220722b7c5630c1d076e2b781da80bf0a0402f8288903b12ac37443438fd60d0a282c7eb0a090e2e3f5838a8c231fac30843158fd60c521e2c7eb0789) (ReplayFast.packedGroup 6 0x62c4274193883e02d4417826c82e7063c22441498052213442580b5083e214419c817306420c7418f8833029105ce0b9883104d905ce425884d10a22044261875104da2014401870f0326187c185414990a212ac408884f109a178c0b885ab031e06140a4851508fe153c0b9430b8dfa1be20c9c4ab109a130c2638539109a1d44385847d031e064c381426d84be13f20b9c22d09660fa205bc3b9109d02d642a8029083e20cc478856f007605ec317874b016a0c8418e8309063e12bc05b815302a2055c182885110a61f9c12b88110dd2063c426884f091a130c19d8121024e08b43e487cf0a9e206c106866901461ae432985670b4902de419831f063a12bc0bd85ab109d02d601485950e962db451f883d0a9620cc2b7817b10aa00ec567882f193223c45f18b590ad631b420f82ff05f6002c42689d3091a26fc05b815302a205544288a8d10a62a8c408856d1536213c3058ab10dda0eac1db80e9072a2b1c46188c9152e1dcc55687df16f21584315882516c212845ba817309d6021c44e84af14a616442ac83c70ad2149c06d8bb1090e2f2431a8bdd10260f342cc830b0fee2f64373823708061adc32985b5019601e40f783ef016a17920b9c17b10aa00ec13640b78052107c2b7883302f6169c426874b11e218bc419817b10aa00ec261884f01d205cc0c7812109c21f24061881b0b5602dc42884eb113a204419d87e9035e11fc11684cf0b1e12b433486e30a6d169e4298597109d166642688530986207c314868b057a1be431d84288b2f03a43b1426d880609b22cac3b9109d15de24689be8adf00a4425848d1099159e426852d0cfe11f41c845378cfe169205ac9e5016a278a299c6590b311416428859705ad13f620183da89f322f406d88170ad217341e344ed90a22a342b6887889bf2f245ee44db8fce05d225fcc5b0f263172136c84b05ca09b4050827d07bd12e617286fa8027004c00785b685b7055400982da820700440078102875318441d44315862a0ea2251c6110c4d0e5618a862685470a8c1ca44a190d218c2243c869176911ce4348bb2865b0cb443642fb85f621b21c5cadd07151156538886a8857078c4144119859604621f6c4fd10950fa6360887687a71f5442a43bf88e62162127c0e1049d0e3e0ce876c81cb03943994343860e03b41c7872486771b242504339893a1c72198c42b10ad031606180c4832b065428240af90ce227a002c9e513c6001405742d785ae2142195c77f0a090c460ad805702b90bbe06184e085cf2b0c17b409d813a205216fc4a306850b4e3a5868a84df18a42bb42658972135a0e1c4bf08a9069e243854c832b2a343bf419389be05c20b7c1e1034d048e478872881e30c441e440df8d4221aa06dcb8d10dd00a6419802881631074450409d91b22b0a03fc1cf0655012e4278a530dda0f12024c1e90e1100a6014882f10b100a60588029009210740a8831d063e178c0b8818b109d012620e825f105e1d82014c84d0052215405881c304be0eec024802910a602c40e1885504be0eec025815502ae230407881e90ca21d3c182870908ba01fc0e7865b0d2101fe42a80b104be0554460815703d203c432883050e1200d412b815310a212ac38e841d013a100c42783ab076e1fac093812306b205bc35d817d00fe0bbc342886310ae0dd40658811099e16d428a82df0f0e08b440d888680ff097c16880db05a5012e01480b1083a097c201882f07b50126425808b02f60b7401d80a3009605540ab80f103d205d432885950f9e037c093804880971074425808b02f616ac427404980fe064a014c84d063a02c418f85e310aa070c20e809d18920eec01488510612215c408831d063e178c190885510a610741dd84ab0e3a01240a98157060a1f9c0f482570e621d3c384845d109e049c35d86d30a2a153c259822d0d2a186c27c81da80931dc4428830918660cf462d8a3f05fe0bec276886d151a2a6c3048acf062a214c2b68aa315622b1c56d838b07522d643b98b6d16f218ac20e8bbb18da294c4e9863d109e1a8429f86ed01d221ac24382b1152e06542a689bd15ae20941988533068621a45b1856f0c6221bc5da88a3178e18dc2fa83a3079218fc3e08c5318ca0b9c4178c988053212c0bd82dd0076028c1328157060a1f9c0f4826f0dd2165422e802901be049c1df804b0091099620e831d063e178c0bd85ab109d070e1dc884e816302c40a8884f01d2062c20f87d11096070c42640b1947e0bfc17d84ed10da2a3454d8609159e0c5442888530ada2a8c5588ac715b60e2c1d48b590ee602c45b68b790c5609941e986a110d62a5c556882510d218c43ef8ad706862d844df809d17c62eec636884f14a616443768559109a274c2b385050ade15a44378527176a228c5e387f70c6e17d440983cd083e0c2c4178c98866b27944f188b7015d09960e1884c817f14cc2dc89e513c61fbc5c08b830a6e1912058c3b9109d027604e80b10692107412f882f0ec102c604e81510162107c05f826504c61f9c46a40bf8692027420f882f0ec102c642681c31095027604e88550162022c20e8349109e03a43698127105e0cda058c851109612ac42a809d083a097c4298345069202c4429884b10aa02741a483bb017e0ee442740bf90a22044255884d083a097c201873109ba20bc3a7865b07b6)) (q (ReplayFast.packedGroup 6 0x992142c66505f108f611e885480cb0194142406f80de214a2e6c66b022913e65ba8163917a13e45c1411782c6045a111c69104461a62219c403086511b6201846c822f15b42e688530006045c11744d190ae1d743f1427784ee224c26846d78952135a03ec07d109118de04380330c6d04c6427813110f604ca244c36d09121e32311c4c30721149e20c852689cb05444288a8d09c9102611686231081037607488ba81b3102400182c28103020406c80dd10c506fe0df80cf045d1b4e33f88508acb214c551856d0ac91b363f687f30d4919ee42c8305029119a61c9842301d911ee42b85570fba19a222fc45f08f60be22a1c6c703dd1436426818f0316150c2864659869a04a227cc8bd09f21aac5c045d58fee11d45ec40b58cb202d20a4c85902920f822a4c45d0e7e1a42200c3fd080101b6203806c81db03b4392448b833e06740c9884c87cf106c1f3432d830a17540b642ff865a299417d82ff147e225c533441590962154172874084a3094436c43998916213a16fc2df10a1097612e841481df03bc2a4409d8732027231bc0110c6d16de1cc867a84df038413743e38b6e213a121c24310950dce0f283728617022c18542db90b20f8c1ed400f801e0b6a161c2c3179d05de0a881768d93007400c809a8d8f008c00f809a8d83213c07485a28d7709e420445398a72212a353c1af04a506fe098802b103906a60d481be850306ec14042c397a20ae416145a190a220243874567808a04b22adc5bf0acd15262ad854884df1fc4137448b891604c402285a08d4306ec143402b826200ac094412b912204aa142c2ab05091a7601d88548d2f0e4c45d4135844e1de402381348d13092c0d682868d0b073c314829a8cf702742b046718f22073c1b58358807b00f421d466b8c9e12e213bc8530bda13420ebc1d703ba094a04fc27704fa027a328c84b05ca0172322c0e9109d136e257817102ae136a248c17b092118f611384430c6f1de440542838f520a0a29ec5ff109e294c52d853c8c632a5c2e78ab30dad136e0bd84da8c5f21442ee888c8c4f1d2c32d86290d2101a61628068813b20f42ff8a5b11862a641d3809d10a1187e09d81c48697213432a853308fa0d2a16fc44d05bd0cae552832a82970c643d1409b94ca299c427814b0135184611882188b7310ec3ca429d853a103434845b78276011424540c18876193c060438987260e22037c06f02b5154e42b87dd0eba154a2d6c4710c65169e20782528b430334117455390ae154c3d884d48b33062433d452f93ca14bc4f145958c0e1f8a2a1c4c310a511462558542828b215c32a8589108e114204dc145045d025604d809486eb0dd41b88862812b02541ab41418282218a2b7c1cf0b4103e608080f88a7b1bb446145398ce2018c253842e8a6f1fd462d447988f208b2200c40110c514ce3d587ad1169149e20080088a2f1174286415b90a6101406a815a8a0b214c202877686e70e4c1b940138806004a07cc0f9044d0b5e5468a9705ae214227ecac30715105645f822687071704280424380760b74051421f8b5a214a014c833005100de00d8019003a00da0b9cb8f094102fe10f8089878e15b442840298112214c42880290d8e107c42c40298706107c28b8028811321540448723159e213c3768a3f107a152c4618aa30112164440a8561082a2d8c1dc8b6d16ea214c17f82fb153a2ac436b88c90efa14f4005860907522dec31584a1151a1564428856d14a61b1c64c86bf17761b2c27e8c6d17c62d642b480db090e2f1c31b85f510260f34299848518661f043e58c3d0fee228c2dc8b811706205c3558243114a1414624817302a602fc42885b917062e0435588170cfe20442b68a8d01d22b3c3768a3f02f621344e98527137e12ac38785a503de030c29b40bf909626f44e980be8a6f04dc2704533890a215a282cb6d16ea14f45bd862b09422eec5ac84f9090e11d45e386330bea22ca216c08b0da502260448857105e10b227ec3b1109d06de0db870289db1a9c34444e5952e1f7a259c7f70ad22f642dc85d8811302243ff442d90b20c242018270882b2a8c276885287d312dc23542f78e620cda16fc2f711b20b7a1e4cbd907910f762f1844687b3228c1e44187830e08b21cac69d0a290dbe3be8b78869f1e5c23b430b89d60c2a19bc4dd11050c2e36687288113229c04442d78a9a0272151c2a306dd09b6387887483871f7c2b0419393ca14b44f14173869e0d241ed414991720f72044c833011102d63b383e8815f0acc29f408990aa02d4057841f0292055c0aa81e9011600ec42780e90da6049c04487cf085a1934328414982f6022c2d5884e816f2e3c23940af815e054c42580b510aa00a420f815702aa21440f484ab109a070c42780e902920c7432685e304ae1c2409386d1016d052601480af1096107c05a884f01d2054c42681c310aa05540ab81e910a205cc1ec8533118e05220b9c029015e2144425841f016a213442780e902a6070c255885502aa055c0f4825f118e0cdc43f812704ae1aec05b41498ca20c1412b8709045a049c3688880816f0b5c259862f045902be42580b500520eec20f80b7109a1d440a488510956064c41885d509ca141442784b3111e18bc057822d0ef6095c136864d0dee05cc20a41938292214c05a841f03260c7418f85e302e2) (q (ReplayFast.packedGroup 6 0x1a165b68700853b1a1414e45cd90ba12b215bcb6316ea0ada011c03b0b99008601180210db106860b48199100d006e0cf81a1100d006600c801b0db116fe5ac84728b730cec1f2822c853f0b940a98821100e01942df83f909fd0a262dc81b5013503065d38475053d00de12682e500760e6c1448037018107460e885a48917294c4df853f009622b43f7848b115508f64df884b117a058c5c08b83115a08f435583350a890fa62e083e88d1b204c64c868c8e970c6433447478392174a282c4a90b8214123a0c57104a51a0e3418aac8e670c843b282da8e5314b4288462d8a461442024c0490c9901ae0e4862c801f01ac007468f81b62eba1ccca5b0731189e55286268d071bb44574353849e176c37683528a0319fc280420b8d061a3c105471d897a087a378c3530ada13f21a9c8af06a5140628082528a8722f424342818aca0fe4140438b96c208fa105cb830415045e0f7811686a72a945568353071508fe5ac823e88e72d84239423f840613e437888ac84072d6442a8b7509f222f42a188ac828f2f3c5e88099058e0afc0a3405f970208fc36c82030d3e017a313c8af0c4d1c3e45781a68e1703541dc812a84172db4105470988060c242da44738a9a11ca1a9ca8d11590a260dc83f105110d461a883530255193e42780e90c9e120a382c833159d1416428881105d20b2c28285a48e03142c1e38b5910aa22642a183c4822f045c4224627955a195a27bc62503610d9e3f8862681670c241b3405b8a4202cc42540458276011402d43fd87fa0fac1ef43e7849a0f9a052c06709ee02922f6c3f910121a722b1c0fd0e490d6e5b18562860f063c2f6816a820307c4080830686af0d5c45c835a85ab185c16a87288b230fe42c846f998b61eec62e46d9904e215235dc1730c061282239c0b708e6180e3018b748ba703bc113421b90aa08cc10d416d830a174c0b6469190ae155c40787e50df112ee162812e88ab12ec22a8a530a7d04ae095884e8caf2a3432b88508cbf22b452980ae8caf208c2a4856d154a22b2282c1850a0913ce41c83db10ae0c8427943e187f220241f042a7854e213a31bc84d13a61dc42a243998dda230a153c2ab054e0e62300c6ed115913160da84c503bd17fe070865710c1176e29e85ce89db13b433f456990a212ac408862e85670acc22a8a53015d159e2b488ae887f181421f4315801614f430480eb06291586005853d0c12173c18a42c9849e0b22239cb9108e5121e5c8848689432e442504559971e121a16bc77d05ad15363be8b7a8a971dcc16b438b958a0e2a2a4cac50ac10bfe17f8a9a85f70bec54d453d85f62a72005c2fb001514c63ab854c8a171d5c2ac45098eae2a6225dc83d0a95104641e85fe85670acc2a544098c0208b200ac015082105660ac8708860f0c1c2b34047808e152216fc6570811027604e82de88a3114442844358c4210d202bc05710a5128e3f888d68867093421940ef83ce18da073c15901dd034e07380d2876312ec35d42e38762212a0bec2e302f909be071826e887f182421f431591920c5221fc43f062911362268a5305fd11360058a8d15361824251844d0c61092e32f824a889b20f429e424f856617fa125c47f049d03b618c80ec81d7214c551856d0db1025e12580ea812b025c04a8214861b01bc32640d381a60c32195c44d065511ae5b68b75056d0bae4f2853113c5029642582eb01490cae044832a83e7142c2848690800f176c0034057909e062c0a880fd00ad07660ec81f308d516e612685b88d8721f442c41b183621a4235dc4a90b821c0426b45698dda213a15bc2b71179036e45e80db0c0615a20c1c2ed03061b0a0d5c84b076206ac218462d844e00d431e462b8eba13ca2cfc81f106d16464048148898b0b0415d87048763167c2624057909e214c1d8805689f721442ee84fa85070f541e58282825704ac094448191ea0cda21fc6311191014602884d4819b213c07480cc882f1de43c440d1802e004442c831d01a10abe053837a81331aec1614057909e120421f809900ad05f60be8417073e0aba16bc62b0c5a180c5bc40df93a60acc06f859105ad1c263a786250cae1a4229fc83d0a7d0076011801d0b71139656784e50ac11bf652d88c28ccb13941c545658cca215a16bc851151a0b5c0a885648cdf024c3ca43d390aa07c41e9441382a2165a150c86306ea104a14dc2a105361034337445b9096131c22d46fb86421d7c3b046f98f36215a009c3b90025187642c8403061209c2300c61d0c02210237bc7310d511b665588ac68d3b2164201824d07bd12163da87b910c90bc642c824d09090a9642c8151094d058617882a502c119660b486588ceb215404284af084606b433a4659833221ca1a4c3490cb111b623688588b0b216420182da826321643b088b105b503ae0e380ea819b033409b81308a0b030c0884411835a09720dfc41110b1044e34e881b0226215202bc85301aa00ac282815b00ae06fa198c03902760452180c3310602161440d81108cd719ac42741b183621a6a335c3b90251044e089866a894f216420282da84cb129c132466b90361a7410b451f909a147c3a385108ccb161446e858a8107155c2c140278106009c113443b88760a0a219c3f10865159e1c68724828f051c431439982860e6217cc84f0276159a132c5190e02) (ReplayFast.packedGroup 6 0x1d1c0bd80b1010615d42b9808d09d612bc3e380010d6e08b43df84bd096a1432046c89b058a15cc2ba82f102aa055c3a3884d0e9e215c2ab87dd0bda162423d87e302a2214c0a98663011a0544429874f0cb6155c0a9800103ee0c1401981d70f8e06c2046c73d045a048c25e83af014a0764394408391360bc4126840305ca215c2f687e30376155c3ee858902a2214c0aa8153109a05ec14f808309ce12f41d7833901f212d414382ab0f261adc257852f0609020e426874f0cb6226c17888570aae1f742f68589049a0544429815502a6100c3e9850307761fcc415808309d612bc00086b70daa1eec06b849f052e08b2041cba7106605540ab874711360bc4058824d080616d41fe8b59089a2b3c0a88a8d10ae1f7452982ff01d6232415f84710cb61f4c3f9850318da054c2ab85ed08f616240bd8b6d109a1d3c3f183ef17c630cc4298c49011a00040fb83050ef200cc0bc866302ea06444e98241049e075c0cc858d08fa1bf434c816909ca06f434085070366020c26184390df21822046c89b05e2215c3ee865b0fa61fcc0a985570bda16240bd824d080616d41f783fd0162213416c873b0e32151c06b808c85b3226c17888570bda11ec3f180b1049a100c30982fd0e861f7441581530aae16240bd884d0e9e196c0a88853024603a433180b9047a08b4073872f04a60a3c20a429f82ae055444d874a852f11fc11e85230e05075e0eb867f0bba096c2d2428f88fa14ac381423d84ae117c36187530d6d0236426833706161d3c2f6855702a2214c0ab889b08061f4c28183bb0daa1114182877906e21eec28f808d0b320a3421c42218bf230f41518c4f0932319c2fb41d1896e18b2067c55702a2214c0a9884d097a07040bd85a50cc606bc36940b18162215205dc7590c1502e62e081d081630b64419808b11360bc442b85571866093423a8ba702a2214c2b68a8d154617ec0ab81551892213456780b103d20b445b6874f13a6093c17d80eb11920ea415f847101720c8418c83cb063a193463680650ef200cc0178a530f9e231422e822102ae193412b83cb06320c8432d88570fba155c126815110a6213414b828f0f2a0a0c0dd81b500ce162c11787170ed6033c16f83570ae602ea110cbbb0c6608840c78127024a047c53286fd09ca16fc35183a30c7e17e415184990bee319432e83c917862ebc15b83c7115a0dd4406880f05ea15fc5ac89d316c22dd445e823d053e1374287437590ae1f742ab87e30b1206ec3b583b305160d5a17ac7dd14a6196c4e987d30a061fcc39388430e06151428e89be844320cc44d842c81770eec3e940b99066055444d81570116093416882f505b207a405482f110ae1f742ab84030d7a16d41fe86c30bda1de41f7803302f21f3c431876d01720dd405d82210a251db638f842c844306ec110476388da058c3b0cc6d0bed1a8603386a088f3138c23c47518e6e138c1b68478857b214c2ae82bd02a609da24bcc65092d0ac620e82b08e6b17ac2f788648787215c3b383c28e13139c07c81a50e69156e61986ea89eb0fec2da80cb06b1058e27a8708804322f401081628597096c2f9855b0b49028e2b48811109a130c3a882e50cc6028c35c855b059514863f8875d00d2107c3e8451f8066096c28a450d84a618ec29442eb93a60bac2a289bf09ba147a055c55b0145028605080ab09ba148423244e98ea213a423f850c8e2f1b3c1d744798e7611e2168c2dd05a11c2e06b83bb06b90b460f482d081ef03dc0aa87d08c130dbc5b0870116ea1ff445e863f05e618222acc7fb0ab11aee35d87fa85830f7c197835885770aec16088628baf18fc3204463986a118a0a3c3c90bad05060a380030281180e2fc86028e13126415142c98dda0b22231cc3d08c51a3631986a30ffa1a32320c5f90c173194301c603054518262fc88130bae0a8a302c7d70931180e2fb84988baf1f6c24c4463986a215c2fe85d70bee12641518291089e17fa163cc3d0bf90afe5ac854a82832f3c5e882c3058e0afc0a043ad97b20eb201fc03f08c511be2378c548bff1f0432045fd8f8231522fdc6050c15002e00586088bf332642fc44f5993217f224ccc990bf503e603384988023004400680f90fe2206401643e3888613d2140c4d505010a761f1884e802f1e8414e400f801e216200ac017002914c638b8856844f089c42743e987d2214a1fec24d07f91426384885882b31c2c42740e381c617fa0a6c14d02b10e9e19a83a683c30cd4298409783c2025a077c00d01dd0cd622a850885930b244614163917a058c00d83350c051d7e2388634822f0ddc3de8379022d1d5e0b18a8d11591c5e30687bd0a2517d629b86f90f1e13ba2f8c54f0b490a06140858881a7055406943e3877203a41f1452f8066096a27ac0970ba502b605685f080ab01542f8448585561e4a220c85705d614bc24280048877117422043c189ea0f1a181c8571022211c32a83c0803f00644108807003e1c5c1fc843a844f004c42983030316054418e871100de089a179cbbb0be90926067807906ad078e17981e3049117d62fa8559178d1c065dd84750c65180e1c086008ab3156430184868d572a945b68bbb0c4e22b45b084f916ea121c5e385f4806f03a40bd80368aab316c62e8537097e1eec2e084a9096e15e426bc52309ad12162aa84850a25))))) (q (q (q (ReplayFast.packedGroup 6 0x54442981551136054c201884d00aa010c19d88110b7a014c19087670eca1da4267847904ae1d4c1fb80e080a720cc0a88853008615a44df8153102216f42ab85a9109a0cec3ee8a8d00b20bec075856d154617ec56788c90752055c0aa889b0806312403f830906320f5418e864d18660f0c23d8c6d0f1a12bc3bc885516b2095c019817b0ba6152c1168a5313a62db407383990fe620ec0c9880709ca20ac23a854502e62d840518601047e0bcc5dd8701078e0e8c44c8bb117860f2432e8643011a316c2aa833f00a502361eb864080ff054c0a88853008620442de884d067601543ee8557080601fc1dc81cd06be20041b58753078611e203fc8551066155c02a804302a2214c426833b102205ec3a7865b02a616f43ee8403014a100c1b5878300fe02341ac40a5878602943df87b70f761d4c23e84790a8e035c05981cf06aa052c06740a582ae055444d815308061adc25783050ef21ba412b871f045a19242a3878d01ae0292070c6b70d85033e1dd878c81671f742ab81b10d321fcc0de8507036610e42c140a587761112046c6c50add010e02183210eca00f2021c82f007a010c0aa8157063a174c42a404390aa1f7401e831910561e343f9884d0e9e01541098157063a0554257864d079602c45f1824d0aae0544429815305ca00cc0bd8043037608043c0879504fe075c1568067033205a423e85a50b861b3419385070b3a1c6438140439066226c1788c3308ea2e9c5678151151a016417d80eb1192214c2b68aa30bf60ea415f84710632294c0ab831d0ef20e6427285bf0c6a1ff44268155095e198c12683cb05ca019432680330e9e2db43c68213077631b42ab8c49044a210c0218c5b0c7e17e415184990bee319432e88130d46137c5dd8baf0986274c5ac8b61047e082c2a28449137d010e1a087930ed607440208755008604ba02ac82f00aa2044419815110a6213419d87dd0aae055c0aa889b02a6100c04683210ece1da426784790e76095c1fb86c303961adc16085310a2619fc0dd85a50dbe1b8c12b885504ba2212046c15302a2214c2de85690fba055c0aa889b080613543c8885501661834303817b00fe0da4197836306ca142413183f7095e1de43748257006608b40738253000608bc02e82e105da166203fc3091136054c20186b7060a095c080822d0f1a1c2c2a34055905e055c0aa803d063a01542e9885480ab21545d3883302a22a3401e83190642226c17888570fba294c17f80eb10a615b455185fb159e23241d482bf08e21e343f687f3109a2db412683cb0aca06ec00e87950556026c2ab8589101e203462e8157063a1de40aa84af18da02c45f18c3308ea054c62482e50502019c0bd866313a6093c37e84e50b7e18d43fe863f0bf20a8c24c85f718ca197440986a309be2eec5d784c3056e0f1c45682eb0d9a015202cc9d3049d015621c82e8807b020c3e68855007a196c426889b05e2215c04187670ed21cec12684030b6a055c0aa874702f6016402a87c501e50166426874f0cb6226c17888570ece1da439d85ed0aae09340a8885302a6100c267847f047a17042d281d50e050156426815110a612f4070874f0bda155c0aa81530806016426081c107ea169431785df0b861704369847d00aa12bc09187030d6e17bc3db832680ab0b942f68557049a100c04681cb00aa1ada02cc84d02a2214c25e82e502aa054c20180f9096a016425786b7090a1a2202cc84d02a2214c25e85ed0aae09340a98403011a072c35b81ad06f2016201ec85511360bc442b85ed0aae1f74289884d0e9e196c041815702aa1d1c01e81ff03f61f1434d403d909a0544429815311360bc442b85ed0106155c3ee851302f605540ab874705ca029425e80e103761d3c32d87670ed21cec12686130c2a0bf40cb8743007a059c06784c1038201fc2d286d308fa18ec34c40cf897a1d3c32d87670ed21cec185833901f220ac3e28415050e083c34a845d0c9d00f60aa81570e8e21343a7889b05e2215c04187670ed21cec2f680b1049a05444298153007a03a4067403d8e9e196c01e8885067212d413c882b0f8a094c20a847d0d5a1a52052c74f0cb6215c3b387690e761f742ab84cf08f2092c23f80a503fe07ec34c40a58c2619fc30c85a5074a0ca40ea870280b300f425a840d0e9a01643c9408390aa21343a7889b05e2215c2f687e30aae1f742c4847b049a100c2da815110a605540a9808303f20694162857306da1cf425e81c1019e0fd42d284af0bbe170c36986b708fa06bc3db80a4834b226c17888570bda1f8c04181f9109a100c0a9815110a609342ab847b0fba162432d874f02aa16d40d284eb095e0c6c35b87d30a061eec1dd87f310561b5406b849f052e08b40e083f50b4a10e414786d2834b2134201815302a2214c126889b05e2215c2ab85ed0b121d3c172817b034a139c25e86cf038202342d2862f03961adc2e08054834b07e4426840302a60544429824d11360bc442b85570bda16243a7817b0c260a7c17e87d30db60eec390825109861bcc04686d501ae127c2d8823d0981048e42980b903b21a9a01ec4bd034a0ce407c803d050d029638185ef064d015602a8792811b0544429815702a6213418287790066198c0d781d681072134201815110a6226c17888570aae17b423d87dd0b12196c3a7815502ae) (ReplayFast.packedGroup 6 0x11d4426869d0b0a0fbc0ab885516b200ec17283e316c211cc5b686350e9e2dd40108061033205a40cd81a1032622f45d784df0746000c0c8818902ce014c4df80410702180431f83c70bf2226415185d9028d01860108833159e00440bd8413147e274c1598403151a2a5c0e18b61049a003c2c2815707c62db45ba8ba700b214f407588c9062a0b5c238847508e618d4172803b02a61a741f7861d10ae17b41fe8c33189203a44268061032206240b38241117a2ebc26f83a300661d6431f85f9054612642fb8c650cba204c5f181e90152166434f839701b901860108833159e00440bd8413147e274c1598403151a2a5c0e18b61049a003c2c2815707c62db45ba884d0e9e2e9c02c853d01d6232418a82d708e211d4239863502a6187442b85ed18662a8c4298c4901d21bb40ba842d09d62f8c52987fd015e1d5c5d784df1026197432185f9054612642fb8c65114a1d6409d82ef0171014e3a784dd10e9000e001817b0826214c201824d01d205d437484eb0d6e072c0d780790e8900ce42982750b820fa421080d70b4a030c27081210c3d00864198acf002205ec2098a3f13a60acc2018a8d152e070c5b0824d001e16140ab83e316da2dd45d380590a7a03ac464831505ae11c423a84730c6a00ec30e8c3310ae214c2b68aa3189203a4376818f0dd210b452986b717c602bc03c87fd115a1d5c1e38baf09be204c32e86430bf20a8c24c85f718ca319c3778c4f03de014a00ecb6d10662b3c01040118cb6107c4198011031605443e880fb01ee0fdc07f8299080e007441787f109e50046008882f0c39004600e88530022213442b875d0aae20443ee83c309aa1eac3d6833b0ea2051425b87e106da1cdc39d874f006611fc0d187031056149439a403d90a6130c40f82bc80671cdc3f0873b007900464178833049a00440a88299080e062c00e81510a42215c0a8841f107100261de80088023004403f885501de00cc042864c8067213400e807f0642004401987f110ae01a420f807d10aa03bc3ee855710ae0c8412685910c9a1624030879f0f3201c413b407d802205540ab874710a900ce184807e802301fc18c8833003a1fc4046885700fe0c84034865b083e00443e8818f109a1d3c429882d0fba128c415857504e600cc00e87f1011a215c03f832100d2107c008884d049a053422e807d010e0214326407d90aa20cc3e8819105ca215c2ab885302da16ac0bf859108ae134428a81430d4100ce24488950e39004642a801d011a215c32d884d10a620b43ee85570fe201fc190815502ae01f41c3832306fe0c9425783d30066040c0dd80110432011c348858b044a1abc35986b50e6a171a03ec07f02a6196c426874f003a214c416808d10ae1fc4415827300fa055c043864c80fb026c27b817b00f9026e00e884d10a61fc43a7865b105a023442b87dd00fe0c84415827302a621541728069049a028c0008625060a1a6c023809b003a1fc4046885700fe0c84034818f0691026e2e886550aca115c0ff809a8147215c3ee84a30aea155c3f8848900fa0614174806709361954140409b84a6161c2b8408d861201fe417807f02a2107c098407f905e107c2c2807f02aa055c1f1885480d303f4034407f883e2154178801d109a02342c2808709d6215c3ee85570eba214c1268153060a000420183df07f216243d587b10f5a01fa046c58505e2215c3ee8557003a1d74126815308060f7c1fc8589049a0f7c1fc85570cb621343a7801d0fe2214c39b882b105a09cc2d2817b09f6096c01986c300021cec03e80fd0cc617441a540838f5a1eac0e8834a80ff196c3a787f10e6e20ac41682730b4a13fc21c807f093607540c3407f8a0e14a203ec7dd0eba1fc442984a300d20db4331871c8013064400440438d261d8a00ec833003a107c021831f063a12bc0bd85aa80ab19742ff8c650ec5010e417804280a712cc61e4043803a0934201841f07b5010625f80ad09dd00f623f8284803b20bc00e885711360bc2015c1e9015100760a88853109a010c2ba801d06421d94267833b0079007602185730aea1f742ab815110a6100c426801d06762044154836d09c60f0c30380e5061219c200ec855174e20cc5678151151a016417d80eb1192214c2b68aa30bf60ea415f8471003a014c1eb80b117c6055418e84af063231b41848c3302ae19341e5824d08ea010c52982c50aae226c0a98c4905ca00cc03280550dfa13942df86350ffa00ac4198acf02a22a3402c82fb01d6232452986fd09ca16fc01982e5109a1d3c32d824d08ea15cc2ba82c50aae214c0a986a31776130c260807f06da0b7c204878b0f02019c0bd85a50c5e198c055402b9026197432185f9054612642fb8c6518b612fc4628341067a0ddc2e08041005612ec0b2807d084217cc2ee85ae80ff130c12c870880ab093417280650d921b1c144401d80a60f5c0588be3063231b418483cb049a11d45d38a530fba155c4198151151a016417d80eb10a615b455185fb159e23241d4815702aa226c624884d0aca06ec00e8795055a0aac04d86fd09ca0b5c23880550e8e215202ac589101e203462e8c3316da16fc31a87fd0c7e17e415184990bee319432e88130d46137c5dd8baf098620b442a82e50502019c5ac8b6116ea22f45c08b830342208435984ed09ad014e41780828087)) (q (ReplayFast.packedGroup 6 0x13e42ac885500060e840178085001e19a4636803b01d2021c36186b700f20c542a586bb0116005c275882d105601942b6807080eb0ae42b584bf0db21822038c0af115a0f1c6248be310ae204461986bd040a2e0444c8bb109be204c32e8023178600f45dd84410dca1aa2019cbe3033a09d40cf85c103de15543048265076214b404f400396da2d64008840307b6037c42a8833005e0214007866918da05ec01d80e9010e1b0c35b80790b6a032c5678059147e274c1598413062a14f407588c90a9620ec35d816702a63124426874f0116005c275882d105601944298aa30dda0cc445d8111056a04f406280c9018e091c1be803301d2215445d813d02f60cc401d80790196215c172827b0006085422982ae80672d845468be316da215c4088c330ada17ac52980af115a0f1c27c85590066215c053837b0f7e1eec3db842510ca0a341224033970222645d884df102619740118bc3007a2eec00286a90dce194a017c84d106605ec03280e910aa005c42b841310a6198c1998153005e17443f8875d105a1d3c01983a1060620ac0d882730f4a1e9c2d94033909a20cc008817b00ca03a442a803b002e215c408841310a6198c1998153005e17443f8875d105a1d3c45d8111027e030c2b8840f04a611f40d884370f4a1e9c3ce86b108ee16243ec8748805f2db45ac8011106603a419980df159e016451f89d3056605ec20983150a7a03ac464854b10761aec0a98491109a214c331801700ca215c40888550076100c019824d01d20ccc0aa885502ae19a4636840301be054c0bd841310a6198c24881791866215c01d8b590b6a01d420185b5007605ec07482dd03d200ac0388115073e0e5c017859880eb01d41cb839f080616d462481530322198c0bc807f08060fac2da407f8f8609040468c5b18ba12fc3de807e811b2db45f1860904fa028203ac19110ae00ec0bd80e9066222ec03a8111027a048408e80c5038a0d7406380cb06fa1f0c266807f806e0172038c121023e047436a87ce80cb100c138405f89be00f4409865d004500f65e185e50aee2eea01bc74f09ba09b2017c4f50196072c38f87ce804718d43fc87fd187a190c6278c670c05008608e859a802f196c417841f007a017c42680211066093400880e910aa05ec2098853105a0c8401b885705ca00ec0be817909220ccc331819102a605540ab83cb07a21744011881b072e00bc049866f101e14ec0dd82090c7a15943e7853308ba1cfc3f8839106ce005a02fc085010e193200bc071002d00f603f841f10aa0b94126803d18da19d40aa846c807b21541268087007a025c20186c2807b022c5f1803d02ce161201ecb5910662b3c008817b082628fc4e982b3151a2a5c0e18b6116da2dd442a803718662e9c22680590a7a03ac464854b08e211d423986350ffa2a8c0108857092a1bb401e808d17761a8c40985ff0bf20a8c24c85f718ca17f461e87f917862ebc3ab8a53015d00f6419801101d205ec3748b59159e104c51f89d305662a3454b81c316c22db45ba8855006e30cc5d3844d00b214f407588c90a9611c423a84730c6a1ff41fe802110ae125401d817d013620cc00880e902f61ba45b68855006e30cc5d38b59089a2b3c02c8a3f13a60acc29e841301d623242a5847108ea2a3454b81c308e618d43fe8b611546008442b849505ca0934376884d06ce00f422e8a53015e080c5d784df102617fc2fc82a3093217dc63285fd187a120c35e87f9026e017c032409b97761a8c40985ff0d7a17e415184990bee31942fe8c3d0ff22f0c5d788bd170209041028180811b2db4419801110aa00dc6198ba716b211345678059147e274c159853d02f6104c07588c90a9611c423a8a97038611cc31a87fd16c22a8c0108857092a03a4376884d06ce00f422e8a53015e080c5d784df102617fc2fc82a3093217dc63285fd187a0edc3fc868703de019203fc41f174e21545ac844d10662b3c02c8011147e274c159853d0922062c07588c90a9611c41fe817d01d205e40c88241004200dc42b849518660b9401d824d08ea05ec37685ab151a05540ab80df006216fc5b08b6d0c6a2dd445e8baf09be01941d183c90bfe1a7403f802b17c61fe461e846f18ca058c2fb874b18d901fe34f8863072e045203ec5d110a6215c3ae836705a6207c23e86550ce607fc180407798da1902034c18f0a2d0196429856d1546176444c865f078d018639a80828043107c32d8020808f12bc189404187ae0c7c18e85e6806303a41f1809701de02141894021905e0082017c24d01d205ec0118397007605f40bc8491032219bc04981bb097212b2010c403049a003c010846d02ae1d2c42a4021974e20cc5678059002228fc4e982b30a7a05ec20980eb11920c542018a8d152e070c16b84710c3a30cc42b824d001e214c62480e9109a31b40108321063a136c2f384af0626063c0c8818902a6055c1e5803110aa2d640be82e500461d1c032881b072e2db4049866f0e9e0a0c25c81bb036a0824108806709c215942e687cf005e2e043b5880f101a11740938125118a08bc1ab8077039e0a840238223051a02a43f986cd10ca2f8c17481f50c461822010cc6d174e20cc5678059002228fc4e982b30a7a05ec20980eb11920c542018a8d152e070c16b84710c3a30cc42b824d001e214c2b68aa31892) (ReplayFast.packedGroup 6 0x31242f183dd065a2a8c33080110eb20f6402a40a397c60bdc34686dd00a21d62050c41f0129027e37681a680f3294c5dd883317862b3c1e48011079a16ec1d688d300f2190c61982208137164428a40438c7e0f24021401f9096114442a801f100e019c2a840878632021a04bc38d0846158a04ac82f10b1024e5ac838b175d01a642783b90d0e01a42a0408d98b63174377811681170b24427408783ca0e22042c4c90cda0a6a002cb6d0009020e54684b080ff157440f87b10fe21d74389407d894a1dd203cc8d3089e175a03ac84f0dda294c425884d0ee2274c51f8acf137a2a341954051896e0142006c07300722e9c5d78049079a2eec5e184750dfe003430e8c32801b00342314073977611d43514053909a316c62e86ef114a1ef4029818f05f101c64de884b109a274c3b8850a80cb294c019884e80c3113c2ad405f97760302011c03b102631242ec803d11a611d41788c330045017626e884c806300c442640598316057a028c4a50a3219f2026ca8d0c6101265dd847501e1011e2f08578808b193425340418076204c62481490c7e0fc46198042807b17642ea403b88ea137a01cc4750c6900de426874d0ced00ce00e86008063146c465402f90a603540c58405062100ae529832a805300e402240218a6a11d41d6401d937a18dc425400d987a11bc00680230bf2312415184950c09005e15b8bae80232d641e2400d8bfe190c24a8c48800300044178858800b0dbc35d4003905e2162000c65b10aa20cc0bd8001083e104a000c41f000603bc0008005010a1932002c001106603a418e83128007107c000800d0002000c04380850c99000e0088003026e04fc017885710a615c40f78833159e016451f89d3056614f407588c9062a0afc5b6884d002e0004074802116b220ec0b98005105e125409d82b517c62044619856d154600ec0bd86ed0cc60ccc546815301be294c03e8b61015e1c0410188ad0ffa0bcc1e38813113217fc5d8803d0ff230f42378c6502c617dc18c8c6c801b0c7c0088003027604dc15a884d106603a43a78acf00b228fc4e982b30a7a03ac4648315057e2db40108be3002e00bc42b8c3310a615b4551803b000205ec3768c4908060c6418e804118da12bc02385e70dd2198c006815301be047c546836f0d76294c3e780af115a0f1c5b1846b0ab22d6400e856d151a02bc45683c717c62044102820d17021ae444c86531762001402f401d80521374205865917760072014c11d024200ec0bd82e50ca20254325401d914a1a32001c84d10660044074874f159e016451f89d3056614f407588c9062a0afc5b6802117c6005c0178857102230cc551885300760004190817b0d2e045408d85cd18da0e841cf8397018601cc30686070b122d6441d801d105a1fc43d687ab10561d2401484eb0006020c030830311a21c3429286d680531d3c429817b0cc60ccc04181530e76087c2af834f03e500764268833002203a43a78b6d002e20442b6803b0002274c0bd86ed147e2b3c624831d008212bc2f386e902f2198c0a980df032207f4546803716c21aec24589bf16ea00742ac8bb109be204c32e802317862eec26182ca8043005c0178833002203a401d8001064205ec426841d0116097c21682b105ba05e4010819102a605540ab83cb00561ae416881e9030600a408f80488053214c33188571022045408d85cd07420e5c06181bb0c1a16242d28029043a00dc2e085c500a2090c1508647009a0a2c124402f86120002010c3d1079e16aa000c41f0cb620bc0328857005e1d744268833002203a442a817b0826214c416800101de005c408803b0e9e008407488570e9e1d7441680ef007605ec0a9815502ae0c141fb8443038e05bc0d481bb060217343d787b30c9609d432a847d006213ac381882b0a6500c609e813901d200ec0bd84910cc60474090803700ba0b84176840106c100863e885ab031e13ac4158083060206ec01886cb07ee08d4089858901860084270403188060f6a017c83310aa0004009803080030934019884d106605ec209885310aa1d3c01784eb0002000c00b882b105a1fc4139806510ae1d74408815300e20e8418184a90b4a153c2dc80e30f4a1e9c2d8407182a6005c42b8811002200ec0bd80e911760444282813f018615c42d3403388060f6a001c47d036e10da000c24d08063124419802f01162f8c00880e910aa13ac042808716b22b3c02c8a3f13a60acc29e817b082603ac4648b6d107621343a7801700ca215c4088c3310a60cec18a854b00760f6c361800f02a6037c00086b70cd21aec03c8c6d006601fc03a801110aa000c1d08b6d16b2100c1ed80df106600bc042800f0cd231b40bd803b01d2021c36186b700f22b3c02c8a3f13a60acc20983150a7a03ac464854b10761aec546884d002e13ac416882b00ca214c2b68aa30dda2d845ba808b159e1af45298205170222f42ac807080ff02e40e9854f0e0d00ce42a8011106600bc0428403001e19a4636817b007603a404386c30d6e01e45678059147e274c1598413062a14f407588c916b2152c5b6883b07b6037c35d85b5189221340458017105a20ac5f180651866215c42985eb006601d4008840307b6037c5ac8833159e016451f89d3056614f40bd841301d623245b6883b16c22a3455186ed10a6213452980af115a))) (q (q (ReplayFast.packedGroup 6 0x1ac041870502ce027c05480b700fa217c01d8813079a01dc30e8c32814f02541268095013205241f88c3300a62f8c4de8411109621343b889d3011614f451f807900160e04428884f0dda294c1d386f107522a3404e82d710aa001426e83b9008e130c074874d00d200a42468ba7047220cc567832b013e02dc3af87fd02fa3124201800900b618fc04982a30932028c32e881309be217c1ad8b588137187442b40778076204c002884f077203a4023884d0e9a215404a817d09860264624865d0c86024c15184990146149c02d4053812a21540028099109e004e0e480130855011e04c82f11866212c42a8005008e02540e4884f002610ac5f184751776215c2b48ba7151a26f4208884d0ee2274c045853d10a220cc567843f009a23242b6802310460b5c2d687fd077202bc11c8c49016603a45518065078e027c05b80730e9e204c029403990a2129401c81530135014e018865d00a601da023c099012a2a344de8411109621343b889d3011614f442a800510a220cc567843f0ada28fc03c81e109fa208c16b80b117c60bc46198475177608e4624884f14a61bb4195809f011a1ff40598aa30152150c03988130cba190c04982a30932029c37587f91786011c0258b588167100c4278009077207341268151077e1b040b0869e81630254126840310aa00140e4809903c610ac048831f0d8502be42684dd109501de321807680c3027c05b86a310260f34454885f17861fe4469864301260184151405b909e0ee4425884d09ba316c62e86ef0f7a131c2888431031e17bc2f5845d05f204b4452813903561ce42fa4029909e213406c82c303320be4014818f00b6144204cc41f012900a615c8099046200a2030c499014601840534005815e025400283190b0a055c0aa809506322154334884e815f025420d8004815b11ec28040ab81461262054c09d06562d8c1ce40a798ce1d82052cc650521028e6328760814330f42f4409f96c61532049cc6d0bf102360b98632810f1284319407d894218d203cc335029d01d6457814e80b3036c243405581b62ec2023c8bd1761011602288588087022c1a940418836021a01cc07d10a100de02c8852806700cc4274005905e0012011c08b14a615142b3809f109d00562f1864d0029007e5b689bd0822274c425884d0ee2022c29e8a530a8a159c0a78acf11920dbc2df8559174e0adc2b48074801b0ea415f4005800a187442b40059096213426e874f006200340a9809518da226c0a88aa316da26f420889d30ee2022c29e8a530a8a159c0a78665155a21442b68a8d109e00cc173836f00160ea415f8005004600dc5d385bf10662b3c1e382b7175e00ec01c86ed1096213426e874f006220b40208833159e00dc5d388510ada2a346368b6d0ee2274c04a8c49137a093423a861d18660e8c31f85f9054612642fb8c650cba0f242ec8011147e177403e801f11322d62020c851109a14dc3ac872b00a201f42f585e1089500de42886bf102221c4214860f00a21d6a011c9bd13a6212c42687710116294c2a28567155a21442b68a8d109e00cc1738b6d177620cc23a861d0c662b3c61983c716c60adc17986ed07462db44de89d3109621343b8808b14a615142b38aad10a215b4546884f00660b9c4198acf078e0adc23a8bbb09ba1d3c0188c49004621442b68a8d1096213426e874f00621dc44e98c49137a1cc42b48871147e1a141ec865d0c8617e415184990bee319429b87590e56198402885eb0bde011a011cba7175e012403c865d147e190c2ee85f900fa02ea006c095049a025402a814907e221442c8884f001a03a4049884d105a212c26e874f0062196c42a84030e66008c51f824b0fba18bc41585dd0aae1f8c23d858900ce12940dd825303ba1ed43dc858f0a3a1304381846505aa11740c7864f050d008e23a809500aa05241f88c33137a10444e9884b109a1dc4045853d14a615142b3814f0016213c3768851151a069c37883a9057e00340748093174e11c42b68833159e208c2df803918da2db442a878506560adc5d7803b0746008c5b689bd13a6212c42687710116294c2a28567034e2b3c411832b056e2ebc42780950806003c06884dd0e9e00c462483dd0bc62a8c1838011006e17643ac804280472f8c0118041011a2d62049c84d1096137432d80950dee20cc05a84ab102209540a4827b01260b3c04780910c9a21fa049c25902d60cb4274839480ab107c04a400d88ea2eec4de841113a6212c4268771011614f452985450ace053c0058851109e20cc56788c907520afc636865b09ba1d3c2b680a100aa2e9c2388633012a100c546824d001e1644068861d186600c45b68c490dda03a40d388230b7e01cc1d1800d147e18bc25287590d1a18fc5f1876318ca0f7432e8aa301260122006c9bd0822274c425884d0ee2022c29e8a530a8a159c0a7884f10662b3c4648ba7034e208c2df8bbb00160ea415f84710c662db404a8c4906560adc5d7800d00f22f8c1ee8aa280ab025454689bd0822274c425884d0ee2022c29e8a530a8a159c0a7800b109e20cc56788c907520afc30e8c3308ea09345dd856d09ba1d3c0188b6d18921cc42b48a3f0dda03a419585b716c60adc1b780050ab20bcc31983a301462db44de8a53159e274c425884d0ee216dc19582b7109e0254201800f01a2) (ReplayFast.packedGroup 6 0x9442784dd0e9e00c4417804d159e232400686ed01d2196c3f88b6d08ea2eec416856d10ae30cc24a882b0e361c8c139804f088e2a34551867910460dbc0308a3f00320094426884b09ba196c3a7803110ae1c6c3918061147e2b3c4de841113a61dc4045853d000a213c417804d11922db42b680e9009e2a342238aa30cf2208c1b7882d0fe220ac13984951866002c00686ed08ea2eec5298065003e0f1c03988a9010e0e8c00887a5006e038c5e1804900b217fc5d380930b76016c1d68046803301c41e388a90086021c03983a314a6004401b8bc3009217fc049840300b6126405182c7075a16ec5d384ab102201645ac80e308fe00840e786210f4e006446d808502a60c1a030c84b067200143ae87f10bba18ac1b686610af6186c3a04059800a212c25583e5102216e444a85f0809f213c4178855002b0244047824d0806003c00a404590ae0014425859310120e0c3b7402f90962134125802500522e9c42b8005092a30cc4de89d30ee2022c23a8bbb0ada2b3c5468679104611cc03988130bfe024c151849901460b1c3fc8bc3002e01941e34025906a0092013c857000a212c398853909a90096429884f0316000c0a881710826009442a882f10a605440c583b9080a035401781c9094e013c18f8045004e04d401a813702121842012c005004a196c169836708ba000c427806108320162030c853109e062c0128005000603a41b3845d02a220bc02b405990a6062c074857d10aa05f40a8800501aa00bc1a884830256098432583450989015e1a484a68067104c086810f042d0096012882f10b100964278853004a015c0c58151105e20d4019813080af212c2ee8853000a1fc4417865b10b205441268407106a20ac41683f308b220e4279847b10ae23842ab888b0b121ec4031805508d2094c25284d3085e17242e54055800a20ac425882d00c6196c3f885dd05c6109c38a84a5093a195427b836c804b00944178858804b2154012884f10a605f40c580cd049a03a41dc8159053a0154153822b00d9009602c8acf082228fc22a85db11922d645b6883b00ae2f8c427802510260184529853e80c31bb45678a8d0d5500965ac80570049016641788588057024c051849900b500964178be3109a00ac425885302a2196c42780e903160bdc20f8267004a05c2015cba70c3a2b3c4de8411147e11542ed88c916da20ec23a8bbb0ac2152c42786ed109621343b889d300b21bd40438639000a215c61984950bfe024c02d849901462a34015405b906a0a8a015cc33109621343b889d3159e26f416387f9178600ac347405780ae20bc42c405790a6107442780e9088e0244047882f00b5006e42f80171706006c1e04047858e02aa019c7110619009642c884f000a01bc1a4802500ad00a600287371096215c2a9875d102200cc26c8895008e00a202dc151083a19340df405790b219342c2401796da005a019c59510ad001604a80330632001402b4055876a015202cc3810116189c4198ace80ab06342934053883a0b34048808f0c9a0f6a023c84b0bba0fb2021cb5900b100de5ac80548067213404a8005008e213c4198227137a1044425877113a6022c29e800b0b9e294c00e8043001a214c0a8818b00de00dc0178acf105e2a9400980d51892014c20f858501a2193420b8779004a04a4099833d00f62a3462d86d9006615245b6836f083e16141848c3317c62eec23a808d0ffa18fc04982a30932028c32e881300e6150c37a8b5880a710740294047812a107c04a800510a6213c41780471066014a023c833105e0014429884d109612341528ba717c626f4208877113a6022c29e800b0b9e213c529801d0086011c0068b6d012a05440c5815b01aa10140ae802f154a004c6248855159e2a34019854902fa03a4376817110b6165c2df804f008a009409484830afa0d1c1d583b7067a192c08581410db206d415d8a3f0ebe077c0ca823b00c2020414a814880a70544029826b04d20b3420b40538316054420283db001e0c742f18170808f02540028226805317742ab80ac8027022c3414005905e004c42a8099000a025418c8373109d004e041884d1096011c009848d174e2f8c529801d137a1dc44e9808b082214f442786ed00ea002c029800509861d3426e80e900d221444198acf11920ea412c856d10aa0ee40148095039208e402d815302a213940ab8155060a2a3455182d700d6110c12b831700ca059c26783c70cd6027c06b80b7087a1d7c27184c105aa2d64265835b1866217c3fe807680b7001404c884f01d220cc42a809502fa216c02d83f103720c241cd80d302920b6c11b83ff07f6079c01a821a80b7001404c8047109a130c029884f0e9a212c26e80e900d22144619801317c6294c00e89bd0ee2274c04584110a7a1bb403a800b10662b3c46483a90ada2a34387882305ae21541dc8029091a2e9c11c807d154601941e3809f016e1d7c3fe809502fa3124201800900b618fc04982a30932028c32e881309be217c1ad8b588107187442b407d909e1b0408585968027213c002809910aa004c04a4053813626f4208884b109a1dc44e9808b0a7a28fc03c800b0702214442786ed14a60e9c37883a9151a027416b8855000a13741dc8047098603a43a68069005215b4029848d174e2f8c11c8095014e05440ab81551546)) (q (ReplayFast.packedGroup 5 0x94007884b00121774002873710ae155c41a884d105a1f743ae882b00060934003800b105e19141268857000a215442581c9080600e432a858907f20fcc2f6867b069a079c01a8317005a059c335400b800a000c126884b0eba0964271884d04de01fc204803904a50026004882f0c390026012856d001e212c002800310ae30cc4178835002a2f8c426848d174e003424a877113a6213c546840300120ee423a8acf137a1044045853d147e01e4464800b0752294c37685b705ae215411c832b013e02dc3af87fd01d205f40028b5906b61a3c01d8813003e00f41e28aa302a2062c466841302ee1b0402b83eb0466041c08482290431003623a8005092a2b3c425884d0ee2274c4de8411011614f451f80791192002c1b3884f001a117407486ed14a616dc54685bf06561d7c00b87fd0076204c00f803d00222a8c0a8818b00ad00564788835001e009442b882f10aa000c38d8723004220bc426874d000a000c42584dd10aa213c3458629006201fc2cf820704a621d4330818f002a1b42007c00f105e2162007c835001d004e0f78807026e129408c400f801e20bc30e400f90ae00140078a53003a213c37685570eba1f7442585dd1056213426e8025105a009c5d389bd0822274c3b8808b0a7a20bc026800b159e23241d484951866215400c823908ea2eec2b6802101662f8c5518a8d002622b441183c705ae027c2d680b70ffa01cc40985ff0126016c24c80a3058e1fe45e1885f06b62d62003c8570aae212c2ee84dd000a06640cd84690a36116c213872d0c2e019c14087ab0f5a118439a86a5091e001a010c4030392078c215815500a5003e51f824d137a10444e9884b109a1dc4045853d105e01340058acf11920ea4012801910ae213c3768a530b6e0b5c00284951866215411c8475177615b405981c90806003c551842b017e2a345f1809f015202342a187fd00e6204c2ff809300b6126405182c70ff22f0c01b804b16b1006600c882f0c39006600288570eba30cc00c8be31096213426e80250e9e196c3f8884f16da093423a8bbb137a10444e98771011614f4005882d0ada2b3c376882f009a2324006882b04e6294c546802310460dbc0108a3f049600a431587dd0aae2e9c2c085ad00aa1ff42c483f9029205445518b59005d0086425884d0ee2274c4de8acf0b6e001442b875d092a30cc5f184dd004a1d3c018865b0fe22db423a8bbb151a0cac4548043010e01cc3fe88130bfe024c02d849901460b1c3fc8bc3002e2e9c40882f700b21b7437080e300a20e3c233401f8bfe0b1c0154019905e18744de841113a6212c4268771011614f4005824d000a) (q (ReplayFast.packedGroup 4 0x55c0aa874a800b0024003841b000a002c4258007109a13743a7803110a2215c2ab85dd0fba0e1c02285848017213c00388550726106c0764005849a001c20d8853080e00140038387105e0f6a002c85710a2001c427883308360934429840707c2001437d884d0012212c26e88570aae1774003841b000a1f7423d84d10b1206ec3d88033098e185c171866109250026201800710aa010400388550012002c0f881eb060a0f9a005c007109e106c1a18009800e003c1c3800710a2106c42a800f03d607c418280050fe20934006885707c20b6c42b8c33000a125442a800703da2f8c428884f10662b3c4de8411151a0bec51f84550c62232421f82bf109621343b889d303c21bb441f865716da0dbc00587fd0cce12043988ba70b7e01cc40985ff16b21bd439c80fd083601743a780310b26168423a856d07262eec416827314a61e1400480890036226402f803d01420b1c6308497014a0a8c01f8aa30316104c21d81850e0610d427881da801f213c00388550726106c076400d800e00341c3884f1066214c003841b01fa21540068413031605441c2806f0b46108c08280bc801b001c427841b10aa0e4c0764007800e2142005cbbb08ea002c11c808c800f20cc003400b96da021c5ac86f480132154009884a800f001c417861c800f) (ReplayFast.packedGroup 2 0x21440018001109d000e00380050836000a002c003000a0c640034005800e215400481f103d60c140028007105e0b6c149846c8013001c42780f510aa0e4c3924005800a20bc42c4005800e213c20d8005061e2154004815702aa025a004c007000a106c2194005909e001442a80070836))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008000800900000004000000000000000008000a000000810200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008000800900000004000000000000000008000a000000810200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008000800900000004000000000000000008000a000000810200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 59, 85, 87, 103, 174, 204, 207, 219, 235, 251] 0x80008000800900000004000000000000000008000a000000810200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
