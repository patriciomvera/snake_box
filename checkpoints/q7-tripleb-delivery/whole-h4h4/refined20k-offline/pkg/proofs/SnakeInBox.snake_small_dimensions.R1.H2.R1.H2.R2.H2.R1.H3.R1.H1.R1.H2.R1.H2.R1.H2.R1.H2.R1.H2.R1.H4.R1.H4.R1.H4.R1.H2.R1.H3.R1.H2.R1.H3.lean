import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x154878))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x10a60d264)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x124818)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13be704de)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xb7d68236)) (leaf 0x2022043c841)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12263d272)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf05d9256)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x157ea8290)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee39c5b8a7)) (leaf 0xf21dc2b837)) (.fork (.fork (leaf 0xb214424809) (leaf 0x114e2226a)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xe3dc024e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x148689288)) (leaf 0x1de3ac678af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xc7d8830e)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xea15422815) (leaf 0x13165b27a)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xfedf63ea)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x168eca592)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 2 2 (by decide))⟩,(up h 64 [60, 32, 128] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 59 [60, 43, 27] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 14 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 6 6 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 22 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 52 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb215c2a853)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1348b8)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xdd5b3364)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x14267d284)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xc0d7a2f2)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0xc214426811) (leaf 0x12964b276)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf85e925a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1616bb296)) (leaf 0x2023c470881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de3ac738e3)) (leaf 0xfa1ec3583b)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x11a62d26e)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1298a2)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1468dc)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x122814)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x13766727e)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x103e003fe)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1736df2a0)) (leaf 0xea1541a815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 34 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 20 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 50 5 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x20230440841)) (.fork (leaf 0x1e61ec39833) (leaf 0x185703604))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x10ce12422)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xdb5af24a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13f677282)) (leaf 0x1de3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xbcd722e2)) (leaf 0x15224444809)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x125e44274)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xf45e1258)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x15d6b3294)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de39c678c7)) (leaf 0x1ee1dc33857)) (.fork (.fork (leaf 0xb613425843) (leaf 0x11762744c)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xe65c5388)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14585a)) (leaf 0x1ee3cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xcbd9031e)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1346614c0)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x101dfc260)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x14f86e)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 3 5 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 59 [51, 43, 123] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 7 7 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 37 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 23 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023f44087d)) (.fork (leaf 0xf21d432855) (leaf 0x2bf))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x111e1c268)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xe0dba24c)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x145683286)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xc4581300)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xe615429843) (leaf 0x12d653278)) (leaf 0x1121dd))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xfbdf025c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x164ec2298)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x11a804)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11e635270)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xecdd2254)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x15369f28e)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x123816)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x139e6c280)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x107607262)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x152874)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 5 6 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 35 6 (by decide))⟩,(bitC h 45 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 21 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 39 3 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e61d439863) (leaf 0x15587a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x133836)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd8daa248)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13de74282)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xb9d6c236)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13a8c4)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf25dd256)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x15a6ad292)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722dc5a8b3)) (leaf 0xee1cc2b837)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13683c)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x128820)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x14968b288)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xc9d8c240)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13365f4bc)) (leaf 0x2023846f8dd))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xffdf83ee)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x14e8ec)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 11 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 2 6 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 18 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 59 [57, 43, 27] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 7 3 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 37 4 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xda1ac32863)) (.fork (leaf 0xea1cc32855) (leaf 0x2b7))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x110e1a268)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdf5b736c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1438d6)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc2d7e23c)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13c8c8)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12e8ac)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1626bd296)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xb1d5c2b6)) (leaf 0xfe1ec3583b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11c63126e)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xeadce252)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x150e9a28c)) (leaf 0x1fa3d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xd1d9c244)) (leaf 0x17e2844f89b)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13866927e)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x105e04262)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x176ee62a2)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 27 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 0 4 (by decide))⟩,(up h 61 [63, 53, 29] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 16 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 79 [80, 77, 95] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xde19c27847)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xca13422843) (leaf 0x10de14426)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xdc5b1360)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14167b284)) (leaf 0x1d638c5586b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x11d88a)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13b846)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12d82a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x15e6b5568)) (leaf 0x2023f46e8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3cc6a8d3)) (leaf 0x1021e434839)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x118e2a26c)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xe75c738c)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x14ce92522)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xcdd94242)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x13f8ce)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x102dfe3fa)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1706d929e)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 49 6 (by decide))⟩,(up h 126 [128, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 60 [64, 52, 28] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(prev h 15 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 23 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2dc4f897)) (leaf 0xea1942a835)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x113e2026a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xe2dbe24e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x146685286)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xc658523e)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12f65727a)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xfcdf23e2)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x165ec4586)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb5d64234)) (leaf 0x2022043f879)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x139842)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xee5d53a8)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1488e0)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xd55a3246)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13ae6e4da)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10960b264)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x153876)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 58 [50, 42, 26] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 28 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 6 3 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 21 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 1 5 (by decide))⟩,(up h 64 [63, 60, 128] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 17 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 10 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xf61ac1d82b)) (.fork (leaf 0xf61d439853) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x10ae0e264)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xd7da8248)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1418d2)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xb8d6a236)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12363f272)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xf15db256)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1498e2)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3ac568ab)) (leaf 0xee1cc33857)) (.fork (.fork (leaf 0xd216424809) (leaf 0x11562326a)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe45c124e)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x148e8a288)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x120810)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x132e5e27c)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xff5f73ec)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1696cb594)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 2 4 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 59 [57, 51, 43] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 22 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 52 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x20238440861)) (.fork (leaf 0xfa1d439865) (leaf 0x2b3))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x110619268)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdedb624c)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x142e7e284)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x11e80c)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12a64d276)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf95eb25a)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x161ebc296)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb0d5a2b2)) (leaf 0xfe1ec3986b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11b62f26e)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe9dcc252)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xd219422825) (leaf 0x14fe9828c)) (leaf 0x1f23d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xd0d9a244)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x137e6827e)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1318b2)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x151872)) (leaf 0xee15c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 27 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 13 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 20 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 0 2 (by decide))⟩,(up h 61 [63, 57, 53] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 16 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xea1942a845)) (.fork (leaf 0x1e61cc29833) (leaf 0x1568fc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x10d613424)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xdbdb035e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1428d4)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbdd742e6)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x126e46274)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xf55e3258)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15deb4566)) (leaf 0x2023f47a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac678cb)) (leaf 0x1ee1dc2b837)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11862926c)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xe6dc638a)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x14c69128a)) (leaf 0x1ee3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x121892)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x134e624c2)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1025fd3f8)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x16f6d729e)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 3 7 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 19 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 49 5 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 59 [43, 27, 123] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(prev h 15 5 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 23 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2bc4f88f)) (leaf 0xfa1d432855)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1358ba)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x12789e)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xce19431843) (leaf 0x145e84286)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x11f80e)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13d84a)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xfc5f13e0)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1656c3584)) (leaf 0x6704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xb4d62234)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11f637270)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xeddd4254)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1546a128e)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xd45a1246)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a66d4d8)) (leaf 0x1ea39471865))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1328b4)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x17a6ed2a4)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 58 [62, 50, 42] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 21 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 1 3 (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 10 3 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 39 4 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e61ec39863) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x9611421803) (leaf 0x10c611266)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd9dac248)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13e675282)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xbbd702de)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x125643274)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12c8a8)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x15b6af292)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc5b8b3)) (leaf 0xfe1dc2b837)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x116e2626c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe5dc4250)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x149e8c288)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xcad8e240)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x133e604be)) (leaf 0x2023846e8d1))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x130830)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x16c6d129c)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 26 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 3 3 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 7 5 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 37 5 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023c440871)) (.fork (leaf 0x1ea1d439865) (leaf 0x2bb))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11161b268)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe05b924c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x10218428821) (leaf 0x144e82286)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc357f2fc)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0xae15429813) (leaf 0x12c651278)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xfb5ef25c)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14c868)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb2d5e2ba)) (leaf 0xf61cc2d83b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1388c0)) (leaf 0x1ea3746a895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12a824)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1478de)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd259d338)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x140850)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x106605262)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1776e72a2)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 13 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 21 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 61 [57, 45, 29] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 9 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xa213c2684b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1578fe))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10e615428)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xdcdb2362)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x141e7c284)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbfd782ee)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xe214426849) (leaf 0x128649276)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf75e725a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x15eeb656a)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3ac728e3)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0xba14426845) (leaf 0x13783e)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe7dc838e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x14d693524)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xced96242)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x136e6627e)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1035ff3fc)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1508f0)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 49 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 15 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 23 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2dc578a7)) (leaf 0x1ea1d432835)) (.fork (.fork (leaf 0xb212422809) (leaf 0x11462126a)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xe35bf24e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x144858)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xc758723e)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13065927a)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xfe5f525e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1686c929a)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb6d66234)) (leaf 0x2022043c871)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12163b272)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12b826)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x156ea6290)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd5da4346)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13b66f4dc)) (leaf 0x1ee3a4738a7))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x109e0c264)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x17def42a6)) (leaf 0xee19c1b827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 58 [50, 26, 122] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 28 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 6 5 (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 22 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 52 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 64 [60, 56, 128] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 10 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1548f8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x10a60d418)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x124898)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x141852)) (leaf 0x1ee39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb8569236)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x122e3e272)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xf0dda256)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x149862)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1622bc568ab)) (leaf 0xfe1dc39857)) (.fork (.fork (leaf 0xd214424809) (leaf 0x114e22442)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe3dc037e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x148689510)) (leaf 0x1de3ac5786f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc8589310)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13e8cc)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xff5f725e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1696cb29a)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 25 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 32 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 59 [57, 63, 43] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 14 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [117, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 6 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 22 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 52 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xee1cc2b853)) (.fork (leaf 0xf21d439835) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10fe18268)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12689c)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x14267d4f8)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xc157b2f4)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0xe214426811) (leaf 0x129e4c276)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf8dea25a)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1616bb574)) (leaf 0x20238460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3cc738e3)) (leaf 0xfa1ec2d83b)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11ae2e26e)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xe95cb252)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x14f69728c)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x122894)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1376674cc)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x131832)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x173ee02a0)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 27 3 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 34 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 20 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 50 5 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 61 [62, 45, 29] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 16 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xda19426845)) (.fork (leaf 0x1e61cc31853) (leaf 0x15687c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10d613266)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdbdb024a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x142854)) (leaf 0x1de3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xbd5732e4)) (leaf 0x19224444809)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x126645274)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf4de2258)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x15deb4294)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be36c678cb)) (leaf 0x1ee1dc33837)) (.fork (.fork (leaf 0xd613425843) (leaf 0x117e2826c)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xe6dc6250)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x14be9028a)) (leaf 0x1ee3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x121812)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x134e6227c)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1025fd260)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x14f8ee)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 26 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 3 6 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 19 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 49 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 59 [51, 27, 123] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 23 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2023fc4087f)) (.fork (leaf 0xf21d432835) (leaf 0x63e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x111e1c436)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x12781e)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x145683504)) (leaf 0x1da3ac5686d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0xc4d82302)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xe615429813) (leaf 0x12de54278)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xfbdf03de)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1656c3298)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xb4561234)) (leaf 0x1021fc3d85f)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11ee36270)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xed5d3254)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xea19422825) (leaf 0x153ea028e)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x123896)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13a66d280)) (leaf 0x1da39471865))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x10760740c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1528f4)) (leaf 0xda19416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(finish h)⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(prev h 5 7 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 21 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 1 2 (by decide))⟩,(up h 63 [64, 61, 47] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 39 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x720dc1a833)) (.fork (leaf 0x1e61d439853) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1338b6)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd95ab248)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13de744e6)) (leaf 0x1de3b47586b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xba56d236)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x124e42274)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12c828)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x15aeae292)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3cc5a8b3)) (leaf 0xfe1dc33857)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1368bc)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1288a0)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x14968b514)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xca58d240)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x133e6027c)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1005f93f0)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x16bed029c)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 2 7 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 59 [63, 51, 43] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 43 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 7 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 37 5 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 22 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xea1cc32863)) (.fork (leaf 0xea1cc32835) (leaf 0x2b9))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x110e1a432)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xdfdb824c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x144681286)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xc357f23c)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12be50278)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xfadee25c)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1626bd578)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xb255d2b8)) (leaf 0xf61cc3583b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x138840)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xeb5cf252)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xea1b432825) (leaf 0x14785e)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xd1d9c336)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1386694d0)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x105e04406)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x176ee65ca)) (leaf 0x7e0ec0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 27 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 13 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 5 4 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 21 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 50 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 61 [57, 53, 29] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 16 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xee19c2b847)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15787e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x10e615266)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xdcdb224a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x14167b4f4)) (leaf 0x1d632c5586b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbf57723a)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xc214426849) (leaf 0x13b8c6)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x12d8aa)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x15eeb6294)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee3cc6b8d3)) (leaf 0x1021e42c839)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x118e2a452)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xe7dc8250)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x14d69328a)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xce595242)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13666527e)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1035ff260)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x150870)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 4 3 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 49 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 60 [64, 44, 28] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 29 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 15 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 23 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c4f89b)) (leaf 0x1ea1d432855)) (.fork (.fork (leaf 0xa212422809) (leaf 0x113e2043e)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xe2dbe37a)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x146685508)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc6d8623e)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12fe5827a)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x12f82e)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x14d86a)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb6565234)) (leaf 0x2022043e879)) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1398c2)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xeedd63aa)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1566a5290)) (leaf 0x1f23dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd5da4246)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13b66f280)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x10960b414)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1538f6)) (leaf 0xde19c17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 58 [50, 42, 122] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 28 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 14 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 6 4 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 64 [62, 60, 128] (by decide))⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 17 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 10 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622b41882d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x10ae0e41a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xd85a9248)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x13d673282)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb956b236)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13a844)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf1ddc256)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x159eac292)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3ac578ab)) (leaf 0xee1cc33837)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x115623444)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe45c1380)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x148e8a512)) (leaf 0x1de39c678af)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x120890)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13365f27c)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xffdf825e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x14e86c)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 25 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 2 5 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 59 [57, 51, 27] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 14 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 22 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xd219c32863)) (.fork (leaf 0xfa1d439835) (leaf 0x2b5))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x110619430)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdf5b724c)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x142e7e4fa)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11e88c)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12e82c)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x161ebc576)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb155b2b4)) (leaf 0xfe1ec3983b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11be3026e)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xea5cd252)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x15069928c)) (leaf 0x1f23d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd159b244)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x137e684ce)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x105603262)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1518f2)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 27 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 61 [63, 57, 29] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 16 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 9 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xbe15c27847)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10de14266)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xdc5b124a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x140e7a284)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11d80a)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x126e4648a)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf5de4258)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x15e6b5294)) (leaf 0x2023f4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba36c6a8d3)) (leaf 0x1021e43a869)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x118629450)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xe75c7250)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x14ce9228a)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xcd593242)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13f84e)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x102dfe260)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x16fed829e)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 33 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 19 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 49 6 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 60 [58, 64, 52] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 29 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 15 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 23 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c5788f)) (leaf 0xfa1d432835)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x11361f26a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe25bd24e)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x145e84506)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11f88e)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13d8ca)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xfcdf225c)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x165ec4298)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xb5563234)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xde14427847) (leaf 0x11fe38270)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xee5d5254)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x148860)) (leaf 0x1f23dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd4da2246)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13ae6e280)) (leaf 0x1ca38c62865))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x108e0a264)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x17aeee2a4)) (leaf 0xea1941a825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 58 [62, 50, 26] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 28 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 21 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 1 4 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 10 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 39 5 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722dc1c837)) (.fork (leaf 0xf61cc29833) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x10ce12266)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x12589a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13ee76282)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbc5712e0)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x125643484)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf3de0258)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x14a8e4)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3946a8c5)) (leaf 0xee19c2b837)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11762726c)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe65c5250)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x149e8c516)) (leaf 0x1ea3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xcb58f240)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13466127c)) (leaf 0x2023846e8a1))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1308b0)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x16ced229c)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 3 4 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 59 [51, 43, 27] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 7 6 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 37 6 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023e440879)) (.fork (leaf 0xea1cc2a835) (leaf 0x2bd))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11161b434)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe05b9370)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x144e82502)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xc3d802fe)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12ce52278)) (leaf 0x3b83f0700dd1a83304e05c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xfb5ef3dc)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x14c8e8)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb355f2bc)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11de34270)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x12a8a4)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xda19422825) (leaf 0x152e9e28e)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xd2d9e33a)) (leaf 0x17e27c4d897)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1408d0)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x106e06262)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1776e75cc)) (leaf 0xf616c1d81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 5 5 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 35 5 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 21 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 0 7 (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c2884f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xca13424845) (leaf 0x134838)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xdd5b324a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x141e7c4f6)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc05792f0)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x128e4a276)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf7de825a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14b8e6)) (leaf 0x2023fc70881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc728e3)) (leaf 0xfa1ec3983b)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1378be)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x129822)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x14685c)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xcf597242)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x136e664ca)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x103e00260)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x172ede2a0)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 12 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 41 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 4 5 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 61 [62, 57, 29] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 23 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de39c578a7)) (leaf 0xf21dc33857)) (.fork (.fork (leaf 0xd212422809) (leaf 0x114621440)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xe35bf37c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1448d8)) (leaf 0x1fe3bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xc758730c)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x130e5a27a)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xfedf625e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x168eca29a)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x11b806)) (leaf 0x2022043c861)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x121e3c272)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x12b8a6)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1576a7290)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd65a5348)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13be70280)) (leaf 0x1ee3bc738c7))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x109e0c416)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x17e6f52a6)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 59 [60, 51, 43] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 28 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 14 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 6 5 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 22 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 52 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 64 [60, 48, 128] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 10 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20641414de7850e1ed26f2cd3b08b9378e20d87b89bc3093c1248d1c9bbf0df41c28c8f074a34826dec2571b7937761f683ef0abd376e3d9878b0b793766694859b0a22143a6ebc107072537563dc859b1ba71dbc3ad4dd19a52144429d850e9b9f0bc41778d209b9b190442886429b971d7c3dc4dc98dd21bac68f4dc7866610826e2c6b30d761f126e0c6851b81370e35586a90f8937063438d229b7f1c2c2b14dbd84a634726ddc569107e158a6dcc4171b6f0af415d8d1c9b6b1ecc0d587fd034d340e3db86731a0619da6d9c21704cd36c615982b11a3935de3258d769b5f0a341498d209b5b308c6194d659aca2a126d5cd65150536a66b28a809b4f359453f4da59aca29f26afcd5f132d368e6af89949b43357c4c94d9f9abe26426cecd5f131d35366a689889b3735344c34d999a9a26126cbcd4d130536566a689809aa335444b54d939aa225a26c8cd5112cd363e6a889649b1b35444b14d8b9a9e242a6c4cd4f1211361e6a789069b0b353c4824d839ab623a26aacd5511b136066aa88d69aaf355c4654d4b9aae23226b0c8bb1ac2352c4564d7f9ac222a26bec7ab0c4135ee35088530d4935e632e8d778d721a7a6bac569106e159a6b9c4dd0bbd35c615c8d1c9adf14742b34d6d8f6a0fac11a827e9ad734d42f485d50c0d35a66408d1c9acf349c25d8655096d359653c8d2b14f5351e37686ef1a3d35061338c5904dd350e26780790f6535464af8d2912c135364be897f1a93149c08487b29a8b25b43fa896e9aa726644cd812b0a6e1ec26afc98b1a6226326acc933017624d26b1cd63128a24cc49a8d591ac635746a789451abe23ec485891b1ac6251c491892c9ab31fb44874d5f926a24cc47887e311e5358e6b18d5f1a9e24346ae88ff1ab223bc6aa88df1aa635146a48d4d1aa2350c6a08c31185e21ba6a0cd4110f9350e6a1888a9aa3354444a4d4d9a9a228a6a4cd49116535166a288c29aa7354c4684d5f9a9e35746ad8d551aae247c490890f121623ec47e88f111e623ac46c88cb1abe352c6a388ab115a229c44d8ce51131357e45d88b5116e02fc6af4d63924624c26b0cd61112e349444c4d619a8e226a6afc4ed0f5d353e4808d2f120535766ad8d5911d9356e6ad8d5d1a9e352c6a388bd117e22dc45588ad114e226c67188989abb355c4664d5b9aaa236a6accd591aae354c4674d599aaa23726abc8c51a5a231a6aac8d31a4e23526a9cd451a9e23026a2cd491a8a22c26a4cd4d1a9222826a6cd511a9a224a6a8cd511aa630bc616886c9aa7350443d4d519a8622226a7cd451a9622ba6a2cd491a8a227a6a4cd4d1a9222426a6cd4d1a9e30b4615886a9a9f350443c4d4d9a86221a6a5cd451a8e22726a2cd491a8a223a6a4cd491a9630ac61488689a97350443b4d499a8622126a3cd45111a351c6a48c27184a21926a4cd4110e5351e6a188809a8b35146a38c29184e219a6a3cd4110e935164418d438f5221fa6a0c7a510e134fe0048833001534f60048831001534ee004882f001534e6004882d001534de0048825001534d60048811001534ce00287d5000d34c600287d3000d34be00287d1000d34b600287cf000d34ae00087cd000534a600087cb0005349e00087c90005349600087c70005348e3d587a70f8134863d487a50f7d347e3d387ab0f7934763d287a90f75346e00587a30011346600587a10011345e005879f001134563cc800a9a271e5c0054d118f2a002a687c6d100153436367800a9a171b340054d098d96002a683c6c90015341631580069a0718a40034d018c4e001a67fc625000d33f6305800299f718240014cf98c0a002a67bc603001533d6295800699e714a40034cf18a1a000a677c4d3000d33b6268800699d712d40014ce98966001a673c4b1000d339624e800299c7126c0014ce1800e12640024cdf800e125c0024cdd800e12540024cdb800e124c0024cd9800e12440024cd7800e123c0024cd5800612340004cd38006122c0004cd1800612240004ccf8006121c0004ccd800612140004ccb8006120c0004cc9801212040054cc7801211fc0054cc5801211f40054cc3801211ec0054cc1801211e40054cbf88ea002265ec473001132ee22d8008997311640044cb788ae002265ac3ff001132ce196800899630cac0044caf848a0012656c243000932ae1208004995308fc0024ca7847a0012652c23b0009328e11c8004994308440004c9f841e000264ec20d0001326e10480089933081c0044c97840a002264ac11d0009324e08d8004992304640024c8f822e0012646c1150009322e0898004991304440024c87821e0012642c10d0009320e0858004990303740004c7f81b6000263ec0d9000131ee06b800098f302340024c778116001263ac089000931ce043800498e302140024c6f81060012636c081000931ae03f800498d301f40024c6780f60012632c0590001318e02b800098c301540004c5f80a6001262ec0510009316e027800498b301340024c578096001262ac0490009314e023800498a301140024c4f80860012626c0250001312e0028023000d31260028021000d311e002801f000d3116002801d000d310e002801b000d31060028019000d30fe0008017000530f60008015000530ee0008013000530e60008011000530de000800f000530d6000800d0005) (q (ReplayFast.packedGroup 6 0x3cd63ae87b89e671d6c3dc4f3181821eba797c4190f713cb627e87ae9e57349c25b4f2989ee1eba793c4ff0f5d3c9627c87ae9e4713ec3d74ec79a7e11da6aac1b10396386a6c8cd911aaa254c4aa894b1292248c3d680c50f5e24cc49c89271d8e3c3626f890e9aab35544998f0d0f5a248c4938ec7012a243a790c1450f613c7e12c825b1a393c763dc87890b463a1278dc44f020e39ea78cc9cd0aea273a78bc33d1a393c5669f846908ed35be2b68d6e9e2736ec67985711a453c4634686930f893b0e76188b89aab355449e4e019c022fda787ce0117e93c366aa893e9d6b3ad44724ea79d4e23d2785c7350e493c260178c5f04d1399e0d981b11a42087c733826e9e0f1cb43988dfa9e0b2f441fd8bd29e0706743fb81a09e030fdc1f387c29dff097c6d7825d01e20dec64a819e9dfb2bb414a8aee9df7287c2e58a209df32cf43448b3e9def287c2e68a209deb099c65282689de7160c0b78d231de334cc6904eef94be3b2c52e4eed945a28bc50f8a211426203c5054eeb8d1e1f12774c5bd0f653b9e69582a91d3d3b9611a839c9dc709bc3eb826a9dc31ecc227806f1d613b7e3d981a91d620e6c6358cf89dbb1cbc74b4edb820a17cc3d94ed99b861a9276bc7411cca1c7276ac22308720df2769c21f074a0e02768c44f1d613b3e3d981af0351376e3d984cd1bb53b3629d85411a3d3b2e0ff82030f6617fc3d74ec98322063c68e4d61899a13da6acc5250abd353e07a8e469abb12ac2568d5b850a1ed26b1c54f0aa2347a6c4c33907a60df273dc3f91cf5362e692849e9aa3152c2a28d1e9a9b19543288d1e9abf2bb414c8aee9a8b1a8c42b869e9d8b3b146a28d5f1a9a364c4bd8d511b1636246b18d5b1aba353c4ad894912ba248c6ac894911c2029c3d64d5991d223f46ac890f1296252447888f30172139c3d74d59921623e4484891d125a35644a04d899b12245c491892a9b17248c6c5892d1286358c4ae4d459aa62692762c9b9136e3b144d38d4513513b166c989771b36368c6abcd531345364e6c98d571aaa250c7628d8b125d355e4ac8d55127a24cc49a895712961fc44a44d559d8a248c4954ec79b0e244a762cd871b1224626c3cd871d8a3b1c6aa8d571d863582763ceb511cd3b1675388f69d873b0c3d788b7095a22d2761c8b51c7622da760ca6b1a6a29b275fcaa71a662aa275ecab50c762ada75dcebb0f5e2db41948b6a9d772dac70b8b6c9d732f1c1f08bc89c0338045f9842d17e1380670087b89b07304c69e8c149d6f306c69f8c1c9b17362448e8d8b1d4e357447d4d899b123adc75a8d829d6f3a9c47c4eb591c21eb403488e29d672a6c11b8a989d63068c3d94eaf9bd6347c316869e9d5b287c0e88a209d571ee46fc8ea99bd61d62753c8f11a8623ca752cae715f62bf45768aef15c2207c56b4ea38f6e0aa410b82ce9d431ee43b685910ebd3a7e117825904253a7628e85649d3334ac1288e989d371cc438f4e998432084a74bc72510aa1c7a74acbad07562eba749cd491a8616dc0d14ce98ac633cc6748d2299e7157c67985629d230a9414f8d209d1f17e428f855e9d1b1ecc0d481a300de34840de81b90f853a2e3d9844f1ca2393e3d98e4f1d1301bc6904e518f6603fc7284e87967a2cfc71186950f6d3a163dc875910b21d7a6b8c2b51ae13a0e0d587b29d031c7c42387269cff10743dc4e7d8f6a36bc69080371bd139ee11a83929cf31ec409483d9028d39de36d86dd1a3d39d601d827e9ccf06bc0d881b51a420a6c73387c29ce305d40bb8d1c9a8309bc6a0838506fa32b47384e738ed61b543b04e71991e3482737c3cf07ae1f0a736c7e1033d39ae0d880ed034139a608281a29ccf0f3c14e826e9ccb18bc31a8d1e9a2b0f5419d837c99f30e941d38d209a1b343467c8d150f89398e04b809b1a3939861a8834f1a39397e3da828505121f6c70b87ae9cbb1edc33b884f0cf133b63d784fb19da13da72dcc87192a0e6272ccdaf04d1395e01e82849cab19cc3db4e5388520ce42104e51836206a2727c1a3034e321c726c1b31a41392e399822304cd392634886971a45391e0cd87dd033d39161d380ef0701390e2ac81491002050a720c2350f6938fe11683a51c7b0e743fd83969c1b0aac7064e3b808212bc3da4e39990a34826f5c6631bd538065f88bf31c021dc43db4e378ace20d42b24e358dce1b9468f4e3385061ed2713c6c11c4d38c64e989e89c5f287c0db8a209c5b19ec3db4dfd8f6617e426485a71bf937ee3bd8dfa9c5710cc0cf4e29875e1f0a713c6010f3938965ed8d3917b9388e59e82f3167d3886155841a9a8701dc6a187ae9c3f2c445924e1d96ee34dc5bc4e1997fa386270dc5c50f6534ee69d8c069c3334ec6024e0b9c161eda70bc6c7064e1ed270ac52f0a423762709c7810eee1f126f8c3331be1384627e883509fd383e29f87249bfb37f43d94e0d8852106a6f8c7b9088e37c2705c2cb102a0b32704c56f0acd381e2b785730f89380e69c8e029c0b2eb41d48bae9c070f341d083e3080138065f8843b17e534ee6008d3b180537fe2d585a91a3d37266e487589bfb1e2429285bc9bf71e143e24df98b4e169468f4df78a6a1ca26fac55f108615826f9c381102a0e0a6f8c7b902f210ac20f4def8732206c1cd4ded8cba1ae43534deb8cc2347a6f4c7b51bce) (ReplayFast.packedGroup 6 0x411668e8e71207d410e378834d0f71410604c87aca07f039c0908f6ea07b1d0438e503b84d2204c13650398bc614fc2ef50378986172470d88411f0d40d621d84291e6940ce38387091a4540c63f08f649d071ecc7a487e51d0540be217902d88763cca78bc33b1e2d40ae07983df04463b54413837aa053085c7ba502784663dd2812c21b1ee9408e0ae81611b9d408610c8d1d01d20d040c6901f82023dba80ec34b0692347280dc7b107be03cc7aa87ff1e4140660ae81611a41405e0338f82a02b17b42f08d72a027088c1ef82669dbb14fc76e50118f6207c40738f20a01f1ee43b586d91e65403626b8f2aa0171b7c3708d1ea01318647c050078c721a7a802c6ad062e1eda801cb491696388c5988b13163940061d1843f07393ffe227810507253ff65c88ba29d6b2e1c5b18eb49f972d045a94e0196322cca6c1cb1916593ae65798b089f5f2b1c56e4ebf958e2b8a760cec11d7d3ede5128a389b4b289451f4da19f5a283a6d3c9f9141d3eee4fc8a149b1b36344f44d539aa627127dec9ad13893efe6a989be9f8326b44df4fc59f863f145a14fc39d7a3f0c5974ebd9d7a3f0458d4ebd9d7a3efc5854ebd9d7a3ef457a4ebd9d7a3eec56f4ebd9d7a369c6d08da5151d3af675e8ac89b4f3ed46d38fb714a13ed67d98fb514753ece7d88fb3144d3ec67d68fb114213eb67d68faf13f53eb66c68fad13d536366ca8d8d13a936566a98d951381354e6ce8d53135d3bce2bd81671de53a9e3c986229b27364c49c8ea71d7225426cecd931b3a360c49d4fc79f8e3802712ce251f953fee7e38fca9ff32ea45dc4ff797562eda7facba9176d3fce5c68b9c9fe32e345cd4fef96b6352a7f6cb3b169d3fae59c8b4e9fd32cec5a64fe796722d327f2cb11164d3f8e5748afe9fc32bac57f4fdf95d62c027eecd8f15a53ace7598ad29acb29146b24fdb948e35927dcca471f713f6650e8a309faf286c5184fd5943a28ca7e9c9f114093f464f98a069d8b3b144f04d879d8a277a6c9cd931b0e24526c9c911125136b66058dac9b2330246d64d9b9816303a6d1cc09181d3f3e7e789c89aaf3f3c4e34ec59f9e3b144e54d9f9b3e26c27e7cfcf1aae368c6cd8d911b2625e27e7cd9f13693f366cf89b29b5b30346d64d3b97fe34ea700cbef1c013f2e5f68e009e1f2fac7874fc997d23c3a712cbc51c493f1e5e18e249d872f047614ebb977e3b0a6bfcbbd1afd352e5b48d4a9b032d9c6c04e1d96ca387475d8b709c3b38745be4fc596563f0e58b8fc1960e3efe5788fbd95b63eee75e8ac49b1f2a546c74eb3952e363a6cbca931b2d36665488d989d7f2a346d04ebd9b4a3af475f8a8b1d662a7275fcebf15553af675e8ab89acb29646b24fb994b635926d5ca571b553bbe52a8daa9b53294c6d44ec1949e369a6d2cfb71b4a3b045268eef14c13b067608a6e9f6f28dc7daca231f6728347d8c9f71f5f279c7d6c9d11b1b26f46cacd53135536764a78ea69aa73ae46a98d9d1b2a25c44a68d8c9aa7354c4ce4eb9926e360e48889249b0b229c6c24eb7914a36126d6cdad1d6e360c60c4eb79d6e30826d6cdad1d72360c60b4eb99d6e307a712ce2517b23ae45e74e259c4a2f8a761cec317ae3ae45e64ec39c4a2f826bfcd7f17aa3ae45e54d7f9c4a2f7a6a5cd4b1d762dd26a5ce1d170136066c08ebb16e5360670e8b7e9d6b3ad475d8b6e9d6b38745bd4d8f9b1e3ad47598aa49d6b3afc5594d8f9d7a2b026cbcd971b1e3acc5514d8f9d7e2ac26cbcebd157d36666cc8d971d662a826cbcebf155d366675e8abc9b4336846cc8eb3153d366675f8aac9b433af455d4d659aca36847778a689b433b0453b4dab9b5636847778a669b433b0453a4da99b5236847778a649b433b045394da79b4e36847778a629b433b045384d9f9b3e36846c889751b31367e6a989a09d4f3a9c6cf8d971b1e25ca753cd53133d36166c28ea71d6a36046a58d7f1d853eae01987ac9f531b8428a859b1ea13e9e5b08b5f1f4e2d7c18b8b609f4f1ab43db4e179c2e0ca43d74fa5827204ec6488e589b731ee42228db89f471ee42248db89f4334a4097810101bd3e7e0f380f3033d3bae59e8b3f1d0e3baa7cecd27097a12da74ec56d1d393e6e2228ee49f333a5c39283fb0f693a7e6958e9e9cd734a419b80e901bd39b60d880ed1cda39aa706ce0d0f71390639e87430e8239041ce4e739ce61ee27cbcd2b04320cd41094f959a5204b408180de9a7f34fc3ce4e279a7e389a7c9c72d0e6a1c8a7c8cc7318ce0b9a656c6a110761a9a652cca5195a0e0270ac6eb1c293e3e697808e9f1b107c3dc4f8b882e1ee27c4c5c30f653e1e2e087b29f0b16fc3d94f83858e1eda7c0cd2b0c193dfe69c874a9efb18fc3da4d3d9a7a11c27bdcd2f09a93de633c87b69eef19d43db4f759a56084a7b9c6770f6d37366e687b49ee319043da4f6f9a52037a7b6c2c50f6d3dae16487b69ed30b2c3db4f67859e1eda69bcd37065d3d9616687b69ec734c42964f61816e1eb27afcd33048d3d76698811e9eb734e42004f59829a1ec27abc1470f613d560a187b09ea7052c3d84f519a52143a7a7c1a50f653d360d387b29e9734d41054f4983521eca7a3c2810f693d162ae87b09e8734f43cd4f4185121ed279fc27f0f693cf63af87b89e7734fc3ce4f398eb21ee279bc7610f71))) (q (ReplayFast.packedGroup 6 0x42346914e698f66113c7344e95975a2ebc74a8e28a24f287c8938a209eaf1ec40f68f569cb30f4c72c4e6787a6399a8c9cc5918ba3d828c8c16902da1f0a784c3130f853bd677a8f091a41463e89d8b96a31b041484e518b89c6138468f51898fce3cc28c3c2e9102e0b9a7b5c7b71ece1f7c7b55185844234828c1c7b7062a019c7b45181a00a1a828bfc0690f59399e81d802d1ccd45f63528d7b1cbd45ee69682fb1a4145e60188f209cb3093472c517782060e4a8bac0eb033145ce07c8f6f191e0e5a8b8cca719563b8a8b7c2231a8145b6073916b83e206628b4c5e71ec200b43d65167806e1eba8b2cdeb0ec5458e0618f4aa2c3025426f87aea0c713648314ea3939a273c0b3816f1a4140c6154821720623a8a645cf2119163d5a793c7af1e4620e4793515f833232340ce515d9a9214941cb515b89563c8a8acc0e301f23dba8abc2a9046640a28aaccaf1a41454e2fb9058a2a318c4838514f87a63b528a6c3a5043e0dea8a5cc7518de065a8a4c7b101e6451e01481271e4137263dc87891b9136766c98d9d21a624ca75ac7b71d6a3db28a2c7b700ce445421c8eb590423e0a7f7c7b7055610bc7c150718d7e137434f4d8da00a385c18186a69f7f34c46914eb7a1ee26ec3d68eb712463efc71890e31b193c1678290709f8f3c147e34fa79f4e3fba87cd0f91f4e3ad26bfcf051afd38767d38e1c9f9b43dc7e64ec1a1023b026ccd0811b313ece87b90f51f6628fa6cbd0811b2d3f768408fdc9aaf43dc6ab4d9fa1ee367a6a9d0f521ee354a7e7d0f71f9d3af687a908121ee3af45964da1a1ee43d46d04fb1a1ee43d47d84fc3a1ea420487b8fc2a28743d487b8fbe9f6b43dc87a8fb4a28343d487b8fb3147144fe87b90f51b19365687b90f51b29367687b90f51b39364e87b90f51b253eb687b90f51f5a28527e9cd871fa53f466c38fd09ff73c147fd4e259e0a3892761cf051d853aee7828eba9fe743e47f94ff1a1f23fc26c0cfa71b01352e7d38b5d1a9544f687c8b88a27743e45c55139820a3dba89bc3bb07c21c8289ac4d90cc61a7a62bcf2118ae3d4a899c12d02623472898cd2119f2087c1bf512f8fde078a896c135026e3472895c54d1dad44a67178a2ca24f17642eb8d22a24b18c43da4d37a20634dc3e151238f6207b40948f20a24317dc2a485dea23f1ec401881f120354476013903aa2371ed425587471ef9446676585f91e993ace50f81cf14413ee6149802d04d936ae8408fa721f23c143d98a0b1c5e369c5148da5148636ac7dc8d971d662b3c7f18ae51c3e2bec7f38b0f1fde2c847f88b351fea2d247fd8b571a7636048798b8b1c322e5c7e48ba517663aea88bc25104aa347288ac7b700ce10e47b65113a0b6113c888c5a30f65443e3d987890a4a3e22886cd4309921ecc22a8f4ca217184437c51098266441e0fc81e2a20b43d487b8d951e3238c2881c28f05221f0a880cdaf04563d0287fc06700d23952762c06103660682878c0f321e142e621c90b8a1e300c41ef814e9dd31ed477e8afa9f0b3e144248ee8a1fb385c35f8f3e9b0f43dc6c390fd137643ec8788ec4a1fb355c76250fba146269a87ccb8320862e1287bc96d01ea25ba782cf050f6a1d045e950f59d6e1eb2879cc111b5943c66cf8fcea1df1364876c4c91e5543ae3dc87890dc6372a874c12921cf0fac1e550cb8f6a1afc86550e581361eb2871cf191351438611a90df87d60e4a86ec7890dc61d8a86dcd1f1aa2435a86cce170d7a0baa86bc4db094a362a86ac03919f1434e4a580c51291434604f809d0d41433e26c84db1a3d374668f8e350a463742866c6d90ec533966728ce31e5134063dc878b1e6934166828d011eed432e3da87410956354467450c98f6a1d042558f7ca18f08c47ba50c58a0614043e250c38ada146c2b44c9387260e6c1168c931a4135d62b6851b1ae9430614b8d20a17f0f343e150bd8ada348a85dc60f1f0142e60339090a16f2e845d850b581fa0e9c6f750b3943e173c51050b19e32275a857c4351a79364e4918d929b0b018c80c4eb79d6e00cc6c250ad95ee42ae5658ae0a15327342c389cea14f132468f50a58f6e018c1788e0aa14727340b289cea1432cf417f8b3ea13f41b41c2509d872e20641cd509b97262e8284cc061038a3c0a84bc9cd0b06273a84ac451088a3cd2849c9f513f942460798198a11f10ac210508d943e17445104e49967a392459f4cf59f0e33d47744cef9c5a33bc72a508b84660e4a844c43f07460e5a843c18703123472842c17b02fa3472841c9cd0af6273a838cb9f1c0a3fd45d28bb320e142065438225151141b61d1906ca0ff12ac3d7507d9296252406580d11a4141ee7a88d1ea0f32cd45a44cb5996a1f0a83bc72d0e621f1283acecd0e3d41ce5cb8ba5176541c67fd8ebb1a763f246d18e191b2141be39f8f3aa0db0e843e1506b8b92348a834c52f0a66347a833c9fd142541967af8d20a0c7132c7955037a06e1eca830cf8b08921eca825c5e32096177a82fc3d90062099a82ecf4f0ff23d3282dc44508a23ce282cc5e30a62177a816c4292059415e3d88f570fe63d6282acd43017a3ca2829c3ef07d63df2828c135026e35c2827c0d501a61f0a826c7b3036203ec7414ce99efa3dc467f8ce8a09714f429c8d1ea09336ec2b9856f1c25411e19b83351a39) (q (ReplayFast.packedGroup 6 0x212c79b52b78f6e34846e7821d1ec93efe7df8d20a363334437791b0a56b1d046a88728a56740143188cad0f5a194c18a87b69b0b3c5c1e983ca9ed33d9c7b4821d1b094ac611a8f9b19120e4a957c7b50d7e33a2956c46b22114aae7b78db71bc53e163d985f90a4a130c7c251b18e8246c2954c2af0cae1eda839d21314063f6450b8d65212641ca632c107073d318e6318c6505c531b61758c6d05c54a9e22284511e794a966f58d291c513a965738ea49ba71ee43298dd2a007335466884ab2475477636e91dca1e703c41d383829fdb2c7459b8fed1f4e3fd47fd8d3b21e638647e48ebb17662e948c791f71692400c951cef91651424e5168eed1df6424a950d0a11c9234b467c529f8f72168c3c28f34a53b10ac22282b702fe108294dc43903314a661f086f320860df294bd005061e0c5435086530f6d476625191d8a2131fa488451e38c66478a94ac9cd0b12273a949caed0c922bba948ce2f145143061c68b9e9abf2bb45778d5f21814a3e2b485671c760fbc79f528d8bc217943e2528b894615c42b152899a66348a943c59722a54a163d981fb1e9a321c75850dfa1be0fac941cc89073936266c483d32503323c1c2527f894a356293ec1fb1d6149ee6a490dea4f33334668852f0a26147c83d5277836a06bc3e152678c72499a93ac59d1acd3e661f58f98a4e71ed47a087db1ab549c62cd859d1a3d3d8e28b85c70ada3d8a937c7b507f200fc79f526d863a3c22935c51f1ea149a62c890dc9bdb18c46f6526789b648aa932d215076a1c926bbc6311aed375e1fc8dd69dff1f5c77f826aa4c71ee49178f38a4c33a0c0d88e4e9f9f1ee436c922ca427292c9098a489fe73fcc7e7925f13853f3e7e789daa4bf27344e78809137549765828b03055e195c3db507ba01641ea7c7c5f91f1d496e28285071a45496621e84031e79495e03381f10332202c0cb525598a6313c7ac52538c761a7a928c3d30432099a6ebc4471bad3e3e05187ae98cf30ec61b901d088e04141cb51cf9a4239340328c6f98de473c6338f8ea49f1c9c422871ca49b39ec1fc82352497209c1ca524993ae3c64923c9a91f7a1ec44eb89d9214626ec7e052458e0a2e7a921c7b70d5a3dca920c78d1e7548fe3c485910eda433291ed1611bd61a7a91dcd510abd48e62558d58a46f44f491acb45168e3be45948d82a4671cf46fa4e3b895a38ec3d7523180ce0662917c2af0ca61eda6acc5f91ab148b6329921ea457197435e869ea45310f46cc5227943e072c51052259c2e466a911c6370c7237e2910c73d1bed487e3b58d989fab1ee42158f2ea0eb1cbc83a4fd99fb23f5450f8a21142e282c4078a089cc311ac7308f8aa43b18e438f4d998f723ccc4268f36a27703ac7ca4f0d8f5e24cc7868d929a97352c89d4ff19a963fc26d4cda91b31355e6ab89da9fe73f3c4ee513ba2763fca6c7d13b1731365e6cb90811b1e2b5290dcd9715a148666cb8ace9b032d646c052179c461edc72485810afa3baa90ac3fb0e921ed2909c1f30f5947be73b91eea3d330f48f451c599a64712908cccf199618e48d951ab86b20d6c8d54e299e3e347478b8e28a41f165c29f85e31ae5418e32584bb20c5405e3db8439202d34fe39f8d3ea30710f48c150f183e243c2906c73d0e821ed411a83fb072541862cb87b90b32162c830500d8b2a12ec8065025866a08cc8124dd199aa37428cfc349233d482e129834522ad482632f9062a40f0cec154821b1d3d3c561f982011e2942c68588fbd9f9a3ef27c2cf850f6548162ce859b240718e431b8d1ea4031e1c79b4f318f5e1fac79851ff87ba0f6c3e151fd8ede3cd28fdc5971e6547e63b587b8a3ef2d5c6c051f588a63cda6eac7b90dde37528f9c4ab0abd47c60f581e50f8547be68f8d510a3e16348ee51ed8f7218e48f5cd471e7147a680e90c6a3c347843dc51e78db21dac79b51e58be633a28f1c4a919d14786327876f0b2234028efc09d0f59477628a8f50a3b71b8c3dc51d98ae215927a1c7731e85427e69e909ea3af374468f51d58fd23d828e9c33f068234726e8ccd1199a16346e85161a2c21eb27d3cfa71fe147466ca913f1c62428c4dd4c6798ce31ac0ce4e1d968a44f689e8b551c39417682e87b2a39f31cc63c819c98df31bc63a819ca17b15c485e51c9a39203ac3d6809b1b6d47362d0859f1a3d472e6248c4720fa1eb28e4c40f080a46a40f487aca38f18c435f869ea38b39dc3088f80a3872bb440f8aee9f973f2c87c51bf8cae46fa8e0cd45237f0aac3db4f2f8f723cbc4118f8ca37b1ed48ddc6bf1ee312ac7b851b98f5e1afc7944f538f623d643ec8f52a36f0e9c07f909ca36b04940938d1ca3671cf48d8cd510e3946be83680c9019e33e28d6ccab1a4146ae67c91a9833231c40cf51a78f66282477d8ee9942628a26cec7ad12463672839cfdd14823f8c7778e1f1b2e3f9c5678fa715ca3fc457d8ff5161e3fec5908d3b166a43cc5a48e1916ae3f246c08ebb227641ca752cea51dd134fe3008d3e9c9b06c472651a5885e10828d1c56d0a36159a8d0c65b0cbe347a77bca1f14423bdc2e987c4a33f0ac410b8249218d46760138266a17f0f4485f4eed945e3bb45048a12a3371ed41268d6ca3330aac2248e52a32f1fa40f151958f6a356c40b8e329c2338443d74e29845e0aa481250b3a166) (ReplayFast.packedGroup 6 0x471c3da82350bee02ac05480a70136025c0ec81d503a607748238cb30ca6471c3da854921da4a1c78180eb22b231d489c81991b5e1ecc21e842b2076168c79a929f0c76494c80a877b0d421adc6e18f071b0932ce7318de1232608646598c5d051a099c1ef83dd0f624a1c7818e8b193631d472693070b4636bc88781c91e02396a6c2c7370e4143b63d880e9241f0f7c7905035813a024c3d785f7262202ac05480a703b2074c0ee9161206a483c11982a921b2382c812863b1a89483e731915b241e1ec407483df1e41456e075929aa06b027498880ab014e024c3d791612222113c3d9845104463d9482d9095206a1bbc8ad8f6d240619c48764f65a552194c7b2515b887a0b447b692a90cde1a8282ad05522b6026c04b81e103ba3612730c7b9088a0aac7304d858f6a09346c2505581261ebc98880ab014e02748b086310d7e41c46a292a91c15456e04987af0bee02a404e9161242a0fb41f587b50d7e12ac8ad8f2919da032c82a8445089e1ee43d984c91d5e4abc8f250558f5e17dc1f587b50d7e4584255905519da3ca41f6921503b207540e98ddd0a62151c2a190530f6235242b08ef31cf1414e75884c925f2347c8298cfb20e137763d783eb0f6a12ac6ee8d4923c54abe74792f89d5f151c2a18eaea3c71ebc90a83ed07d61ed435f84ab1e5233b482a91e3255e3ac431690a6a2b71ebc35f915aa623026c04b90472622427c04987af013607640ea81e122c2316c81c906105ae4a1c7c550619cd24a1c6dc4caf995e325469050398bea162c81c4c5b98b64c4429f9061193632ec84f8cb1015602a405380930f5e027404d809703b207540f081d303ba3f5493c8f5b22a2194c9644f5b8f6a08d47ad86532452398c6f082191f2e099c16983e123fe4994763522981d644e40cc92290f653d6e05580a70f6e451494d821b01d6398a62dc0ab01261ebc04e916118b6418484f81d903c2074c11a8c9b197632c405580a91faa1b8c7ad84371e02396c1ce8c8d06b20d7c1324f5b815602a4053915f033203ac7318c8d2325316e3da86bf0c6235149645193849240ea646cc7718ba46b293cd08f085645d46db4ea186463b1a853ce8f214d418698880a70136025c0ec81d503c2074c8238f0320c242ba6dac361073d41862c5906105ae36d2857c0930f5e45848a9509fa622029c04987af03b2074c8b0844f22221ecc2fa909f20723c0a84fd16103a607840ec931108a2111421f844b22220b6c3dc909f0f6e0bbc04987af089e1ecc2fa8c77014e42bc75092791a42457c36c9258a15f45840e981e103b24c442288445087e112c88887b9213e1edc04987af089e1ecc2fa82dd0156029c04d8097208e42bc81c929b06de4512857cc9b196242bc83687c31be632346e7919318b63d6c7018f010f6a18c496a5279889e1ecc22287b908a21ebc62880d124f21b643dc5279a0b6198c33092791d56129479386bf0d3a466c83a4ea18f721db47508f350dbe198c825509f8f7232c405580a70ca63a148fe8f35208610f442f8199033a03ac64d8e6323fe086484f531ba3fa4c3a988c0ab0152074c0ee9310a6330d1c1a28e62a62f32446428e83072e43762d190dca62b03e40708f6ea6231ec463b905718b64c446538cab26270f7c13253118f6234841ef8c8aa3fb1ee432991fca61f1ee43298f35087a03cc0cc5111888a113c88887b8a3872b5c8e18ad8a61b2fe42288bfa9fa34c0c4f78fd09ddb2864776530b9a921144382909ca05b10a43dc843d205a218c79a53098b9607043d95307839e072c690530582fe3f52981c9e303022792894c7b31416285c89453018f7205fc7ea4e7f8f7239fc7c552ff870a1fdc1c052fd9c9a3c0a97dd18f17494be631686331a3d4bbe3dc842b1bc60e0c0758db69f573eac133519d862a4672978c31525e139b673692eea5ef3edc76052f59a4200b472c4e9f86720aec10c8e9ea5e7088c13752f1805a09c2977ce4d1a4201940d052ed943e06fc51052eb81e607c476252e9862a4b22973c46f22114b964a589490a1614243e2506f8d8241ba8d0cd1f23423e02971c0eb1f414b86901871c9b3b367496fd161121d4b764ff8a13252149f603a927ca5b7486457252d980e60b8a73fc82b1cfd4b5e2c985951a3d35f66d781c522053a9e3da822906463d02685d17f00ce3dda8ddc73d0da61c8a8bbd01d046a45da689c54f1ea146c662a8c4f04d54b263db8223228944ae10f8ed30fee0e127dfc2fb0d223efa969c44f212a37e43d95185a30a373c9698d20a5ab4b543a0912b2592198c6a8872107c245848d88deb0952362c32987b725861b8c35f87ad0066027435190051a26088c132826704ea46ec8648d0b0c8e08dc3578ea71af94b563d780930f594b4e67c8f5e9d4f3a9c35852c9a25646c496487aca5a32bb47488aeea59f01d496252cd9b5228a451e52c38e82493c38e854d1d020f8496152c9813a024c9644d7ba2c240141848d7aa5970aa468e52c98f5e4b1e86791c6a58b0b8c41082e4a5734ae479c512b8dda3a041f08741249e1ec46698cd52256079c3d6803101e63c82961c7b103ce1eb401880f31e414b060b9912e9e63317479852bf81d20df295ecf8318e63d9a735c1051cd536a69098da89d83484c7604eefa4263bba7edd2131fb535969098d64a5771e2c2c88f38a573)))) (q (q (ReplayFast.packedGroup 6 0x168c87791212406018488a8e591b5e45a438f4c65a382027486380ad012e026c823931101261ebc0ec81d503c2074c8b08e630466319490591570c7637849158fec98cb1edc32991c70f6a37848c98fb91f2e099c928828d051e36dc1f083df07ba31943d891ab00c23b846d78e0f01e20dfc21e81950866425498b8f4b1e020e728b4c3e104c93fb696a87b49e0f12ac3a08562a38347048b081dd03a607840ec809b01261ebc04b9047218e02747ea917f1a52018489d80eb22b2019c7b791390f6e17dc2a48d490f66194c2d191c721de448410f90ed0f6a480c2f092f51a8a1b0435b91151e0e1c7a8e0c2191cc53c1e78390770ece1d8a88ad2030dda351c86d84a50aaa15a2863c0970136411c0ec81e1218e44547ea80970136411c98880930f5e07640ea81d303ba45843298219043e398c69490ed238243b481c8f610f6639a40168feca3833c0c07581991ede44e42fb843d085635243d98d990b461bb489091c122d2494a88ad0c704461eda863d0c71cc602740ec809b03c2025c8238db9222a4c4404987af03aa074c8b08caf0f6a45449548653202d32be8238db9195e4aa43299016995f45148238db9238e08cc6f08f9705a60b546db8c651f723c0c63c8caf197632ac29f85f50b463d84838843d0fee43ac79a83811a261ed411a83f91c7a435479f4d13873a4c2c13092151a26379a838cddf22be0f841e982611a42383c7a08de71c7e427490a907099571ec41ef80f3070132ee65d87b31d1606bc17a8cab22e247fc1fb8f409b4b36946d44c658b2e31941ef92870f6141c671d90af9a92157a689ce3b0abd431e88a80970136411c98880930f5e02740ec81e103a607748b08d29218e445404b809b208e024c3d781d903aa07840e981dd22c2344c0ee81d30b2e42bc8764d138f7211147c582d71cd240e487650c79e063f548a280eb22b232ec63c865303323dbc89c85f7087a10dc2158d490f6648a42d18f3508a21e248e391210dda1ed48e090ed046a13248b48e1b19f234840e3839d05ea3c0288ad11525be4c0c8b081dd03c2024c04e80970136411c8638b3d262225247868fcd1fe627bc7e889330f5e2d440ec81d31a261ed456c823520e235145618efd1d4a20741268de104ca2eec016803112461ec44d39105216227b450189ff1fb23bb47ed8fdd1fc63ed48888cb320ca1ecc2d193009f6b2e3c89d80eb1da63ed2752d16103c2076404e80930f5e025c04d9047218e344c3da81d504de3ee41468ee125be4c0c8b081dd03c2027404987af012e026c82390c71a261ed40ec8efd15b22b0c7868fcd1fe63f444f7826700621ec44d390b113da280c7ec893326222524491910513fe3bb47ed8fdd1fc609bc1468fb921ce2eec11a8b3d171e2d440e98c651d4a3ed2876c7b1006243b2832c06f227233e407290649fdb44e403780e51a413b867ea85a31d153196133803122a61ec2838d2df2606431c0f080970136411c0ee9161013a024c3d78d130f6a08d456c8b3d171e4c444a48f0d1f9a3fcc4f78fd112662d440ec81d503a618ec31c863704ce3ee4561826f00623bf414689230f62269c88290b113da280c4ff8fd91dda3f6c7ee8fe321ce2eec8388fb507f23a9481c87b3089e041c6328ee119f13a9692e930d012e026c8238e05171e02745a881d903aa07840e989f51e063f5489d8e8b1f7639349838e63141228847cb91571b4e28a46d282bb1626290c6d48be51c3e3bbc90d8acb1d4a2b845878af716422c347f68b9f0dc63c727dad30325be497498689bb0bee3c647d6905913ea3c0c7ea8fb11c9a4c1c5158a091442443c5218fb31f6a3bbc6d48ec124322b2c75f8faf1d4a2bdc75c8b0f161a3f945918b1f1fd22cdc7d38b4923ee463c7828be5088a49e2838d1cd1d15344e35f86311a89431e04b809b208e07640f08fd5218e0d641b5843d012e026c823931101261ebc04e81d903aa074c0ee91611a263d9483887b5187e34ac1ef87b11bc23ee47968ccd19964702796c2331f2e0aec3da8d2b1eca37fc7998f351a8e4c2c2fb92871e5a3c0a689ce631f2a3dbc89c8d491db61ecc2d18f6506b210f41ef87b1250e14c478185df212a10ac8b48e411b32159c37685531a2541c63189070a18f025c04d90472622024c3d7809d03b207540f081d322c23cbc1ef87b1218e0f7c3d880eb250e0662863ce631a563d948e387b51bc2431c7dc82bb1eca471c3da823507b60f749438f03235606648af80f51a2635249858d85238216ac9318f610dc609848448def072e3d7c1fb82df1a42426469b50c7866a431a707c6e31c1e3a126c2c5a90dde498a689c5f71eca471c3da82351e5a47042d486ef1a253cb62d58f6104c23d7c7458e4d24a74c1c2648e1aa383480c86d80331ec147ee3dc876d23f5383e3808e0e98d3444495350359bd63cca82ac81d04c94c4698880ab0152029c04987af013a026c04b81d903aa07840e981dd22c241543dc8445203a3e2c7c68db92552471c3da903518d249e487690390f6644e41b5837301ca36bc13250358f5e4aa48e387b5046a34a422285f71cd232cc81a87af238e1ed469485f72382494c90184c91e523cb406980d522b2109c2118daf1e02357281ac7af18d2032c81a8cb39c2e1af41725035a3823cb42649202a0ab458482a809d01261ebc81a87b70ca6) (q (ReplayFast.packedGroup 6 0x1f0a954d16103ba074c0f081d90126026c8e092d71dba4c447c586370c7237fc98c863b046a03ac7318db71f2d3e2e31d87b91b723cbc2228d291f1618c431c863724064aa415587b71db60ddc7b74e1b844a3b8a76dc2350f5e352407c810502063b6c63d87b3239a13242a48f9d1c3640340d084270846071c0e78daf1e5238ec6ae8de7063e3c02794c55f1e52485472f51bb945627d46d353119dba4b5c11a91c12622024c3d7809d0136025c0ec81d503c2074c0ee916123760fac6da92d723760fac76e82352382024c3d7809d03b207548b0911120b645448ac824d00ce01843db8d450ca61afc72f828d1b5e3a2c86e90de9b6b1ee46dc8f2f1b6a398422287b71f1635149548e170d4209348cd900521ce482c72f8e3b07c20f641eb83cf051e098414687b11ec214fc2fb92a71d421cf49068e4122e645dc6a48cb71a424a3c3e18c711ec94a9e39486d321c245dc8574f658aea3d2a8acd05b23764b5c04987af013a45841f58235049a019c3db8d450d7e482a82dd05b22c24a5a905ce171cbe31546b6505ba5ae46ec1f58edd046a4c4404987af013a07840e981dd22c20934873905b237607740f08edd25ae093487383eb046a4c4404987af013a07640e991612416398c7b0802d04c609848ac8dcf1eca471c72f869ea0b71edc6a286bf1ec2098472f5111a3821b6496b91bb2622024c3d781d322c21114888905b254e4c64331866122a21edc6b18e971a5237ac2528d8b00664a5c7b04e978136025c71451bb9dba4b5c8e09311013607640f081d303ba45848dd8db90db23a5c88892a722a236ca74bd1c103b2026c0f08edd22c207740e9809d012e024c3d7931125ae46ec6dc86d91d2e48ac73182351eae47040ec809b03c23b740ee81d325ae46ec6db908e9eaf36cc05780ad22a23d5c38f85db0aa2153c81a4f578f620f846458f571bc2099c77a8c9f1f2136ce36c8e970f6200c494b8f609d2f1cbc29f871ea37746ec74b853f01ce1ec274bcc7b1d2e1c7c39780e70f6146ee2a491791d021c848dd86d9242a1ee479783631f353a5e11a86d90da621743dc8445072648542a487209dbb026c04b9046a2f30f8439791790f6145463b580670f6d4c663dc8653201d4b5e8e080930f5e027404d809703a607748b087b50d7e4b5c821901d26321ee48a886311dba194c33186610d461ec43db8d6306363a5c1f080311e4231f47318ca11b654b5e04987af013a1ed435f91c1262207640f081d303ba45846da91510c621b6495486530cc6198435187b71ac64b5c18d9229256a0f8439787b100623d5c645902302c23da48c18c69192640c43db4c939cc634a40818d1f094e3d8403182c1192609947488dcca56b4584049809d03c207643da8db50f5e454433186610c62470436c92b49b6b1ebc3dc84451f164aa48e34ce9895633b46745229a42a0fb438e52d78f6a18c43d786bf0bee12ac67690caa383024c3d7809d22c2470480292d7012e026c82381d903c208d491483f91b6a074c8e080b12452406c8b081d303b20274049809701364704057900524520fe418a87b70ca61a9411a87af25664a5c31d8e5f0c6e18e46ff90fd063a411c149828d07f208d42fb8159250e3c0c9838e4d221e42d4800924d089635f26dac7b91b723cbc22281031b6a3e5296bc7b50d7e18c43515229a38245840e981d9013a024c0579005062a1edc189831d0f5e17dc91492a90d421a9436086b725ae1144222843f0896113c88891ed0f7247f479a87b322423c0c987876709921ec49468f871a72454a96bc09d0126025c04d91c1015e40148b0922925521a8431b863903ba074c0f081d9208e1ebc96b92df26060274049809701364704057900522c248a495486a10c6e18e431d86a51e1a3f347f989ef2622252449989231aa649244f68a031d6e27fc7768fd11fb207740e981e103aa07645c780b1062a2c4c3db831d158608d482387af1bfe49e494387b121da0f7c7318db7191608648fe8dd51dc6347c6d7900d1a8637ec88652798c7218dc6ff91210d6e1b0470b863b238e15242fb823516a227d478192791f7636ac07980f10f62405467b876720ee4a342b987370ac6159c71d8d49233643f46f38e0f07ee42246be4cf797ca18e431b8dff0d7a2ca435b86c10c762b642a485f71dfa08d47028f331e6a1b8c38b870f173e2eec67b8567253e0e8c9854dab97ca3c0c4fa86390c6e37fc89086bd16521adc360863b238e2b642a485f71dfa08d47028b51033210f42198f331e6a1b8c38b870f173e2eec94f8cf70f620f7c79052d78f7236e493c92d721d9454e0e387c2a5af4b5c8a94dfb98f232ca67bccf70bca4c3492e85730ada485c6fd8daaa53f385c2b185671c764c2c87e8de7074e0fdc6be5229813a024c04b809b238202bc80285490f5e17dc8b081dd03a607840ec83150f6e08d48239229238245840e981d9015e0c543db823508a2111488887b923fa4a5c329863b1e6a3e5c21e91751cc548a67c592970ca618ec31c86371f2e37fc731912121da178c93c80eb245206647b791390e1e10f46a487b31e6a159c352929f0ef615cc35b928ca383025c04d904703b207847ea91c1218e319404e80ad012e026c82380930f5e07640e981dd22c243b48a2853f1a5245fc07586531f2a3dbc89c91c71a9203e476d87b30f6a) (ReplayFast.packedGroup 6 0x147c801500f8f720ccc982518b967a2cfc632c2f705fa1f0a907c7b10062483a982d3050f71422606691aea28f1ec41ef9146a0831eb482090889fa329047775113a2261ee47e88c650f6248543d681f10062462c3d687b90c6e18e46ff900f2381462e0798f210a9a1c7437786ed23164a5c9248feca083410488b511398ca48543d88fd1222644542a491aaa22b44541fc86310f693e761998f9ca22b445490a87b11fa2444c6328549235618ec31887b51c8a32027ceccf91f39320664086310f6a08d431d87b12226111409381251b6e443481392d9239a1eca640c7b10c621ed411a9113088a32041a491cd0f664b648da51cd8c6218e431b863b0a921ec42f991cd0f6a48540f3817f024e46d46db8d27203643e48f78d1f0f5e147c7478e3b0f6a0b8c6368de71a8631846d78d550341391613c8ee30f59445690a87b11fa2444c6328549235618c43da91150f5942260188f649fa30f7c3d84c658f5a358c63252c38c621b6496151ad98be46b2632c7b10f5a00c40f38a35158626a46cf87b515b20fe41fb8efd1376270c63283df24920c3c18e8313062a2d445898fd102e61ed41fb87ad0f6200c4632908907be4924189831d07ce2b0c51a81e715b23bf44d48d9f07f226ec4e1830f16a20c545898fd124ee113c0938e450f6a0fdc3d687b10062485463287b9211215341ef924906260c745618a3503ce2b6477e89a91b3e0fe44dd89c3061e2d4418a8b131fa2487c36c91ab0c7618dc31c8ee3204648a41468e8b03ea3e7c7804e4581e63d54722844f07224a7c86090469c8b391497f8cb71da632d41c5919119323a240d650c180e63d3a7e8cbe5165226a46cf8ff322223f443d88bbb0f66282490f8b8f1c0a03cc94f83811eaa32d472290c102d63e544e7925d1dc3275c6da50898f621eb401881e7211203cc7905249a492099a844c3df0f6131963da87b10f5a31940938125012e4222632c7b50f5a319488a51ab8e42217438e516982ce390a88ac7b10062404404d8097211131961ef87b0a18f0494735529fa0860e246cc843d06f5487e3dc86d9243d42266f0910ca2270ccc889501b857a406a707c06d05fe0b92710c42f1c4133de77989cea5b30af496c501587be3e726d5c4bb224144366db91e91a3949e657b905a9d6f1ee43b7859d1e6534c6698925aa49309cc13251819eca46041334f0d853649da69ccfc11c614a360c181851a394c3e6358c79230d3c268818f09206944862c790ee9f2b2cf459f90dd05fa0bdc8c85287851a3d7a80dc07105c536ce6d98bae9c3338c44ff5299a5321c82787ce311b4d3efe59e8b3f21423efa6bfcd7f1e1e38626e6cacd15c13efe34b8fbea15f42bc7a74e9195c22cc4818caf71927416c58e50b3a60e34cc8595081939a273c7518d2f2101469e4ff91a6a2931ec40f39148a3773b2c7275147a28e1ec28d3ca09234e284c8dd4c69966238728c1ca3d1b513da671889ff142545561758c6d22a943e609e80ed21f209aa811c02f052609aa942c07525094ad63dc86e30f12488c74252298f7249c46e94e8d8f6611247464f918c624b0a7cfc173086606d47cf4c9f845e3dd281ac26f0fb209b27abc42b01e60f7c8e9837c9b670ec41d98d20a4d31dbc9344e9783763d3275ccfaf1d71358e04e809322c2471c3d74f65861e099a638c6130df146268c487ae9f8702bc0568266a613287c9848a20a427484c7e18b291df23f2a947d04d1c9d45ce3bb8f36a4fb49f43d952a78ece3cd285dc61521753d4628f8f509e2735bc69184a11e25482e2f785fb20ed466e69492029f8b26ec7e250ad95b21ed45618efd215947762a2851f23b93f168a18fc4a01318448044e619f4e3fd286ed0a11a42456659e82fb167d3f1671890e3260545ee59e8b3f214245ec72450f78c22186c7c04e7388aa112473950f5a4ee3a0a840c57b0b06348a983ca1f260e28827aec0ff1eb943e66d7827718d947462ac8f06a5bf2cf417b8b3ea0e7191c691530d9f96484c7118b129f933f2470c525da4ba4c348395303a6064b7c8e85213a4ba4b7c981921321f2420487a90f71f8a2d4a882d30325be441275cd25d1d713ece96f93031f653f9692e8fe49c3f497470f4d53a5be354a75ed25d25be4c0c9098ebc9b434b7c9818da09f634b7c9818fb09f87497498192df24263f0a8a1d2df2285450696f9303228144fe96f9303227d365696f8d949b274b7c6c94e31a60638c27d6d30325be3eb27e9d3031fa5361e9818d8713e2281a69dd30d1a7538669868e18a0b749745865111a60627ba6dad30313d947ee92e8b0ea01b10f42158f329f3b03cc2158386a0d7171c8354edb81d23dba889c0f308560df2954c6c32191455e07b8f6e996b0e0465a8cb786fa32dc1c04f8b9c5e2822988c7b101da3d4c648819e9dbb10f48a88eb4a5af45840ee81d303c20764049809b23824b5c76e93111f1618ec31c86370db237fc8ab916103ba074c0f081d90126026c8e092d71dba4c447c586370c7237fc32993192552444c31b86390c6218ec3d78d2922723dbc90187b31db613247ce900d0331444e0ee81d3238245840f081d90126026c96b8edd26223e2c31b86391bfe4c6431d82351cc636dc7cb51578f6e455c7318d291bd6444c8fd87b7055610bc21051fb9e6647ec8a8915a9cbf00c47b04f299a6a))) (q (ReplayFast.packedGroup 6 0x48541f5924ea487490c112826699bf337c66e90d324b61eba846ce2f211a1eca7d5c24d1f55394e2358e529aaf355c4e68ff31b3e26a44d38807139d393e72787b49cdf09347374fb19f6238c289fd13f1f5932c689f8cb09b3719746cd4cb986b232e2931d2630f6937be1268deea2e345c43da4fa182ea3e82990c34b031a44e279ec7b91e7a216c7995075849241d2763c6631d8d42c685892469ee33dc43da5201a4021ee298fcc4518823a8a79fcc4b188e3a8a6b4cd4902aa1592808c031202145b61f0909ea2a310f43b6915122d9313629a8720994332846268d6898ab3d0462a8f3e9dab03cc76a531d805e4c7276ac3df1da936067038e36a46b48d46c0531d852640ea7acd2150e4934e639791e29f8b3f1469c4dff9bfe1ee2838d0710f71316662c8f58a1130e743fe8398a02f1edc1119016a35f46bc84480c719f13c9e3718f26a0971afc6a2509fa13e1c827b3c72f00621ec27cbc2331f2d46b63da83f9007e316c93752bda57a46b47b352f387a64bca83ac2311f2d3c9e39d8631249d407e0b9812d01d6407a646cee11e32491a69cc9bb0f62269c78c8d38a5074a0c1c9523183d210bc0bf9230a31b111c8c651e38da6478a763c5a721dd372e3dc85910f12372a6eecddd1a414b2611a90de9eb7348410f8dde99633eb48c150619d663a8a89ecb47227936261118d889c73317c71c4f0d836206cc786829d0546348291fcdeb247d350695e8d409b4b3b2c6d24c899912455268ac0f31a29378e6f187b898b720747a3509f90c21c7a853c2171bc2327a8f1c73d0e49397e3568e5ea12727f48948a192125397e3d681ed1cbd36966a485251d613a3e71d84ab1ad93d766908e4d1eb93eb66ce8fcd13863b844ff8fad1d1e38c2813c72f0e3d36463478c650d2a364296fd2df16793ec67d890269f1701748b54fb38f5e24d486991429ce33c5c73851178f7237ac7994ea39d463c643d84f6b9b9e3daa718cd9d1f9a270c7708fc11c62445c4fa8fb11f663e2c6d24cfb87b243a2829d2271a65378e2238de29bbb33e4115839ca3cb03c41d3837ea55f10cc6f24e4fa09a498c7274ed18f66041c7684c6fa1aa31ba8b5c0f322d53abe0758e469cb73ae46c15281a5020df265cc35b1972391a64dc0f10396065a81cc4dd207137fe6ff8f32a4c70a349314c5d9c3e3f9a6f7c3cf1afb0a447714f05851a0a4c7828d7ca4c708a47a04e6fa20639bc13752e3889a3a82637ce4d18de3482738cd1d1ce24b8a6c2ce4d019e49da719c0391c65479e8f387b89e5b1afc97c8d44a16f2e7c70290b69e0b07340e48d20a56311149584f1d899a370430b87910d0531be0308c6ea603111487050659c7646527dac4431d413ba64fe8ee9230542c67de8f191dc145de22291769d4b03f41d3909ca1ab06c486a4e4fa2e2393a76cc6b71db145c601c8293232943560788e469a2749dc72350719e6a218c7994cab94523bba65dd0430e394bfe90c92fe995f13347c3530d95f647ea75ecebd2619494e3dc8333088a378a6d0d1411b423bec97b5299a5321c7298bd1cd235549768468eb319ed4b7e59f82fd25bd448e3d883d501e6448a6d6c031024a404279dc6bb0f1e17ec79d507fa0fe46e2748cacb1d2134ee69d8daca04f36948138fb29f2b2d146c052c183f24b027d0c0e71f413a2690d8ae499330c4c93b4d919a6a1f126d1cda31b21496e4a5925b129146462bb85790f8932d62528e76a0131b6c8044cb79b263f0297fcae521832bec88851078246441a827c94b209e2522767c1f51d9d48de7009236a53f43fc0cc511793ea27f47dd91169e032cdc5a45153939a05ac4e7514193ea3ec497b8f8b22813c3693b82a11e1935f66be81c322053ab650f8a211d5a454a67bccf713993f9626c90cf2477147c91d4d9b8f1643328bbcc3b186e45da89dc33702f644ea6cbcc39186e398a7edcfdb1b2d35966b28d969fbb35947ee4d3b9a76366a6d1cd3b1b4547ee8fd8fe49d8347ec5915111a3f62c826abcd5722213fce7f991109ddf290c7774db593b236d2955d2ab0f71498693087b2a1b7480c86d4e219c421ee287bc6d721ed40263269008a53b0ccc94e52258d7e48928d3c2f1089e0a9c190806f046a0bb28e2cccf238947a661c91e8a45b48b43dc4dab8caa36aa8eec58d23b941be300906ea4cb0f84932502585524092747ce8f234d3ede7db8ec09d1744f47008b449aab01740cc4d3392962524699907c9eeb089c7ba5141a2823b026d9cdb3175936a67588c6b1e914b765148da49d1f3a3c96e4f0d9e1a39327d9cfb31b514b060f392c098c314847d4509188564242636ce311f75397635683151cb93ede6d08e2f1f6d3ca635e90cf0d494aa63da8631255138462658e10a5531ed430f92a8a5bf4b7c7948eeaa48f491c6da505b95f2416a876c7b103da04948764e8fa04e28a2649cb31215b42b464950c98f6a1afc86451c18bf2470287cc3490696398a63ccc7905c934c64a589491a6241f280dcdaf1dc5473631c863723dd4b6635486b50d4d409e77d8a0aa0e741cc7604d339a66496a948d2910f65443631891aa9903363c5d250739e1e3eda75ccac30f6a2b6477e8eb89c8b39143da529395da2bbc94990729c8b354488dc61b22354a76236929ca22b252c06a8948a22f469c7178a289fdb10442038198a383) (q (ReplayFast.packedGroup 6 0x1eda646cefb207224d46c98fcd191a3fcc6c38fd91fae280450589f50be6162c491904520b13c263d98a0b1c5e4dca883cc59220d43c6083924ca5db1ecc5048efb26e54c26984931f252a4bb298cc21f1dc5441e8838d9f1fe628d47ee903f1b3a42c29c9c22f21f9441e3da809b134e26a4883824918b228d47ee9393207e4edc04989331b263f349c38123012e39aa68aca0b0f66361c7178fd6a07f361c5018fd8a20f3164883532b87be4caa822c4dd0f5e24d48698d52a20f36747e68ff31b0e269c0f689a90f6a026c51a8fdd276e3f645008a0313ea4e1c717817302463f5c88380931416025c822812302e607b404b9107255a11a423087b90b223c5c81f8e631a2a4c6481487b69a2b345487882190866058c0af8f08a08b411499b81731f9a26a49c389a70f6a4ee4206903f1cc64e5c69c8dd6a77316443d789a9134e1ed49dc921d1c96198c9ce91210f6e16cc21c8f330db240aa822c7b9204234e4083901d1bae4112810d0211ead48763d789a9134e43242ad8f1b208648729dcd3b31d5140a615490289c971ee44d380311352351c9cf8faf0f6e18dc18a8e4b1d013ebe6a38faea76f28243d98d871fae3f6477d89f514014ed61988fe0a7671b8c90853b1a4061ca29d7c42303a2067a9d6d21507821c829d5c829233a3c5a9d4c17921a94676111919ca51b30f461a928d1f153c2e3968f0a992b325472353a7989231040f48e4d00c205cc78153a5a4e2418a9d1c0930f5d4e8638b93329ed71edc1558f6a9e8b00cc0188f44a73f1ee46a38dd2a33311ac8cc522f830205cc68087b2a537019c94d51bfa37e48bc3dc4de38f7210ac19981791bc53ebe68f851120d1416e93c905b23863eba9cecdab24de1eba859d31f252a42ca80bc7b7062a405a9cdc21906f9376e3d985f90a3e376a6ebc2311bad41fe3d784d9099241fa9ccc7b90856494a6b0c7af0d7a35829cbcc3d04323d5a9cac06b05cd4e4e7f98d9d1f994e46126813318bd46961a1846b2349384670887aea6030d0c98051d981fe0e9c1cb4e6ba10e39ac68e51a582fe4692945d28b107a47626efc22307a60cc49408ddf1b5e4bc26ecc51f1bb14e3e2e781b70f654e3659e868f167d469615591a4a7172b643da8efd1fc53e967d28f549b9337ac6e44f519ea2347a9c4c099236932be3c58caea54f1dec95350c98a9618e486b5125a24a432267fc7b50c6233fa9c3c9bb1e324e12653d0931fa146f635f91349d531e242c886e31ba23aa292dc66324b53f167e28da69bf71ecc0378dfb1e99328e6518d209e633cc41454db9987e30e43dc83491b713df631d83e107723a028d0c61d23413f8611583a5211134e692393371a713f7e7ef8fe123862b9297cc7b50d7e186c97c8f7ca4731d1c91c4fc19b3a3f02948d291230533fe3da90c90e8233fc8de4ca39946329c175511ba2361ed29c2c9c31dc14a1694287b29e5716b42d98f2a9c1317c47045383887243529c0c257233942be32b82b719594d7e6258c4526bd417682e90aea6ff1ee4235818b026a04dc1e38fa2a6fb1e1c3278762a6f707d40fe87c29dbb0c5476e52af998a49dc957537982e215d43d853778ac616d42b2517787f245da9bac7410c621c82873c24d21cd339666787af0bf2436c35e8ce4a21b1d048865373942e28b29b8ce77204d4dbe3dc842f02fe0aac929536d8be218043e24f638a363d8a6b0c7af0bf235829b5c9cd139e15fc2c287c4a3e71d048f94edd8ed63b729b4c32124c54d9e31c9116a6cb025c7318dbd042e417a9b1c6ab0d52381a9b0c3150f6e401432986a4a4fb1ecc224927ca6bf373c10e9286a6bb0c8c3e1535b8c7609348d551a5888a46929acc09d0f5940a61179028a6ab3d9c1f09354a6474c8c3dc5357806e3d1a9aad05526a940fe080903ea68f0a349a3535587c23d9c13351278e6e1cac3924d5f8f6a2b646af8fe2a65f4cbc3dc4ef1851a0a4c8e74c5781e6315a92cc45124b14c963189324a41f1ec4079920ea5db4bb47789126a6a71cf438e5351887a10ac838516d8852371a873c3d321cd4bce111826f25e645b29a7c3e107a61c9262cd2d70f593d8606580631ec1404e18a80312025317e1e983f507953db63db843106023db27bac2151ee948063dc86e32401495692a8de918be31629a6d1130739339e21591749e471ab4133515781ca455a6c5c6391b1544e6075913899db33b47918ce71a4541a68348f50a6971edc21e82231d694d26183900519594d1e10e826c9a2b086468a52e9a5d21eda9a2c3eb06863e6a9a1c2ab1b9e0bb29a0d1d31a3a36dc99fc219193d371e2228dc6a02340443d8533d866641b41c1533b894215c46dd5339898e1a1c34153378a6a491a99ad1c715b22b0c96d4f258f5e12ac36185f9099a3c927dac4671f694cce31b863924514cc638f91351a8d34f60f78d3ca65f1b649974edb831e3b6a997c76d1e794cb66a387b8a6570574077814ea4df1ed4192823524dd3d2676585f91e914ca62238333236d44068808d20a64f0f841e9909ea64b1b8c39d871ca6471e1c900884b1e7133962668ce4a01318bc8044fad8a6a478a982c7b9067211ac9824de5836a0eb46f250b983e242e2718c43d0852445a92dc4b909823caa981c2351ffd3f166ce8fc49d8b05cc0f48ec4a20b441498187b0a3cb43cc40991e499bb) (ReplayFast.packedGroup 6 0x450a854d0a9252a4a229c6ce1706423512743ce87271a464298ac34b262946468c892169ecb09447b253cb88564f2c7ad518780de0bc48c34f6580620f7c10c8f64a11704c4899904721154b6631892d89f370ccc7cd53bd94263ef49de8e18a79f10ac8f253cda5ae1eb29e5c42b21e54cae0f6803126554f2632993c10d494f1e31d871ea78b349c901538f94424e3c50f5293989631249684cd799ae336494953c39882310c96853c18ede39d43bb8dc2a77f2b0c64650fd9296450a944d2891d453d867b087ac98b71ed470b8c5b21f94ef679f8d32a77700c418a8223202620749894f57a01a371a74cd3731d3131b663691d4a057416c58e4d39938634e274fca0b1d3e1eca7bfc24b05263dfa99bd3371df632aa61ec2ab187e0cfc61e53379c324cda9cac46525c53b0693c8ec09af33a946ee4d9b8eda366a9a1cf8d1f071edc18a805f1f0532365658c8c9d3f386474f51119c3231b2858c9fd216143c622790f0991b323488852ff9dfa4bfa95fc341257d46b63da8235064a46b27c1c7b7044610a47c14f1f98b228d2638c3a7066603fc2238396a03b111480e839c9f47410c2a683c70e3939d63298762a0e71ecc5058e2f20e5359e77e90c0a45338bc7744e9f9426475671792cca34f088c1384c779df22ca45984c738c76385c185869e996703443d651f18c76401418286a099ef4bb44fa90929f632b2c7d850459c764112729c2ab1ca53afe5668ebea5970ab496552418e7249026d3cda71e1e472c67b5293a5263bf43da4e039a4236bc7bf51c3874e470a61acd9d270e26a27bfc30f1efd470e07f8394a59f08d42278325259d4b9e4dd92e6a223430488891c315c14ed66f0901d26054d66589866f16293e3604d8d1c98af1ec40f38c56a6330a3498c4f31851a087c135537f81fe0e7a844c23507d60cc4844937f19f209347988f8d26b24ed27c6c24d046a0cc484483eb089e1ee4235818b1f1a0d6461a4f318f5e0c9401b80751e614ed61268235066242249bf8cf9089e0fac9da91d91b5e1eb497a831325660c7462a8d5b0646314c13e8c511c06422493b83a320da4dec8f88f4a9d333f4496d5051831646629bfd37f066211bc873937f07d60cc4981823520a204dc0528e991a394dfe9bf93a30f594dfe2278235066242241f5930326fe32cc6398c7707d60cc422790f1234e194c12690e11a924c0c3d691d507d60cc49818e9f1cc547569d38dd5274232b473391d51cbe00cc3d890c922c2398c91e8d2b272648a468f92711c761c446b384f51be932ce8d383d3049a01bc22783eb046a32cc3d68e750f5a4e9c32993a122c21a7a9bfc7b926fe11ac0c58fa31f1a096c1ac8c70986b1ee49bf8c709ceb025c74f912d18e1469e0378c4107d60cc4981844f046a47643db92071b9e469c73a87b7234e0cc4227823523b231046e7920707d64c0c61a8d1d1e3e0f4c8ce87ac9ceb1ebc1928e7526864b1431887b922c235e261ac06f19661edc61a805b055a4e54705900520564584352502b8cba1ee47648e0c9ceb0bb41568e74a243385c19086a698e311ac19c83caa0671ed4147831f1e8136d69318d209ccf1ab41878cac9e1b3c347334d9d9b3a3b846da925f1f81446688c905c9a47348c8198c70a73b36bc7bfc02d20754ee62b993b91efd392e97b8ea31e1d487663692cd2306375e71792d49a733b8487d8d92a6d31ed41259368a4af10e492b53b98df61bf42b3508987d6422282ccee306ea0de40cc5045807e157a710c7b9088a3882788cf1121794abe95791289ceb1ed478f8e751a393e867e08f0ea37336dc9cc50218d72197c34f52d594123c3a715c7c324ee38aa943c21f250d4c5e1c1881306fd4cde3d98a0b1c5e42c65098caa9b27364c7708db524be32da973d039138636d49c389a9196d491e7de8e191e3226a2653cfd3194d3eee7dd92af1fb24bb49234fdf9f764abc7ec9129248d354e81c8d52a2232bf48884ec195fa3b028fdcafd23f5486e90d8fde991b486c5735219a4323f7a7d8d21915cd3bbe5158eeea30728ac8c14d579aae2802853cd571405361e6ab8d869fe73fcc50052af9fe6280a7ddcff31b0d44168828fba9b4f44146d34fbda20a27fa6cecd9d1f793f366ce8fcc9b27364c7de4fafa4e23eba6efc24d1bbd330666092aea20344043da4e6ba36a39aa97cccd525f130f661e90a698bf093462f53419bc24d0289fd13f1f6137662978dd8a45f05fc91753978ca649a2953d2a70f71496e26c925aa6971dbc9a5513982ea44e299fc249267d45b6155916ca6c30c3c9b04de58866379276dc3411db54eb631d93aca3ab47543d652b9a5721ee261ccc39272d4d7e114935ea613270c9848ee09a2b2b0c9db4ca79fb2329a923cfd11ac9329e6538d64a07f410c36c8ed2a76f4edc7ee8c5914694ede9db89a91b3e3fcc81f8d9d248d4ede9db8ff31b3a3f32883c7b3141638bc7eb53b79b0e4edc8838d151fba316451a53b794023f647ee8c59146940e66c98fcca20f27d48838fdd146a024c81c87aea20f27d4883903f276e323404992e70f5e24cc6c98fcd21624cdc9c389a70bf212ac3a0812322c2026c04b907f1ac218c498b92d520421ee2973c17301261ebc4998d931f9a42c49c389a70bf212ac97392ad22c2026c04b87b90d7e46e478b859126c216ec7d091fd26ca))))) (q (q (q (ReplayFast.packedGroup 6 0x48764fa89a71b3a27f43d891051b2a4b3475989f5243a4b3484690a8a6572cc49e190309da30f4c126821f051a09ba925d215249648328dcd1b90f71379617c8de4a3c3450475c51738ece45ca6f8cdf10f71376e2d28dda9ddf354493f4fa193763e828f8d1f104c94e6e0be9085208e4e6a725c9f521424564725938f244e45ea6ebccab1bae3bba7d0c7b1134e3c647d04ecf8f6605cc767528b8e8214d4945500ba01639d288cc6d9279949de93b9118a16f2e3c70290b69b1f2e546c74c6d8e821b6431892c18e5e37da92ed25d258231b48719104a79b1cbc29a872499d31ed467487aea583475492eca0914261ecc966925d243930d67e68c34a30b461469052bb8f72197495d508b8f721e2c84553d9a14e44a2712ce2527b21ee496093cd0dc643c29e6d3cd27b21ee48f086530ede4b0471281f91da207b4091933302e63cdc6cc916108a2024c04b90d11a8a1ebc8028031265640646d48dfb0202372a80cc3df1b5e4c4c81d821f1bc24064074814ea74b4e949f04dcb845e398a8f0d2c11da24eec3db52c18f6a4f643dc92e90ca6358a9e6ce25279a3b4409192c0a117193c79a4e258f664f643dc8e250dc6422c7688eb527761eda712d08b27b21ecc71291e1046a0fe43dc85911da207b40918dcb249a040c6e9865320861bb43778e3d1d8636ac867939f24064e348848d25249a03f482182351c7a040c6b88f7f22a944266568d45200a00c41ef8c5b02a2053c1b280971bc2099a6e5d3d90f6638943dc859108a247f2712d08b0f6e4eec7684f5f85363d7a845c7b527b21ee43d9859101261ebc04e92e90f72374c329908a9da34f649e687b11da2410c71292e91b964ccc0b991090e7a493a6e5d3d90f724ba43b78e251da2410c6e587b2a2130f148844eb58ede16443c48e749c4b389475a90f10f653ad69ec87b91d6a3b4482185911ba53ad671290f10f664f6476890430f7216443db8335066e389404d8f8d04460c54965805f1d6a42941a99259249a03f49ea92b69c4b1ec43da8ed120860cc43188741249d3b4676893d90f724f3471286e325d2194c6e99397257206043d9845103f2465c73d8f1b07ea0f241db93191b624f643dc86531ac536c68b8928e9cf74ba49ec87b90ca6358c3da4f1b8f721b8c99987b10e7a493a978c29325e138969ec87b9013a389478d823507f21ecc2c892e90ede194c6e990951baa1bb473d8ec31b56433c9018d4502b2316a9efc6d9204d481626d8d469d87024c3d74e25a7b21ee497486531ac61ed285bcb93176642dc7128ec31f9234ea845c6ed0dde4b1a984c7b90f164d0a8c2c22d23094d0e9a187b8a35b3df41324d3f8f0634fa9a1c65d25713b469ec87b925d2194c76886e326863c6c6b187b4a6874ba476887b3013a4d0c0968e62a6874f643dc86e30ca61dbc2c8909504664d0c6b187b5235a0fe43d78c5b1b564c22768d2e927b21ee4329876f02661ec46e993331b324ae40c0924f08a2485439e87b310063b44083807321154cbe36c932f240a409a991c7b90cba1b8c99152ada19e48aa706cfc91a754f669ec911ea03f43b49a0509f884a34f29ecd3d9213e18c480f87b4a7bb0de49ee53d9a7b2383497493cd213e062c95693df08da36c480f87b4a4eb136493a4db18e761afc9278d450dce36c29efd3cd213e062c95681f91c1a465c9ef813121ae3c9c3da80972681435e224818b03f24f7c6db8e7ea03f026c04b934123a6407a84fd2e91c1a1ecc9cb93051c1a4ba43d993d91b563744901909f0dca1cf4927509f9c1a4ba43d993d91b5637449018ecd23ae427c2fc85250e7a435c25285570ad54ce630e93389e3b1af43258f1c9b631b948674fad8e5e3eb2750c3fd1d4149062fe86c12481383670691770136025c9a04e0d9c1a36c43da86531ac536c66d882bd0576394c8bb8f8c9ca736c470686571ac61ed26d8c17f273138361998e0c9d4308047504e0d9c1a45dc6d84e0d8f6e11140bf916d08da38349ec87b50d7e18c489a8e530eae4c22729c7b7088a05fc72987b50c621d049275309a00e351a87dd0fb1b393aee5dd8eba9e471ec4876803107be3c8a957ca0b255e4c249b9500789b6401a791d161012e398c3528de104323c8a6d8c7b7233e36c29f1c28f062609c29f0d2671a8d408626c9020a7bf04b40c79196a7bb0dc47714f438d5617ac7a153db8ede1b8c938937ca7b3024c3d753d78a6a44329a1c15302ae0e4a6d8c09b0f6e36c49a150fba1f64e129eac02d0526099266bcb3119ae40c26a9cd9321f6354a7fbce05231d3b865c98ee09b1f363c5d3518fa31e3fda770d18f174d3f6659b8b4a9fd72cd47f54fd7966a2d2a7e9cfd31fad361e6c38fd89ff72f947fd4e2597ca38927e4cbe51f9141a65f38ffaa5f32f9c7e44d078d3e341c35051a1a342347a641c3a7262e320c84e4cc199863302754cea90f71485e3169216a657048c9954c5b8d7e316a6cdc5911b354e561f8939499a7334c97c4ce5999633346724cd599a2335483450e78662439a8c8c461232144167de9104a4b7167492d5139866e44e2814c24920513b6e0928eda9f7b36747de4d7987f235e26a9cd531dc14f4e1f08268a7a3387c7f451a787be469a90bc6b90c3219129c0c223270146461e88435063234f2764cec922d9441e6c39106a513248c7d952959246) (q (ReplayFast.packedGroup 6 0x3eec5c78e251376024c49992e71e361edc3d785f919fe3bf498285351e322c4c51a87b916a22ca42248dd1173e4ca41998e05046a3d8c7b887b91b46460c70c8cb7134e431c7314f719fa235947b88ac3243231747d38ff520d234ec97c8feb25f647dc83c90c125b62b646ba91d11a66269c95051d79b46431c731528b8666460c70c8fc122864a2c4d34e0d96a24f447808e0c99b71af432585f90a6a1cf43c88cdb23ae4ce478951d18a6a47426e8c5351ba24b82950c92319613eee5c78e251376024c499918325ce40e43db87af1b5633fc77e93051e863bec5898a350f722d445048fbb25da3f449508b9f06663814807846708be43cc77c8ce512462b649c58ac325b643049e88fa71fea41a469d92f91fd64bec8fb8f01206242ac96690d71f7a0f7c079894908564702879c7b91c4a4c143db80930f5e4a847028333173e28d44dd893323064bb47e88a09171e4b9c78d8cff1df62c4c5948235088a3d8c7b892cd21ae0f7c079842b21e6453483e89231f7947068d78382a517252c4a491cb07be3cee06893ca99cb1ebc26686bd0c96339479d85f90a6a4a2c3a091c1095635d47838f251b82347c30c92170d06343c9f24f638a6a2cf459f8f630d2e1a44720915d217a38da950cdab0bf23d0c29a873d0a4a3744950927f24824cec8eb8e3724063e4c6a690bb1e223c4c83584bf1f0a130c7bd877d21893dc66b28b5124363dc28ebc73d0a6a36ac93f91d69ee331747d38ff520d234ec97c8feb25f647dc9df9078a3a347449ba52e18e7a36ac95092e099ff4c1471285350f6a18c43a080930f5e17e48e0912519fe1afc2558d751ee233b48678cfd249d38367d38e0ca6572ca458987b720f23f5c9958fbe9f2f094c7cb4edb9db603a46a4814f0aea159a66bcb13191a42ac58987b720f23f5c66b8e48a0ff32dc96a5397a2aa40c49cb4cd3a36e37729cbd019272d3ef661a89bb22863ef2722cd311f6d459693891649ae34a4449193bca40b3e449028d7099d31ed43d786bf0e82458491e854b19d140de3da87b30f5e40dc91c86bf0b1e391281bc7b50e821ecc3d785f9206e12ac669907f2195372667092b6a1d72cc497d8e1d216d443e3d985910e7a1b8c3c4910f1bfa43ac95c8dc90b5e198493f8f509f7b3ef48718f68a1bf0cc4192823507d6437c91f92c499bf26ec65b8fc519be369a9ded3bd21063da26b0c7b30f5e35846ed90ce9dcb0fac77253e58efe381a6bac5f91ae9394e83e904f07ce3f82793c0930f5d4a866d5927f1c693d8e1d48f63254131a65948e2318d1435e97389bb0f62269c78c8cb71ed1412e049916120961eba63bcf0118ee3f62659c94b1292472c6599184a21f1ecc2fc910ea77b24cc6c993bd0f5d3cb68678f2c9d533aa429a873d24fd37262a2854b1b914d9e39e85350f7238543b6872f24424ec42ce9366a1eb1ecc0b990f49c4f1e047134db18f7249c488b50b3a59a42cc96a4d879aae361a78dd0a71b0d4f1687d90a6a30734e48534f5d81e2311c6218cf91eb94b5688891d525aa460a8f0cb291c3a44f485091591b063a8c8f04eef8e7a3bba92ecb291c46497477e930c9cf747dc73d4e9195b22ca456187b31c5e282c9668e911c95396e5988e4b9652387489e8e4b1cb532ee65d93c523a539ee6a58f1ca4bb2b5c92e8ac321554ece9d991dca5eb41e459891f71c3a4bd2706cff523ee38329cbcfa7205747dc95b4e0da5f641a47f592f91a753fde7708ff71c0a383275bceb70f713afe75f902a9b470cfc15d933e9bf737ec8184eed9dda4a8c8fd4ebb9b1e3fdc7fe8ebb1b4638145d852b7a5f6463c7064d6f831e06449a050f79dc23fdc83490f71a7538367fd8feb1c1943de97c8e051fd539963698ed71cca43dc6a84e9d9d3a20d46b74fb587ee3ed292cc6f50dee39527dac1fd1f6942963da83e705223d0297ad2fb21362ec47fc8ebb25e945567118eec98b70fe462d4d71a38e1d5c7c852f59afe3f1c69d4da39f8e35fc6d14fe7a222375a78ecc811ff241a469d92f91c0a3faa923c9f5248e487262dc03918b53e5e15d8f9699c338f48fb4f23813a3c8a7aecc43188e3d72925c73d2495336e66d8ce11e3943ee7e690fb186934e697390391a713aee5da8eba9fd72ecc75d4ffd97263ff26bfcbbb1afd41a65dd90689ff72eec7fd4fc797763f1a8fdd1fb1fd5387e70f8feaa61b4c347f3525da3f63f9a7f4d30d1fd13bb68fd8fe89c333864776505ba0b62c7a93cd279163d491e923925c9da33b4497a4cfb88d633ea8b9d1730f714abe95787b29983331c66050c7830e431a69fc6c51a7d3d0e3988f42a48f354c92351098eca1de43b14f3b8e7e3cea67dc34319f54e7e70385629c1f383c73e51a78f721d943bc8f36a57b4af48d34f77a25a439a845c7b90ede16448455243a4863dda774cd531dd13c462b785731e213ade32c8eb69aa7354c61a4cfb849a33ea761c0a10f5d48fe0368ddca3bb477491f50e987aa0cc48744e3d9652388c83c524d89de3c4a79cc7b91e72217c79a4dcb846a31526e4cdc90f713ef67de8a129bf73a7c85550b7973e38147fa90b698c315146304da98f7216443b691dd222d40667118f00a09b1ecc0fc817320993dbe075817b1edd453e198914e995f32bc3d950a9846a11141cf4f5d989615d47ae4ddb9bb61eca846d22323d9) (ReplayFast.packedGroup 6 0x269c6cf9385214e32dc70c8fd10a6a4cbc5c79323173e4c246e98ac323aa2c5496d90ab277e4e5a9dec7410c6246f49f0871ca523358c99190889ac74dbc3da865d1ac545be9a5806322dd41c670a8deb20e139161128ceea2371ed435f91351c2a446c7964fbb81261eba9dac24f276947c601883df2632087c8f8536f98b24dba84fc31d07ba117c84f4edb824a3b6a9b7d36f1f75494e9ea8f5aa0af10a48b7919d23a530f63d883df006207b4876842904460c541558c3d1f0646d46f0905719164af27ddcfbb24a628d471289bb1c8a1ec44d38f191b3e4e147e08e9e9c8b28d47dd8e251376024c49992e724a6282c72289a9196e4a4449193bc9c8b389451a93051f76391492987b901264f5c4998db908be1ee47dd87b30f6a4c147128e451f5a3ed49739253146a3c6474f89bb06664ca472989232285394e11a8e529b73389451a93051f76391492993d70f6a3eb449992e71e323a7c01887b3137636e449191429b7308d43dc818b12920ccc6dc8125262a4c846338fff015641f40a08ca924914f5e49992e7141626ec9eb89a9196e35c2929d3051c4a391492987b11f5a1ee47ec87b51f761ecc9948333046a3ed43db8f211df22c4c51a89a71b3e26ec78c93851fbe429c8948fc114163da499b921b15b24efc9e88efd12462e7c56190ab20623c04804900f08be024c4998fb71ca72524729907d235e0be49434fd9a60a494c3d893d71c8940263db8ef916262d4473d8e1d1d723802929cf2124a64c143db8e4520121ed43dc8fbb0f66431c6d18e62a4a7024c3d750098c9640248868545258d3c8651a8f21134e367c7dd8e2513761ec478c93851fbe429c8948fd124364c147228fad173e494c5948a0b0f662c4c3db8b5127ae1ed456c8ac31dfa4efc8558e1f20622cc47ec8e7b1c3a44f459e8b3f22b2360c3488d311d72248c7db809312653c861ef803103da494c3dc8fbb0f6611243db8e45260a3c843da8e6516522c4c51a8e250f724c147dd8e45012624cc81c92e71fbe26ec8c191291fa2486c3db87b30892494c0f6803107be3c8456c93bf1c3e1ed477e8b510a6a3d0c7d68e7f173e4ca4233845f066608d456190ab20622cc47ec8e7b1c3a2cf459f90a122f636bc2b68d4d26b638dc1358d4906ce0e5a732c7b921da368c7314d4d8e6e1cfc72083a11b213c8631886bf27ae44346a2854d0a96151426c90cf1e42353473291c506f20da41ab82372699494e04987ae9c8b1ee472287b121da30e47314e459c4a3c643dc8fbb146a26ec72292531246119c22f8c351d3e3f044d383df012624cc8a1894b1292445406980f308564cf2758d19718fe3ac2722ce4519fe1af498287b7146a43f44d38d9f1f7638949c38fdf1376429c8948f191f82282c7b49337243614d43258ef9171e1ee43d9818b16262d448038ac3191a4f447d391251dfa35dc56c90ab20623c0470691f70e7a3a7487b8e1d1c023ae469993051c8a33fc35e87b71aee2c4c7128a351f761ee43d9818b171e3be44dd90fd134e3f046cf93871fbe429c8948f1914163da499b921b0c96401c5618c8d224a3bf456c90ab20623834224927d03f601d47a68333071e10ac0c993169a67248c3dc89331f6e34cc215833323c935de71290fd134e367c9c38fbb1376429c8948f191c8a4c143db8fc114163da499b8b1319fe1af45618c8d0c96401c4918a351fbe486c29a8ef9171e1ecc3dc86310e8235dc9ba902106661c741f08e351c1a3afc8f989331f6e252c4a491cb1e7547ce3d9818b24fa13c46a491f2a24b1ee43d984490a6a1ed456b9125255218c43a09021215608dc30c8e0d0e3a347c638903119e2400c94993c3237533fe04987aea1fb3eec3d987b70f72025c04d8cb50f6a368c7354e0d973e38147064e7f8f7211240c58e7f21fa0af415d8c371cd539163dc8fbb146a391467f8e25146a3eec7228f19137642bc3dc8e25146a4c143db8fbb0f663cbc72291d10f6a368c04b9370a15f269c6cf93871f823a7a67fc9231352282c71289bb186a3f049488cff277943f63dc8449031639fc15d8e62a3a33c644dd86310d7e30d46a289231d3e3f044d391d109e213a449990fca4a73eec3dc87b30892062c73f82bb057a28d47128093126647549b8c09b1cd5391651a8e25124630d47dd8fcd1fbe26ec9e291291fa2486c79787b31652282c58987b7260a024c499809b012e2e3c3dc8b51137632d43da8efd1b46407c9df8f191c3e3e9c73589a71c8932d6318904a9c8b2b645c78ac3215640c45988fd923ee43dc70e913d167a2cfc8ac8d830d22391475c51d594161ecc86b91d49e5f024c3d751cd81261eba6dccdb91cc53eee7dd87b107be43b43dc900f101a45248dc4cff8f6207b49078091187246d27ddd3051f761edc04987af19fe389411a87b9088a36ac8e6853506663cbc65a880d06ba0d8c1b3937124a6432426d91bf215e00cc8c0900520a93cbe11a87b9088a1cbc28c87751b560ccc65a83a906c63cbc6b78d2523de39dc8854cb58e5e17e429a8e4122ba1c9465a8df49f773894049893325ce1edc3d78dab19fe3bf49828f431e322c4c51a87b913762e3c7dd8f1b1df233944918ad9066638142238cdb173e4ca46f8846708be2b0c9db8fe325163f4496d90c11c1a40c48558de305b2475c4d38cb11292394c8d78cc09e37))) (q (ReplayFast.packedGroup 6 0x16446d585f9254e42547d78e07094a492c2b153c59c4a2d449b78a351ac62ca47d98efd1b024ba43298ac31d6e410c68a8ed727762c4c6ea86ed258e2b647f186e30db22e3c11a89bb278a3f3473380310f664abc22791d9218e3f4496d90c11c3e3e9c9d091f720f242846d791931cc546ce4d491b30c7618e4901931925a612ec6d592430f66476470789331bf546ce3298dd50dda4b1c56c86d9171e433c3718ac30ede2ca45a889bb195a351468386ab0d8230d49e28fc1236616446d585f9254e47f484a8d471aa24dac2528e191fa24b6c8608e1f1f4e4e848fb90791d0e492c9bb4dfba5ce32dc8d9cb2927b23f4496d90c11c3e3f5c7d39333a3ee4e82707c235064a383a925c5691a92492a75bcfb326de4ba43298e251a2a28d46b18d811dae4eec58981ed15861dbc77e8b2916a226ec7c88eb726663a0479b8d9915b2399c2288fe3186a4f647e892db2182387c8d9936f0ca64ccc3b78d990f663a0475b8dd50ab6436c69590c71cc546ce4d490ed1f824d545c78fa71fae47dc9d091b31a56398a7ebcb2920f23f5c850915916623a8c6fd5355a6aa0d541b383791c8245e42a691aa9daf194c5618dd51dfa2ca45a889bb0f62269c78c8d9f270a3b5c4dd89a71b3e1ec478c93850ca62b0c6ea8efd16522d44711925d0dc61bb436c8b9f258e2e3c7028ad91fc6429c9018dab0f664f649678fd112664b6c8ea930d21563e9c7608dc8a14f194c6ea92c715b2433c71189bb134e367c3d88f19270a429c7a1853515862ca45a88d451a0e1b047e08e191fa24b6c9868fa7256e47dc71e8ec121563a7c77d85911b5617e495392cd23fa3ebc7038f69094a28242dc8568a4bb26ec4d38d9f0f623c649c285350ca62b0c3b78b511f224ccc6cc8ad9204e4f647f18b8f1fa23f0496d8e9f24ba42ac7d38ec119c240aa76bcb131dae410c37186ed0db22e7c9638b8f046a2b647f18fc120bd3b5e58989bb1b3e3c649c285350ca62b0c6ea876f16522d447c89333249e3cdc6cc8ad9204e485439e84510f664f647f18b8f173e3f447e08e05046a4b6c74f91c321823b5c8558e1f22f63e9c66c902b265647da82fce051376429c78c876f1c323f4496d90c11c3e3e9c95b91f720f23f5c598903121563a7c2c890951ec540ae29a924f204e1cf45c793a1973e381495b4d819f664dbc712824d1b02194c6ea93a1195a399c35586a9205600c482f9251044a3e0429a939f0ca61dbc6cc87b321124e846d892210ab64322815d3a10ca632b435486ab1baa1ec429a939f0a6a194c3b78f371b321ecc844873d1c4e45cc70387051c6d36067d987b7240e36043db8223062a0f4c7d9936f2056443c31b871724e237641e99381062a09349b7809721124eac952936720e240b48b74dd99bb21eca887ce251f660f4c3db8315044640ac126936f221e389429a8fb30f6e481c8c88223062a0f4c126936f012e42248968ea90dc638549798def27023eac9d5828f1c52421c86491571bd63b4495c80631eda01bc228937b1e9a3ac40dd84691cdd443e3d9910f0b2217e419882351bb21bbc3888d471bd644d47638e1722fe3a3c9a58df5212a49ea6c0d0ed1cc53e068768e62a73f1b8c37687112112433c3d98d45271a16442fc86c11d1e4a9c9cf4db18a6a4e843298dd50ede3cdc6cc8db10f663e0484486ff0e06389c8b98d809bb337642c88315222e38c46d4934b00c6377a815cfab21913ece3da8cb525d1358e6b180930f5d3c064dd893525ce4f647e88ef916a24b6c86093d11f4e4adc8fb867f1e021a9c81889230d561aa48558fb326d63a7a6b1cd630f6e4dbc933902b0dda4e92815d36f1ac61edc35e92670cba3754999923c9daf3adc76b8ac315b2323485593d120623e9c780902a9ac74dbc32e8d630f66164468092bb2412024c3d752098f6616449f085f9241216c46574d639ac64eec9918e051ac63bf45cf936f146a34545a88e2513761ec44d38f190a6a4a449978b8f1b72434c8aa8e2526de345451a8d631dfa381494887b1134e4e8c4dd8d9f1e324e142c893d91fa2166c2ce92030a6a4cbc5c79323173e19745a893bd27c232b49568ad927164d0c5618fc125b63a7c8558ec1272e2c5433586811f0145568aa8ad91fc64f5c3d88535265e2e3c4dd89a71b3e3c649c290a726462e7c32e8b5126121bb437793e1219e418c2658ac3162a3f0470c8fd125b643049cb90ab1e563a7a984c7b10a6a4cbc5c789bb134e367c78c938526462e7c5a893091ba62b0c9ec8b151fa24b6c860939721563f0474f53d7926a4f5c821902921162c54734905b1d8540a651a8e251ac63bf49b78d15205236e282dd0d31e32248c6588ac3215539a66cf9385214e32dc70c8fd11d12248c6584ec3a1824e5a814d0291d86421c73451558a6a4ef49d14e6983f6025c81480751cd234726dcc7b10a6a4cbc5c789bb134e367c78c9385214e4c8c5cf865d16a21ebc4998cb71c323f446dc87b11e3226ec4d38d9f270a429c4998cb71c323f443d78d3f0d7a499c29a932f171e4c8c5cf8b510b22166c2ce8a0b23aa480c9f0921b12463a6c99893431dae1cb4561877915b24b9496d90ab1f6e3b048aa8eb91f4e416c80c902a9b734ef456c938b27ae1bb437793e1219e418c2658ac3162a4b6c860939721564754795cf2b1a014f5e3d88f191376) (q (ReplayFast.packedGroup 6 0x3b6c9a04c6198c23ad41ef803103da4dbc90286e31ac61edc18a842904464afc9b28c3d05561ed47c18f911b7a0ce46c492bd1cf14d9639e86e3249e0c549b24eb598c23894902873d26de1b8c6b187b10a6a38549a78eb5233e34bc31d86390c6e05fc9018deb24e2349c6a0876f24d23d0c25d8e750f66473422887770f02496c93a8d4320ae3894902936f0f62385469792031ac61cf463085350dc64d3c31d8d411d6a18e46f59269239a49d46a1925b0c6e433c938876f1cea1e043bb84510f6612ec7a18d2702fe368c235870d225a41448cb8ecb1e26340c68286990d524ee482493c8a0af3c2c82b90bd1a061aa49e0936d209142f685e8f131c6e3b2c7495057862a0aac8c39056a093381c8248e0909d635246b58f4e9a831edc6a0919d067232ea697ceb518c23894902873d26de1b8c3d88535269e38546b1909f1bee493c398824d06724c646a0876f0ca649a43d991cd031632b473386a91a5e42ec867869f21b6332c93a916509ea13cc82450db8f66093429a90db1a3e00cc6718557207636fc71b829105260a3c7658d49272a3a32697c7b3239a025c0c5833908d6368c89691971d963c4c6978ed122ae365c9a04d418f6e0c541118429055635028cfd20526de1e1c75a8c610e7a1b8c3d88535269e38546b1919f0c7618e431b920327b6459469387b7087a0c5411190571f72311c7b5519fa6de389490287b10dc638548cf876f26fa16747dd87870cba14d439e86e30d7a499c91592ad195a468430e90bb0cce1a0c262924ca33f358c9b792050dc61ec439e924f233e3ad6902936f0dc61ec429a87b5264a3ad46b192050f6214d49b787b5264a18c482887b72236024c3d74eb58f663ad49c04c61a40a4dbc6b18c6118da3eb49d892031a4e026c80f53b19f5a1ec40f68c6d26de481463086e31ac64ec490893b31d02024c6f587b30f5e32b4224900526a94ec67d687b118da33ec6b14fad9c4a4dbc9028c610eda1cf43718d630a6a3eb428c872f25824ec431c863702fe47748b287b308a23c9c74e925b23321edc93a8d231a8615c499d8da51c6d31b6712936f240a31843718d630f6a18c463687b103da3e442358129012640dc0c581e31d9633a2902c09324094e762238333236e4e746695205a40a358c8c190ed1b46398a8c1c7af26de4ba48c186390c6e36ac3d9936f25d21ebc56191830c622b6451a8e2512664b9c4dd86390c6e36ac9ec8fd125b634fc31d8d63240a05fc7cc8b8f1dfa34547f18da3088a2ca429a8e050666427c8d28b9f16a246dc7da8e53275a2c4c04b809b1cd643048ea8e1f1cc136ae6d58faea3ab2b0c56c893325ce26ec9ec8fd125b643045058b291e3238144d391d5196e42ac7eb903123ee2cc497d8feb1f8e34ec6bf8bb1213644f46c18eb912463eda9d6c31527593e669b79271240a08d46b184450a6a0ccc84f91a50db21cbc28c93cd1f32483472092b1200240cc6a483a106ba0d9c83d8ee324ea36ac6d78d430f663ed49bd8e9720d9460e9b792e90ca61ebc5618f43240a34fc11a8d631b4611145948e250a6a3c647028333137624cc8c192e71dfa46945cf8a351a2a2d4473393df171e248c8f48ad91fc6025c8b0809b1cc61a7c6b786c125da4f7c5c78ac31b4611145948e050666427c8c18efd173e46dc7da8e53275a39ac98191431626269c90a83e71c3232c43908fd11f6242ac646872d1dda40c496f92f4a5db1ecc50492ed1df63d8c7e892db261a3e9c7fa93bb1626430483c91f725f63fac7e38d3b1afe2ec484d8e1d166240c485592cd21ae3ef41ef91b501d24c54769907ca5eb3e9c97a53bb95b22e3c56184451c0a0ccc4998efd173e26ec21493bb1906269c86b92cd21563b0471e91f725f63fac7e38d3b1afe2ec484d8c6924f23ae46d091cb1b5e32ca8f4d1bd0d7e3e448038d46a75b0ccc22291b70852088c1558097230e36bc929918507c23ee49d693b49a7f1ebc9028d6326de499c69f9161245618ec31b91e924e2398c831919a9a7f34fc902936f0a6a1ebc8d292670d7a358c3db83150852088c94093310c763ee47b58333088a320a940c7b7044610a418a833307c24f549408f6a9a7f1ebc9b78d3f24ce1af48d2865d0a6a358c199909f240a1b643b6872f0a32366c81391271f321ecc31d863702fe111c8db92712212433476f8fa920f6433c79490631c224d843db8d0d04461fa47a28fb91ec2377276fc7b31a924c2c1d183a106ba0d9c7718293051e4dec76f52059ac64dbc8d2920501261eba902c7b50c6246f490251a5a34a09346b1846b21ce04d473191e9857608648f4519f8f6e467c2358f7705663e0a8d2d1a5196a1ed28d2c7b7234a358a9c0c3d30f6e358c23593811f2e3b226b1cd6301261eba66ccc5d191a4cce7d390792665335e66b8cd92655358e6b1936f146a34545a88e2513763ecc77e8d8125d21dbc3298dd515863b5c01883df27762c4c75b90430dc61bb436c92c7171e08d456c8fe323663ecc77e936f1a2a4ba43298dd51d6e1bb49638ad91fc6358c37182350db22e3c5cf90431c4a28d46c08ed727762c4c1ef803115861dbc5948b511376341c31d863924064c6496984bb1b56490c3d991d920fa383c49992e720be248c8a14d07a5d23d0c71285351f664dbc75b82350ca6375437690cf0ede351468386c1278a) (ReplayFast.packedGroup 6 0x1a7c561892318b64edc7e68c3501263c7c6fd89bb1abe3fcc84989331fa243b48a191fb222242ca6eed0f90f6a377415490749bbb1eb46b181e900ce456c7314c4d81261eba6b6c7ad01261eba9c6c7170f5a4ba48b090f90f6a0934821878908a243846a487ad271a35b471d81590e221c642af85f901261eba890c7b5049a34847688c550d5a44827fdc75120861e243c590f90f6a11446228c4b18923fec62683eb1bb9313682187ad0db20e94974912b1c824d341f08c4c9ff718ec7fd904321f21ed411a8451051a4a4c19093691bd2485471d8715074a45747c7855ea5274a4c87c8ad90f121eb456193b71fc6358c3da828d0c763fec3c591591892312c622930f16522d447e483eb0db22e3c8c2931916260f7c62e92db1fce024c4994fc9a1f21ed46248c4b188a410c3c484511bb93fee821878908a238fa7fcc65325d141867f9909326e641849c24c8199023fe47fd8fc91a7547ee5c792db165247ea703ce071e0d43e63d6809d0f5a32d4974505392661ebc4fa92d5259a450c9c7d38f20a5456e0bd915aa74342146aa4fdda2ba37d27f3c9f520723fcc973909313761ec44d38f19196e3f9a8fdd0ab1d8247ec7d38fdd27414c3e98790f90c621ed2987d30f068611ac80b845102fe423a987d0f90f6a1d4c7c85017a1f21ed415587b720961eb2946c42b2519412e04e904aa1f31d4c87c83eb242a1eb480b87b103e24c3c3aa803120221eb480b8d8d0f5e0244050901ea0231c74393854d07c240446458daf193a40148684c9d84ca09a464e8e629b1b43e41f586370c76405c3d887ad006236343a9878b07f23e4490a8d6303e24c3c3aa84511f4a43e40bf83eb0f161eb480b87b11ac607c43a68755200a0c543db9113044a43fc8484fa59f4a45fc76392031aa2147c7ac926501e638dc72191691de93e960bf863b07d63e947f787b124ca03cc2a68f530332068492a840b1922328a7f7d1131fdd3e963d882691b5e03b46458fa5034148ee31b923b24053f962fc8fe49b1b43e41f583f9242a1eb480b87b103e24c3c3a687530eaa1e2c70b832504f609e43d780311b1a18dc631900526c20c5426c90cf0f6e354428f911324ca03cc71b822527a5318e018903aa7a73d546778ef29b1b1c9c6c693d2a1f31d5487c8c6322c231ca631c4510f121e2c11a87ad202e43e43a983330726318c6f08c7f1efa404287cc789202e11443a9930f21f24c743d68d6302fe1ec40f8823522be1ec467d8f90a2bf4404941915f069210248da9310a63b1ec411a8c5519f63e4287cc7ad202e1ec487c8e17263a45849b050f9a61e11443c482350f5a405c3d890f91a42385c0188daf0f5a458404b809b26c24074654826ca1f31eb487c9282a2bf06143d6805d250610248af5017a02e0af415d8f770a6a405c209840b056e1e243d6930f046a1d4c3aa845126de36bc64a8753261e11443c4878b046a1eb46b190170816104c9b78daf213e0aac3db82bd056e07a40bf874d0eaa1e143bd83e10e5e1cb439893cb188a00b492987b708a248541fc8cdd0c7618c481d8ee3200a089487f8e2d0332383c1b287af261638dc6308f10a4a70e741c98d4924a600b431d903b200a3fb2929d24f24a640146c68e670d4e1ebc31e9356a4a740ec9298de1044a0d948bb81991a1643fc7c88d091b86381c9058d350ad238ec7a38323240932567ac871f1bba18ec016903b200a325280bc7890f5a358c0f4817f261e1e2c11a874d0ea61d543c2877b109a114494e8535202e38948028e9b062a0c747ab840d080e119c9b78daf25b214d43a98e9b261e11443c482351eae1034203936f1b5e409c397863b0c623d648ca839d19f20d741b391b0a5b332541f0872d0e624f2c62292d919ba0f9c31d86310c6e3b8c11290ff1c5a06647078d9101ea1ebc86c926b219e4d8296cc7ad063a0c4c8028235073a41b469a907725b23fb431d8d8d2692459c7a34feda2c245f264acdaf046a3d6438f863b22c245f27abc75302fe1d544268f56991f323c64a4e9b88a205fc2358343211d3896228817f1c4a11ac1a1908e9c4b14d43a984510f121eb43a690171ac607a40bf930f0f1608d43aa87850ef62134199900d1b8e427c2338e25044a087c9b78daf1a4200b481d863b19ba3a6c38f8f9b0e5a0e841b28fed21fe342c6e18d911a6a48141754e258f121eb46b18753109a1d5480683330a6a05fc98784511c4a368c3d680eb1cc538967238e2527aa3ee41f093c69c4b33e47129332a40b0c7c836536fa3ca4a0c3978f589c4b321c84e53339bba33e490a9265279a0e126fdc0971bc14c3e98781e90f594c3e3d68d63261e0aec20a840b235203ac731530f8f5a358c030878b08a24c3c0bf8f029fbb47dc71ece3d19af42ac5948cd6a2c707dc8b14dcd9b9a3bf481851079376441c7ee8fe31bf54e260f69389241d317662e90c1266535f61ed8d7c9ac702746b14fc99f9238147f54c618d16381a6b1cc591ac54d3610f822d26993dde2358f769ac7358c6308e251ac6318431887b526de481475a863b20261edc6d1865324d21ecc70a92031a4e026c7354e258c621ed46d190ed1cc531866b18c611c4a43b465a87b51b46398a712cd6326de4814630865324d21ecc0c58eb507be00c40f68e250e7a1b8c29a924f08d604a404991970f5e025c04d8ecb2236)))) (q (q (ReplayFast.packedGroup 6 0x1a6c90f87b50c623a0290fd0910f72373c3298dcf2122487c3d98e810c761ee436c938d0ed6358c78c87b100620c3c7ce8f190f62273c4e68c49051a4d1c7798e4520693e769758ea29d03382c84887b90db23a046e78f190f62079c32991e708a23e7435692c326aa1ed27cecdcf21221ee432990d0a12305fc6b18f190f62079c98f9091251a477c1ef806104323e7261cd28d0f6230e48ef4e0b9e321ec409481e7241d46b65c787b91dc21b8c85b4e278e8a389a6e7c7b70f5a019c98f8f3f1b9e46b46b18f190f62079c8ad8e0b21ca4b2a8d6c7b7062a1eb29a3d347043a0a348d64f5f85ea087c7af538d8f7206040b98e851d321eca895c3e12255317e1f08c5ea36b3a646fc8f34a6bb0c7c9ae50a3a1463c643d84f8b9ac63e2c8da4c5f84964c62806ccfb0f614c3e1888d3ca5af358c0f487b121da483c7c581271eca3472647cc8f01e24c5a675cceb1ca931ae0308c6b03393a6674c92d70f593a6674c809b0f593a663d68e990f5a358c987900d1f9e1edc0338c5f03d24e3442684511e6640bc76e8217210a06643d68e6322a231ec63e87b1241a4f32806c7ad271a213474c900d0f121eb46b181e921f21ed422890e101e2320c19a93a1208d43863d68e9921f22b643da8fe30f5a025c8708c5f244e28d43c487ad1ac607a44fa8ff916a24e3487c8ad90f6a4c3c3c58b2908a2411c937922713ea3fe45a8938d21f21ed4987878b0f121eb4228917f00ce018476387b716264a541fc91711af14a563da8daf046a2b643d685f9252a24cc1928e7d24e637a41d29319242a38ec9a683e1247637da94ac9bb1aae2b0c9688b8f16521eb497390931fa24b6c8fd8c5d22b23a8c83e929525a949be8ba90250f6e2c4c5618efd043249bc4dd8d57227e444c29a92651dc60e141499306a27f1eb46b189f516522b0c93789bb1aae1ed477e823515b20e741d2907d260e00b41498c5504d60f7c89f4fe395863bf49db8fe29d33194c9745307874a2e3c3d68d6319f2437498393a718ba282474c526f8f6a3bf45c789f515b20fe493790f11c7e45c44998a0921ba4c1c81c90b2a1c31eb404987aea2eb42148ba8d1c98bf1eb462f90e11ff243e43da90e90f624ba421c9227271a1e243c590f90f6a4c3c3d6884d08a23f3c3298f330ce219bc86f87b51882377a86fd0df0f5e32b47639203229e03d466a4c5fa1c21e243d68d6313ea317c4dd8d5721f21ed41f59227146a3fe45a8878b046a2b649878b2908a21edc5898fcf0ca60cc45c792c91dca422487483a514121ec44d38f191b3e41849c28fd1194e419c9c5907f277e387c7d38dcd21f21ed43c4908914123e826e6cdcd1882315470b83250f5e3b44890829326c21c4c31b8d5d1fc937365c78b9f21ba4c1c83c92f723ee373487550e198be1e2487c87b50f5a358c0f4878b046a11442348461100a0edc1e292c921c23b946a483a51d421eb43da8d6303d2019c8ad92071cc53a863db8ea10ca643e43da83eb0f5a3fe411a8c4118aa315c19287af224217e414987131aba37d2750ccf900c23a846b181e9063e41b40eb90989d4331ac0eb8f0298bf317c75092e90f593a8687c87b50f1211441e28ee525920edc2308ff91d420fac3d68d6303d24e3411a930f109a3f3c329900d22e240cc7ad906d03ae426262fd0f902661ed41988c5e9d433a8465e8f14a0ff27d43da907f259a24cc983832518a941fe6c989bb1e3241fa7fcc7ad1ff24e34987884d1e66489c31d8c4d195a34449ac87890f5a358c916900d1d4a27d48ec8b8f16a243e456c87b50f162ca43c2877b15863bf497493b70d5219a47f18b3f1f9a31747f992db19ba3e2c3d889a71b3a424c7e88a350bea14fc6b9871f0bc241da66ec7ad1ac627d47f98249049e18ec11a8de1208e477c89d8cdd249e4e1c7ff87372126282477b90b0989b31343d64ea5a1f209343da51d9a1f21ed40be817b1bc148b69c6930f245a4ba43d65227813a1eb28efc1e90f6246d4907538da71a1b6482187890f1643e43da823515b24c3c3d684511ac627d48ef922723b23a9450489bb1fa6355c9b98ffb124630d48338cab1fb64e2c8f2823523b228249138ea516a20e9c84e8c87190a4a0c1fb83e70f5a358c2198437209e10e458989f51376355c9b98c3520ce32ac0f48b8f16522b0c77e92db23f6317496e918b1f8a458c4994ffb813a1eb28efd1df0f121eb46b1938d0db23fec6fd8d21274e2824983878b21ba377458989f5171e43e456c87b5261e2ca45a88ac31dfa4edc7e68fe31fe631749b992db1e3e3f42635cc6b18f137ee6fd8ddd16261edc6b68ffb0f121eb483e8d6313ea4e3436c8b8f0dda1bbc3a8878b21f21ed411a930f1652310498f93c31abe31046fd87ad1ff643e470187b49abf2d448678ac3124636bc01693b71f9a40ec6af8ff3252e4d8438a870f1c2e316c73e8de9137630d44998e3b0bf2424c8a18cf32222375c8bd933518b944fe4d389bb27864c7c4fa87ad064a0c844998b5112462b0c89f8fe7276e486c8fd4dfb9bba2c4c3c487ad1ac627d49c686d9171e1e2c87c87b515b24c3c594809d16a237ec56190a11d664e9c77e93b71f9a282478f8fe321673fcc74c8c5c9bf73fec69092d11d4635b49c686ef0dda433c3a8863b0f121eb483e8d6313ea1b643c590f90f6a08d456c930f16a2) (q (ReplayFast.packedGroup 6 0x368c02e91df20ea4f7c1998c8f221a282483387b31d3241bc4dd8b8f0d52372c0338b131dfa2d440f4903d249e2b6490a873d0e6e4b6c7cd8b9f1dee430470283a5259a41f485590311dda31dc7d391f71fea4bec7f58fc71a7635fc5d8909b01264584499922b22862ca472d4f8ba3c2368c3d68dc703d205fc215819901d6398a83ac7ad03d2474a8f0d2250f5a194c94e81e90f6a1afc31891bd200e351c81ed1d3207944369128653253a1eb46e381e923a644346e387ad23c21eb432990750c76399c7c592250f5a371c946863b066607a48e993df049e09242158d2918763abc0759175262e44dc90a873d276944de0da81af0c7648943d6909f0856493c89b92990e9e1bb481f82251a16433c1d08c731f6a36146328d369f17025c6f050758f5a371c946842b03d205fc83a8f8b134e30e46948c3b186e0d047578c7f01d645d40d79231231a248c912865318b24a745618b13146a371c4fa91331376355c6cf938721263f4463a8fc125aa32347d8911122fe1eb49db921908564ea49d392d11c5e427c5a8817f0d5a0c4c73392b3016a18dc9018ad912923ca476390ab1652335c5058e9124fa3bb4224920d23ee24cc88c8d4b1d7a2e3c75d918f08ce3a5261cc7ad20ea398a8f0d1e1187241d473181e9085630dc0579174987344e46f0918ca21b1ed435f8631221a1d048de90071872351c92753538dc64d4a8f0c0970f5946366e387ad03d2474c9d3842b275236bc83a817f2076463401686e30e7a31bc9a79318a2832c4c4fa89bb1aae367c9c390931fa22b0c56c92db21821eb49db92191652387c7d38fc125aa42ac66b903123ee2cc48a091e11d72463c6c192131f96282c72485f92345463e8c78d8f1ffa3fac5d88fc71afe34ea83ac2bb20e94a360f487b1241e43b461c928d07be049c6f0901aa3a71eb42a68535241d44ce329929d0f5a44cc3da9161238d44ce6d1809b012e3e3489991d302023dba68ccd191db130e661c87b0a31b0ccc88e903b1a3a00b467d918ca76b025c9da939ca44b05fc235922522da1eda7bbd0cf0d493c3605781989b8f358c3d65225a44a371c31887b4993332647864dc7885605fc2358dc7057a0aec7bb501b8856358c84293a72752406a912d2250f5e024c3d64dcb8d5632b2912d225253a45846a2539d9ac64e9c9ce4cfb9ac64e9c67c52258d7a1afc3da883b1c2e1eb41a1865308d648941268cfb1c76372c3d8934527224b029a2c7b5049a372c222823507d6358c0f4817f06864d14964840b18d64402960cd6306861cf49608535264e35649e593a70f654b06369929d0e7a471c960900d0f693abe0ba8eae9c03380491a500b8ed6402a9a2c7b5268a4c046e58445046a32228f5d1eb0f71372e3da83eb1b9542160f4837506f208648428d551a3931d63d68c751d463cfc96892d721463c643d88e8101e62e3c84887b91c16358c6e781e722a626a44e789cd26f2194c8a392571f3e2c4c5618ef30062483c1ef821f0a9a3bd48898313063a0c3c936937b16a240fc7c887b515b24c64971863b03be4d2438e8a35126a1cf488351478f663bce84887b91d32373c32989cf139a3c643d88c751de63a8c74080f303ce4c7c018920f07be3bd4356914700ba40fc9c651478f620f7c07981e7228e33e48238df307060e0421e8e44a71b358c9c68f37087a45aa63acf191d0242446e787b107be03cc0f391471ac631d421e939b235131d63dc86530f6201840f380f318ea397c6b18ec50f663a6479a922321a131d63dc8d631d8a1ecc74c806118ea452c781843d0302194c79a52d79e321ec474080f321221ee46b18dcf03ce193c96b86ad0062483c650922f1dea31d472f4ef59e321ec41ef8f3f139a3a8c77a821f0c764c4c40e8ca50f6a1d047d14ca187be00c40798f3f139a018402e8ea31dea087c6508ca5262548be7818197087a48ba96bd0910f72373c32792d71e321ec484b90831b823b54716822507be43b482090a31d023c643d881e7241e15341ef8031158642443dc8dcf0c9e382c96b90972106370476a92011c0a38b41128b9f162603cc5c78f3f1bda1ed456c8efd1fc63cc43dc864f1ac63b143d98d0124464342798cea31b5e3cc481f826523e218ec6cc871d1e7a3cdc733873f0bba1de451a8f00a5af42443dc8dcf0c9e3c644e789cd0afe161421e87670ed24b5c6f68dc51e461ed296bc7b101e6079c8a392d71eca421276ad0911b9e3c643d88e811ac642e49c690431da93a0684887b91ac6425c8418dcf1e321ec40f389cf139a15fc2c28f3f263e1b649c68e810c76194c7e7863123ce1ecc3da8031243e37048d387831b86420418a9347239e39b4161813f04cd42063dc876b1e321ec471682250c26420414683df1dc5487e7408e0b243e18c456c90910f722b0c92f8d6313ea355c6e78fcf1e1218dc32986d90ed618e46ff8a351fa24b6c3d98e2f23ce11443da8b510c764e3484b90831c923c643d881e71352273c4e6857f0b0a3cfc986918719de3c643d88dcf1ac642443dc86d9271a3f3c97587b299df3a8c7798daf045233bc112911322c245f28c3cf190f6200c436c8f3f263e0c549a391cf1d460afc8c3530d8f6a3bf456c8fe316524c345058ac30f7227d435486ab1c2643ec7e08b9f20ce4b348558ec120f247dc6a58c811d2242e4589521f9d02) (ReplayFast.packedGroup 6 0x4b6c6cf8d631d0a27d44dd8d571e123f445618ad925b62d4463a8a0b1e1e1eb485c8b1321823fa47d38093126634e48339229215640c463b91f721ee351c49191429b3f269c6cf938720ce48a48558ec11dda3e9c9788b13206231dc8fb90f71f82351a7b2cac30f5a4edc6b18e8513ea26ec6ab8f091fa2486463a8a0b1e1e1ec44d48f652172367c5a88b13270a4c9483392290f6a2b647d88c8d1dfa42ac77690311f4e31dc8fb90f71f82351a7b2c7b11eca4e22978c06704464bc497e4e858f5a07a48e993991d0a3be4951908d26a53a1678793991d32476c74252a39f163c3a70fce1f25464f429ccd29d196b05fc65a9399057a368c3d68f8d0f5a3f748df8ad91af618ec6e389f512463f347f98c35212626ec80291b901d6477c3d691c91886311483e83331c422c4c7ea8cb51dfa11142158b511e1e2b0c7f191611e3e35147e886bd25b62ca48608e1f0126076c49992ab2272450c923838f141242ac71e8b9f2062379c73d4fdd81261eba6f3cb311c9546fe9cc91bf1bce024c3d64de78f5e45848e34d7b9b8e10ac80291b901d61eb48e48cb5052600b4786903aa00b1eb48e48cb505264e648df824f006a401412787ad052646fc6bd911ca00b44748028de6a3bf32d49cc82bd1b461eb47c691df1b8e4e641998fdd088a10ac72093cd07be269c6738cb523920a4c3d6802d06663f748e984451c824f341f087210c7640ec8029375269e4e648df8e21085645fc6f38035237203ac92c931699cf339c0cc8db706e22e3c98f4de7852608d46f38e1722c21a929e6c3331b8e477c7ee84451c8232d48e482930f5a00b49cc91bf08564f345c7931725de03cc4d3931f996a472401a824f1b8e3f748e982930f5a4e648df83331c42248c77e8e05223a4014189831d1af61eb46218c4520fa4c7c69691bf046a2d447878d5b1bce0fdc1f38e17064a0b8475686a50f5e24cc8a084e514694f368e987ad279a4d6c37a8ee32076401494f51df996a1eb49cc82bd1b46477a8e4cdc708563f741998fd5273247242228cb5046a1eb467c9015279e03c40cf8c8719220e5c85486d3242a474c9e691e3269e3d9c7aa50159b8e10ac7ee83331faa4e648e48cf9057a32d46d184451a4236bc10f90150f62498c7ee83331faa4e648e48d2119f2087c80a87b1225632d411a928705a60b5c6d78e57088a4a1c17c8f5f197e3b2c3d691d31c824dd4390863b2632379c8ff8e3b208a325c8ae905c9caf371c9cc91bf1fba111465a823508561eb41998cf91a4236bc10f9287202a0b5c16982fb0f6244ac8b08e570f5e462401d91b901d6339c8e98e4122621c9437a86f71a15498e3d7912b0f5a3e3493191d326e947266e391c89caf0ccc6e39399237e087c80a87b11fba111465a842b238e498c1fc8e57020642a2931d12b046a4a1c16987ad23a63904390863b2632498c8528de707ba0fdc71d92769fbb07a43d65277a4ee17e47ee52778f6631bc9438f5f05ae49da7c6d13b1f1932d63d68f0f196a1ed2786c0b31e19395e1fc8db7046a093c72b52cd8cca19bc79a4d198f5a32d43da52298f66282c9144f0f8f5a1edc18a8223228938ce3da82931c653aae31b908d19a333446658eaaa5bb4b7463a8f0e9a3703ac98b51e19a964782907c7b10252483a68bcd171a363462777cccf19963bba6a3cd472599392e6a38e4aa0a743ec829512b8e5e44aa842cd63210945d66b1917499bf337c7d050f7a1ee3fda755ce991d55323e64787aca11b3a648465119a2321ee265ac09d196947d622391f4a61f118c987515b9ac6456a8f0cc8123c23c729d3cd63274d3e7e6b18f9e994f329c9c552479376450c9234d639ac61eb26a3cd630f594d4e9a987b8a44b194c3dc51b5a36a1ee2846d08d0f713a6674c87b89f17194c3dc53dfa7be1ee2713ce270f7139ee8f08e7aa1ef478487b51b9a3c246e26edcddb0f7138868f08e20a73347849cc51bda37a1ee2992d3250f714c168f093049d8f3b1c3dc52efa3c24bba94bd2970f714aae8f092aaa45748ac3dc523da47a1ee2911d2230f713f568f08fd49bfb37f43dc4df99bf21ee284fc6ed0f7144363b387b89d1716943dc4ef98b4e1ee2748c6530f7148e636c87b89eb31bbc3dc537f87d608d467c937e9c0331dc7004c5f8f6a317c7ac93689d7f40c475f90ab20e648e456c4dad9b5a1ec2966c7b51dfa2b6456187b31c5e4b34855903113ea41cc7488eb91df23a2a8f0c7ad25d21eb48f080930f5d4a7e1128379253d47868f0910d0f663a643d6909f1b8e07a40bf842b1b463e2c8bf806100ba3b1c8ef92250c7618c431c92232406351c8058d29268217e466a851f0666479407a8d4f1f1236bc8989317275e071c01a83a126ba37a2912d2250f5a47846d18f8b00ba477c83a8f8d22ee1b8c39e924ea0eb371c4fa922518b24a7432989231f9a3fcc3d691e11b463e2c02e91df20ea4f7c5c78067162644343d9917f1d8e3bf45048ac3276e2d440bf8c75146a10ac4dd8c350bf20ccc8499067191e3f4490c8dcb0dc61bb43778d4727c22e7c96390cf094a2ca47028ad9266a430c860917b1c3e41e47d391f71fea4bec7f58fc71a7635fc5d8909b1c3a2cc481890ab0126414a6e5d2250ca6316494e8ac30f5a4edc51a8dc713ea32b44918fcd1fe630d48498fd1243247847c5842b02fe))) (q (ReplayFast.packedGroup 6 0x1ebc6b291c720321eb461d8e63187e1ed43d682191a560f4c67b911f049a0fd48b08c8f23d61ebc6b2869f195a4a5c9c98ccb1f5638ec7668d8b1bf130fe6b287b30e2e3aaa61dc7ad19ee30ec61f8f8c9b0f1ecc7e78f0e99ef33dc3d98fcf1e1d33de3d68c8f137628246b189f523d624cc973906718b228d481c8ff319ee3f446c387b30f5e17e45a88d6518ea3a645c78ac325d2391c58991750d561aa44919053191a387c7d38ddb1652333484f8d99221a19a459f907923ee41bc66c87b31d3247ac3d7906f27321cf4292920f0a6a4d8c71b4cd9973e336497d920f216e14d470e8e07192533363d68ddb1652323c5a88b8f25d226ec5048d6313ea47ac49992e720ce316451a90391fe633dc7e88d871c8e2c4c5618c7522ea248c8298c8d1c3e3e9c3d78d650f66332c6fc8ccd1e5a2b648568e3d166247dc7708b3d167e456434886691a6236648a18e4b23593b863d68c8f16a2376c62c8a351ac627d48f5893320723fcc9738cf71fa22b0c7238b1318ea282483389bb25d245d44919053191a1ebc6658d871c3e2ca46fc8ccd1e5a2b6471e91f7215a2cc45c78fa70f6638747708eef216d37e66fc8ccba3d61ebc6b287b319963b1c33691b49bb745d497491eb0f5e35943d98ddb199e347c64791eb199e1ebc35e8ddb0c6e48f268fd1b51a3e19b47635175a3d61ebc6b28c8f195a1ecc74c9175087a488c79a5175a3d61ebc6b28c8f195a1ecc8ba917f1d8e42328bac7ad013645d48f587af1aca323c65687b31d3234ac7bb8b290c62488c77c91eca2eb1eb48f587af1aca323c65681e90f6645d4693908c9df31eb45618c8f18b228d46b189f523d624cc81c8ff325ce33dc7e88ad925b61ed477e8e4716264ba45c789bb1412419c6c387b30f5e17e45a881e91d323be42648dfd19a23e1c67a8c9b22f61c5c62e4f77991e47ac3d78d651bb61af47bb4e478f5a07a4033915b1c8e34ac7314e478f5a4ba40f4806722b6323c8f587af1aca1ecc74c8e470cde4c146cc91b51d163be48218d251e5a4b2c3da933f1cc5391e9748c8f23d61ebc6b28cad0c7247ac3d78d650f6646d46fc86711d8d4ba697487ac991f02743d64d1b8f5a346c3d680f1191e391c8238f052239346e6d7911d1a3a411c68d4ec19e1e3b0477690311f4e31dc8fb92b69eeb0ad47ba51eb81261eb2987c7ad086e0f749874d3d8f5a0c7469e4df99aca1ecc74c8df923d5483e3d681e9241d486e3d681e91ac60dc41b68198a2471eb43d8802b22453ce66fc8f389acb3a447874d878f5a316451a8d6313ea361c6b28c752436248c8294d6196523172667cccf0f5e12946b04d3d886e34f2982d305259933469828cd09eb34c147ac51dba60a476a84fd305213d3aae9828eaaa2334c1488c51ada60a46b28dad305236947ae98291eaa11b4c148464e99a60a3a62640d305190131769828c5ca3f74c148fd4cd9a60a33626b0d3051ac21ee29efd30527bd4e3e98286e30f714ade98292b69e734c1479c50b7a60a42da6edd3051bb546f698291bc9d8f4c1476351e7a60a479a95ad30525694c6e982931aa52f4c1494b4fcfa60a3f3a915d305245548f6982923c9b334c146cc51eda60a47b2911d305244537f69828dfc9bf34c146fc532da60a4cb2886d30522193a2e9828e8a9df34c1477c4e91a60a3a4291cd305247147e698291f89e6f4c1479b4f35a60a3cd280cd2e90f594a2694487ac996b1ed456c92fea53b1ab476852ff95864bfa982d305253a32d26b3d2db13ea4b546b38e3c98ef31dc80c87b6a6e740e47f9909326e64e3c6a94db5a48e42aa9bfc331089e4dfa719c3d32631385e70b8e331b694f4664693d09ddb3b047765399a7323a1265bcb511e1e2b643d98e2f25ce282c4fa9067137632dc96e8ac3215640c491b8eb90f5a4bdc4918cdea6a748a48554e859d0a1ecc9a98173276d4d4e0f487aca76f31649db91d323b63a1439e87ad26a61c9488c863b07c23d9c78787ad1b5a1ec43d993a7229203cc7cf9085244a3d5468c82671dc635f49f190231ce64c6418e8e3926f649829dbc7ad276e024c3d753b7a3a6476c742873d0f5a4edc9a9934f0c764c9487a53b78f5a2b0c9db8b8f23a6358c4fa8a3523b63a143d9873d1e1e26ec6ab8f091fa248647138ecb0c0217c441a93530e4a4d3c7b28f0b23a64c92785c63b0e623c2c3da8ad91dd63bf498c92db25e22c4c8608fe91d2245cc97287c51b8644bc6b189f51376355c7848fd115862b6496d90c10f6a31d45058f0f0f5a3dfc0498b5112663e9c4919143248e3ef48398d471d7e3ae470090f6a25f44bc3d98f0f0f5a31bc97e8e4d087a45fc7418d031ee63c446b4512fa25e458468b50f58f6607e482693a70f6a4c646d78d21005a45c481d83e907fa056c189831d21e9389e8e993250f5a389c39e91d3146a2e3c7b28e9d1e1e4cec72493530c76476c9a78ac3276e358c74289f51376355c7848fd124321ecc9d387b515b2317c7c58efd1efe4b6c9788e031b6631bc589843d2182480479b8fe91652114483c92851fe224cc69c9229215640c45988f95256e49147ae8e369c4f1cf48e98a35171e3d9474e8f0f267639248ed8f0b0e4a1cc49a9863b269e2b0c3d693b71ac63a144fa89bb1aae3c247e8921918ea282c3d98b511d224c9471391730f6a2b649728efd2632) (q (ReplayFast.packedGroup 6 0x34f462c8d6313ea28d43da8ad921e226ec9cc8d5721f6424c7e88ca722c2026c04b80931e1e1ebc49986bd1586248c99a8b291dfa113c8238fe3236e3f3c5c791fb18ba491c8ac907c9fc71eb43db87b515b23f8c5898a351ac627d44dd8d5721263f4465a8e1f03d2474c70280930f5a2b645618a351ac627d44dd8d571e123f4496d8cb50f6a3bf47f19399173e2d4449992e7245242b48558c771d8247dc5c78d4b19024f7c4d48cb6a1e3399c9cc8cf721e21ed29d3c09d0f59399e3d68ee70f6e34f482587ad19ee024c77387b71d2234f43d78e67274e1ed46218ed09e1f1eb469e9161013a1a7a773cee71d223c3a773c7ad1dce1eb478b81e900ce456c04b90250f5a34f40f4830d1bc21ed435f91bd207a401c9965025a04a398a773c0930f5d3c5e3d681e900ce456c69e809b012e398c78b821b1dce1ed418a904b228934f669e8e911e1d34f63d68cf7274e34f431887b50c6e18e494d8b130f6e479c31d8d6302e60fe41fb8e0513764e6490a8c351d56488c84691b52086349c21e91e518ea0c3c9878f7f1c0633ec7ba8d1a98eb1eb45c78b9f18b2358c4fa8d570f6a3bf456c8fe3158631d451a8b5121f6424c7e892db1d8242ac96a92890f5a33dc74c817303d243bc8bf8fc12636269a61ac7ad18b24a6c5898d3d0c621ed456c91e71c0a0fe431d86390c6e48545c78efd1fc62b0c04e8a351ac627d44dd8d571e123f4496d9399173e2d4461a93531d8148563d681e923a6485479c9239223249948769149210a31bc7714d3d99ee1eb49d391e70c621ed41f883e50c76358c0b981e907a60efc1e183bd1a7a326478180af015a3b4492891571cc54a6e3d68cf71ac6019c31d817303d218c43da831508724a6c9c182231de23ee477192fd06b64d7a8f3c6310f6a479c8e19399209a33dc3d691e70f6a470c6b1817321aa10f49c78d98a09b33dc3d68d63012641343d787b525c6470c0b990d5086610dc21e81b10c76483c9c78f3708a21c6c3898e371eba33da71bce371a923b3c7a4910320ca36ea621ccf718864dfa8e1ccf7089e08d48e151e799ee1eb48f3918516261edc62c93a7171e2b643da863b1ac638bc4fa8c75146a4b4486e8cf70f5a479c8c287b7274e1ed431d8d6302e607a494e92e31b5e33146618cc7199206d422084331c563c0c757917f00ba37946908e331a3a3c5c1178c5519820bf47bc822505a6327a660ccc119720d9477f8ed09b5f1eb467b87b5274e36bc67b87ad1ac64e9c3da91850f6e4a74844863b02e64654738822522c202748be8229045e34847318c4f1a5203ac72c8f0d240610f46759350a1bb2b0c7f18daf21ba33dc3d687b5274e2b647f18ac325a2358c4fa8a35188a024c7bf917120fa24cc5a889bb25ce4e646ab9093173e3f4470292db124636d476050dda1ba34846d982291d4e4c646f2936924e60f741ed83df16a224cc82789a7124640e46c991051b2a48747f9909319563a249df90ad21564f4463b8ec11f4e47dc5cf90f7256a351a719c09b0f59379667b84411bc939c667b863b232a1ed473881f903ea38cc89180351e8138ce67b87ad0c761ed49d38e331a4139c63d68cf70c7646543da93a7230a1edc94e81e922c2027404d809722fa08a41178d211ce2448c6288c531e8206bc7a552e399ee11a40fe92e29e8333dc3d68c590f6a3d04117863b232a38ec0b98097225a3b2c8cb87ad0c760edc7714f418f5a1ed431d8f4106460c7c85f8ee29d9733dc76587b521123c5c68e912d1ede3524919518599ee1eb46b1817303d24e0c21c93a70f6a18ec18a82231de23ee48c251e78f5a33dc6b1817323ce4e0c3d691e700ce1ed431d921aa3cf1eb467b91e702e607a46b190591886312c97e5059a3ce1ed431d921b99ee1eb40b981e91ac64e9c90d8daf20b1479e67b87ad0f6e3f3c50591e72472113c58987b515b23f8c561863b18b2358c4fa8c75146a45fc030805d1c9e26ec6ab8f091fa24bfc70f91f927322e7c11a91c31b5e49cc88e8933061e02d472e892325ce2d444a4867d2286419c6a38d6723ee47828fcc7ad19ee1edc8fc8d6302e60f4c70d90d506ea3f0a70dc7ad07a601848bf87b7253a36bc70d8e549c9f33dc3d687b51ac605cc0fc9171209a393c9478daf06460c7c10f931927ba35f41ee836d1a254a3e67b817303f24a3a79cce991e7131be3d68cf7051e0a3414882931ac605cc0f493a718de36bc21e843708663cdc9bd84511ca144763d68cf702e607a46b193a7223a40ec823802d1fc231bc669843d23e933de3d68cf7227647ac3d78c8f22c235948e387b5195a025c6f04cad8f5a32b482190191b0e30ec67b91db216a45848f587af191e35948e38ad91e1e2b0c62c8a351ac627d450489330f663d6449193731fa24b6c84f87b51dfa3f8c5c78b5122e243749158639211a46d47638ccb0ce23ca45898d60a4571eb46478c59146a358c4fa8a0923d624cc3d79019195a248c9b98fd123b630ec8b08d65238e1ed477e8ad91fc62b0c6c38cf716a21a7c9158e1723f6472c7598ee8995b1eb480c8c8f23d61ebc78791611aca471c3da8efd15b23f8c6b18d8715862e3c62c8a3516a224cc4fa87b3141236647558cad24564d64334892316522cfc9b98fd125b64e6462e4c3b99ee323c8f587af22c235948e383f90f6940668b08c8f23d6) (ReplayFast.packedGroup 0 0x7ad1a7a3b9c3db904b19ee1eb49d38b511cce3b9c3db8e911626))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080010000000800010000000000000a0008020000820000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080010000000800010000000000000a0008020000820000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080010000000800010000000000000a0008020000820000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 59, 77, 87, 101, 103, 156, 175, 204, 219, 235, 250] 0x4000800080010000000800010000000000000a0008020000820000008000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
