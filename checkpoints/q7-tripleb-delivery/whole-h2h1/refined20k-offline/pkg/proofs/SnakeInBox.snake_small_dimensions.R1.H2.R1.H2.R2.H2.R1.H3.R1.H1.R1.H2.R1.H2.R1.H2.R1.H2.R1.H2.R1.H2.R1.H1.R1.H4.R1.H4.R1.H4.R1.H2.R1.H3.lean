import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1398c2)) (leaf 0x20230440841)) (.fork (.fork (leaf 0x1e62ec598a3) (leaf 0x154878)) (leaf 0xe3dc024e))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14968b514)) (leaf 0x120890)) (.fork (leaf 0x1da3ac728cd) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13466127c)) (leaf 0xb956b236)) (.fork (leaf 0x3e86f0db1a43284d05a) (leaf 0xf05d9256))) (.fork (.fork (.fork (leaf 0x1b62ec4f89b) (leaf 0x161ebc296)) (leaf 0xd85a9248)) (.fork (leaf 0x5602c) (leaf 0x134838)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 32 1 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩,⟨⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 59 0 (by decide))⟩,(inc h 14 6 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 43 6 (by decide))⟩,(pinD h 7 1 (by decide))⟩,⟨(up h 118 [117, 114, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 37 6 (by decide))⟩,(inc h 2 5 (by decide))⟩,⟨(low h 109 [111, 105, 101, 125, 77, 45] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩,(inc h 11 4 (by decide))⟩,⟨(filled h 21 (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x12a64d276)) (leaf 0xb155b2b4)) (.fork (.fork (leaf 0x17e2ec5783f) (leaf 0x2b3)) (leaf 0x1298a2))) (.fork (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x148860)) (leaf 0xd159b244)) (.fork (leaf 0x1ea3cc728b5) (leaf 0x1318b2)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13e675282)) (leaf 0x11e88c)) (.fork (leaf 0x1d639c728e3) (leaf 0xf85e925a))) (.fork (.fork (.fork (leaf 0x1d62bc558a3) (leaf 0x1706d929e)) (leaf 0xdedb624c)) (.fork (leaf 0x12222408809) (leaf 0x117e2826c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 34 7 (by decide))⟩,(prev h 0 3 (by decide))⟩,⟨⟨(up h 95 [93, 87, 31] (by decide)),(start h 1 (by decide))⟩,(pinD h 16 1 (by decide))⟩⟩,⟨⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 47 0 (by decide))⟩,(inc h 9 4 (by decide))⟩,⟨(up h 122 [121, 114, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 40 5 (by decide))⟩,(pinD h 5 1 (by decide))⟩,⟨(up h 113 [114, 115, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨⟨(up h 85 [87, 81, 117] (by decide)),(inc h 54 7 (by decide))⟩,(inc h 13 3 (by decide))⟩,⟨(cycle h [4, 8, 68, 72] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x125e44274)) (leaf 0x1ba36c4e89b)) (.fork (.fork (leaf 0x1822f45d89d) (leaf 0x1568fc)) (leaf 0xe65c5388))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14fe9828c)) (leaf 0xcd593242)) (.fork (leaf 0x3e87a0f31c434859072) (leaf 0x1025fd260)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1408d0)) (leaf 0x11d80a)) (.fork (leaf 0x1ba36c6689d) (leaf 0xf45e1258))) (.fork (.fork (.fork (leaf 0x14227448821) (leaf 0x1696cb594)) (leaf 0xdbdb035e)) (.fork (leaf 0x610a212422843084) (leaf 0x13583a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 33 5 (by decide))⟩,(cycle h [77, 78, 109, 110] (by decide))⟩,⟨⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 61 1 (by decide))⟩,(prev h 15 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 45 5 (by decide))⟩,(inc h 8 3 (by decide))⟩,⟨(low h 121 [122, 125, 113, 105, 89, 57] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 39 1 (by decide))⟩,(pinD h 4 0 (by decide))⟩,⟨(up h 110 [109, 102, 78] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨⟨(up h 80 [78, 72, 16] (by decide)),(prev h 52 7 (by decide))⟩,(prev h 12 4 (by decide))⟩,⟨(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x13d8ca)) (leaf 0xb5563234)) (.fork (leaf 0x1d636c658c3) (leaf 0xecdd2254))) (.fork (.fork (.fork (leaf 0x13623445883) (leaf 0x15aeae292)) (leaf 0xd4da2246)) (.fork (leaf 0x1ee35c5b877) (leaf 0x10a60d264)))) (.fork (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x143856)) (leaf 0x11f88e)) (.fork (leaf 0x1f23a472869) (leaf 0xfbdf025c))) (.fork (.fork (.fork (leaf 0x1e62dc5a8b3) (leaf 0x152874)) (leaf 0xe0dba372)) (.fork (leaf 0x13a26c0e81b) (leaf 0x11c63126e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 36 1 (by decide))⟩,(inc h 1 4 (by decide))⟩,⟨(up h 101 [97, 109, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 48 6 (by decide))⟩,(inc h 10 4 (by decide))⟩,⟨(up h 123 [107, 91, 59] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 42 0 (by decide))⟩,(pinD h 6 1 (by decide))⟩,⟨(up h 116 [114, 124, 52] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 57 0 (by decide))⟩,(prev h 13 7 (by decide))⟩,⟨(cycle h [13, 14, 77, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x12363f272)) (leaf 0x2023e440879)) (.fork (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1558fa)) (leaf 0x128820))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x14ce9228a)) (leaf 0xcb58f240)) (.fork (leaf 0x1de3ac738af) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13766727e)) (leaf 0xbc5712e0)) (.fork (leaf 0x3e86f0dc1b63486505a) (leaf 0xf25dd256))) (.fork (.fork (.fork (leaf 0x14227c4d897) (leaf 0x164ec2298)) (leaf 0x12581a)) (.fork (leaf 0x72064) (leaf 0x110e1a432)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 32 7 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩,⟨⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(pinD h 15 0 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 44 6 (by decide))⟩,(inc h 7 6 (by decide))⟩,⟨(up h 119 [117, 115, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 38 5 (by decide))⟩,(prev h 3 4 (by decide))⟩,⟨(low h 109 [110, 111, 105, 101, 125, 45] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 5 (by decide))⟩,(pinD h 12 0 (by decide))⟩,⟨(filled h 49 (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x12ce52278)) (leaf 0xb355f2bc)) (.fork (.fork (leaf 0x1ce35c638c3) (leaf 0x2bb)) (leaf 0xeadce252))) (.fork (.fork (.fork (leaf 0x12622c41803) (leaf 0x157ea8290)) (leaf 0xd2d9e33a)) (.fork (leaf 0x1ee3cc738d7) (leaf 0x107607262)))) (.fork (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14167b284)) (leaf 0xc3d802fe)) (.fork (leaf 0x1e63ac71863) (leaf 0x12e8ac))) (.fork (.fork (.fork (leaf 0x1622bc56831) (leaf 0x173ee02a0)) (leaf 0xdfdb836e)) (.fork (leaf 0x13a2340e80d) (leaf 0x1378be)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 35 5 (by decide))⟩,(prev h 0 7 (by decide))⟩,⟨⟨(up h 99 [97, 107, 115] (by decide)),(start h 5 (by decide))⟩,(inc h 16 6 (by decide))⟩⟩,⟨⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 47 7 (by decide))⟩,(prev h 9 7 (by decide))⟩,⟨(up h 123 [121, 115, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 41 4 (by decide))⟩,(prev h 5 5 (by decide))⟩,⟨(up h 113 [117, 121, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 7 (by decide))⟩,(prev h 13 5 (by decide))⟩,⟨(cycle h [6, 14, 70, 78] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x13b8c6)) (leaf 0x1ee3cc6b8d3)) (.fork (.fork (leaf 0x17a2b44e83d) (leaf 0x1578fe)) (leaf 0xe75c738c))) (.fork (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x1478de)) (leaf 0xcf597242)) (.fork (leaf 0x3e87b0f41e6388690b2) (leaf 0x1035ff260)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x13be70280)) (leaf 0xc05792f0)) (.fork (leaf 0x1be36c6b8cf) (leaf 0x12d82a))) (.fork (.fork (.fork (leaf 0x1ce2bc53827) (leaf 0x16ced229c)) (leaf 0xdcdb2362)) (.fork (leaf 0x11620c05803) (leaf 0x115623444)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 34 1 (by decide))⟩,(cycle h [105, 107, 121, 123] (by decide))⟩,⟨⟨(up h 94 [86, 78, 30] (by decide)),(pinD h 62 1 (by decide))⟩,(prev h 15 6 (by decide))⟩⟩,⟨⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 46 1 (by decide))⟩,(inc h 8 7 (by decide))⟩,⟨(low h 121 [122, 123, 125, 113, 105, 89] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 39 7 (by decide))⟩,(prev h 4 5 (by decide))⟩,⟨(up h 111 [109, 107, 103] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨⟨(up h 83 [87, 115, 19] (by decide)),(inc h 53 7 (by decide))⟩,(prev h 12 6 (by decide))⟩,⟨(cycle h [1, 5, 65, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x13165b27a)) (leaf 0x11b806)) (.fork (leaf 0x1b635c698c3) (leaf 0xee5d53a8))) (.fork (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x15e6b5294)) (leaf 0xd65a5348)) (.fork (leaf 0x85) (leaf 0x10ce12266)))) (.fork (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x145e84286)) (leaf 0xc758730c)) (.fork (leaf 0x3e8770ec1d63885506a) (leaf 0xfcdf23e2))) (.fork (.fork (.fork (leaf 0x1e62ec5b8b3) (leaf 0x153876)) (leaf 0xe2dbe24e)) (.fork (leaf 0x15a29416825) (leaf 0x11ee36270)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 36 7 (by decide))⟩,(pinD h 2 0 (by decide))⟩,⟨(up h 105 [107, 109, 97] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨⟨(up h 75 [79, 107, 11] (by decide)),(inc h 49 6 (by decide))⟩,(prev h 10 7 (by decide))⟩,⟨(forced h 1 1 (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 42 6 (by decide))⟩,(prev h 6 5 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 85, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 58 0 (by decide))⟩,(inc h 14 4 (by decide))⟩,⟨(cycle h [18, 22, 82, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x12263d272)) (leaf 0x20238440861)) (.fork (.fork (leaf 0x1722dc54839) (leaf 0x1816fb2a8)) (leaf 0xe45c124e))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14585a)) (leaf 0xca58d240)) (.fork (leaf 0x1da3945686d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13f8ce)) (leaf 0xba56d236)) (.fork (leaf 0x3e86f0dc1b63284d05a) (leaf 0xf15db256))) (.fork (.fork (.fork (leaf 0x1b627c4d81b) (leaf 0x14c868)) (leaf 0xd95ab248)) (.fork (leaf 0x5d03a) (leaf 0x110619268)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 32 5 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩,⟨⟨(up h 92 [91, 84, 28] (by decide)),(inc h 59 6 (by decide))⟩,(inc h 14 7 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 44 0 (by decide))⟩,(inc h 7 4 (by decide))⟩,⟨(up h 118 [114, 86, 54] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 38 1 (by decide))⟩,(inc h 2 7 (by decide))⟩,⟨(low h 109 [110, 111, 101, 125, 77, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 51 0 (by decide))⟩,(inc h 11 6 (by decide))⟩,⟨(filled h 28 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x13c8c8)) (leaf 0xb255d2b8)) (.fork (.fork (leaf 0x388690ca18c31061842) (leaf 0x2b7)) (leaf 0xe9dcc252))) (.fork (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x156ea6290)) (leaf 0xd1d9c336)) (.fork (leaf 0x1f23dc798d7) (leaf 0x106605262)))) (.fork (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13f677282)) (leaf 0xc357f23c)) (.fork (leaf 0x1e63ac738e3) (leaf 0xf95eb25a))) (.fork (.fork (.fork (leaf 0x1d62bc5588b) (leaf 0x1508f0)) (leaf 0xdf5b736c)) (.fork (leaf 0x15222414809) (leaf 0x118e2a26c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 35 1 (by decide))⟩,(prev h 0 5 (by decide))⟩,⟨⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(start h 3 (by decide))⟩,(inc h 16 4 (by decide))⟩⟩,⟨⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 47 5 (by decide))⟩,(prev h 9 5 (by decide))⟩,⟨(up h 123 [124, 121, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 40 7 (by decide))⟩,(inc h 5 4 (by decide))⟩,⟨(up h 113 [115, 117, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 55 1 (by decide))⟩,(prev h 13 4 (by decide))⟩,⟨(cycle h [4, 20, 68, 84] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x126e46274)) (leaf 0x1de3ac578ab)) (.fork (.fork (leaf 0x17a2ec5689d) (leaf 0x188f0a2ac)) (leaf 0xe6dc638a))) (.fork (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x150e9a28c)) (leaf 0xce595242)) (.fork (leaf 0x3e87b0f41e638859072) (leaf 0x102dfe260)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13ae6e280)) (leaf 0xbf57723a)) (.fork (leaf 0x1c237c6d8d7) (leaf 0xf55e3258))) (.fork (.fork (.fork (leaf 0x1ce2dc578a7) (leaf 0x14e8ec)) (leaf 0xdc5b1360)) (.fork (leaf 0x640a813024043084) (leaf 0x11462126a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 33 7 (by decide))⟩,(cycle h [85, 87, 117, 119] (by decide))⟩,⟨⟨(up h 94 [93, 86, 78] (by decide)),(inc h 61 7 (by decide))⟩,(prev h 15 5 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 45 7 (by decide))⟩,(inc h 8 5 (by decide))⟩,⟨(low h 121 [122, 123, 125, 113, 89, 57] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 39 5 (by decide))⟩,(inc h 4 3 (by decide))⟩,⟨(up h 111 [112, 109, 107] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩,(prev h 12 5 (by decide))⟩,⟨(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x13065927a)) (leaf 0xb6565234)) (.fork (leaf 0x1d636c6584b) (leaf 0xeddd4254))) (.fork (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x14a864)) (leaf 0xd5da4246)) (.fork (leaf 0x3f47d0f41d83705e07c) (leaf 0x133836)))) (.fork (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x145683286)) (leaf 0xc6d8623e)) (.fork (leaf 0x3e8760eb1c43285506a) (leaf 0xfc5f13e0))) (.fork (.fork (.fork (leaf 0x1762dc598a3) (leaf 0x17a6ed2a4)) (leaf 0x12789e)) (.fork (leaf 0x1422741081d) (leaf 0x1388c0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 36 5 (by decide))⟩,(inc h 1 6 (by decide))⟩,⟨(up h 101 [109, 117, 37] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 49 0 (by decide))⟩,(inc h 10 6 (by decide))⟩,⟨(low h 126 [125, 122, 118, 110, 94, 62] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 42 5 (by decide))⟩,(inc h 6 4 (by decide))⟩,⟨(low h 117 [118, 113, 125, 101, 85, 53] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩,(pinD h 14 1 (by decide))⟩,⟨(cycle h [14, 16, 78, 80] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13a8c4)) (leaf 0x2023fc4087f)) (.fork (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x185703604)) (leaf 0xe5dc4250))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x14685c)) (leaf 0x121812)) (.fork (leaf 0x1fe3bc758af) (leaf 0x130830)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13866927e)) (leaf 0xbd5732e4)) (.fork (leaf 0x1ba36c6a89d) (leaf 0x12c8a8))) (.fork (.fork (.fork (leaf 0x14227c4e821) (leaf 0x165ec4298)) (leaf 0xdb5af24a)) (.fork (leaf 0x79072) (leaf 0x111e1c268)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 33 1 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩,⟨⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩,(inc h 15 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 45 0 (by decide))⟩,(pinD h 8 0 (by decide))⟩,⟨(up h 119 [117, 127, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 38 7 (by decide))⟩,(prev h 3 6 (by decide))⟩,⟨(up h 110 [109, 106, 78] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨⟨(up h 80 [79, 78, 16] (by decide)),(inc h 51 7 (by decide))⟩,(inc h 12 3 (by decide))⟩,⟨(filled h 56 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x12de54278)) (leaf 0xb4561234)) (.fork (.fork (leaf 0x1d636c668cb) (leaf 0x2bf)) (leaf 0x12a824))) (.fork (.fork (.fork (leaf 0x19226444809) (leaf 0x1498e2)) (leaf 0x123896)) (.fork (leaf 0x1ee39c6b8b7) (leaf 0x10960b264)))) (.fork (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x14267d284)) (leaf 0xc4d82302)) (.fork (leaf 0x3d8770e81ce388630a6) (leaf 0xfb5ef25c))) (.fork (.fork (.fork (leaf 0x1622bc48831) (leaf 0x176ee62a2)) (leaf 0xe05b9370)) (.fork (leaf 0x13a2540e815) (leaf 0x11b62f26e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 35 7 (by decide))⟩,(inc h 1 2 (by decide))⟩,⟨⟨(up h 101 [102, 109, 117] (by decide)),(start h 7 (by decide))⟩,(pinD h 17 0 (by decide))⟩⟩,⟨⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩,(pinD h 10 1 (by decide))⟩,⟨(up h 123 [115, 107, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 41 6 (by decide))⟩,(prev h 5 7 (by decide))⟩,⟨(low h 115 [116, 113, 119, 123, 99, 83] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩,(prev h 13 6 (by decide))⟩,⟨(cycle h [10, 14, 74, 78] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x12964b276)) (leaf 0x1ea3cc728e3)) (.fork (.fork (leaf 0x17e2ec5b8af) (leaf 0x18c7112ae)) (leaf 0xe7dc838e))) (.fork (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x153ea028e)) (leaf 0x122894)) (.fork (leaf 0x1fa3d4798e5) (leaf 0x103e00260)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1418d2)) (leaf 0xc157b2f4)) (.fork (leaf 0x1be36c6b85f) (leaf 0xf75e725a))) (.fork (.fork (.fork (leaf 0x15e2b45582b) (leaf 0x14f8ee)) (leaf 0xdd5b3364)) (.fork (leaf 0x14620c11803) (leaf 0x1368bc)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 34 5 (by decide))⟩,(cycle h [113, 114, 121, 122] (by decide))⟩,⟨⟨(up h 95 [93, 91, 87] (by decide)),(inc h 62 7 (by decide))⟩,(prev h 15 7 (by decide))⟩⟩,⟨⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 46 6 (by decide))⟩,(pinD h 9 1 (by decide))⟩,⟨(up h 122 [121, 126, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 40 1 (by decide))⟩,(prev h 4 7 (by decide))⟩,⟨(up h 111 [109, 107, 47] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 54 1 (by decide))⟩,(prev h 12 7 (by decide))⟩,⟨(cycle h [1, 17, 65, 81] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x13365f27c)) (leaf 0xb8569236)) (.fork (leaf 0x1b635c69893) (leaf 0x12b826))) (.fork (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x14b8e6)) (leaf 0x124898)) (.fork (leaf 0x87) (leaf 0x10de14266)))) (.fork (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x146685286)) (leaf 0xc8589310)) (.fork (leaf 0x1e23b4758e5) (leaf 0xfe5f525e))) (.fork (.fork (.fork (leaf 0x1e62dc598a3) (leaf 0x17def42a6)) (leaf 0xe35bf24e)) (.fork (leaf 0x720dc1a833) (leaf 0x11fe38270)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 37 4 (by decide))⟩,(inc h 2 3 (by decide))⟩,⟨(up h 105 [107, 109, 73] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩,(pinD h 11 1 (by decide))⟩,⟨(forced h 2 1 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 42 7 (by decide))⟩,(prev h 6 7 (by decide))⟩,⟨(up h 118 [117, 120, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨⟨(up h 89 [91, 81, 121] (by decide)),(inc h 58 6 (by decide))⟩,(inc h 14 5 (by decide))⟩,⟨(cycle h [25, 26, 27, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x121e3c272)) (leaf 0xa213c2684b)) (.fork (.fork (leaf 0x1e62ec59893) (leaf 0x1548f8)) (leaf 0xe3dc037e))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x149e8c516)) (leaf 0xc9d8c240)) (.fork (leaf 0x1da3ac728ad) (leaf 0xff5f725e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x134e6227c)) (leaf 0xb9d6c236)) (.fork (leaf 0x3e86e0db1a43284d05a) (leaf 0xf0dda256))) (.fork (.fork (.fork (leaf 0x17627c4d81b) (leaf 0x1626bd578)) (leaf 0xd8daa248)) (.fork (leaf 0x5b036) (leaf 0x1348b8)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 32 4 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩,⟨⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 1 (by decide))⟩,(prev h 14 6 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 43 7 (by decide))⟩,(inc h 7 3 (by decide))⟩,⟨(up h 118 [117, 114, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 37 7 (by decide))⟩,(inc h 2 6 (by decide))⟩,⟨(low h 109 [110, 105, 101, 125, 77, 45] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨⟨(up h 77 [79, 93, 13] (by decide)),(prev h 50 7 (by decide))⟩,(inc h 11 5 (by decide))⟩,⟨(filled h 26 (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13c848)) (leaf 0xb1d5c2b6)) (.fork (.fork (leaf 0x17e2dc4f83f) (leaf 0x2b5)) (leaf 0xe95cb252))) (.fork (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x1488e0)) (leaf 0xd1d9c244)) (.fork (leaf 0x1ea3cc72875) (leaf 0x105e04262)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13ee76282)) (leaf 0xc2d7e23c)) (.fork (leaf 0x1e63ac728e3) (leaf 0xf8dea25a))) (.fork (.fork (.fork (leaf 0x1d62ec578ab) (leaf 0x150870)) (leaf 0xdf5b724c)) (.fork (leaf 0x1322240c809) (leaf 0x11862926c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 35 0 (by decide))⟩,(prev h 0 4 (by decide))⟩,⟨⟨(up h 95 [91, 79, 31] (by decide)),(start h 2 (by decide))⟩,(inc h 16 3 (by decide))⟩⟩,⟨⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 47 1 (by decide))⟩,(inc h 9 5 (by decide))⟩,⟨(up h 122 [121, 114, 58] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 40 6 (by decide))⟩,(inc h 5 3 (by decide))⟩,⟨(up h 113 [114, 117, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 55 0 (by decide))⟩,(inc h 13 4 (by decide))⟩,⟨(cycle h [4, 12, 68, 76] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x126645274)) (leaf 0x17e2ec578ab)) (.fork (.fork (leaf 0x17a2ec5a89d) (leaf 0x1887092ac)) (leaf 0xe6dc6250))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x15069928c)) (leaf 0xcdd94242)) (.fork (leaf 0x3e87b0f41e634859072) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13a66d280)) (leaf 0x11d88a)) (.fork (leaf 0x1fa3746d89d) (leaf 0xf4de2258))) (.fork (.fork (.fork (leaf 0x1ca2b452825) (leaf 0x14e86c)) (leaf 0xdc5b124a)) (.fork (leaf 0x2402803004003004) (leaf 0x113e2026a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 33 6 (by decide))⟩,(cycle h [85, 87, 93, 95] (by decide))⟩,⟨⟨(up h 94 [93, 90, 78] (by decide)),(inc h 61 6 (by decide))⟩,(inc h 15 5 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 45 6 (by decide))⟩,(inc h 8 4 (by decide))⟩,⟨(low h 121 [122, 123, 125, 105, 89, 57] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 39 4 (by decide))⟩,(pinD h 4 1 (by decide))⟩,⟨(up h 110 [109, 126, 78] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 53 0 (by decide))⟩,(inc h 12 5 (by decide))⟩,⟨(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12fe5827a)) (leaf 0xb5d64234)) (.fork (leaf 0x1d636c6588b) (leaf 0xed5d3254))) (.fork (.fork (.fork (leaf 0x15a2744680d) (leaf 0x15b6af292)) (leaf 0xd55a3246)) (.fork (leaf 0x2023e47b8f5) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x144e82286)) (leaf 0xc658523e)) (.fork (leaf 0x3e8770eb1c43285506a) (leaf 0xfbdf03de))) (.fork (.fork (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1528f4)) (leaf 0x12781e)) (.fork (leaf 0x13e26c0f81b) (leaf 0x138840)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 36 4 (by decide))⟩,(inc h 1 5 (by decide))⟩,⟨(up h 101 [109, 117, 69] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 48 7 (by decide))⟩,(inc h 10 5 (by decide))⟩,⟨(up h 124 [123, 122, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 42 4 (by decide))⟩,(inc h 6 3 (by decide))⟩,⟨(low h 117 [119, 113, 125, 101, 85, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 57 1 (by decide))⟩,(pinD h 14 0 (by decide))⟩,⟨(cycle h [13, 15, 77, 79] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13a844)) (leaf 0x2023f44087d)) (.fork (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x184f022aa)) (leaf 0x1288a0))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x14d693524)) (leaf 0xcbd9031e)) (.fork (leaf 0x1de3ac7386f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x137e6827e)) (leaf 0xbcd722e2)) (.fork (leaf 0x1c23746d89d) (leaf 0x12c828))) (.fork (.fork (.fork (leaf 0x13e26c4b88f) (leaf 0x1656c3298)) (leaf 0x12589a)) (.fork (leaf 0x73066) (leaf 0x11161b268)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 33 0 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩,⟨⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 60 6 (by decide))⟩,(pinD h 15 1 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 44 7 (by decide))⟩,(prev h 7 7 (by decide))⟩,⟨(up h 119 [117, 115, 55] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 38 6 (by decide))⟩,(prev h 3 5 (by decide))⟩,⟨(up h 110 [109, 112, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨⟨(up h 79 [77, 75, 71] (by decide)),(inc h 51 6 (by decide))⟩,(pinD h 12 1 (by decide))⟩,⟨(filled h 50 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x12d653278)) (leaf 0x11a804)) (.fork (.fork (leaf 0x1ce35c63847) (leaf 0x2bd)) (leaf 0xeb5cf252))) (.fork (.fork (.fork (leaf 0x18622c41803) (leaf 0x149862)) (leaf 0x123816)) (.fork (leaf 0x1ee3cc6b8b7) (leaf 0x1328b4)))) (.fork (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x141e7c284)) (leaf 0xc4581300)) (.fork (leaf 0x1da3a4728c5) (leaf 0xfadee25c))) (.fork (.fork (.fork (leaf 0x1622bc54831) (leaf 0x151872)) (leaf 0xe05b924c)) (.fork (leaf 0xbe13c0f80f) (leaf 0x11ae2e26e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 35 6 (by decide))⟩,(pinD h 1 0 (by decide))⟩,⟨⟨(up h 99 [107, 115, 35] (by decide)),(start h 6 (by decide))⟩,(inc h 16 7 (by decide))⟩⟩,⟨⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 48 0 (by decide))⟩,(pinD h 10 0 (by decide))⟩,⟨(up h 123 [121, 107, 91] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 41 5 (by decide))⟩,(prev h 5 6 (by decide))⟩,⟨(up h 114 [116, 118, 98] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 0 (by decide))⟩,(inc h 13 6 (by decide))⟩,⟨(cycle h [7, 15, 39, 47] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x128e4a276)) (leaf 0x1da3ac728e3)) (.fork (.fork (leaf 0x1822fc5d8af) (leaf 0x18bf102ae)) (leaf 0xe7dc8250))) (.fork (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x15369f28e)) (leaf 0x122814)) (.fork (leaf 0x1f23d4798e5) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x141852)) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1be36c6b89f) (leaf 0x12d8aa))) (.fork (.fork (.fork (leaf 0x1762bc568ab) (leaf 0x14f86e)) (leaf 0xdd5b324a)) (.fork (leaf 0x12620c09803) (leaf 0x13683c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 34 4 (by decide))⟩,(cycle h [113, 114, 117, 118] (by decide))⟩,⟨⟨(up h 95 [96, 93, 87] (by decide)),(inc h 62 6 (by decide))⟩,(inc h 15 7 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 46 5 (by decide))⟩,(pinD h 9 0 (by decide))⟩,⟨(up h 122 [121, 124, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 40 0 (by decide))⟩,(prev h 4 6 (by decide))⟩,⟨(up h 111 [109, 107, 79] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 0 (by decide))⟩,(inc h 12 7 (by decide))⟩,⟨(cycle h [1, 9, 65, 73] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x13e8cc)) (leaf 0xb7d68236)) (.fork (leaf 0x1e636c6b8d3) (leaf 0xeedd63aa))) (.fork (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x15eeb6294)) (leaf 0x124818)) (.fork (leaf 0x7) (leaf 0x10d613266)))) (.fork (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x145e84506)) (leaf 0xc7d8830e)) (.fork (leaf 0x3e8770ec1d63886506a) (leaf 0x12f82e))) (.fork (.fork (.fork (leaf 0x1762dc59833) (leaf 0x1538f6)) (leaf 0xe2dbe37a)) (.fork (leaf 0x1622bc1882f) (leaf 0x11f637270)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 37 1 (by decide))⟩,(inc h 2 2 (by decide))⟩,⟨(up h 105 [107, 109, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 49 7 (by decide))⟩,(pinD h 11 0 (by decide))⟩,⟨(forced h 2 0 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 42 6 (by decide))⟩,(prev h 6 6 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 101, 53] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 1 (by decide))⟩,(prev h 14 4 (by decide))⟩,⟨(cycle h [23, 24, 87, 88] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x122e3e272)) (leaf 0x2023c440871)) (.fork (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x181efc2a8)) (leaf 0xe45c1380))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14c69128a)) (leaf 0xcad8e240)) (.fork (leaf 0x1e23bc758af) (leaf 0xffdf825e)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x136e6627e)) (leaf 0xbbd702de)) (.fork (leaf 0x3e86f0dc1b63484d05a) (leaf 0xf1ddc256))) (.fork (.fork (.fork (leaf 0x1422744d895) (leaf 0x14c8e8)) (leaf 0xd9dac248)) (.fork (leaf 0x6a054) (leaf 0x110e1a268)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 32 6 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩,⟨⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩,(prev h 14 7 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 44 5 (by decide))⟩,(inc h 7 5 (by decide))⟩,⟨(up h 119 [120, 117, 87] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 38 4 (by decide))⟩,(prev h 3 3 (by decide))⟩,⟨(low h 109 [110, 111, 105, 125, 77, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 51 1 (by decide))⟩,(inc h 11 7 (by decide))⟩,⟨(filled h 41 (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12c651278)) (leaf 0xb2d5e2ba)) (.fork (.fork (leaf 0x1ca35462845) (leaf 0x2b9)) (leaf 0xea5cd252))) (.fork (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1576a7290)) (leaf 0xd259d338)) (.fork (leaf 0x1fe3dc798d7) (leaf 0x106e06262)))) (.fork (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1428d4)) (leaf 0xc357f2fc)) (.fork (leaf 0x1d639c71863) (leaf 0x12e82c))) (.fork (.fork (.fork (leaf 0x1d62ec5582b) (leaf 0x1736df2a0)) (leaf 0xdfdb824c)) (.fork (leaf 0x19222424809) (leaf 0x13783e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 35 4 (by decide))⟩,(prev h 0 6 (by decide))⟩,⟨⟨(up h 98 [106, 114, 34] (by decide)),(start h 4 (by decide))⟩,(inc h 16 5 (by decide))⟩⟩,⟨⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 47 6 (by decide))⟩,(prev h 9 6 (by decide))⟩,⟨(up h 123 [121, 127, 107] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 41 1 (by decide))⟩,(prev h 5 4 (by decide))⟩,⟨(up h 113 [115, 117, 49] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨⟨(up h 85 [93, 117, 21] (by decide)),(inc h 55 6 (by decide))⟩,(inc h 13 5 (by decide))⟩,⟨(cycle h [4, 36, 68, 100] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x13b846)) (leaf 0x1be36c6b8d3)) (.fork (.fork (leaf 0x1fa2f45d89d) (leaf 0x15787e)) (leaf 0xe75c7250))) (.fork (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x14785e)) (leaf 0xced96242)) (.fork (leaf 0x3e87b0f41e638869072) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13b66f280)) (leaf 0xbfd782ee)) (.fork (leaf 0x1c237c6d89f) (leaf 0xf5de4258))) (.fork (.fork (.fork (leaf 0x16e2bc53827) (leaf 0x16c6d129c)) (leaf 0xdcdb224a)) (.fork (leaf 0x7f0fc1f03c0700c0) (leaf 0x114e2226a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(cycle h [105, 107, 109, 111] (by decide))⟩,⟨⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 62 0 (by decide))⟩,(inc h 15 6 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 46 0 (by decide))⟩,(inc h 8 6 (by decide))⟩,⟨(low h 121 [122, 123, 125, 113, 105, 57] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 39 6 (by decide))⟩,(prev h 4 4 (by decide))⟩,⟨(up h 111 [112, 109, 79] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 6 (by decide))⟩,(inc h 12 6 (by decide))⟩,⟨(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x130e5a27a)) (leaf 0xb6d66234)) (.fork (leaf 0x1e636c6a8d3) (leaf 0xee5d5254))) (.fork (.fork (.fork (leaf 0x1aa2744a815) (leaf 0x15deb4294)) (leaf 0xd5da4346)) (.fork (leaf 0x5) (leaf 0x1338b6)))) (.fork (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x145683504)) (leaf 0xc758723e)) (.fork (leaf 0x3e8770ec1d63285506a) (leaf 0xfcdf225c))) (.fork (.fork (.fork (leaf 0x1762dc59893) (leaf 0x17aeee2a4)) (leaf 0xe25bd24e)) (.fork (leaf 0x14227c1081f) (leaf 0x11e635270)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 36 6 (by decide))⟩,(inc h 1 7 (by decide))⟩,⟨(up h 105 [106, 109, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 5 (by decide))⟩,(prev h 10 6 (by decide))⟩,⟨(forced h 1 0 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 42 5 (by decide))⟩,(inc h 6 5 (by decide))⟩,⟨(low h 117 [118, 119, 125, 101, 85, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩,(inc h 14 3 (by decide))⟩,⟨(cycle h [15, 16, 79, 80] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x125643274)) (leaf 0x17a2ec4e89b)) (.fork (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15687c)) (leaf 0xe65c5250))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x1468dc)) (leaf 0x121892)) (.fork (leaf 0x3e87b0f31c434859072) (leaf 0x1308b0)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x140850)) (leaf 0xbdd742e6)) (.fork (leaf 0x1ba36c6a85d) (leaf 0xf3de0258))) (.fork (.fork (.fork (leaf 0x1422744c821) (leaf 0x168eca592)) (leaf 0xdbdb024a)) (.fork (leaf 0x2102202402803004) (leaf 0x111e1c436)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 33 4 (by decide))⟩,(cycle h [77, 78, 93, 94] (by decide))⟩,⟨⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 61 0 (by decide))⟩,(inc h 15 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 45 1 (by decide))⟩,(pinD h 8 1 (by decide))⟩,⟨(low h 121 [123, 125, 113, 105, 89, 57] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 39 0 (by decide))⟩,(prev h 3 7 (by decide))⟩,⟨(up h 110 [109, 106, 46] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨⟨(up h 80 [78, 76, 16] (by decide)),(prev h 52 6 (by decide))⟩,(inc h 12 4 (by decide))⟩,⟨(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x13d84a)) (leaf 0xb4d62234)) (.fork (.fork (leaf 0x1d636c678cb) (leaf 0x63e)) (leaf 0x12a8a4))) (.fork (.fork (.fork (leaf 0x11e23445883) (leaf 0x15a6ad292)) (leaf 0xd45a1246)) (.fork (leaf 0x1ee39c6b877) (leaf 0x109e0c264)))) (.fork (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x142e7e284)) (leaf 0x11f80e)) (.fork (leaf 0x1e23a472869) (leaf 0xfb5ef3dc))) (.fork (.fork (.fork (leaf 0x1762dc5a8b3) (leaf 0x1776e72a2)) (leaf 0xe0dba24c)) (.fork (leaf 0x13e25c0f817) (leaf 0x11be3026e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 36 0 (by decide))⟩,(inc h 1 3 (by decide))⟩,⟨⟨(up h 101 [103, 109, 117] (by decide)),(finish h)⟩,(pinD h 17 1 (by decide))⟩⟩,⟨⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 5 (by decide))⟩,(inc h 10 3 (by decide))⟩,⟨(up h 123 [115, 107, 59] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 41 7 (by decide))⟩,(pinD h 6 0 (by decide))⟩,⟨(up h 116 [114, 120, 52] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨⟨(up h 89 [90, 91, 93] (by decide)),(inc h 56 7 (by decide))⟩,(inc h 13 7 (by decide))⟩,⟨(cycle h [11, 15, 75, 79] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x129e4c276)) (leaf 0xb0d5a2b2)) (.fork (.fork (leaf 0x17e2ec5789f) (leaf 0x18ff1862e)) (leaf 0x129822))) (.fork (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1546a128e)) (leaf 0xd0d9a244)) (.fork (leaf 0x1ea3cc728d5) (leaf 0x103e003fe)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13de74282)) (leaf 0x11e80c)) (.fork (leaf 0x2023846f8dd) (leaf 0xf7de825a))) (.fork (.fork (.fork (leaf 0x1d62ec568ab) (leaf 0x16fed829e)) (leaf 0x12681c)) (.fork (leaf 0x18620c21803) (leaf 0x11762726c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 34 6 (by decide))⟩,(prev h 0 2 (by decide))⟩,⟨⟨(up h 95 [93, 87, 79] (by decide)),(prev h 63 7 (by decide))⟩,(pinD h 16 0 (by decide))⟩⟩,⟨⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 46 7 (by decide))⟩,(inc h 9 3 (by decide))⟩,⟨(up h 122 [121, 114, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 40 4 (by decide))⟩,(pinD h 5 0 (by decide))⟩,⟨(up h 112 [111, 110, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩,(pinD h 13 0 (by decide))⟩,⟨(cycle h [1, 33, 65, 97] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x133e6027c)) (leaf 0xb8d6a236)) (.fork (leaf 0x1b635c69853) (leaf 0x12b8a6))) (.fork (.fork (.fork (leaf 0x1762744d81b) (leaf 0x1616bb296)) (leaf 0xd7da8248)) (.fork (leaf 0x4f01e) (leaf 0x10e615428)))) (.fork (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x148e8a512)) (leaf 0x120810)) (.fork (leaf 0x1fa3b4758e5) (leaf 0xfedf625e))) (.fork (.fork (.fork (leaf 0x1e62dc59893) (leaf 0x17e6f52a6)) (leaf 0xe35bf37c)) (.fork (leaf 0x1722dc1c837) (leaf 0x139842)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 37 5 (by decide))⟩,(inc h 2 4 (by decide))⟩,⟨(up h 105 [107, 109, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 50 5 (by decide))⟩,(inc h 11 3 (by decide))⟩,⟨(filled h 14 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 43 5 (by decide))⟩,(pinD h 7 0 (by decide))⟩,⟨(up h 118 [117, 114, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 7 (by decide))⟩,(prev h 14 5 (by decide))⟩,⟨(cycle h [27, 28, 91, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x15b41af458b8b1616e42bc85870ae614fc2ef45eb891e12342f5848d012a123a2f5c14f038d15d60e2811f0ae917a605081788aa7154c09245e7821207122b2c565036917960ca81cc8a7b063c0e64593821a07122bbc197039915f60c981cc8bc706440e6457f820e07122ccc5990afe0c4c2c1830906160c5406681bf05ea0be417185e3059215ec165454f85920314165457f8afe153c17a82f30afa153c179857f0aee178c17282cd0b1616e42bc85870ae6177c29f825f03d209822bec2df05c615f42f145778592009c165454d838a0424109810a8aaf0e34074838e8bbf177c139454f8a9e0bf22c4c58909ed16062c484f48aff153c17f45798af20a7a2dcc5b9055d161626d84dd0b0a02840e5458589b6062c26e458f889e0244228454b81da014c2a5855b0a9116461f4855907cd154608f81068aeb030408345598242071403880730386048c0df457181ca03842a345bb807e16ec0e045e18bc215c42ac85750b360cec2a885910b1e16142bf85810aae0c6c184831d059215342bb82cb0616031c14e457785460adc2bb82cb05920c2c18482ab055a00b406481be8aef0b1415982c305b20bac2bb83008b1f163c16985930b060b9a2c8c5930b06164417583030b0a0c722b8c56d06c917861bc83770bc20d9c2b883688bc3166c19b85a30b5615562b683628b37166c2aa854f060617842c882ec8aab0c642a782fd05e60bd418b830b03ee0c222a7c5e105d20b9c2a685e38b1a0b3a2f0c58d0b1e0b522c6c58d0bc2178c2a785550bbe14f22f1c579054117862dc82b08bbf177c0df8271016a09ba2efc26f003209c22aec3f30aba0fd22eec4230ab610922edc42f026a10c22ecc49902ba125a2ebc5d70392134c0c284d48baf0704269809d09a916260e484f30b9a13c22eac50f0aca14422b3c5170ace14622c8c58f05b216442dc85810569163e2c785d50af216222eac5b9056515b61ac856d038a039c1ad45698832105c2b4807d039516e615585b90559174e184830b01a2033c2a545d182ea08540bd45cf839a06a40b2818e8b9b068c05281cc8b9716d404245c9822a04222e3c391074517161e0806507851586271856109c916e62dc80b9037d170e232846e8abf12842af84a28b8313f42e045638ac6141a2e0c5050ac714042b185028b7f040c08085468b7b03fc07e85468b77034c0e445b9804202ec0e145b7806600d42a445b5811a023c2a445b38a3e14ba2b5c56b081116c62b584068b5f15ac20245ad8ad6100a2acc55906ad16ae2ac83548b5315641a945a78ab20d422d2c559069d15d62ba83488b4715d41a345a18aea0d122cfc575068516762ba83408aa31544195459b8aa20ca22ccc551064d165e2a883248b2b154419145938b0a0c6a2c8c5570589163e2ab82c28b1b155c160458b8aae0afa2c4c57f0545153e2a782928b0f153c14845558aaa0a122b9c555050514f613a853d0ae6099a29fc53d04c515be09381c88ad3105c09584188ad70ffc2a984008af30a6c14e80b7003e071a2a8c31f0aa20c822bac33d067e035c06c81c30086072a2b8c32d03f20cba2b6c35906b6011c06e81c08ab30d2c2ac834c8af702fc01481c48b070c2c18481f505bd15de179802f05e916162c2830505e60bd42be85850b02155c1828577056a0b1416b85850aae15fc1828577060e0bac17682df05a60b0c2c182b28afb0b240f982ca8aef0bd417982ab03de0ab22c2c5850aee155c1638581057215f4154854f053215ec2b685710aea15e42b585690a5a14ac11445698ad208da2b5c56b048915e62bc824e8aeb15d412e45718ae209b22b6c56d04f915ee2bd828a8aef155c2c0857f0a9e155416d82dd05920b2c16282b5056e0aac15682a505260a142bb85730ade0994133826104aa14fc129457784ea09bc13880310aed16162ab85810afe0bbc17882df0a9a0b5c16282b70b070a8c14d81ed0539153616f82c903e20b2a29ec53d04a21534129453d8ade09522bbc0cb037d155e15d8557057916062bf857d054d15fe2bf85810aee15cc2b7827704f209c4132826704c2095429e82528b031554143457f8a9e0a522bec57d0aaa15ec144457d8a9e0a5a2aac27f0aaa0a022a7c28d0a9e0a3a2bdc56d0aee09ea2b6c5710ada09aa2b8c5750ae2096a2bac5790aea09322bcc5790af614ac29482268af715a411a45798ad6090a2bbc56d0ae609a22b6c5710ada09622b8c5750ae2092a2bac5750aee14a429382248aef15a411945758ad609022b9c56d0ade095a2b6c5710ada09222b8c5710ae6149c29282228ae715a411845718ad608fa2b7c56d048e15bc2b885230a42087a2b8c569045915be2b5823a8adb15b42b785250a4608822b7c569045d15b611e856b837608e22b4c1b70455159e004820d00151596004820b0015158e00482090015158600482070015157e00482050015157600482010015156e00281e7000d156600281e5000d155e00281e3000d155600281e1000d154e00081df0005154600081dd0005153e00081db0005153600081d90005152e0de81b903a915260dd81b703a5151e0dc81bd03a115160db81bb039d150e0d9800a8a83057c005453f8162000a29ec0af000514ee00380ad000914e600180ab000114de00180a9000114d60028011000d14ce002800f000d14c6002800d000d) (q (ReplayFast.packedGroup 6 0x160e09d85828c1f183c0e2456d8ada07122f2c1cd0bca08642f146158c2a07322c4c5890399168626484eb0b4117060c18013038117fe0e6813b0bfe08742e0461581f214f22e7c1cd0276173a309c1cd0352181a307c1150c1d16262df85e28be301142f880488bff073407c85fe8acf159c262456d8226183e05e85e68abf071407981130abd176e2d5859c8b0b115c2c2453f88e214fa2a5c54b0719160e0d585828ad715ac2ed45858b0a11b2301c6030c1d158e1cb85628bc304c42f0454f88e211d22b0c1590ac1180618580390611157621d84450b1e15722d8c3d70b6116061ca85628c2305dc10d81728a97152c1c745c78b8e175a2c9c55300b201740e181c5023a164a2f5c3d50bd517f62fe86108abb15742c045ad8bf616b22fec4450876163c2fe45a18b4218022a4c3c10a920f0a2bdc57b0a9e15b22abc57b0a9e155a2c0c5810b11170e2c085c28b57153c2d545c78af6171a2d1c57b0b460ea41d946118b021182307c57b074d158e2bd83a48b0b160423146018c0216142b1460d839a04dc2f7460b84060202300c601039613e40d784fa8c0313e430084fa8b03116c09f845c8a9301a403385488af70e842a9c05f038a03ec02d81c28adf162c26045d58baa15ba2cac5470b2a154a2d2c5a50a9f0b24165854f0af606fa2d4c5a9089516962d285ab0b020bd2304c5eb078e0f522d7c0d502d917ae2f585ae8adf17ac2b745b18bd616c22b5c5eb0ad5181e0e6813b0a7917a604f85e88c0b022c0f580888b3f02740e48183038117ae1ee85eb07b5180e301859f0b220e0a2cfc59f073116461c6838f03f60dea2f9c1c50b27038c2c94599803a01b40fe80628b7b04c409985bc8b37166c2cc83c107860ef41db81ff076915a62b485f28b5f16bc2c846038b3e0e6a2d4c5a9088118060d880a7038517ae0378119038114de2bd80c3037d14e629c8537026615c22c6c5bb0b1917ee09981310a8d17fe0d5857c8beb02f408e80f90be9177624485dc8bc3071408e813301c617822b6c56d0bfe171c2fd837a8b4f169c24385ea8bc317842bf456782de131a2f0c0f701ea151a2c3c30b061200dc2c081be8ac304bc2b04593838a15fc10785928ae306242b881728ac3052410881408b2b04e409e85468b5b04dc0a681428a8b008c01285448b17162c25c45cb80fe172a2ecc0bd02a2050a2fbc0930bed17b60a085ed026216fa2afc1c5017a15322f5c5eb0abd16ee2dd85d88adf15bc2d645918ade16422d4c56f0b51176e2b785da8b3f16ec2cf45ff8b7617fc2ca456d8b7617fc2b645a58b7617fc2d245ab8b7617fc2d545858b0a15822d0c5850b4117ce2f985868bbb17ac2ee45698bd6122c2b445a78be612ba2c5c5f3096115462a881c48aab05f40bf81d68b67047c071810e8bd317a40bc8189039517060e680f9035614f22c0c30b019a0c222abc5ff0b7615b42ab85c68ac7158c2c085c10b65168e2dd85a30aaa0dec2c585a70bc115562aa85e08b1717ec1b345f3895617cc25645bb865a16ec19745ff8bfe162c05985668bff07042b380150b1516ce28685b28b4f169c2cf45b98aae0da22c1c163033116ae2d585830b7117f622a843f089117ee1c6804f071d17e61c680eb071d15be205856f081917d608a85f48adf15bc03c81c68bef026c00980828beb036c08745f382d2073404b81670395173605185cd0bc517c6025804d0a9117362e681c88bdf07340cf81630bc517b609981408bbf11a423b453f88d211ca2c4c45308bd157621e84468b5b16b42ae45d5878a0f4a2ebc3ad077116562ca83a28b1b0db41c2459d86da0dfa2cac56d0b2a0e4a2b6c56d0b3a0e022b6c5a50ada0dba2a5c0eb00a2152a2d5c5ab0b1916e62d582f90b72175c18845a58b5616942ea82fa8ac315842c44573898613322c3c4b3097515e623e84828b2f113422c45db8bb6110a2b5c3d90ad5166e1df83cc8b330efc1e745e18bc20e7a2d1c5e10739163617c85a48b5716ac2c682d08b570b3417245b38a1216ca2cfc59f071115562cf83868bc3167c2f0838a8b4f169c1b8459f8b3e15542d585a30b32166c19c459f8b4e0dd22ecc5a706e516ce28585b28ac713fc2b1458989de16222c0c4ed0b01158626885608b43133c2d04569892a15a22eec4930bb9157e248855f0bb2126a2afc55f0949176e20a85da8b53104c2d44591882216422aec40f0ab915ae1f2856a8b630f8c2d845af87c216ba2d6c3df0b5916561be859d8ada0daa2d2c30f0b7115b62eb856d0b4a1674198830d0b2915b62b6835c8baf0bdc2eac2cd05c1162e130858a8acf097c2c545b38b66159c2ea85148acf159c28e45b38b66175c2ea85128baf159c28d45618ac213842eb84d88ac3158427445a18b42137c2eb84d68b43158427345698ad2176424f45698abe12a22eec5dd0bb212722eec55f094d176e2ed85dd0ad210822eec5dd0859176e2ed84388b5316a42d08569083d16862ee842a8b53176c21b45918b2216a42b4841c8b53177421445918bb610d22aec55d0b2215a420d45918bba109a2aec5db086515ae2b5855d0b220fc22aec55d07f916c62d885a90b220fba2d4c55d07f516be2d785a90b220fb22d4c55d07f116b62d685a90b220faa2d4c55d07ed169e2d385a90b320cd42d045a78ada0d822dcc5b90b4e167c2cb83328b73) (ReplayFast.packedGroup 5 0x157e2af80590399157e2af85bd8b7a17940e4858300c2070a2f2c1c90aa617922dec05d039915c62b881c90b7a17fc2de80bd0ae217c40e4816100ba17822dec571039217c42de805d038916f60e685cf01fe03f42de85388ae315c42f8861700b2070a2b8c1c300aa071229cc161035a14e42b885d10b2a04a40b585ae8c2f185c0e645f18b2617c40df81c90a7a17fc0e185750a7a02f42f881bf039a056c09d85ec8aeb01542ba45f1839214f42ff81c3017a17c429e81c90bfe158402a81c28ac314f407181cd02761584222858f0bce0b7c2d283ab0c0607242ff861b0b4615ec21d856b0b2e154c2f784670b8615f40d381cb0386058c2bb8565017a182c2e283b7090a12f41e8854d0be6183c2a885b1022218742ac836905ea16a42b385550c3216ac2c285e90a6a17f42bc846b0a9e12d42ee85690ade162c25f84b70bbe15742ea859d0aae01042c345f18b9207022bbc1cd033606942bb4587802e161c2f845e78a7a179c0e4453d838a01540e6813b038607240d585530af916b605e81030b5915f60e6857d0a79169e0e681630a7915f610e857c8bbf177c2d3454f8a9e166a2bcc4710af116ae1d582f50b560ebc1dd81bf05be187c30485eb0ab6152430085568c3f16ac1d782df077618242f5861f0b4117262a980550b91168e30185a28b3b0dec16f81c106d216742e3461782ca185c29f86130bf517862f0853e8b8f171c2dc82df0bf2171a2c5c4cb0b1517e62fc85570a9614ec2e945a18ba6155a2c5c58b0b41167e2cf80808b17162c2b9459b88f612022bcc4790af1168e2d1859a8a8305042a081428b2b16542a3458381e2160a29bc5370055159e2b3858103ad187e1e1861f0781179e0e680f30bc914de29b806b0bcd15ee096857a8b0706842c1454b8aae171c2c3854a8b0313140b884c68aff071405e80f90afd16ae2d585810ac616442ed45eb879217aa301c6030761168e30185a28aaf155c2eb45a58b4a16ea2d5c5ab0b19186e0e183b70b8a186a310c5b7005516b608085ac8af7054405e857a8c170554305461f820a01940e145758aea071230ec111022e075a2cfc1350b3e02642e84595825216522cec5a50b3915d607185748c370ef41e545c1830217022d7c1890b5d182e0a581468b8317042cf860b0c35181604686048c37167c2e080828acb05fc08b8153033a159230cc18702fa05e2309c1cd0202184a30bc1cd0206173a2bdc145042e050a2f2c5e5039914fe071818902e517260e280df0b91181603b80868b6b154c0e280e30ae914d6299853500fe16d403d809f0c0917960b181a10bc9169e2d3853f08fd155e2ab857b0381))) (q (q (ReplayFast.packedGroup 3 0x15ee2bd812d0afe17622bdc57f0af614cc2d6860d039114ce0e385330be2154c2e74533803601fc2998531002601b404985f7039201d430a81c300ae16d42a2c545037d15ee2bd81c70b5a18340e4457b8afe154c2e785f10af6157c04d8093002607242e586210c0d16d602a85b48c0f181c0e6456d835607322d6c5ad039917d62fa81cc8c43058c0e646078c0e167c0e145458a8a18822dec14b0c3916fe2df81cc8b3f00f42a985cd0b3118560e681630c2918163028077011a167a2bfc13b039918560e681ab0c29181e30381630391181e07181ab01f20474303805d0afd157e2af85bd038a070c07780e30ad9) (ReplayFast.packedGroup 2 0x6342d9801d012601b400985b70c16187429b45b3837e16cc30e85bd02ae051a2a0c57b01c6072431086190a82050c30885d1031a154c2be85e30a86155408d85bd021d16662af85990076072400e809300da004c2e0805500ea15442a245ad838e16b40e3860d039117fe0e185ff03911766096857f0bb1)) (q (ReplayFast.packedGroup 1 0x2f42bd81c10bea17240e1457b8afe15ec2ec85ff0abe16b42b881c90c42167c00980930c0a038c30c8541026604c42df85890afa17342a1859902f2) (ReplayFast.packedGroup 0 0xaa607242c9857b00aa070c2b685a70b2615fa2bdc593038a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800088000000000800020000000000000100440a0000028000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800088000000000800020000000000000100440a0000028000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800088000000000800020000000000000100440a0000028000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [51, 53, 77, 79, 86, 90, 100, 157, 175, 215, 219, 235, 250] 0x4000800088000000000800020000000000000100440a0000028000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ false
    have hv : Q7.OrbitH7.ext p d 25 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
