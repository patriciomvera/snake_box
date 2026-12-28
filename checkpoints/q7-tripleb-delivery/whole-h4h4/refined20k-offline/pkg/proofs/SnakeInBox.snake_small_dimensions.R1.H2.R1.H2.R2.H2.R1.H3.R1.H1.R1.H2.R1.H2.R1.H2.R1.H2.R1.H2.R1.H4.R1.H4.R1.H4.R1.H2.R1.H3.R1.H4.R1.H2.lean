import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1346614c0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x154878)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xea1942a835) (leaf 0x12e8ac)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1488e0)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ca1b432845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1438d6)) (leaf 0x19e324638c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13623445883) (leaf 0x105e04262)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x168eca29a)) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1b43582d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb155b2b4)) (.fork (leaf 0x1da2c45688d) (leaf 0x121e3c272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 37 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 52 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13b66f280)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xb215c2a849) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x18c7112ae)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfa1ec3583b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x15eeb656a)) (leaf 0x1d639c728e3)) (.fork (leaf 0xe21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x14ce9228a)) (leaf 0x1a233c66891)) (.fork (leaf 0xe619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e2644b893) (leaf 0x1338b6)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x172ede2a0)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb956b236)) (.fork (leaf 0x16e2d459893) (leaf 0x13c848))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 39 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 62 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 49 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 44 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 55 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x137e684ce)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x185703604)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xee1cc33837) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x15a6ad292)) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1a433827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2bc548a7) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x148689288)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619431843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x15222414809)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10960b264)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x16ced229c)) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1bc3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb5563234)) (.fork (leaf 0x1622bc568a9) (leaf 0x126645274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 38 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 60 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 48 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 43 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 53 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x13ee76282)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xba1542681d) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2bf)) (leaf 0x5b036)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x14c868)) (leaf 0x1d639c718a3)) (.fork (leaf 0x1d61ec35863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1762bc558a3) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x150e9a28c)) (leaf 0x1b635469853)) (.fork (leaf 0xea1b434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea1941a825)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x152874)) (leaf 0x1ee3d479873)) (.fork (leaf 0xea1cc32835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11d80a)) (.fork (leaf 0x1e62dc59893) (leaf 0x13065927a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 40 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(start h 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 45 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x136e6627e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x15587a)) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xf21dc33857) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x157ea8290)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10210418821) (leaf 0xde19c27847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x146685286)) (leaf 0x1a232463889)) (.fork (leaf 0xe619c32863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14620c11803)) (.fork (leaf 0x19a2b44688b) (leaf 0x107607262)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14e86c)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb355f2bc)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a844))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 38 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 47 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 42 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x141852)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2b7)) (leaf 0x7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x161ebc296)) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1468dc)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1b432863) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10d613266)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x176ee62a2)) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbc5712e0)) (.fork (leaf 0x1e62d459893) (leaf 0x12d653278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(start h 3 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 50 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 56 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1408d0)) (leaf 0x1722d44c839)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x188f0a2ac)) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xee19c2b837) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x15d6b3294)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x149e8c288)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xba1540e815)) (.fork (leaf 0x1a22c448889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x16fed829e)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11b806)) (.fork (leaf 0x1622bc48831) (leaf 0x128e4a276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 61 7 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 49 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 43 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x141e7c284)) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2102202402803004)) (.fork (leaf 0x15226444809) (leaf 0x103e003fe)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1656c3584)) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21b435865) (leaf 0x129822))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1d62bc5588b) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x15369f28e)) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219422825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4d897) (leaf 0x110619268)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x153876)) (leaf 0x1e638c69873)) (.fork (leaf 0xf21d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc05792f0)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x13365f27c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 41 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 51 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 46 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13f84e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1816fb2a8)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ea1d432835) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x156ea6290)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1942a845)) (.fork (leaf 0x14227c48821) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x145683286)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11620c05803)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x106605262)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1696cb29a)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xda1942682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb255d2b8)) (.fork (leaf 0x1de2bc5382f) (leaf 0x122e3e272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 38 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 59 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 47 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 42 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 52 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x13be70280)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xb215c2a819) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2b3)) (leaf 0x5)) (.fork (leaf 0xf61cc3583b) (leaf 0x130830)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1616bb296)) (leaf 0x1d6394718a3)) (.fork (leaf 0xd219c32849) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762bc568ab) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14d693524)) (leaf 0x1a233464851)) (.fork (leaf 0xe61ac31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x173ee02a0)) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba56d236)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x12c651278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 39 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(start h 1 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 50 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 44 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 55 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1386694d0)) (leaf 0x1722dc54839)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1568fc)) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfe1dc33857) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x15b6af292)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x14968b288)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619431843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4780f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x14f8ee)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb6565234)) (.fork (leaf 0x1622bc54831) (leaf 0x13b846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 38 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 48 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 43 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1428d4)) (leaf 0x1a631c61883)) (.fork (leaf 0x1ba1742a81d) (leaf 0xce595242))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x6a054)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x164ec2298)) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762bc5588b) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1478de)) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee19c1b827)) (.fork (leaf 0x1b627c4d81b) (leaf 0x134838)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x17a6ed2a4)) (leaf 0x1ee3cc71873)) (.fork (leaf 0xea1cc2a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbf57723a)) (.fork (leaf 0x16a2cc52835) (leaf 0x13165b27a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 51 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 57 6 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1376674cc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xee1642b853) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x184f022aa)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1dc39867) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1498e2)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12781e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x144858)) (leaf 0x1da3746688d)) (.fork (leaf 0xce19431823) (leaf 0x123896))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12222408809)) (.fork (leaf 0x15e27c4788b) (leaf 0x1328b4)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x16bed029c)) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb4561234)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x125643274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 38 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(inc h 60 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 53 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x13de74282)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2681d) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2bb)) (leaf 0x4e01c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1626bd296)) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21a433829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14fe9828c)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea19431825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xda19416825)) (.fork (leaf 0x1422644b889) (leaf 0x10de14266)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1776e72a2)) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbd5732e4)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x13d8ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 40 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(start h 5 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 50 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 45 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 56 7 (by decide))⟩,(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13ae6e280)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1578fe)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x15e6b5294)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c440871)) (.fork (leaf 0x16e2bc53827) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x14be9028a)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x150870)) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1e61dc39853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb8569236)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x129e4c276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 39 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 49 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 44 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x142e7e284)) (leaf 0x1ca354668c5)) (.fork (leaf 0xbe15c2781f) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1922a444809) (leaf 0x1318b2)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x14d86a)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xda1ac3284d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1d62ec558a3) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1546a128e)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ca1d436865) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x110e1a268)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17def42a6)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1d432855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc157b2f4)) (.fork (leaf 0x16e29c4b837) (leaf 0x133e604be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 41 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 46 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 58 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x134e6227c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1548f8)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ea1d432855) (leaf 0xfadee25c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1566a5290)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x20230440841)) (.fork (leaf 0x14227c4c821) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x144e82286)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15623445883) (leaf 0x105e04406)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x168eca592)) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfa1b43282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1da2b44682d) (leaf 0x12263d272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 37 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 47 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 42 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 52 6 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x13b66f4dc)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642b855) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x18ff1862e)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14b8e6)) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc4087f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x14d69328a)) (leaf 0x1a233c66851)) (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e27c4c897) (leaf 0x10c611266)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1736df2a0)) (leaf 0x1e23bc758af)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb9d6c236)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13c8c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 39 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 63 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 44 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 55 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13866927e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x15687c)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xee1cc2b837) (leaf 0x12f82e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x15aeae292)) (leaf 0x1ba3546685d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x148e8a288)) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619431823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x19222424809)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10960b414)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x14f86e)) (leaf 0x1e23b4758cd)) (.fork (leaf 0xde19c2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb5d64234)) (.fork (leaf 0x1622bc56831) (leaf 0x126e46274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 38 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 48 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 43 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x13f677282)) (leaf 0x2023045e8b9)) (.fork (leaf 0xfa1742a81d) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x63e)) (leaf 0x6704e)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff260)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x14c8e8)) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14785e)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1a432845) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde19c17827)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10e615428)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1528f4)) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11d88a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x130e5a27a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 40 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(finish h)⟩,(filled h 38 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13766727e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1558fa)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21dc2b837) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x149862)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x146685508)) (leaf 0x1da374688cd)) (.fork (leaf 0xce19431843) (leaf 0x123816))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x18620c21803)) (.fork (leaf 0x19e27c4888f) (leaf 0x10760740c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x14e8ec)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11a804)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13a8c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 38 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 42 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1418d2)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xba16c2a81d) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2b9)) (leaf 0x87)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd260)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x161ebc576)) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x14f69728c)) (leaf 0x1b6354698c3)) (.fork (leaf 0xda19431845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14227c1081f)) (.fork (leaf 0x16e27c4b817) (leaf 0x10d613424)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x176ee65ca)) (leaf 0x1de3ac678af)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbcd722e2)) (.fork (leaf 0x1762dc59893) (leaf 0x12de54278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(start h 4 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 50 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 45 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 56 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13a66d280)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x15787e)) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ee1dc33857) (leaf 0xff5f725e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x15deb4294)) (leaf 0x1be36c6789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee1cc33863)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14585a)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xea1541a815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d418)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1706d929e)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb7d68236)) (.fork (leaf 0x1e22c457831) (leaf 0x12964b276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 39 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 49 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 54 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14267d284)) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x610a212422843084)) (.fork (leaf 0x19226444809) (leaf 0x131832)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x165ec4298)) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1b435865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1d62bc5582b) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x153ea028e)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ca1a432825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x110619430)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1538f6)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21d42a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x133e6027c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 41 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 51 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 46 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13f8ce)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x181efc2a8)) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf21dc39867) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1576a7290)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xbe15c27847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x145e84286)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619c32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12620c09803)) (.fork (leaf 0x19a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1696cb594)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21bc35867) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1de2bc4782f) (leaf 0x12363f272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 38 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 59 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 47 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 42 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 52 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13be704de)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b21642b855) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2b5)) (leaf 0x85)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1308b0)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1616bb574)) (leaf 0x1d639471863)) (.fork (leaf 0xd219c32829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2b45588b) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x14685c)) (leaf 0x1a233448851)) (.fork (leaf 0xe61ac31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x151872)) (leaf 0x1de3ac738af)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbbd702de)) (.fork (leaf 0x1e62d4598a3) (leaf 0x12ce52278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 39 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(start h 2 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 50 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x140850)) (leaf 0x1722dc4c839)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1887092ac)) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfedf625e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x14a8e4)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14968b514)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe619431823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x16f6d729e)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb6d66234)) (.fork (leaf 0x1822c457831) (leaf 0x13b8c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 61 6 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 43 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 54 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14167b284)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2b84f) (leaf 0xced96242))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x79072)) (.fork (leaf 0x18628c41803) (leaf 0x103e00260)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1656c3298)) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de39c678c7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x152e9e28e)) (leaf 0x1e636c69893)) (.fork (leaf 0x1ca1d434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1348b8)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x17aeee2a4)) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ea1d439835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbfd782ee)) (.fork (leaf 0x17a2e45a895) (leaf 0x13e84c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 41 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 51 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 46 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 57 7 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x137e6827e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215c29817) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1857032aa)) (leaf 0x1ea3cc72875)) (.fork (leaf 0xee1cc33857) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x159eac292)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1448d8)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac32863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1322240c809)) (.fork (leaf 0x19e27c4788b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x16c6d129c)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1de1bc35867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xb4d62234)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x125e44274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 38 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 60 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 48 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 53 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 1 3 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x13e675282)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21742a81d) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2bd)) (leaf 0x4f01e)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe260)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1626bd578)) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62b45588b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x15069928c)) (leaf 0x1b635469893)) (.fork (leaf 0xca18c22825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d893) (leaf 0x10de14426)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1776e75cc)) (leaf 0x1de33c5786f)) (.fork (leaf 0xea1cc32855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbdd742e6)) (.fork (leaf 0x1e62dc598a3) (leaf 0x12fe5827a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 40 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(start h 6 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 50 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 45 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 56 7 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13ae6e4da)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21642b855) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x18bf102ae)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1ec3983b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x15eeb6294)) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x14c69128a)) (leaf 0x1a233c668c9)) (.fork (leaf 0xe619c31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xee15c1b817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133836)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1508f0)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61cc31833) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb8d6a236)) (.fork (leaf 0x16e2d4598a3) (leaf 0x12a64d276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 39 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 62 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 49 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 44 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x142e7e4fa)) (leaf 0x1aa33462845)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x640a813024043084)) (.fork (leaf 0x11e23445883) (leaf 0x105603262)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1686c929a)) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x148860)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xda19422825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x110e1a432)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x17e6f52a6)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1d42a835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e80c)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x13466127c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 41 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 52 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 58 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x143c17b85369583156c0a04abf829a02e40a14abd819a052255dc2bf04a20a1255cc24b050e2ade15282a713712ad603c807b13692ace133826513692ac629981d703b2155c53b852e955f119423389ba955b14d421e848d08da142c55549ab8a5e0dfc4d5837c955711ec29a4aa985de093c1764aa7829e26e2552c0bb14ad2a8e0d68532954306941528a9f853a15cc14b4a7383d629ca54ec03506ae14ca534c31314d12a6e23b837708f9294e23b8a52953311d423f4a6b91e223cc53585130a692a5e25b84c6952b12c425789b6951b12745464a938e561d02548c77502a21dda547c363080529d61248a7494c314c4216836507e2298252fc51714bd2a362188522951723744e888de95132134113884e950f07ac17249db80be276c2974a85906620f2541c3a909d61322540c87f139e220253cc8fd14f129fe12c82e094fb164c1744a7b880e14c24e9c9d3120d29e64e9890494e329c429a4a77893e08fc2994a7585de0baa530ca610a6129ce17782e494e308142c2820694db27445364a6f91620aa44594a6d85720a8416382d694d723c418188f294d304a417649d39202274c4814a6788ea10e421b4a65885a2982531c44b08ad28f651e84fa94c314741cd83fe94bf146c2a14a5d87e20fbc4db4a5b8752134252cc49b0901295e14485850515295614c858b0535294e23a89b694a3274c18e4a4f85ca14da526c1c3037a26d2525c285051a25dc15289b89493144427e4a4793820e241d58386948b089411089b89487142426f85209483115c2db845a947f140429b4a3d896612d44db4a3b88c2117c4dd4a3984920bb251bc31305c128d61708a3383f607e44da4a3188b214ca517c9231265277e4ef87c6945b277c3e24a2b93be1f0a514c9df0f81268e4d186f0944f268c3774a2593461bb2511c9a30dd528864d186e893cb27943714a1f93ca1b8250ec9e50dbd286e4f286dc9433279436d49e993d21b1250bc9e90d8528564f486c0942727a435f4a1193d21af2507c9e70cc928364f386629417279c3304a0993ce197a503c9f30c8527b64f68632940b27b431849ef93de18924f1c9ef0c4527de30a89f713c6181a501c9f70c052806239849708f927fe1b9841c93fb07dc4da49fb8a660b2c4d2c1ad03a5277e3de89c30f7d276625b84b9136d276e1b580610a6127a635c89c10d75279636b86d913c30e74068853093bb1b1c2b786c893d71bcc07886f493471b944e486e693e31a34048868e93f327e434f868d0d1e27c44fc89f513ce1a7c4d186550cca19d44fc86a10cfa1a1a4f8c5670cd1268e347868d0c96157432649f993f2268c4f3866713ea19644f8864913da18e44f589dd13c227944f489db13b224c449785c893b327642eb49db93b617924f4c9e90bdd27964f285fc93c3278430649dd93ba18724f5c9eb0c55268e4f389f513e627b44f786790cf619a433286550cae192c32686450c6618944d189e313be181430386010bea26942f949a38c2a183c3088095134527e633e868a93ef27dc2f889bd0be527de4ef85f493470dec29749e78cb6271c32e49f593e627c432349f393e627d44f389e313be185c30c86110c0a181c30085f5134617ca4fac9ef0c4d27ce4f6863493e327c44f789eb0c5127c64f6863693df187c4e2862093db18b44df862e93d727744f3861a93bb27844ee860a93c327944f085fa93cb27a44f285ec93d327a44f5892f125a171a4f5c9d90ba927a64ed85e293cf27744f1860893bb27844ee85f893c327944f085ea93cb27944f3892d125617124f3c9d90ba527964ed85e093c727744ef85f693bb27844ee85e893c327844f1892b1252170a4f1c9d90ba127864ed85de93bf27742f389df13c2249c49285be93c327642e649df93b6176a4eec9dd13be24a449385c093bf27642e749dd8bba276e29485d893b314942e549d78012168c00549d58012168400549d38012167c00549d18012167400549cf8012165c00549cd8012160c00549cb800a154c00349c9800a154400349c7800a153c00349c5800a153400349c38002152c00149c18002152400149bf8002151c00149bd8002151400149bb8a56149c29f49b98a52149429e49b78a4e14ac29d49b58a4a14a429c49b38892001a4d8c435000526be219800a935b0e7c00349ab86da001a4d4c359000d269e1a18002934b0d0400149a3867e000a4d0c007067a00124cfc007067600124cec007067200124cdc003066e00024ccc003066a00024cbc003066600024cac003066200024c9c003065e00024c8c2430011263e0dc8004931b06dc002498b836a00124c4c1b30009261e0d88004930b063c0004983831a00024c0c189001125fe0c3800892fb0384002497b81be00124bcc0dd000925de06d800492eb0364002497381ae00124b8c0d5000925be069800492db02b4000496b815600024b4c0710009259e037800492cb01b4002496380d600124b0c0690009257e033800492bb0194002495b80c600124acc0470009255e022800492ab010c0024953808200124a8c03f0009253e01e8004929b00ec002494b807200124a4c0370009251e002801f000d2516002801d000d250e002801b000d25060028019000d24fe0028017000d24f60028015000d24ee0008013000524e60008011000524de000800f000524d6000800d0005) (q (ReplayFast.packedGroup 6 0x2e664098824972f20544124b95902a209a50eca1d1005277e3ca89de97271e5c4ef4b918ee61e125c7c7710f092e363b9878697171d2c3ae4aeb95d61ce2505caeb0e6d285e50b8a0b0cdd285e3358682945f242c5174a15921228ba50fc90b121d289e484890e97132e2439049ef97121c7a575cb8915d61c8a511ca230e112e265c489ef144e287c50a8a170da52e26511870c970f288c3854a2f921a28ba4e9c8ff13a529ae4778a6a970b23b45354b1991d62c625c1c8e916312a2e4638a8a970323145454add91862b72571c8c115b9284e45f8a12943721c450d4adb90de2b6a540c86d15022b8c43c4a819502221250ec7d3143928963e88a2496131f3c5844ae78f9a2b9a4efc7a313bd28b63d08a2c94571e7c5154a298f3a28a2574c76314071d3c4f1c73f140b1ca4508c715143327ac3814a218d522b4a4f5cae113d6288450c86cb0d4e28424f5c9eb0ded2b863488a078cd619fa504c60114112b7e2ff8a08945f28bc56f8a0712312b7e56f8920945f28bc5708a07122d2b8656f891e95172a2c46d8ae111a12a2e54588e495bb2b7446c8ae1119d2b7654588e29427284c46b8ae11199284e54588e09437286c571887c94372a044444adb95b62b8c43d4adb9502221a572cae515c621da572ca811105287650e8ae515b61f7a572cae50fd528763f687f4944b289450e8adb0fb9287657287e8944b1fb43f94b099612289456d87da944b2b943f34b098fda1fc2573cae716122b6c3ec4b0995ca1f92573c7ed0fdd277e4ef8ae716121eba573cae70f7528b65168a2516121eb2512cae70f7128ae5158a2516121eaa512cae70f6d28a65148a2516121ea2512cae70f69288e5118a25142a1b3c50e4a2393d61bea569cad31446286c50986cc95a727ac37c4a0994122b4c56e8a0513c6280c5744b7f89560e341f38b4294ef29dc120852e946b14dc1878a3496fb14dc1898a3496f70c3c57f4acf93862b3a55fc9c1049a02d40574ac1829a02e45608abe94e714dc0f582ef14e615fc1754b7994e614da551c4e709da13ac551829c954b0a9c5524a8d938203d406580ae93af275c5464a679386299a531ca630a652dde29b850d095213f25bac2170b1608625b9c95d12ce08525b8c47f0b52121a5b7c53705d615fc1724b6d85d214da5b5c2e10a6d2da6202853096cf10042984b65880614c25b1c2010a692d864e1843696bf11542994b5d93aa0caa5adc9c303212906520853296b311742994b5788ae14ca5aac9c1015d2d4e0ff853496a3080c29a4b4f840a14d25a6c2090a69273e4e782449697081c29a4b4993920e825a3c08d0a592d164e581ba93a3274416b4b4393820e1a4e6c9cd03152d060a58530967f07542994b3d83b214ca59dc1d30a652ce62808536966f275c2914b3589f614da599c5030a6d2cc627f8536965f13f429b4b2d812e14ba595c2e30a6d2ca61c0852e964f26fc1ad4b2586fa14ba576c37f0a5d27b64eb832c942b28544f686ad0d5e1a94351867d0a5a0264297868d0d261a045768b1786ea19a24f6c9ed0d1a2c5c296867d0d022bb403b86689647071c0e589b496430c640678ac6963f1c941e98726963b094c4da4b1b89ce1312574cae90c2527b64f6869694d729ac47b4b1994d623d258bc9ed0d312b7656e863e95a72b4c3274b1591a60b5446a4b13827e15c40a14b1185a20b242a04b0f8eea104c3bb4b0d839211fa585c3d9024626ec4e589b896131e9c57787a4960f1e043c187750eee1da42c08760960b205c231881896070ffc2984b01938607a45674aff835a0a7257ec0cd084e14c257dc5090a0e150a57cc53714be150c28384fe95ef0674180828495eb03bc0b6816895e70d242274af187560ebc4db4aef82fe060c298842f0a5d27de09c8137136927c61cd83c893cf075c29949f5877a0efc4db4ac785a62b1a4f9c9bd068927e61dc83b3136d28362988393081a1002532ca650a61283e237846b136d27a626a84a715952796111821f0a81268e40b81e51031277624085b908f92bae57589dd1346279450b86d513d2283c50689f913e627d44f386b50d461adc33e89f10d4618ec041852c93e3190c32b89f10cd21a94351864b0c9a023c1bc852e93e3199432986630cee1a1c4f8869a941b2834338867d0d09283e33e8a0f0d0e1a744fc86b693bb27ac37f4aeb8e221c3c57589dd0e012bae50b86d1143e289c4f7c9eb0df9285e50b89ef13da1a745758a0f0d1127be35989ed0d2e1a3434786b10d4a15ac35149ed95d619f43424aed941619b2575ca0b141a19ca505ca0b15d62bb44f689ef15d227da576cadd0c812bae569865095d32ba4297861106aa183a574c60f153a1842573c7b1139a1eca572c7e113961f8a571cae30a5e21d4120887295c721cc53b887495c3232426e88ca94d729ac47982f311e129ae5358536940f244c4ea891495bf246c4eb891c941f283433b8a0f15a627d432a4a0d941a2b7c56e8a0695bf2b4c3294add8c7614b402b863c95b71f5c0d787d495b305242984ad794a611f2525c2471495297629b8a5d15ab294c27d4ad38c96276c3264ad18a6e14341f18500959f069c0e381909353103c2068a3a935b0f344d689a9137526b61e489ad07992b3602d89b893fb07cc4fe4acb898e16c42674ac985ce14da563c1ad05252b1601781d29587) (ReplayFast.packedGroup 6 0x15c2964cd181960a4a667c0b702792f9e2548be6999b05d409e4ccb823a04844f24cc989ce3182663c4db09a13316248848d16c5253e4aa894f0209299e2208a66977b01dc1ba852e958714345618055177928de29b8135146d330e39287270236048c4dc4973820225cc0814ae9827a25d409f4aed86a62bb2514c98f13712fe62158bf89927228c5d38bab13a622a445b8ae3170629e46494b8781da040251ec5370a3a28f2510ca17144231bc3464ae58a6a2b945a94ca58a6a0154652830115cb16445b14ba185ea2d8a513c49b06e611f258acb15144d2e0658a8b80985730ac5d04c95992a30ac5724a13962a284a540cc2b150130b66168b86985330a45144b0998522c2256fcc2d15be2ba43c74a259852289250ecc29143927be61689ee944730b451149eb95be30b44f54b89985a2e225c2cc2d15be2e12501cc2d15be280a569cadf185a2b4a660cadf185a2ba43c54a11985a2b7c5084a19985a2b7c50c4a21985a2b7c5104a17985a2b7c50b4a05985a2b7c502876a9717282c5c54bab962a2eaa545cb1515152b7658a8adc95c72c545714ba5992a2e925d1cc9517452b6e6158ada943730ac4328a1a997f32544484cbd992a224a65dc43f033e14d265cc0cd16a932de1b7847708f932d64dc8ab703360a1a4a8c10112a2041a659c56902d132c65488780995f29dc24d84990a6606b41084cad82e203bc0804cab88560edc20e4bcd804e05d45e64ca98a6a079c5228a70994f1dd40ad8776994b14d402a830116a5328e1f68530994314c428e839b16d1327e07b817d02d132762518b329937123423f4c578602315a64cc42907d6282260cc4db1831325e53b849b16752bae26a84ce941730b45058aeb18921c4a575c9ef15d532564458be9111930b636380c10d912c5658a853309d6235256fcadf0a5930a66148c2d0a6930ae615852c992724445174c9186de0d945934a3f8a6e14742568a3e991f03bc646c2cb056d322e299849b18c532261b8834d17d9321e03d852c990b06b4641c2cb0525320601082bf18ff02fc0804a758a6e0c3c53a4c7d845e08cc2a04bd7821e2f5a63dc49104562dc25facc4b17ea26e263cc9db06d2085263bc51d095a141263ac9b713f231c2639ca770932086a638c371069a27ca5b0c43908862d82637c6a501321a8a636c07f00fa11fa635c36f06e226da54ac9b7152a0e645234c6989461412633c5370a3e2cc2632c51f0636086a604c53106c63022631c53309d60d4c4fc89b2988313546204c6189b6296a62ec19918b9317e29984eb06a62d7a62ec1a916b5316e55b8a5494a30c24528497b92f626e262cc1e11371315e02a8c3898ab229445a4c53818a0a9c52a4c5185fa2d72547c531147626a45474a0986ca2c0a50bc67d142d2b7e56f80291411313e3fd880a989b03946234c4b8a6a014c1128a7098931c9408b8726988f26e45e4802317ed311614b85890535310e44d88a49883137461a4c3f8e4a0f643934c3d86360c3c5984c3b8e9a1d5261cc0bf027930de3ba84170eed30d605f828a986700a45fb4c31825604b44da4a8389b62a0a617c72507aa1c9a513c8a314de2e9c45488b7144d30b63e4819f0f9530ae4338bc110d130a63e4843f0f95305e1518c16983f102c60f4c2786a614ba5fec531081a2ff2612c6a50d46027c05289b898472d0c4db4c2183562a7a60fc4110a8530764238854983721544304c1995e2131a50ac4e713e1289e5d58ae313a62e0c5138a7914292cde2748b36982f0a842a04c15881e26ea609c1810a81304626d83a909ce1322607c3a3074e26da606c7550ed1302e26d84509813103c5b24c07868e27ca602c531072210345b44c038a6e04bc17a8b2a97c72f8c2984c018a622da45b2839106c628ea5ffc30f06362cd25fec39316d12fee26984ce97f310841d2841c97bb0bbc5ee4bf7820615b40844bf58a6a066c1108b4c97e7276c0498b2497e30b3c1658b5e97df02a40538540935b03ac4da49b396be2d5c4d989ac97db0d244f94beb849a092c4da4be98976098c29b4b59937628ec2228b5897cf10ec5b04be588420eb420e4be386c6103c53d85ad16c92f8618182ef16612f7e2868b2e97bb0c0c5974b1d84a22c725edc53517a62f240298a7097b306545ad4a7594ea14da5ebc0bb020d2f560cc8b5a97a7043c0898a4497a303245aa4bcf84c2097c4da4bcd858a02fc5e5c0ff0aee04025e4c10f022626e25e3c05516c52f160ba80b302012f0e29b850b09462cba5e0c235092614d25dfc4a9095626da5dec0b302792aae29a848d1555290e15183090539275624789d5084a290a5ddc319019a0a4a5dcc899114d2b96447886b15c92ede428885c976b20dc4214bb3903620b25d8c7f910112b9e3fc880c945328a45734baf8ef21e2a5d6c7790f1d2e16502876494d71d443b24a078ea21daa508ca110e8127ae4f5871c95c31c1438e4ad393d61c5a4f1c7050e2d2ba65018ae90ef5280e5028a030ecd281650289e30ea528165088a050e85284650c8a110e5928664f58a190e3127ae51089eb0e0d2c2e1ea811b1615285e50b869315a62b843554a21942e2884503869497032e045354a8b95162e125d5cb8117092ea645788ba974f22b445d4ba5912a22825d1c895113d2e864318a1a973f212c42c4b9d909221625cdc833107d))) (q (ReplayFast.packedGroup 6 0x97412d8ab492df030c0588b5492cf259c5f58bf712aa25cc110853519362e324b9cbf7137225cc4b782bf09ba0edc69384c89b7b058c0ae816512ce021c0418535044236f41108967010a0c545fb82fd130225546dd89e49b7b36f45b14d258a6e11b46924dbd810a2fdc0cc8955156a26e44b78abe9b7704644dc4db9817e35ba6dbc53708da2cc418280bf0279328e1878319194614da64ac805192a201a6dac8f9063623ea5c5cdad0e8e2e2a583c76f160d36ce20981530a6136c60ad8157137136be0978b8c97a302d45e84dad8e7604c439e4cb18a621d843b68cb09b57205c23288189b53338c4544da78a6e0c4c5bc4bb784622eda4d6c0f3135936965d78c28976f00940e64bb5976a2eda6d1c2190abe086a61ac24f05e230d25a2c23116892cde24e8b36944328846c5cbbd0cd135a63ab87691ad1283e2468a0f16e13666698880e986b0afc61a4d8f89ce12842654cd1979e06b46684b458a6a06746524b8780422e1a66accd5148a2d144dc4da19b4213ac6c78d9908ee27e42648bbd1b16294c1a889f3093614b403e844d0901368629780750a592d1655b8b449b33363c6c58d990a59367e02e8d949b3b34b43be878c9a03363c6c58d0108ee14b46ccc07d00ea36626cdc1e9136936662978d9798d6345a6cacd950421363e6c7852f00ea14b26cac59104252cb6097824905e233f455b8c4096672ccc59a4cb3824e32ca4abc957165928ae0668abe9a5b34b45154c299a5a30a2516cd2d14592e4e6968b9293bf34b44ef494f860202fc1418599050936466c889b5016a253a6c9c07d1a812cce2d98b329b1f126c4cd89971b1e35026c8c9b5016a36326c7c07d0a5936365f58ab714ad362e4cc84b91a0136261db842b0799361e27589f909a1361625684e5099d25c60d68b7b12e20a4a6c1c533093626ca6c0c0230246339a6bfc325193d34062758d009afb07bc2388534931b29dc6398961131935ee1a7849b1a81258610d8961042135e6187831b167135de52989c119d1292629b846d149135d605f816d1862013c09e4d73933626641a98d3e9a37129468d4c3b8f022c1c5878c3a9ae30bc418781f5025e0bb26b7c301027935b6182850d027935ae248822d046211fc2368534993f158c64f4d6995221df26b3c42d073610224d1c8171032268c62c4d65939626ea5fcc3e517f1320e64182cb12e20a726b1c977051927c61a689f0977f26544cc83a307160e545df4d61891a2dc26afc4d309c613426aec3e707d226da557c817155e20625a4c38f081a0f445a44d5b89ba131a63bc3e318ed35661b88d3a9aaf14dc69e8b3497130c141778b389a5b1e6c6968798974b2e945c48d550e352e265c487329aab1c94393857b0e25308e415882903de11c429a4bbf977e308a6a9c383070a26ea6a8c30505b22ce26a7c57d0275353625084e709aa13426a5c115022215026a4c4cf0b5e1312563cac705a606b46a3c599052935163808ae10e5e1cc4624871313c5350e28e83e30a1a31a260ac5310a3a0f8c5fe8c1516d135065de8a5308f934fe4fc83c894b713ac52d4a9d86aa2a742974d3d83de11b429a49f1885a27c269dc473093211f25a6c5351696156c5a64d3985fe2d7269bca77093229145ba4b8d8a6e0bc46854b9197222e343ba87770eda1d842c0875e95670c945598b6a9a6b2e8c1778b6e9a6707bc0f3847c961312342368488997b14dc59785b516652a3605b8a8c962f14bc3468b17142d286e50d8cbc945728ac58449ef93de1cca5d2cb890e6932f665e8ba4944b28944004d31944a1ffa697c2d509de14ca696c1790a592d665ac85329a57265c4c98d029a53139c2568c6099d32c8c4da8b1d19d127fe1f283ad084227fa62ec1c503e231725e3c53506022f1a644c3a71911327664e85369a4f139c2758533035a0b541494bd5849606ac5ea4a9593362a525f3c47517cd2b3e12881e903322b3a64ccc990a612b866168ae0965b14bc2b28b2c9a4b14445984d2384b609744da4d2187ca2cba68acd1511392b6e4308ada98cf319c29b4d1f884e26ca633c4690a220f8c6334d1d80fa14b268dc38d1685346654a89b69747095412b89b4952b26644ca83df15292ef65de852c985730ac5d14a81943228445498c490e25256e4ad895f027d32fe4298cbf10be2a02586c48d161925964b28969027d345e24d847c9a2b32f460dc84718362b6a689c80708a62012688cb050a65325640b858f10312ede5db8c949a1f11c40f585349a1b07ac29a4d0b8a6e2cac2ca8b6c96af14cc24d835316ad3426297849b16492d9e26e84ce96cb2d942d58b669a0f0a9c0638c449a0b0ecc27384b10999340e2738d0193f2131267fcc17013a028c55b498d931a26e267ec13d12c6050267dc5310ebe2c3c3b4877c99c30b3414c858b19c133e6180805502892886296867d144133de24d852e99eb008c089810a954f05345534cf385ea0bb2525c3010336292a678c37319d52c1e3c18b070ebe1da2677c1eb06262aa2676c56302d133ae239849908f933a60d381e917a9326e2368c9a957b14c418c8abc99cf05c4081495392a6255c5a34ce5823a04842a04ce3997a2272670c2cd0535337e29a819b19ad2aae02a8cd3155533762b08b2c99b712442468b4e99b3085c2c3821499af14d45a6855916a133560cd89b899a7) (q (ReplayFast.packedGroup 6 0xc3c6518d79178614d4561807b00f233a26c7c98102c6059c6dd8d8f14e9342e52285349b1f0edc26a8acb0992363c2518d2f0a6e342c13b8b7a9b7701ec03c8bea979f142c02a8534978714dc2368bc294eb260403a852f00fa01ec03c853314ea2f3c6dd8537144e11dc23a89f515d929d64c084d5177a01d403e816702c614cc53a852f144e11dc23a89810946361a53ac52f0a6e0c3c5b58d7d1a2d26ce1a989ab1365260603a852f00fa2ef44c0849114ea14cc58bc49b090129d64c08bbd02ca05740b3815f02c601f403a807900f62b5c3518897011619f42488beb0a5e27fc5b884810a6a35f424e8495046208cc1178a750fee2a6423b89f5162e26541f984b91aee306426384c509ba134c62b8101018232ac5a1841f13c22bec6bc8d26962f362c6d6852f17d627fc29a8d7d14ea11dc4fa849b100e12644208a8914ee20d40d68b17185a2e943a38b8b0d1a216c5298d450a5e326c644853519d20afc68f4d45917a32243808d4517ee315c540874507ca1d5c3ad8b0717222e4c50e8bd30856301c63a834d1a5e0d1c2648d89142a13746c0811b12c2263466a4c07885629d41f28bf70936201c24c8841151229dc0d6834d180e28544b089ed043608846658972942b308c6da8a6f06360c3c18c8c051812239c2988cfb137628543c98dab145a2e646988a85101e2e744108c2b1062324c41d8d1497a72f4c6398309062a352a5c6c4ad163526065de816702c601ec03c8beb130201f45c68055193614d24c0c07900f62fac0b1816713022e3403e8bbd1935260603e898100f201ec5f58ad700ea14bc0b1816702ba05945de8535033206742c28ab51a16270461e896f07ca270465d84dd04fe2d5465c89e10a620edc6558423083e2d1c15f8029152e13242278c7509c6122c52f8c9892df25bc299849b144e35ec54d8d9308ea2d1c4fa802913e525be6858bf91a160f9429a80b5157e25bc1458cb912a20a442988a4517ea0edc6558d7d1a6607ac211841f15fa127424a8d5f15f12eb65d68d2c930301e403d8beb00fa058c0b38bbd171a326c6524afd87ca27040d684b717f202d455f81011972278457e8029195614c423e897f13b629ec63a83f71921259e013896693ff326c29b830f1b6d348629b850d1a412b5e03a852f00fa01ec03c816302ce2ef456b8537061e2f3c5b581eb1b6e14d24bfca770932084a56bcbbd00fa2b5c64d853492cf02d4162810095af2b5c1db807d00ea14bc2158967010e0214041807b00f2058c0af816702ba05945de897f17d627fc0d581e918e6277453849ff956a30f44ff8bf7016a260408084dd0586368426485331a5e2a8c4f68cfe987b02dc6b7497f80ea14bc215807d076e2ef4651841d06320c6c4b380870106058c0ae8165193629c44bf8d7d03d230f45928ab4969735f42368b4a96a70c141058b531afa11e423f4aed89aa128c2634ad7876e2b5c29981ad15da36ec03a852f00fa01ec03c816302be059c0b28bbd17e214c418c8b751646071c55e8bbb12ba28dc64d8535055e35346948d90946f14dc51b8db71a192dd65de816702c601f403a852f1b762fc4298831916ea05940b38aed1b760adc26e807d177a01d42978ad717e214c418c8533035a10ac4b38c9b19e214d46c18bbb156a2c044c28215190625744ed852f1602064c4c289b918e602945944b758a6e28dc6db8d0c956714dc18781eb1565360e25684e709a12fc66dd80750a5e01f403d807902c6059c5de8bf100ea14bc5de807d07da10ac20e896715ae14cc64d8d8312ba2dd429a80870106058c0ae8a7112fe35f40f5850d09462cba5f8c537061e2acc0f58db70a692dd629a807b00f2058c0ae816512fe2b3c21082bf1b21360e1f68533035a01d4297842b12ce021c041807d177a360c53b849916ea084c6be82dd06360c645988c9b00f601e40b1815d02ca14d44bf8b2519d1360e23e89dd1afa29c2592c3f916d2278455f4d1f816a040256bc0750a5e259c043808300fa2ef424d8a2713ba35f45384bf383560852576cdbb00ea14bc215808500fa01ec5de8d2f059a0b2c299849b06a62bb44d5809f17e60c3c18c85370a622b5c68f4bf38a5e10ac165853309362ef41a98bf313562c941668d2f02c6057c0b3815d02ca360c1d283b507622fc44f083cb161604244b58d4114692fc656c8365136e2fc44d88a2695af0ed41d88ad69b0714bc69782cd059614cc24d83531356360a576c52f09362bb24b3c07b00f22fac4b38bbf00ea14bc03d816302be059c5de899117ca31441078bf916d5314655e8bf914692f9621483dd17c9264603e816302ce05745de8b8d193625fe04380830a6a32946b78199016e2ad24f6c23b13d936de2468c9b16e2343c5b54bbf92ce020c03a852f02c605745de8319194614c42148bbf17ca2c4a5dfc967194601d45df8bbd02ba059c0b18967061e0c2418a8ca30a6e36dc29a80750a5e0c642988429010e020c03d807917d625fc5f28d6f04fe32924bfc97f1322314460b854114ae25d4522895312aa27445368b111b4214ca5dfc3190a620c3c29b831b0a5e2efc2518536977f2ffc23a8bbf191229725b1c27d05022d8a6dbc53700fa326a4b3c08302c605744b3831b061e328c6db8967041a36f26dbcd251b6d259e042807d00f601e40b1816702ba05945de89669b77) (ReplayFast.packedGroup 6 0x13545654d1f84ca099c55a4ae9825e0bd45744c6189ce12b46304b8b971626e256bca0515ad296e4ec84db14b5329e6538cc295bf11b429a819b15bd31ce11081a118e52f5e0738bd69a87294c6a14abb817e2aea5d6c4c916a316f42634963890214b40298cda98771d54658876f187525a64b4896316a12fb64db8c6b17d92f5e15f8bd6930f137426d8106940b2884616871b1abe1d5c502898715252ace26b84c69b0713044514a039406360a666c04b19992cbe29b8a53165d2b7e69e822119ad281e5228cd6990305d46404d8589ba0afc6c24a93944230b438d8d5f13c62a4c503874d14062b7c5598bac9a8b0afc6474b8b956e068c14e4afb847200b401889fd14512bb605e82a7050d333605f8ccc98b3079462c4d639ac60a12513ca851739304e0bd8c1294bf307c5b4497792ee04ea62ac8a314de31524a5c15902aa26e24b8c30f12e133762978033030a337249bc30f126d311606282a718893376297823d19b936c63be8a2c9acb10546b28db0953b2fa42624d759a6235d24acc93f127a25046234cd39042334a4fdc53704920c3c5274cc199822e145878da49a5b10f44c04b41864a11b429b49a7934e113a614cca719552e6e4d189c7155d2d6615f80bf1959342626784c90772276263fc17518fd309e6138d0899ef01d467b4a2f857e02fc180828e94f70d8c53d49d393a628ba6c1cbad1b062b7a51dc53314762d641a58a40980707ac6014cb382fa32ca534c2f503d629a267bcbbd19ee121250fc0730a5d33ee67d8ad69aa71a946a986a29657166c5954a1d942e278a6bac80f129320846db4bef8d4a2fbc3514a078e9a1d54503894899a31c9408f872699831d345018da515663302655ccab0e4924de49c893719a124ee49d89351ae92a36126812b15192e4e5c98a1c93bf277c50e49d393a6287a669ccd3173536de669883a93df27bc6db4ba5974a36da516c79314592ab63988aac9a6b34d429b4a87950e14da6b8c2491ae12fe61b98bf89adb089418c81e70472016c0d6821c949725144a08a4a992311bc6484d1b87be346a59bc431166d31761258c5c97ab07a45ea4987930e35b25d7cbaf1851272e35286a313963092660ccc118512b6656c895f168135a63be8bac930f261c6b44adf95be34b2659c16d19652dfe1cb8b7e98730bc461c4baf970a2a445d74b01891a121a5e1c1070aaa0412651c81f194536d66718db492cf05c40748966930f360c3be495b82e203945508c4698bf14cc24d8c5e9ae710b46b94b5392d2084a4e4c6a50d4627246124d21851a15b41434bd181c62f42506c5a71419360e58787609397272c6a94cdd99ba14ba6b8c3271ae126364058a9a929335b4548877c9563352c5fb4c97891a11fa6b9c3951ae536be6d78536935f028467f4b038f2228b26afc72f155928ae0748a2a950f0bd45434cab96161c9a648c35f19212a6e40e8ca293ff014409d4b63977a326a4e4c9c91aa52d1e4af896919b127d62468b7094f300a4013844e99230f846484b1995261d5a535ca9314d52b365228acc9427284c58c8a78991b2074651883893771c943938cc3138e26ea6b6c7570ebe33ec3b48d6c959b086c10b81a115992b5e3c68d2c94eb2a4c3ab87689453086c4b08a2896b7069c5ad4aeb89422baa63bc51118ed337602e8cdc98472ec46114bb380fa01d45de8d170a5d2c561ef83e1136d36ce3ba8db30eed2a061ca8b429a370ecc1ca8d1a9b17135426849bb87aa0f644dd4a31946226ea5c1cb8314f136b66d68d8b150136d66da8b149847308c5d94adf9b1636b456f4b9b98462e6a542cc23150927ae6c589ea970b362c6d68b849407362c6d68a0295a7362c5694cc19b1636b46604a119b1636b45084a199b16286250bcd8b142d2a4e6d68a92940b36b46c58a04941736b450587490eb9274e6da89d294f336d453c4ca3984620ba6dbcdad0e8d2ab66d6874499a7308c4184d6b860a0bc45974a318a6611145ac85a514612d5605a8b54930302fc178828495672a443af4d8f93c232126b6c77f0e9a29aa5e7cbcf1ad936ee6dd80750a5e01f403d807902c6059c5de8d8f156626046b58cd300aa2ab2559c53715660c3c6db85349ad735ac6518981094629d46c78dbb00fa01ec03c816702ca2ef456b841b07da14c464682cb035a2c8c6a68bba991b323426e84d1193614d44fa8ce895af328c53a8d8f1b76260456b807d00f201d40b1816702ba05945de8b4716c62c8c1db89c100522ef40b3816300fa01d42978dbb13fe14d44c084d51946128c69d8a751b1e0b2c0d684d1153629dc24a8d9513b610ac6558c711a9a357c6938a531776278423f853114f62c0c24789ae9537270403a852f00fa2ef423e8a9b08ea31d25b1c52f13fe14d426a8c8d16c6128c69d82cb035a126c64b8ab11292263464183b71b05263653b8d95148a26346be81eb1a422cbc1828b5312b6261a5b1cd3316c527d60668d269ad7328c03e80750a5e2ef469d8a751b1e0b2c6dd81ad130205740b2808b092235ac5b884811afa11b423b847514ee126c26a8c7312c214d44fa822103fa2f0c4dc8b01156a270452989fb055e256459f8a9d12962fb4081495983ca25642288349020527ee53b8ab1129a27ea4d7c9af14bd2b0e0f58d56978735346414987930e26e2651c981094629d46c7816302ba)))) (q (q (ReplayFast.packedGroup 6 0x32026a2c4dd057e2b2a5b6c46d0a09255e3b48a911b392efe18683070a812e8602a8ba0992b0afc6374c5b859a316a688c0a50a5925de6da874d18752aa60f58aa89b93372429a4ae78ffa2b9a4c0c2bf13012a5e1188a969b3707b46cd497d92fa25da5efcbdf0a6d268e4d18d10936328844d887009b3f06b418c823d1b3d2e563898b949b6f25246db8c951015279e4f3858d167d2af603d89b492a305b44a849ed835a0b2c12389ed157a2adc5df895716da35145dd4b6d977e06b412389ed05960c6429b8325026a2db41388d6c92af14bc11e802b00ba255a5ddc52d177614d42368d609777091c1658bbb159e2ad25dfc2cb048e2eec59180790a5933be09a8cee957b351455e89d10a592af618c81ad048e27b41658bbb157a2efc2368d60957b14dc55e8325026a2df45b681cb04e22ab26b6c537157a2ab25dfc05b127a0b2c1238bbb063206b45df8535159e29146b68ac50a6a35b41238319035a2efc49e8a45159e0b2c5dd8935190e26d2562c52f047a2b145ad8d950a6e2ef4500493580b625fc29a8935009207b45f28a71092235545de84829aab11cc29b89f716f12b1610e81ed15892ab6192824f056d2bb629a830103d2066466b8aed148928865108d5f155a35544f14a039522280a6e4c22b178d371e6248d5e93db0b2c4f64dc58a6e0c3c5434ac58a662c8c56289b494fb14dc1928a7c94071d7c5354a338a621d8454887691b612c062368b00942f285c6af8aad1aaa28725cacdbd0e362ab44d88701143927ae6de89ea9b6f208c6db4a25944a2042698cd31172928b63bf8a2c93df27bc3ad4a0b93de282a5d2cba50eb12ec65d2875a95c32e945054dad9b5a1d5a510ca2115c130b65108c2c942f285c5704a9984562a62673c0e519cd2c5658a8bb0972f12e45cb4a4d949a28ca508ca111405356e15f8d5a98ef11b463b4d7d88e635f2593c36f164d2a5e2888a96947307ac51c4d3982ee34e2685c4731a152afe0718abe96672ccc29b4ac997d22b226e1c48b0901269629981bf13492d5e29984eb16ad37061d484db098d36fe298876115222e3a4dfc9bf13b136f650b8c2c9623033c5634db58a621d7c5878b7497b307a45ec4c1b895a34aa5fecd4b178528365068bfc957f032c55f4b9f912e2e7c6158c1b1b69337e29a822119bd29b655d8c811369274603a852e940f14d40f58a06954f02f45538cf892ab14dc4ec8a4899df0c946774bc580522f126b7c0551add343e6878a579a7a14da5d8c9b70712303a651c2f5064a09641764a9b9536328c64a8bb0935f14d411889ae98a314bc1b78365184d27ee29b82f113f5299e53389b697cb016410a499184b20c946d14bbf818e0a9c14b4da3825e33ca691cd23190933ce0f58cf2947b294c51e49a58a6608e44d24a81950226da4c2c3b918e135f66be846d130a368a4d8c713163e28da51ac49b196d2b5628e83e3095a2a5456a4b2788ee2c9a4bac0b912ea0502594cc89141d2616110853492af255c0ed4cf189ba0abc5654b97876613425cacb95172e32544074d918a6a064c6c84b5f8a66126c2238b5e93c728844f14d0d84e609e45e14d91928e25045038534946f1c6c6af495d88e207d45b84abd8a6e0c9409a80fb01fa0acc5be493785a624da539c537061e09245394b758eda1e025f8c537061e07ac5b74b258a6e0bd409781eb13f52d261c88b48931b14cc4028b05131929f629b813514f92a8e392872707ae0f6c2a14af9846e087c6d14a9989222a64518497989aa1342679c30f19e529fe53f85369807300c29b4bd9834e2f62520c34b148125d64ba8979020d29f629b831114f92bf6299880713462e624a8c0bf12a1354618d8d5094730bbc51c4d939b7614b2585ccfd12f536ce39387250eea1ddc6d98419161535ee29a82ef17e9339e4dc8bc90046339a64cc9e119c1303e6078a80952f14d4182819d15c928c663584809a7308cc69c4b45968a14d25adc1eb148a0872519cba3136a28cc0cb8b5a94730c3c51c4a7f861e29fa52ac0cb14a92a3e4de8c3097fb14cc5f18bfd151e28c265cc47508ee2bc4263496f898e32dc4ec4b5d82e62d72654c535045632a25b5c9d90a6d29062308a4098b7091c62d4a05862209246834ac982620b7c59a4ad18a6e128c5684b2b8a6e2cac5644d2193722adc6904a938a6e093c1928dae9a5b32ec6964d53857e2a9262bc17518ad31be05d810f17852c9e1ae8361164d2eee0d68bba9a17250c49e8d3d08da342c66c499d933e26746378d530a5d30de5488c370a612aa61928aa893df27bc3928ba514461c042bc87269407280c5494a119422281256bca1115ad33de03e8cf694fb14dc53e8b6a96cb2d942984d65882e359268ac941127a330a649c9471286330a5fdc4e117f5308661089b49b6b225c6da4dab97922f0a4b9c319154125ee145897b020d2cee26d83a9099125362518bd2967b2cf44a68b3a94bb14dc28e8a5c95ef02fc1628af6999713ac6634abb8602066455d49ed853a15d414c4d39858234e2690c19b1a41353e05f83011a9e36e2517c24713722adc0cd8a2e92f725444bd49af8a6a06745e34cff99fe26bc04d8ab69a8b091c19481c91a8936060cc8286980f12b46034a15893627725a8cb510991362653b823908f92d3669e846d1699301e2728d489583049c0b68ac097a7) (q (ReplayFast.packedGroup 6 0x271c6d78537157e31ac58449c7956e335452a81cf17aa2ad255ecdaf0a6e14d45d98d3d157a312c55f8bbd14b12af66d7853717662af45e685350a620f8c0b880e5138e332c4ac49c79a7a06b45228cd51372074456f8c6517112a566438d9a957b36bc29b893f1286031462d8d00979b14cc6d78537179a11b45d94bcd8a6a2f345ea8a8d1569339e51a8934979b14cc6d785370a620f8c0728bcd095a14742728b3916660c146c28adf19ce36bc29b84ad0a3a2ccc23a8477157a2bc41e18075152a14ba673cc6f19ce271c03a852f093629025e6cdaf179a14dc299846d17652f365e68be912ba0ad42998daf1a0214da5e6c8350a6a257415a88bd114620142998531161e1d7c6d7853713421e245378bcd0fee2c14541870114462b844ef8b99150a2bdc42d894d1b5e14dc2398cf2929b253444b8ba91aea2c0c5108bba95ef08a44ae4a838a66257415a8a82975321045448ba8979b2f3429a895d056a36bc29b853107c62bdc559853692bb14cc6d785370a620f8c03a852f00fa25746d78531134201d4297807d0a6e14cc51a8d59108214d45448b45106a1e243468dbd176e1c0450b8bb11b6a2c0c6ba8c1d161e1d7c57087f713be20145828b99150a2e7442d8adb143619f445180e514de2e9c5cf8daf0a6201d4297807d0a6e14cc51a83e309462f7c26a84751b0d2e7e44b8b9f1b520abc64a88b71516274c5c18add18aa226c65f88451072263467d8d631b59257629b8a4908da25726b1ca4b18492ede6d780750a5e01f429b8533146a24d46658532926b12dc25c893513b1356629b8d5917b12ace2518ab296db14441f1851d16d92ace55983af0a6e143455983ab165d331e5788cc697db11d423b8d77132a2fb2603cdaf0a6e11dc23a8af11a7a14d403d8231033a301c0e082bd176e358c2988cdd00f235dc1a4834d06e227ca603cdaf0a6e14d42568c07138234ac5294bb783ba2eda6b1c5350a6e12b41f1851d15a22e246b14d7b86e2276255fc0750a5d33ce5d985329747226c45b8c5515162b745c189d292bb12dc25c8d96957b2b5427283af09a12f6629b851f0a6e11cc5994c079b5e14dc603853317b22af2562c0750a5d2ea65ce8ba898ef2e0c4e94daf849236bc1938c77158a25742368d6092bb36bc63b8ac50afe12344ae89fa9b5f2b1463b8daf08da01f46b0496792ce293263bcc7700f601e45d14c7798ee33cc16981ad157d309e2168c26957f0c3c29a817101ca25641778abf1af62ad40cc8a069af70314153829e99e733cc29a81eb18ee05c40728ac50a662ef452c895914e636146378d7a99e709246798327061e14d40f58c7702e203945628963126e0b4c0d6897116f62a1c16d8bbd156a34ec6c88a28950f33cc2bf830f150e14d24b1ccf30a660c946d08cf30afe0c3c543853499e733cc130825f156928a64ac8a2912c626e2679c535025e33ca520ca41141a28ea63bc9a118ee04d46bf817d180628e456284db140233b41938d4907562eb263bcc03147214c463b8a931a3135265d683af141d346651c8d19095e139c6a44d199472300c2988ac519222bc468c8b51085a0e6c2738c71069a0f041e74a0d941a14c254aca951a3231ac5f24c038492300c6308a389807300c1928a3907522eb2601cc030a6928e651c8b7900fa2d8a5bcca39158a2de4246895c96f304bc4fd4a39849214d40f5812f061e2b1451c8b79064e0c8c18f8d5516420b4c0d689711b6e14c467f83e3155213e425b84f5097231ec6cb8c6b1ada362401689e5167e05ac02a8952955314d4187812f155237024f2c2a1182e279411b81e3139d355629a830f025e28e41938b79158a14cc24d8cb71aaa13e45ad4d558a6a0c3c0978aa90a6613ac6a44b5b96b627625f2c34f13e52b8e45e8ae2940303dc07c8b5096b70dc423e4bed878e2fb249acaf1069e2fb26accd5913b12b1603a852e975b136c5d64ba998562ea25facc5317e931266248a3693d731244f54ba9983a2ea2556ca6f19c534ce44d8d3297532e9c56d8bab1b52274c45b8ae31705338e6718ba89a67338c4554b8f908e215a570cae1171d282e5058b8e97232b845c84d5f94162e425d5c8e717552a2e4738a8a9707239c5c14aa7927e2a9a56acad50a6d2906520853294f729ec2984ccb8752332a5d0cba10a69303e4cc899b181d2d761908b5c964f0fa45934bd9837a2f626d6ca211b592e7e47388bd173e35d40ce82c5129d31161698c449b57066c6d549eb93d6357a4c6c7f713192df65be82ab18492f46099824d17a12afe09b8abe9613126c584853514b234cc6254b5d85760bf41198b5c9ac7358c5fa49f793ee28e25becc25055a2fba6dfca0b1b7d2966248822b14b135d63fb8533100a2c146ba4d6d8a6a2f8463d8bf497772ec46da498d8ff626324eeca77047227724b1ca4514ee258a6d5c26f04d636aa5b3cb6718dd336602d822519b129561268a549b6f09245bd4b8b8ed236b45c58b18934336ec2964bdb97b62fda4e4c99f128a27224d2c53305a626926e1c4951b8525164a389451345267e4cf89a1155d2ed629a883515122ed253dc40f14f52e2e64989ca95372a6c41c4dc78e36371a4abc76112ae14c2519cb19146531166228b8a944b1fec51249579632255a588c319162128965128db6957b01e455e4c819b261e224d6c9b5135a) (ReplayFast.packedGroup 6 0x2e0445a8a1313a5351e2738d46989330b462489b09b7b2e546de8dc695c722e45714b9d916e2b8a5dcc89b1771284e45e8a12975722f45d54b81917a2e02669ccd3173936b66d68b0696332c645834947928e2a9a516c2bf1459309e613852e945704cc5154cfd864a29fa4a8caaf129127ae4f589b094232c8c647c2bf048e323a585c841151230724cfc4a317a52ed64208bb4966314dc59a85bb166125164a48a25128a267c4dd8956947b28f429b498b8a6e306c28e8b8d095a0ecc5298b32985336b43b44c37914629bc5d38ba296ff0ecc5bf4d439a9a0ee46a14dc597d2128c6e24d699ad230dc6144c3582da03940844cb989b632e26a3cd2f1a8e349a4c0c24f130230d44c582bf017e0bc409780ef02da2c2a516c4dd1595280e6d88a0314592e8e44b8a6f174530a63a687131ad230a4508497581de05b418082bf12ea03bc0b680bf12a233f45174ca3977e328a4d9c533136614ba4d8cc2d13612dde29b847516ed26864d08daf0a6e2d8c6658abd1b5e14dc6c484ad162136266658abd1b12274429a817101ca36bc29b807900b601ec5848d3d1a1630646258317061608bc119808b15612c265848abd199636244e88b1102fa36bc29b8a951666032418d851d15b12c2655e8d890a6a332c4e88b111b5e14dc0998a95161211dc23a8d029b13332c55e8daf0a6e36242568b109b1326846658535157a05c40728daf0a6e01d403d8079177a14bc6758b111b1211dc23a8c1912b22f5c681495992b234f45de8c47148a06840cd8adf1afa2be417c82fd14ee08ec2408d4b09222fdc0448b4a9b132af466589a1177a14d46d7853700ea14bc675807900f605c40728b3318f6362423e831b19d233245884ce992b233a4064813316aa36ac6524ce981ca366c6748c73159a2f244c34c1988ea11dc26d8c1915e22fb42684b09959e2ad2665cdaf0a6e14cc665846d1765332e6658daf0a6614dc03a8bbd161214ba665cdaf199614d429b85331b0a1394256817101ca01d45de8bb30a5e296423b8475198e25646378c47148a066c5a64ccb8a6636bc29b8ccb08da2eca665c533199614d41128abd00b601e418c8bd11b5e256c03d8bf299972af403c831917a214cc0b880e519962fa44b98bc9184226846d7853719ce01d42974c2192b22fdc55b80211841332e2998abd06322f44067817101ca332c4ac8c5b16ce092c55a4bf3936a366c5f9495b8a6e11cc5d949878176261a659c9f91719268655e89a101ca32ca5b3c4eb16ce256a55ec5311b5e14dc55e851d095a0f8c0b88b6d16722ccc6ab8535060a11d45e68c4d00a608946258cdb19ae32ec0cc8af301162ad44e080b514ba2f2c26e89a71ab52bce26d8af315a931366d78537157a12b42988b6d07c614746ab8b39060a337c0b880e5189a36bc29b8d29157931366268d4518dd2f365e68daf0a6e2af4256853116da14d428e8b3308ea11dc1f18d5716720c1466f817101ca009c1188a9717b601346038c19163a26f456a4abd979a36bc2988abd18ce14dc1f18d25149212dc25c8abf192231ac4aa89dd193626f456380c517d22afc0d68a9f1b5e14dc06582d313fa2bec4b0895b126a0d2424689e7134a31646054d259b5e14c455e853707c60c6c6924abd957a250c55f8daf0a6e273425b893d0a6a12e463584a317d205c45468d3d14a6312c4de8a991a6e257c05f8aed17b12a3655e8abf151a2a525eccc3119f127365e68535139a2b3c5ec8bcd035a0b4c4e68247148614d45ae82bf157a24f44a1805319522afc1128daf0a6e14c41f1817101ca0c6c18a8bff1af235445618475152e335c66d8c4b197608bc6a58d0d1976091c15f817101ca36bc29b84db15e629e4529810b148e09e464c4d0d9a1a2fdc5e18a5519c2008453c80c119d227842618b4300b234dc5184bd9958e032c55a49cd939a36bc2988abd0a6a2f645e68abf044a06b416981710a6e290c5b98bcd035a0b4c52185310a6a2af449e8053044a36bc29b83e302e2039418d831517fe3544561847708ea2fd466b8cdb183208cc1178cbb1a9634345fb8c4114f12dce5638a9f01960a8454a8d3d1896086c5b98b47046608bc11d8d4b1826305a4e6c24b049a2ad2609cc1313992a5629a8c7b152a312a55ecbcd035a2af429a82d31b5e14dc0b88ad106362e245f484b7097213cc6228abf005a31ec6358d89167e01544a94b89979a2b445c4831b158e03140658535035a36bc29b853107c605c407289411542335412381df17ba091c11081ad1a7a11dc23a8adf18ca306417c82fd04d209b411d8bfc97bb2f7466f8d9b004237040868bf697132f34568831b158e0314065853502e203946238dc1159e2ad2568c5311b5e2b445e68535035a0b4c29b83e302e203945c48be9096e12e46298a43137225045508d2119aa0c5417e8be103be11dc5298d4b158a32246198c7493732f341698b8917d2314c03e853502e203946d78537188e26e455f8dc3057e01ec67a80b519d232244df4dc38a6e12e425b8c6b1b86275429883e3085a2cdc59d83c509c6297a5c4c5351b5e14dc29883e302e203945998b8908ee11d456f8bc9162a24fc0628c5b138d2c566238abf19122c524e3c0bb130f261c5654abd8a6a2f341698daf0a6e06b403e8abd17d212dc25c8c53138e05c40728daf0a6e25646738abe938f))) (q (q (ReplayFast.packedGroup 6 0x34fe69f89cb1a7e349c6cf852f14e62fc42758d01093628d425b84b9146234242268c7497e3349c69f89a114e6267c3fb8bf11456251469f89a114e6267c5378d271b3e14bc4fa8835112e1fdc3898bf11b7e1a346de8b9519622e4c18c88a31512210442d81eb05de281466c8cdf134630946618ad3146632046988957144e28946158b0b174e36a24a2ca6f1b3e14bc4fa8835112e1c4c6df868d1b7a2e546588b930632228c03c8a891082216c40389450f122fe433e8cab0e02341c50e89a315fa289c6158ce315b62c2c4a48d99185a30bc5194945933e225c3898dbf1b7a2e546588b931512210442d8b031a6236645138c2b19c62b6c58589451292272456949cb8a6636845394c2f985e272a569c7130cfa2b4a69fcd3f1a4e29f44f6853301de01e45308a2b14da126c27584d509462e5c6c583b91a8134fe03a852e93db27b46934bf197e234fc5f88d270632228c03c87f710b626843898d9f035a14bc3468b951b7a357c539899f13ea225c41a8a6f0cfa2cec3808a2b143a341c6558d73133a32043898d9f0d1a2e546af89df035a14bc4cf867d14de27d441a88971b7a0c644518a891082216c0f582ef140a336466f89a3184a330c5698b19160634c45138c2b174e32bc3808ad7144a2c2c6d4499d9902277c4038a891082268c57e8a271856338c56d8b0b129236645818b19133a36b269fc5331b4229ca6b9c52f085a13ac6b98353146a340425b8c6b1a7e0ff46134d0782e2341c05d8be91a362faa655c31900f2016c1128c8717e526764ce8caa96770c641d484db167632246578d4712de16440a3897e9b532b6c6d48b9d1702274c50988b5188632fc4228c8d189e201c51a8d011af6345a657c3190752136c59d8c891a8e32bc4b74bf193422fc46938a7d00ea14cc275852f085a35cc299852f093613ac5de8d41077226ca5f8c9ed1a4d32be0a38cae94fb14dc12c8a7c9a4f14c469383e317e1349e03a8d270a6614c42758dbb0a5e10b45ab8c5113523004539853309360d4c6848d0114c613cc5b84bf18a6e092417a8bf09b7726846938dbb0a6233f403a853309d614c4297842d17c60d4c5af8c51191536ee6dd80751a4e14cc58288050fee26843898531161e1d7c505878913be2e6467e88a31512210442d852f0d1a2e546de867d12ee2c0c6cc8cd31aea13542988d270a6614bc2168c51142e128c6c3899116ed285e4c885369aeb225c5398a6f185627d45308ba7106a1c046ba89e31616285c56d8d9d1b52313c6468845197e26445d14cfd82620f8c29b81eb19f9349e6c980751a4d346e6a28b869a4f1e24298852f1a4e346c51f899f07c6128c2868d791a8627dc5bb8b2f1aba31d4644802919422bfc13a827b195928fe3c48d270a6e07ac1878a3f132214da51fc9e905ea2dba650c25b04ba2ad26a1cd1b1a85349e0d687f713421c4c2988b0f0ebe282c4ef868d1b7a2e544bb8b031a6214bc544884110b6225c5398a6f13ea20d45138c2b1a4e32844518a3f134214bc5398d27194214c41f187130d1a36f45ca8977160610b4587875f0fee091c53d8ae7048e26843fb81ad14e6354c1658ca11146225c42d8a890e2614c4587875f1416277c6de8b9512ee2c0c698884113ea20d45138c2b07c610b458f8b9b180a272c53088071b3225245858adb1b5230dc65f8845191a313c6ce8a750cfa2b4a573c67d0e261a343808a1d048e354c15f88a3112e216c5448a0b13be34c4420852f14e627d441a8a2718562e5450b8d9d144a2c2c56d8da9186e32fc4228ae71b4a2d645258029184a26145c28c2f13762abc6468c4f100e13ac51a8d7313b2299a51fcce315b62c2c5128d9d147e14c41f1842d0fee32241d484db167637044b78d2f1a262fa44ec8c051b322c9c4a84a3f8e02287433e8a1694c3322451a8a5a994314c41f184e7095a14746508a61147e2ccc51e83fb08ea27c45404d27912e216c54487f713421c4c2988b0f0ebe282c4ef868d1b7a2e544bb8b031a6221042978a7313ea20d45138c2b07c629bc0f5830f04920bbc66f8d2704920c3c0f5853114e60f8c0d6842d073631842568a6514c235144ed8c79154a3654111821f148a08ec4e28c1516ba32cc23a8b609a4f228c5d389f70cfa349c3808171143a285c6ce8a2516162b6c6d48b9d1702274c50988b5188632fc4228ae7025e368c05f8323063e33e45a38cc319821a946128bef059225c2693cc891676370469389d909ea278450449f7864a2b3c03d89f696bb008c0b880ef16ba33945fb4a7b94f6363c6044a17942e30bc53a4b2b8a6e0bd40978b2a95ff0b2c57f4a098a6210b45044b9b859614c42168c05155e2e6c604831b190530162988c0516920c6c154829c942b01d45de8a150a5d2fbe3518bef16fa344417d894b044629426c7c31b1b1d27d623689f4994314c42168ca0942f1a3450b8b8b0a5d28f61d983b91479357629b899307d22cba4ebc51913ad2dfe29b84ad0a1a2dfc29b8d5d165d357e4f78d5e989331244f74dbd9b7a27ba548c7610a622a445704da797d212b429b81351b4d2a6e2568d0095cf2b9c54d4ce39b52338c5d58b9d18ed2e3e6468c2b108a2e3c56d8cbf1a662ab45d589d317062e7457188b31b06310a6e3cb9d1b8d30b661689eb176232c43b08a19185228cc6d98db09a2f345c27c8d009b8f) (ReplayFast.packedGroup 6 0x5b466887270e4a049457a812f05ea267c69c8ca3045e2e8257acb3515ea14d42968b25196a315a595c537165604bc17a8325063e2d3c1178bbf13d2293a5a7c53505ea01545d0cba1169e26244b28cc2996b04c4093899716612cd657a85350a5a0154592816d187e324c68a8db9017e353c1808131025e04ec29885371646359459a8ac916ca12e425b8cb506ce26dc4b489bd17652bd629a852d00aa2c940b68db9025e11cc29b4aef941e14ba4cbcb230a612b2e23985369b27345429a8c93148a2c9402a816f06022e446c98cd703da07a458f89ac9b2714d4592805502de2e440cc8ab4927f14b403a893f0a5e364c0978bbd15960c944cb8aef08562bd24cbc533132e264c2978353093626ac631493f8a6614bc49f89991ae2272a4ccc52f0a66364c1a98acb0a5a04bc1928999133603bc6768c9f1915364e49f85331ae214bc5658d93132a265c4c8853508da365a6c9cacb064a14cc6b8852f093614b40978d930a6224fc5b183ef1a812d8e5b189910a6a11b42858c68993f14bc24d8bbd135533b6577842b19d9364e6c98c9e927f2a4c565cacb0a6614b46b88a149597135429a812f1b8a2b2a4a1c46d1ac12ba657480750a5d2ba64cf842d164a05bc02a8ae9128624fc59180bd060235bc4be813b0262049c096815716d22d941ca836513b22cd45658a5309ba26f46c649d986022fa44ec8d81151d2c8e2968b2315fe34746e0802101da2b2c26e8c7e964714b45918d1d0b6a36846b5852d164636842968b25136a04b466649b5936a25ec2968b2502de2c8c5ea897b0a5a01546b0853497ab333c5ea8d610a692dc6592816f1ac22dc429a8199186235ba6d0cb2508da14d45ea8c3118ad26d629680750a5d333e6188ccf13692bfe57f8da10a662c8c6474aff8a3a3684299897b0a5a2c940b7851f035a0c6c1588aff12be14b42998b2502de01545c88acf1569257e29a895f12f6368429982cb164606b459e8a771601257e55b805112be29dc580495f92be05845894b238a5a2c8c5928beb0a5a2c940b78b2312f6351c4fa8b710a6a260c02a8c3d1569351e68e852d164a16d46b58b23199a34742da8d471ad63214678852d0a5e147c6d08533047a347459285b51a8e35ac64281ad063616644ff8b8699e32b2c678824d1881321628e852d164a05bc5918da10a660c6c0e581c7048e32144ba89b512d635bc29a846d177a2c324bac51d1b4214cc18d824715fe14b4592816f12f634742da804b12ea35ac09e8279143e2dc65b889f5178232924bac52d164a05bc23680810a6a14bc4ba8d6f018234742da8c89181e294a5f5c46d18ae14d2591cd471a3a368429985b5025a04ac5918cf0970f16d468e8d471b4214cc5918cf18a5a05bc6788dc1017e2e1c5f589b5129e260c29a828508da35aa6a3c52d1a8e0c6c28e8da10a6625b42968d23038e072c5e78d1d155625b465e8da10a6614b449c89c101f6294c64482af178a26126a3c0750a5d2f3e618816f179e25ac55a4939838e2ad2691c1c7039614b46918939156925b668e8bd292f701f429649ff816e2b2c0b78c4109ba136c15289ff12f60eec4b68d47098927fe4af89fe9a3b34745ba8535187613cc6b0495f92be2d4a5bacc3b0a5a13cc6d08533060201545ba81e918ba06646628b7096eb14b4592816f00aa2e4455a4c3b8a5a01d42974ba5974a30ec5ba8ca7146d36865b18da0996f2e1c4a7c52d129e2ece5928bb29b932c9429a8dc91767315c0cc8c3096c72d8c296807d00ea2ad429789c31766126c65b8a1509e614d455d84d51b0d2d8e2968b250256315c29a807d16c533de236848d19ed34e61908d38972304ac61e4ae195c22e44587874d17492aae27884f509ee09242968aab0a5a2c940ba8a249557015455585351a8a34b2512c12f18712c9603e8b2500ea14ba513ca27144a30ac60e8ada964b2c945a2846d1ac12b6e56d8a6e968b2d146774a6f914629bc6714b25964a353429a8cef00f601e429b8a150a6629344b389c11651353603a852e99df33bc29a8d4d16c614da6a6ccef1a9a2d8c29a4d4d9a9a343c09789fa9a9b33bc29a848d18d933ae5de8ceb0a5d33be5398cef1a9a2ef46754d4d80ea14ba677cd9319de01d42974cef99de1e246a688971a7e349c54487f71342369c4eb8cef0a6e34fc6308d271a9a28aa4ebc53713ea20d4630870109ce275c420885b0e26262c5c68a9b18362b2c6df83b3100e294c26c89df16662dc44d88c4913c61454245844b19622a8c40c8b0312ae2e645128c4f144e2e3a515c0ef00f228ac5364cef9a7e349c6778da716362b2c1d98c5f03d635341778d2719de268469f8da716360ecc6958a0f19be30440b88acb09b21c045fd8313026a1e2444b87f710b61c4c66c8cc31a6a2a6c529880716e2122c225881913de139c4eb8d2b07c6147460f81ad1ace276c6ca8a771a8127be4f780750d1934d60f5831300f201ec69a4c5f8a66317c5ab8447089631ac58b49ef944628dc4f78a1d16322c0c6cc883512922c2c56d8a891082357c4ef8d31144e30ac33e876112ae313c6468845197e34cc5568bb518462ebc4a38c24976b2a2465f8bb5177229bc6e34d4d9a7e13546a684a107660ee45bf8d3f09ce2bac69383251a3e29a25bfc53716fe14345298be716ee10ec64e84bf07ea12f24e5c49b1a81)) (q (ReplayFast.packedGroup 5 0x2aec58f8d15186a358429a8a930a662b3c61c4c35986a27e42758978987314b429a805518722ad42964c898a5a01ec03c80750a5e35845498535163e32246bb852f191214cc6b88a5a928735c44a14d779ae235dc29b4d159ae2345258fcd71163d35866b88d60986b30d46b8cd711526123418782f10a5a09245b78d0f18d930e60b78b90952714b429a8a93187204bc62b4a93952614b45608023164a2cc40ba853500aa295c05f8301176624ec6678ab912d204ea560c535158214d42968b25017e0c045988a571b92015449d8175199e2ecc66b8d4f0a622c8c56f8bc713861d7c09d896910b626bc3fb874d142a20d46128bc90a5a288c2968c7b163e32e46448b6a944701d42974bc98e022f24511871315c2267c51b8ba5112e30345c98a1d00ea14b250ec52f0d1a31ec50e8acb163e280c535884119662a246988a270cfa35a256fcc5715be263c4cb8ac91b012cc603d852c932f315c02a81750262353c4cb8b3094af295c296807d00f601d429780bf16e12b065608ae90a61333e5928cce95772aec296499f933e14da574c52d15d214da5c8cb25172124ee592893a95832c945604ae195c22a42592cb250a592dc65b885369287250c29b4b23964614da549c99f0a6d32e665c8536996732cc29b4ac9959214da6b8cd7115252b7e56f853694b7296c29b4b6f9ae22dba68ac4750a6d2c7e23b85369ac311b429b4c35894614da5e4cbc9186935c661c852d1ae214d40978c569ae335c429780750a5935c62368d711ac130e6592852c992701f42964a158a5a285429b8c9308da12346364a15942a2c940b6812f1872014417880bf163e35c46498d1509ce2adc5968b511a0a0ee450780750a5d2856592816d025e30e402880bf163e35c450a8533192634545968aef1a2a2adc6978db695df13241dc83b300ea2bba5a8cb51153a310250acc931ae2285258fcb25163e2d0467b893f130133de29b8b410a6633dc6494b41968204ac096816114212d066498b4113ea35c45de8c9693eb01f4649853713ea01d42974b4199262d042368d0f14fd265e4cb853695770154592816d15760c045c8893b1359324e29a852d00aa34546498a45166a2c940b68b9114e2321c6cd4b35966a14d42968055164a2c7c0b68c3f1a2a36e429a8bd31b2614b25e9c99f17a614dc0978dc49b7336e405f8d4f06022e44539893b026214c409d8b231aca2d944ed8cd1145a32da668c3011a2a324c5228cd10e4e1c940928be91a42056463e831500f62fca59acb350a5a01f403a8cea966b2cd429a81eb0a6d2cd62968b2502da14d466887270e4a049459a8b2b166a14d42968055164a) (ReplayFast.packedGroup 1 0x2968c931ac214bc644816f128614d402a8c7b06022b945c881991569358603a852c991332246b085351526)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080024000000800010000000000000a0008000000820200008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080024000000800010000000000000a0008000000820200008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080024000000800010000000000000a0008000000820200008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 45, 53, 59, 87, 101, 103, 156, 175, 202, 205, 219, 235, 250] 0x4000800080024000000800010000000000000a0008000000820200008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
