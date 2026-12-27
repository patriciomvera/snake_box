import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21dc39867) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x103145) (leaf 0xc6d8623e)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2844e895) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfc5f13e0)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3d479873)) (.fork (leaf 0x11318f) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12781e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2bc53827) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x111e1c436)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd5da4246)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4e821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10760740c)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xed5d3254)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb6565234)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11fe38270)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 27 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x104a07) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb214424809) (leaf 0xce595242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4d897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1025fd260)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa25449815) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe6dc6250)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d239c728e3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x117e2826c)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdc5b1360)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xf61cc35863)) (.fork (leaf 0x10e1a1) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10d613266)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf4de2258)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xbf57723a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13b846)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de39c53867)) (.fork (leaf 0x1021e42c839) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15222414809)) (.fork (leaf 0x17a2744681d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xff5f725e)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe3dc037e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394668c5)) (.fork (leaf 0x1622a452889) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x114e22442)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd95ab248)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f821) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10a60d418)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22e44c889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf0dda256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xba56d236)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x13a844)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd1d9c336)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x131832)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe95cb252)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb255d2b8)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x11be3026e)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e27c4780f) (leaf 0x143856))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdf5b724c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2b452825) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10fe18268)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x6604c)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf95eb25a)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13c8c8)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c63867)) (.fork (leaf 0x104177) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc8589310)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a88d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12f8ae)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe2dbe37a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1101a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x113e2043e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d638c6586b)) (.fork (leaf 0x15623c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x124898)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844f891) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10960b414)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10ea1b)) (.fork (leaf 0x1722644a889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xeedd63aa)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb8569236)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x121e3c272)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x122894)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xea1541a815)) (.fork (leaf 0x17e27c4781f) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff260)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe7dc8250)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc738e3)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1378be)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3946686d)) (.fork (leaf 0x10f18d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdd5b3364)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10e615266)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5602c)) (.fork (leaf 0x1b627c4d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf75e725a)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12964b276)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1005f93f0)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1288a0)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2bb))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1368bc)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdb5af24a)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844e891) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1338b6)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2023f470881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12c828)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x125643484)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 3 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x123896)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xeb5cf252)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb4561234)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x11de34270)) (leaf 0x1141df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x114a27)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x145683286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe05b924c)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x110e1a432)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfb5ef25c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xc4d82302)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x12d653278)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2f45089d) (leaf 0x160eba572))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfcdf23e2)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e638c69873)) (.fork (leaf 0x12223c46889) (leaf 0x144858))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe25bd24e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11361f26a)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd65a5348)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844f899) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x108e0a264)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1422644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee5d5254)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11b806)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x1398c2)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcf597242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xba1540e815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x102dfe260)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe75c7250)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc728e3)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x118e2a26c)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023e440879)) (.fork (leaf 0x16629451883) (leaf 0x153876))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x10de14266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x4e01c)) (.fork (leaf 0x1762744d81b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xf5de4258)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc05792f0)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x128649276)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x107147) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf825e)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe45c1380)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d22a452889) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x115623444)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12581a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c22844e899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x10a163) (leaf 0x10ae0e41a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2744d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf1ddc256)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbc5712e0)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x124e42274)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239464869)) (.fork (leaf 0x18624c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd2d9e33a)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xea5cd252)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x138840)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdfdb824c)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1131a5) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110619430)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x73066)) (.fork (leaf 0x1422744d88d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12e8ac)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xc3d802fe)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x12c651278)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 9 7 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021e43b839) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x120890)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12222408809)) (.fork (leaf 0x1ba2f44e895) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfedf625e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224446889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe35bf37c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722a453889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x114621440)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d632c5586b)) (.fork (leaf 0x15626c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd85a9248)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xba15426845)) (.fork (leaf 0x14227c48821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x109e0c416)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722844c889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12b8a6)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb956b236)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x122e3e272)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23a472869)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd159b244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x129822)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb155b2b4)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11ae2e26e)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12689c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x154878))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x134838)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf85e925a)) (leaf 0x3a03c0700d119c32048050))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x11e88c)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a64d276)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcd593242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1308b0)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x102151) (leaf 0xe65c5250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2bf))) (.fork (.fork (leaf 0x10716d) (leaf 0x11762726c)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdbdb035e)) (leaf 0x1141bd))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x20238440861)) (.fork (leaf 0x14227448821) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x10ce12266)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x5)) (.fork (leaf 0x1762744d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf3de0258)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x11d80a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x126645274)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd4da2246)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x15a29416825)) (.fork (leaf 0x1822844f89d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x106e06262)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12a8a4)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb5563234)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ee36270)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023c4778d1)) (.fork (leaf 0x10d18f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe0dba24c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11161b434)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2402803004003004)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11f88e)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13d84a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc39867) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x107145) (leaf 0xc758723e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2844e88d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfcdf225c)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11518f) (leaf 0x146685508))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12789e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13583a)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1922a444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd5da4346)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822844f899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1328b4)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xeddd4254)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb6d66234)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x139842)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021f43d875) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xced96242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2844f88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1025fd3f8)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe6dc638a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da3ac728e3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11862926c)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdcdb224a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x14e29451883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x10d613424)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x87)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x159eac556))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xf55e3258)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xbfd782ee)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13b8c6)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce31c53867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x101147) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19222424809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xff5f73ec)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe45c124e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722a452889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11562326a)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd9dac248)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844e899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10ae0e264)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023fc778df)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x109159) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbbd702de)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x13a8c4)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23a472869)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd259d338)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe9dcc252)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb2d5e2ba)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11c63126e)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110619268)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x6a054)) (.fork (leaf 0x1422744d895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12e82c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x12be50278)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c53867)) (.fork (leaf 0x108177) (leaf 0x13e84c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x120810)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x18620c21803)) (.fork (leaf 0x13a2544681d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfe5f525e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224447889) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe35bf24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1161a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11462126a)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d638c5586b)) (.fork (leaf 0x19623c45883) (leaf 0x141852))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f891) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x110a1f)) (.fork (leaf 0x1b22644a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12b826)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb8d6a236)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x12263d272)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x2022043c871) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd0d9a244)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff3fc)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744a815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe7dc838e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb0d5a2b2)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11a62d26e)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3945686d)) (.fork (leaf 0x13e2444788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12681c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10e615428)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5702e)) (.fork (leaf 0x17627c4d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf7de825a)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x11e80c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129e4c276)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xda1341680d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x130830)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2744a893) (leaf 0x1458da))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xe5dc4250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1762bc568ab) (leaf 0x2bd))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x116e2626c)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdbdb024a)) (leaf 0x10f1bd))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xf61cc2d853)) (.fork (leaf 0x1c22844e891) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10c611266)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x20238460881)) (.fork (leaf 0x13e2744d81b) (leaf 0x149862))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xbdd742e6)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x125e44274)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3b47586b)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd45a1246)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4e891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x106605262)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12a824)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb4d62234)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11e635270)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023c4778e9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe05b9370)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11161b268)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x610a212422843084)) (.fork (leaf 0x13a26c4681d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfb5ef3dc)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x11f80e)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x12de54278)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 31 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c638a7)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc7d8830e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12620c09803)) (.fork (leaf 0x17a2844e81d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12f82e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe2dbe24e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x10d1a7) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x113e2026a)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d638c658ab)) (.fork (leaf 0x13623445883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda14426845) (leaf 0x124818)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4c821) (leaf 0x150870))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10960b264)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644b889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee5d53a8)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb7d68236)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x12163b272)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x122814)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x13a2540e815)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x102dfe3fa)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe75c738c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de3ac738e3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13783e)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da394668ad)) (.fork (leaf 0x10e18d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x15629c51883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x10de14426)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x4f01e)) (.fork (leaf 0x17627c4d893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12d82a)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x128e4a276)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xffdf83ee)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x128820)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1d22e454889) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13683c)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12589a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xba16c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x133836)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023fc70881)) (.fork (leaf 0x17627c4e89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf25dd256)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbcd722e2)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x125643274)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239454869)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x123816)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeadce252)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x11a804)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1388c0)) (leaf 0x3bc3f8700df1b43384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1101ef)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdfdb836e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x110e1a268)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x79072)) (.fork (leaf 0x1ba2844e89b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfadee25c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc4581300)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x12ce52278)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de39c63867)) (.fork (leaf 0x1021e43a859) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc9d8c240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1322240c809)) (.fork (leaf 0x17a2744a81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfedf63ea)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe3dc024e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d22a453889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x114e2226a)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2444688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xde19c27847)) (.fork (leaf 0x1822844f821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b22844c889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb9d6c236)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x12363f272)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd1d9c244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xba16c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e003fe)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1298a2)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb1d5c2b6)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11b62f26e)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdedb624c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1548f8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1348b8)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xf8dea25a)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c848)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x102a03) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcdd94242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x101dfc260)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe65c5388)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1762b4558a3) (leaf 0x63e))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11762744c)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2744680d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdc5b124a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xee1cc33863)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10ce12422)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x85)) (.fork (leaf 0x1b62744d893) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf45e1258)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0x11d88a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x126e46274)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x10218428821) (leaf 0x107607262)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xecdd2254)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb5d64234)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x11f637270)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11018f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe0dba372)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x111e1c268)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744a88d) (leaf 0x14b866))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfbdf03de)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc658523e)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13d8ca)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b3a778cef115713d667788ab69eaf3bc455a4f559de22aca7a9cef115613d4678a8aa89e9f3bf45284f4d9dfa293a7a5cefd14993d2677e8a4a9e8f3c245174f039e06287a7a2cf0314393c167828a109df33c145074f0f94023c3c77c89f29e873c3c4f74f4191c6161279fc8df0ae53cf6471847a9e77238c23c4f3991c611da79bc8e308e93cd646f84649e67237c2314f3191c20842797c8dd03fd3cb618482f69e5715242a589029e531a3c41287f69e4f014c02780510a5619c44754f258d1e209435b4f2381d2239a790cbe10d462f8a78fcbc31db22f1278ec61d0c3e18843118ed10dc61b9c4814f1b82e623aa78cc87100aa23aa78bc7e70fd23b3277aca2714523bbe255809311e53bc65568ed7155d3bfe5658acd1df73bec2c088ec9df723ac09388ed0b0623d277bcabb127a2af2779cad91dbe2b6a780c4e511dd3c4e54c8a9714d624dc5364f0d9502034c5414f159e2a2a4c5408a831e0e3c547858efd15263c345208a5114c63c5477e8f0915263c3454a8a7914f629ac5368a5f149e3c4c51f4f0794aa24d452b4f0d95062a0451b892b14713c5678a8f0d1dfa294c7858a451e0e28d47818a251e023bcc77b8efb1dfe3bc47778d9d1b3626d2777ceef13853bc677889d09dff3bfc4ed4efb9df627a277bcef713f13bce7798a089e033c0450b4f0d9dfa3c2c7848f031e0a299c5348a5514ae29445208a43146e28e45188a1f14223c3477c8ef513e227cc4f689e11ca6277a786ca0113f627f406e8f0c9e2b3bf47858f0914fa29fc5358a6d1e22298c5288a431e2728bc513892714513c465368a6b14aa24c452b4f0f9e1e277476989de9e1f3bd44f04f0d8a4a239a77eca471dba2922785cf091e0e28ca784cf091e163bf477c8ef5140628144fe89f113e627b44f08e5113bd3c2e7828a129e133c0c5104f079e0e3c147808a149e0f3c0c5114f0594163b6c5064f0394323b5450d4f019de63bf45034ef39dee3bcc4fb4ef79df63bdc4f34efb9dfe3bec4ec4eff9dfe3c046cd8d9913653c0677789c09dff3bc44e74efd9de63be44fa4ef39dee3bcc4f24ef79df63bdc4eb4efb9df63bf46cc8d9713613bf677789be9df73bc44e64ef99de63bd44f14ef39dee3bcc4ea4ef79dee3be46cb8d95135d3be677789bc9def3bc44e54ef59de6274c77a8ef71b2636444d54ef79dde26e277acef1138d3bce7798ef51b2a364c4d64ef59dde26ea779c9c91de323844e24eef91ba26da776c00912d2002a775c00912ce002a774c00912ca002a773c00912c6002a772c00912ba002a771c0091296002a770c0051226001a76fc0051222001a76ec005121e001a76dc005121a001a76cc0011216000a76bc0011212000a76ac001120e000a769c001120a000a768c8e311be23fa767c8e111ba23f2766c8df11c623ea765c8dd11c223e2764c00b11b60022763c00b11b20022762c00b11ae0022761c8d300153b06467800a9d7f23340054ebd918a002a75dc8c300153ae643e800a9d6f21ec0054eb58f8e002a759c7c500153ac63e1800a9d5f1f040054ead8f7e002a755c7bd00153aa635a80069d4f1acc0034ea58d62001a751c6af000d3a8635680069d3f1aac0034e9d8d52001a74dc6a7000d3a6635280069d2f1a040014e958cfe000a749c67d00053a4633d80029d1f19e40014e8d8cee002a745c67500153a262cb80069d0f16540034e858b26001a741c591000d3a062c780069cff16340034e7d8ace000a73dc565000539e62b180029cef13440034e75899e001a739c4cd000d39c626580069cdf13240034e6d898e001a735c4c5000d39a626180069ccf12440034e65891e001a731c48d000d398624580069cbf12240034e5d890e001a72dc485000d396622680029caf112c0014e558892000a729c4470005394622280029c9f001c22180049c9b001c22080049c97001c21f80049c93001c21e80049c8f001c21d80049c8b001c21c80049c87000c21b80009c83000c21a80009c7f000c21980009c7b000c21880009c77000c21780009c73000c21680009c6f0024215800a9c6b109c0044e3388460022718c411001138be20780089c5b10340044e2b867e0022714c33d0011389e19d80089c4b0ce40044e23844a0012710c2230009387e11080049c3b087c0024e1b843a001270cc21b0009385e10c80049c2b085c0024e1383de0002708c1ed0001383e0f580009c1b07a40004e0b83ce0002704c1e30011381e0f080089c0b04ec0024e0382720012700c137000937fe09a80049bfb04cc0024dfb826200126fcc12f000937de09680049beb04ac0024df3825200126f8c111000137be08780009bdb029c0024deb814a00126f4c0a30009379e05080049bcb027c0024de3813a00126f0c09b0009377e04c80049bbb025c0024ddb80f200026ecc0770001375e03a80009bab01cc0004dd380e200026e8c06f0001373e03680009b9b01a40024dcb80ce00126e4c0650009371e03180049b8b01840024dc380be00126e0c05d000936fe02d80049b7b00a40004dbb804e00026dcc025000136de0028023000d36d60028021000d36ce002801f000d36c6002801d000d36be002801b000d36b60028019000d36ae0008017000536a600080150005369e00080130005369600080110005368e000800f00053686000800d0005) (ReplayFast.packedGroup 6 0x2db43148b6ea17f1ec447350bd8db21b5c433845f11d200f447250bb91e2096470d825aa1733e0418682fca16f174c0cc8ed1216b3b8476750b397523c445d350b18c1e23b2857c2f5125e0bfa856c25d11e142ae47280c5125a030a854c17b11d5429e78886630cca23ac47383b300aa3c6a852c12511da198c47550a385f6254c17a505784520cac82b50a18eb61d5c481509f91ca033448b80c8a13b0c0c19282fe9f4b23b425f8fa4a1370eb40a1838aa1331b04787c4550da13d462d085a91d993c3646484669e2323bc78881db0cd623aa788c66f11cd3bf6195832d11ce3c2e25f852a9fcf3f9c47b4f0991e2398c73386ce9e2b0b243af88f29e9b16e42dd8ecc9e9f0db447a4ef1823a15c44744eff91da15e430f86129de71bfc37d8ecc9def30d414b8c36a127424c77b8ef31dfe3d645648ef11e9e3d3478a8f091e163bf45548a97155629547888f0d14ae295454c8a97144e28a405e84f311c93c365178a431e1a295c52a8a99152e28dc51c80d10a42239a786ca51147e293c5328a791e1a2a3a7a6cf4d14be3d447898a749e9f3d447898f4f14f22a4478a8aaa9def420c5785093960a2c0c8498af31dee2bd2849cf59158a3d847b48f05a1062bba7accf591e0a3c0c54890931e9e29ea782caa71e062a2c5408a83154a2a6449c8a969e07424c53b8a751e22425e7a58a5aa1273d2c7a68a609e973d2c84990971e063c1484a8f0ea12f3bd45165093a0f228f284ad0952126239c4fe847113f5425647589fd00b227ea849c9fb00ae27f2848cbb51dc62eda847cbef1dc22fc2846cbfd047a2ffa845d08b11ce32fc1988cc0a11732fc3da8cc0a113422469a88691a65422647890891a6621ac69a508991d234cc1cc8d34a10f357c8278d5c9e8f35fc7758d80a10b361c7768d889e9f3d345328f4f20f23c2c5204f4d9e9a421477a8f46a10b41e451f4ef5944e3bd4472808f1451420e57385bd11dd3c865f18be11e42083c47a508191da15fc3318616a0ff048c0bf817aa0fb23ac0c180471f3941ee5b681c516dd41e651b8fb1147141de54b8a990aba155c7685075810a01ea839c4510a2d41c647886bf0f1e114c368506f91d605cc6fa8176a0db23dc44c85dd111941ae3cd8795120541a6827888107d9419e380849d09254196689837b1a29418e3fb89930ff1418639688f2a0bf23dc443899b111941764c3884ea0b70fa447b50598cd214aa82bcf751d9e01247da505591ee22cc3ed8886a0a71f543eb8ecca0a3169c477504f91360fec47b4e6b91ce14bc735904d8a763b42825c8970f9a223a760c651039e23a2746c8e9023605fc0b24eb19d623a347608902a0930d441a78ecaa08f0e341c78900a08b09dc13d891f0f6a239a821c6e10dd63b42820c8f30d261e1c37e8897207540fe479873313261cd2735c8e70a5e39ac295503d9eea096a81dc72f11e540e604680c4a06f15642ad8902a06b209c4118821104a3b442a98555120540ce68988291a2940c63b6876f1da140be0d78923036540b61b9893f06d940ae24e8516a05323ac7f983ad1faa09c40b98e171bea3b3a813c5e70bca409635c8ecca04713643c050218c56189c481501f91de19942f4863ea03b1da43b28ed09fc300b47f088eea0371f7c3ee8ecca0331aec368501796422cda80ac69f20271d4c4b7874ca02303b44734e7b9cf623b2807c73711e540363a989710ea1402e34f8ecca01312547db500791d63f0449f8f9ca0071b7480150059a8e3b9c6a450038a7e1f22800c2f912ae0bd27ffcc5918d93ff66668ee5199d3fc66b48ff09ff725641f54ff98c3223b27fbc3bb04293fd647784e30c7d3fce1d682749fa73f4c6b94ff19fa635c27f7c8231042240a7f6c8b11152240a7f5c6bd0da13fa645e88ec9fcf0fb44a483e29fcb206c47a4fe391e23a8c75386ce9fc316944744fdf89f214042984fbd9ce23ef47684fdd89aa124a7edc56b1da13f661d682769f7b23c47de8ea50d9d3f5e1fc83e89f9b22f47e64fbd9ce23ef27eac8eb075a3e727e9cd6d1dd235ba7e8c95b05f93f267e488e69f9f17cc2f88ecc9f9b15fc3074fc38e1a3f0a7e5c8ed0e0a3e9445b8fa70c2a39fc7684fc98a5625cc2964fc78bde17b47664e7b9cf639e430c4fc58af63b327e1c70b1d993f060be88ea9e633cc47dfc6a311e939d673a8ed09f7b3a847684fbb8d26225c3f94fb98b4a23ba7c1cf8311e53ede38985ef09be124a7dac279129e09d27d9c5e911ed3ec626088ec9f5f16944744fad87ce23da7d5c22d044e3b2a7d4c091095a23ca7d3c7491d3a1d3a7d2c8ed116e183a7d1c57d1d993e8634f87489f3f1d444ca874e9f3b05dc4754f9b8fc61f947664f998a3623927cbc7a90f5e240a7cac8c111d93e3e3ac8f8e9f270c4417b8f9185560ab47654f839f061ccc7c7c75d1da13e3628e88e49f17101430a4f8981de03c47674f878d2220943fa4f858de61bdc7664f8391e61cbc75087329f030a8c14f8eca9eff239418e8f7d810603127bdc2311e593de6472831d012203127bbc2a9054e3b2a7bac27f050a3b3a7b9cd8f1b3d3c7e78f8bce9ee33c7c5e64f6f9e3e2f2a7b6cf1f17913dae78f8bc69de73bcc5724f699de62b8a7b3cef315c13d967798ade9ec73bcc56e4eff9dfe2b5a7b0ceff15a93d7e77f8ad29ebb3bfc5684f5b9dfe)) (q (ReplayFast.packedGroup 6 0x422454f4f639eb23d8c7a38a88a00b401484351c7a38e421a8e5d005239547ee8e391caa3f3344469151f79a1e348a8facd111a4147ce6878d20a3e333a467e51ef99d233ea8f6ccab1df147ae6418c98a3d3320464c51e79906325a8f2cc81192d478e62c8c6ea3c330c462351df986631228eecf5518393c7e5c98f1ea3b72e5478f51d996d22dfa8ebcb6b1701475659f8b52a3a72d045aa5093a1262cba8e8d09316593d2e5438f629eb33d647a58a5c9eb329645394f739aee3dca7abcd751ee53d866bb8d7a9ed335d46bd51cfa39e2c5a782d1cf1629424e8e7909316313d967b28afca39f473c7828f691ec23d5c7ac8ac6a39f3d9458051cd9eca2bfa7b9cd791ee53f4e6b58fd2a10f356c84351cb9ab2421a86acd5721a947266aa90d4a00b34c480251c79a5e401284acd2d2129471669590949e8734a47a151c39a4e3d0a8e0cced211746fc66f4ef9997a3be27a2ccbb1e893ff665c8ffd2116331a7fecffd19a946fe8de91bf1966422c66151bf9ffa33428decc9d237732248dccc73236f317c8dacc4f236730e4859cc231e4342346074f5597be3d527aecbdd1eb93d7e5ed8f5ea11f2f5c7b3508d9ed642348478bd51e422f92847d08f17e542368468c009e3f2e9478f4f7197463dc27b7cba11edd42465ce8f6c9ed746c47b59091173642cc5d55091a1222ee28d8cb85235f2dc48d6cb5b23572d148d4cb35234f2c7c7a9cb0b1eb7420c57b4f63953a41e2841d08921063d8c7ad8abf15363d4a841d08315d142265428f4794b229ba7a4c9ed1e9142164f58f489ee73dcc8428f471b0942168428d8c9ee73dcc8448f471b0542268428d8aa00b40146a290891a7540168028d4ea12b42546a190891a7142568028d4c9e873d0c6a090891a6d3d0e8028d4a9df33be48458cca9df33ff466c4f459e8a422c6644f459ffa335a77acef52116331277acffd19a53d567aa8ef51e422fb277ad08f17f53d568468c089ebb3d747aa8f2117d53d568478bf89ebb42346034f5f9ebe3d747908be89ebb423c5fb4f5fa11a30127b3cf671ebe3c845f34f5fa11e2fd27b3d08d18053c7e78f8f6721662eca7b3d09117813dc67b88f6721662ec27b3d091177d3dbe7b78f6721662eba7b3d09117793db67b68f6721662eb27b3d09117753d967b28f671eae2b0c7af4f65a1062bb283cd0791eca3d747aa8ac0a0f3420c5754f499e9241e477a8f451df23d0c84a51a588ba434c47251a399620c4c65751a18f6a0cd4473503d82a223c40a98e012079467e35e86c306560bd2865c30d2195467676a84990925466e76a84a109253bae77588d0a06b3b54040807aa0cf3b5426a9066a097412c47b50379042208c81b9034a057239426e902a9fbb3b547ee4fdf9fbe239a7dbced51f6d466678881dc9e4b3b8479251978ba2064454c8a970a8e150485b810511c94656472851912da3e328c9c8e902c224ec0b1519191ee0fac4ad83e6a31f3b74054518d87d623da8c5c3e311ed46261f688f6a30f0da447a51858c2e23b28c1c61311d9460630a88eca2ff1844476517d856e23ca8bdced90d0545e6773887ea2ef205c47a5175903e23d28b9c81911e93ba677488c6a2e33b8435b516f902a23d28b6c81d11e945ae7758424a2d3032447251678a2e23928b2c51511c9458e28c88e4a2c318fc477515f9dba134a8aec73511e5456e39888f29e833bec7a051599db207c28abc73311e5455636c88f0a2a71b5c47851519dae044a8a7c2b911e5453615d88f2a2970afc47951499dca0d028a3c2bd11e5451676f8598a2873b5403d51418186239289fc0cd11c944f606288e4a277031c47251398196239289bc25911e144d6769802aa26705e4475513184ae23c2897c36b11e944b61b988f4a2570dc447a512986de23d2893cedf0279449677383bca24705d4475512182ce23a288fc16111d1447676d806aa2370574474511982ca23a288bcee303c9445613088f0a227097c478511184b623c2887c6cf11e1443636888f0a2173bac46851098daa23c2883c88d11ed3bb677688d4a20b221c47b5103911e23da880c88b11ed43fe44488f6a1fb039c47350fb81ca239a87cc3e511ed43de29888e6a1eb3b5424950f38a6a239a878c52b11cd43be29988e6a1d714b447350ed8a5e239a84bceed08513c1e1bb837d1201434e01f803d11e211844744f579eae434c5508aa315322a5c7898f0721a62a847898a9715322a8c2a08a83150e29c484b8a551e02295a783c8e501ee2a045438a71212e3c0e52a80b714ad434e8698f0315062a047838f03150243b486990eb212e29cc52c8f4920f23bd47a28ef9212a3d0c4f5891913d943b67818a8121a623945368a7121d6425a783ca6b14e23c1c84b50eb94aa02c452b50e9990a407464350e791de261431f50e582be23a2871c237047e3b2a82fc8f7116a17a482f50e1817602e476550df91ca19242548f98a1bb0c5c3c382f8a1b7175c7c750d99636173c58e50d781d6239a84ad09513fd3c0e7818a8aa10f421c6b150d5a10e3582869cf0315193bd677a8a2aa0f341e451d50d191e61a4c3cf872ea19f1b4c47850c99a7a34fc86483b511e9433610783b32089432e4798311062e23c43498736a19334f44398d3ea18f30d41438c36a0eb3b541519074a18b2db43128b6ea18732143af8c86a183) (q (ReplayFast.packedGroup 6 0x4d6e8bf898921613c4e33285e71e254d6617f92ad046a4a22849c829070a23d29a9c3ad07721af496fc857109d433682290cd1f7d47467a491d125be2c1c986935321254b7e7829092a61b4c04579508599b649ac66e4f4995763bc455e52e3a5c63d248d29084a5c723a49718f49261a239422f9084a5c723c484280411e914b2696492e311e1468e6588caf26ae468c96f88f0a6af4c8c47253559afa3dca9a9cf65239d4d4627484b921e94d3e6ef8ddd22d14d361d3838aa697436457a5349874e461a9a3cc2118514d1641b88351da14d0e18c832112014d0645a87db11214cfe54c80f7152d4a8e95188eca67b013c99a533b8fa6224299cc8b71182462299bcea51d361d4a99ac02f22694cce7298e5121e139d687b8e5d21e13a7e74f8e74a4bf23c4768925f0d1e3a9c8aa533191ce14e425990f2a65f25b4807532d91ce14e425990f6a6573f840229134a6530ea41c54fdd89723f72775c85b1dd54c9e1059158a64b3a9474d874ca6474c8c3d3831f11e14c8e3d188f2a64300cc89a531f9c460b3c7674fc991ce12fc7e4531d8a8a150c481531b897e186a98cc28d1d9d4c5e45b84bf0e914c566838d18a6272c6c0c78b1ca6232db43168b6ea61f436458491c0a0f3319463c8c8e9e2712e48584f599eb23c4c83c530da10a434c7a4530b987e4c2660a8c28a60f2c6c2ea8b1ca60b344c41b8d14a60745a46e2913ca6032c6c0c38b1ca5bb4b744764f4f91ea3d3c4a7912aa5ff33cc68352fd8c623b4297dcfb121614be67b48f56a5ef2d0c5a552f58fce4ba2979cb6d0c622dba818cc852062321a978c1071d9d4bbe8c08e7f21614bb68078e7120754bae34988571d0d4ba6343917aa5cf08ec11a8ecaa5c34b8476652e59636174458e52e397a21a545e952e19db23b2a96fccaf245e32c296ec4b70e9e39dc8c052db916e12fc7d28e7f23014b4e30e92d2a5b315b441387f0a4ff23b430f927e9f533ea4254913ca5af2a6454b92d5820a042c76752d38c46240a968cc7d19254b3e03e9142a59b324c65352cb8656239a964cbd1250e2f4a963c05124954b161069158a587398c72d90eaa5833e3c3a752bf861a0bda95ecd0b1a394aee19590aea5733c5476752b7a3f647147e991c91ed23fc47ab52b59e0e3b3a959ce611cce43aa958c6211da14abe77d9186a55b0bec4aa82f6a5572d2c5b052a9a19e263c88452a7893e43d273acea90ea13e9e47384bf0e9e3e9c73a90f6a54b129c39c52a38c4212dc8c052a1893643d2743c7f31d0e1fea94fce891d024612876d0f312de43b294ec8f110ae4a6e3498e65a21a39948aa529990ae1f2c945529791ce14e425a90f6a52b0fe487c529391e61a4c453903aa52323c422d886722194a3e25d90f4a51b23b42bf84bf117a42c2945d25324bd495e92b88eca1a323cc45390d0a51302cc05a8ecaa50f1a5c0fd88f2a50b1e143c98feea50723c41c8803b226d4a0605980b5247d49fe2bc9184a4fb214c427527b91ca00d4085913aa4f326048b05277833a066c9164ec19d82458293ac5af0b563b32939c1471d9549c64818fef10c21fda937c5a30b3e3b32936c02f207149ae3f588f7069a1f8447a52698232499e0929150a4cb23940599244a4c70464930c13f22a139ce7368e7321ed497e3fd87f90d1e15b47684ea38ff23a8c3f9525d8f061e347f7525b8f9e1f4476652598d1245ea92bc4b30c4249567fc897f2301494e41288271da149460a1905111d13bbe77788e4a49f23a40c18039232549361fc904f21fd48ce11880b5246540e647281cb2071492e01780b5028244d2924c8f707f2067482d52478cca23b2922c8e50396020489e52438cc219048b0524183aa458291fc34b06923b2a91ed11b1282439291dd121247305fc0c18ecea05b40b447a5237839e407a91ac8f7112e1f4c87f52338062053489a523189ce43d2917c3230f3e23ca916c24104863b2a915c96b11ca434c9148787227a02344795229a4521e2c18f88f2a4531e444784e959d223a548b752278b3623ba912c6e124470a1c478522191ca44fc492913aa43f2394082808922d13d0e68b8f42a43b33bc684521b99de340a77acce1196a3bd290ccc8b193d485e8d98c7aa42b318463d51a998c231d28d8cc3b18a13db68468c249ed73044612508f982230aa848d091211d3d9e5b98b86a35f2dcc5c650b3a34e2d728dacb4716b946f65a38b629ea73d4c59b5083a1062c4a8dfcaf9162546ee8418b0ca3832be4586508ba1164704682508ba11646ec8df8ce2a117422c67851bba3763bd48de8cb6a37746e48dd8ca0a37346dc8dc8c8ca36f46cc8db8c76a36746cc8da8c62a3673c848d98c529e433c848598c3c9e4342347908c26a11b42348d78f671ed62f62846d08d182546be8d78f6d23622e7a8d7d1ad235e2e228d6d1ab235a2dd28d5d1a723562d7a8d3d1a723522d228d3cf53234e2ce27a9cf5b1ea62c8a7add0831eb62c3a841cf6321062bea909cda31b423b4c0278fab0055400e3cc8ee5200548468d087b6a16f17440c890b6a0133b542579008a41f1eec241520d90f215d2905c879090148264658876a40f232c2c45205919611fa901c8cb0ddd48064648636a3ff23242b051fd866e0b4a843c3bb07393d1e1dd8202a11310842044f4b883e0a727accf591e9541e67ac8a8720f2) (ReplayFast.packedGroup 6 0x48fc993548b91e2217422d910c9e2f1bd478b54898dea23daa43c8f5104a1a748b954859c7a1bcc34f9450a9074dbc88a5481914a442a78bcf1728ff22742ee93f0a8fb127ca10501186560c02780c0b71e022392948c6932521435e47390d7123a4042a3dd05320b951e68f691eea8ef16c447754758d7a23c2a39c0ad02824cd2a2ad44d28aa2402a38cf5b1ea6405c9808b06a8b7516c86188f2a8df016423888ea9bbb37746f081b0a8db2394043909e9e5f4a1c797546b9a32346c8198d01243551a66479467a732328c7fe54659fde418aa31c82d1a2951866f38ded0361378e6f18de90361436e58d8b1d260e436aa2fc5e70bca3b32a2ec7230e4a1fcaa2dcc85059e321a9bacdb51b662a6454b92d701f623949bc88e6a6ab33ac6798d0d23f247ec7e993551fe247249ba91c4a8b3199447354579142442a966cc7d259a3d12a2acc35052a30daa29d25b0d0a45eaa28d053289f1a2c8bd544d986e0a4461a5219a4323bd2a25c59b11dd5126a2288eea88f24041d281851f3951163628f4ca04b1afc81250fd91de45848738f110cca23ac473805521f9510e27884ef20355106477865f0c8a4582a1fc8e92242246c88c543d861223caa1dc0f70aae2392a1cd18112f6460aa1bc5db097a4a82a1ac4df0936176ca105139a2722392a19c56f10b21fca953cf85254d50c670f8ecea85f06b46f281b2a63f321498f8c86a85b23b45ab90c516c22dda9d1c8e514da4e8aa15cd1d238941fe83f88eaa853239401d81cb2281509e15083f907dd38668c38e19225549b6472830d11ca02d4936542591da39d49778fa69f9b3f3447654238e061c1c76654218e0e12f487a541fa14a429a860cb6d16de43043198902a83b0a9c0fb8227264d3c1e07980f51e0e3e22a0dcb7d16ae2d82a0cc8f50f9a494c8b65417a6224bcc7685415870224027dfc20f1f7d504e47890ad129a4442a08cdc71b964502a07c193032e2402a06c0ab015a3b2aa05cc931a3a50266538d0b1e8a501e9cb8cf6a80b0eb478d54038c96218c8855041811a4102a00c94d22994ffe2528ed0a7fb23d41d4912aa7f70e0c41488f4a7f313c42778ecca7ef48a43c3914ca7eb3bc43f853f38bd24fc645b8890a50f4a1c34a88f0a7df23cc8a58925229d4fb693788ee9dcb3b9448153eb8cca42c29f4c0551fe54f9e47a917512fa45ca814c8eb205223ac02583ad04ea37347ea53e58c9212a48b34eef811e3bba872c8e9072243929f1d3451db63b3a9f0c5e3113a22429efc7f512ee1fea9eec5e9116a2242872c03b21c94f6e34f917aa7b3226444853d78fb24f3a9e6c69f27994f5602a88e6a7a723ac899891d21514f4608c81cb035940a602a9028a78f4f1c76753cf8d7249629e6c6a1230d4f2e1498900a793074c0d653c791e20a6418e803722214dee4778f1126f649e29e2d2290f0e45f29e1c6b922f54f063e688b311214ee63e693b8a77f439c8b08f111f813fd67fa92b71e223e729dec08b22994eee7918ddf21f53dee20e8f7aa77322cc7e18890a76f16c447553b5861a0a9495653b1a2aa39949d853b391e21a4c42b9155253a4ec67528ed0a75f13a494753ad916a44129d5d13d1bc644ea9d4cb1b163a06440cc8ecea09b14e482653a7a1ca37ec88f53a5835a37f40d8518991e207e488a524981e603d4480518d91ee46341a892492091463647b83f9231a46240cd8f76a4933ddc92453a39eb23d8c99f8a80a7433e0495f539f87f245f295ac8eb024605fc8994df591ea461c8968df52569422e3cc87a512054cbe479932f22b54ade47784e321cd43268648d0d23f24dd495b4f659e922c2447588e915ea4c047b28b111649421686492b6a38f43248e351a3a346421497192c91e92422a8f6d1a323d93bd684291a31de93d0e8648f42a38743248e14ffda3463ff28e6cf49239942469649090a11b3d2496492e3211a30aa7afd2c91ebd46b67a492e3235a2e327aed2c91eb9477696491dc9e0b3d24782539d9e923d92841d2e31e92420a8e7cf49239d46ce97192c91e9246cc63a4f6da5c63d249648f6ca1673d2497190b2a3573d2497191aaa36f4b8c9648f49236d3c869718f4925923c8462851bba5c63d248dd539ba5c63d248d68b869ea73d249718f529eb73d249718f5a9ec73d249718f629eb33d249718f58a34f3d2497191a716c547568e891d4a3a747448e952179e924b249719216a3f743248fd5005a19240128e5d0c9239542568649094a38b43248e251f1a10a47c28f7d08523dd3d168d18f449df3468c6568ef8a73342146725397a10a339a9cac4dd09c23b329c9c8e501e200d489f539189ba138478b538f8b6223ba9c6c85110aa240a9c5c8e71c9211b47355149a6de452448053898f42442a89cd139122a45a28abd15b131e455a9c3c3a9024a3c6a9c2ce1d1d9d4e0e5b681c316dd4e064788285006e444a9bfc22f04663b2a9bec8f70bd222dc882537b8bd223b29bcca990a822a5a781ca5514ae3c0c26d88e4a6ef23bc4c0901ea6eb347468f90331a02341a9b9cd13268a34529b8d2e31e923d6c80b8f5321b22c229b7c281050624029b6cf75041209ea9b5c08d011e40ea9b4c8e52276248c89c536791ca00ec18e9038a6cb30846218c4526c7431c6149361981630529afcc3f1882431c6058f6aa6bb3f4c8e48ff126a9)))) (q (q (ReplayFast.packedGroup 6 0x54faae0d0e105e94a0e478831125053c86ac995a12ad63084790535dab46472c9ae55bfab2655ac5a18b57235956f6474811b287e38040d955bbaa6e3b749a255b99de21fd44d193f4ab6f2de45a191b4ab6b3b7482155b3912e023447955b1ab2655ac8dd9017261a3d4aad7c1bb120156b68d78f6ea0bf1f6c82f55ab92a244c2ad4d04f0d261fea6e4cdc11b92401aad3c7d325bd5696090811522a1568e6b294af1acd568662595a118961be462655a191e60a9462651d3ab262cf48e9541b96ce506aacfcf1122c1567647b87db220d566e7cc896b1f194b2e78084d725964002accc8f11e12399c4cb9152ab2f070c0df8eceab2b16dc0a288eaab272cc4599959191de17ac4765225986a489461b558fa45e23c2aa4cd07191e5522ac6c3112af9562e1cc9584ab1300e41429412ab0f501c6855585904a1fea939c14924e5560e7b58ea99ece42428d2d1a5008223a29f3ce9b1d4e4f9a74ece9d1d524f9aac0c11b02d155fe19580af05f155f619580af05f955eeab588e715064cfc7ad55798e9a26743a555779d9a508c8bd5575855e0bd2a1ec70f0e0a1bd4a1e82fcaae744944805571875a08e4138556f8f1e4c8c17f556daad6239c54093791eb53d8eab58f63274555ae52a8f0114ad55a67778f98aacf4e64616556591e61e742549060a7871c0c9e15563861a02bc17d55618d761b04766555f90ae1feaaaec5df0bc23b32aadcf7503724dba7b1cf631eb24de45415559897e1d52aabcf8f0e7a1cfc73a55559fca26548b655539de21fcaaa8c325060e0be2aa7c149028e3e42946c8ed0ce24a32a5fc305297d488647280f124415536477864921cd552e7b78b7717155526a338cf29bcf45f46f3914a9ffb473c7fe8f4925924b8c8dc8ca49edf473c7b75091a39e42427b8d1cf1ee1476e8e791da9e3f473c78f4f6da39e3db2790d1cf1e41551e26c878f0f015406434950111e155161439110aa870c74479554199fe23d4a5a8d0b23f242148198d1caa7f02ec0269134aa7b0fc41fa94e2a443239401a9220a04f1afc81353f18e0a4fc2a9dcc2f26c954e647b870522094bde5bd941b218a4bda738ce710e3e1c749d85537a7f6424c7675535917a12f4a6e55339636175c58e553199d633ca9f1d09327c554be1fb916aaa5b0e4c43488f0aa5723d48b789a122ed54a63ae8e690e9d549e8e78cff11ea46f45bb8b8b1ede30546148c3f18aa319463c8c8f28ce52d468591f9236a3d9c8488f6b236246a490c8cf51a0e347c8e290051fa64be47f890d5238654968198d18aa4730d461b8ef72631548644b93c0aa3f190c32789029f073e0c479551d9dc23b429f1d3fb27c5546e04380ceaa3337e489655179f1e530425b8f9eaa2b12ec8784f83a7fe3e0aa61c8f30eb2530aa89d2530d3a45d29a4d34911e954467ba8fd8aa1f36ac6d28f90aa1b12c48ce550b84f6247c13b5509986a410c61b550787660154138546d91ca03bca3655059e9a23ba9a0c5dd2681540e47b870f220954061cc885911d1440e47b87d3220553fe47688ad0c46460a8e7cb99295a2e5a8f8d1f1239e53f458851cfa39e2ca2a7ecb1b163a2c244a38b06a57f0a8495f54fb8fe226843f954f9a09e225c8a654f78a8e153476854f58b6223baa79c8e921a6072c8904dbf9b7e4482a78c4bf284949363e9924ca9df12fc73a53f78f0e48a49fb8e1d22f93df64728ecb25123df2a76c20722b153ae0a4933ca9d3239418e803b2155539e27384eb1d99539602a832b04e1538e0c28181120153863e98fcf1121537e24e90f4a9bb1d244cc874aa9b7260c42754d998fa342c6499493280d535e57a91bf11d22c945939301160e4702a6ac32b25ce4002a5dc2292975534e3438ef322f5534633284d721ed533e3858fa0a99b430c64754bd8c1652f2a65c7b123420be2a37d46f00ae239aa64c8f50afe21c48b754bd91ce15e430494bca98f3c6478d54c5811a06b2a61c691265d53067c78ed10d3a1d4aa5fc30f120152f682690f2a9770c2417f4f2f836624a40da51038dfa440a7a3cf471e5d52e65b681bf16dd52de47991471252452a881c8972205475e8eb8b5716c93d7e3c386fd0f01440e47b90ff131a440a781c8e715023c0c7ac5397986a30dc86386e911e147b68f693969df33be49cb51ef9df247ba7b7cf6f1ebd3c167828b28a3e3473c5955397a72e47c2a5ad39719f13d567fe8c8b19493d767ae92c91eaa307aa59cf5d18354e667ae8c189ffb3ff49cc4f4599523d12a58c3b511ea21c41dc88eaa95f230447654ad839e23a40e9865711c952366d4948ca8a71a6ca2954519c825142953ce3f254d52167209484a8ff1bd4a3f538b9c8e4e2a99ec0ad26794e1e0a59386a5b74b6c47652f58d764bd2921d24311dd50562f0849f246149a609f9268a133426447850bda17a23c2a39c04d28e550761a4941ca75f1c1c9d753d78e224f5a832cd131a2a4194a0a5157a2ae23caa55c5db092e12bc87a4f139e2623b2954d2a911e149e693c88eea9534a1c46e81fca37f47348df4fb7897a3edaa3ec5db28f94d6e9ad88eca94f1b1c3628ecca94b1a4c42b910ca947227488054a1916e4402a4fc345068e3b2aa4ec8f7209243e2a4dc45922a5526644b88f6a92f1a4c4538738a92b1a4c4785493994e3d12a48c0512269523e1cb916aa91b) (ReplayFast.packedGroup 6 0x239c724938a9e5b0a8479651ada35a3dba9f2d3e511c95b9e9dd8f74adcb215c34987f2adc7454c4cb910eadc323d447688bd0af255547449182adbf15f4b69565b9eda46c4a5c965aadbb239c25f88f5117a4cb487b8e7524a655548ba85792db71a7482656d998e231f2b6bce551d9939ae3d89618a8e3239c82694711cd55b5667f88f519d640ccb1452bda3e64af2b69d5612c0e3b32b68c75d22b95b3e80b91bcad9b0a84a5d50238d7a1ec48115541a38a470caa055278f121364a9356cba38a4352b64c8f5117a1a7c3ee94c8ad8f1a743489170ad8b23b445e84bf0ce215fc9ad56c39eca5752b60d4d72ba95afe62095d8ad17215c2dc85bb2ac25a2ab5ec4d70cca5a0a86fc79721bd5aee27794a69c5f3054b494e339c6638bc48056b991d62c249808f20ad6f0c2417e56b5a6fe4c82b50cc931852524c61f8ef92d4254c297cccf3238a341c8028d191fa64be27f8ca9901fa2a5a86ad00523863f4c86a8f611fe23dcab59c66122c15ac60c1911ca5d316e47a6956125d15abea6f8eccad5b495c93f8ed0ad573b7ca9156a9a18a2d62b4dd69b21215a9e77094f6ad4b448477887f2ad4741dc7b656a1abb25a7e83c94669ba7374c89e569da96a342a79ed46f1e795a6eb318f66ad3330344788c21218e5822af8d5f122cd5a5e4758b09260246aab4acaf511d223ac58493012ce55a4e6149674ad2349ac96f568f9532043454b568d87b20f040d6567b8b6259eab45d053109d4cf67818f63267a29aab44c1bf224d5a1e01a9120ad0b2e3c7b855379a2654dc68a56838bb219248b05681882a0c3ca97567facd63d32b3ed4b526a959ee1d988ea9b9b3734a185679964a5752898d131226d462613f9188a16f42dc58e5677893e59b2b3acc3f2bb144c61319130a33b12bc8ce4f2b9e56494aaeed39d23e2575c5a888ed2836517c5a695dd2ce7470480b56718336067476555dd9eb255acaee8a82acdf434c01d910cacdb176c9a8566b8bce57728a2c579104e15b430f9144acd306bc49d81b0accf405c5a65665a4723f02b31d0172369598661a8c37272e1b94481505fa0be23da97cd2f92cbf470cb2ed0d51fe1596e9c19522ab07560c8d85659982e30a2b2bcc792cab30fcaec8c64aca730d41468c36aca34d7caec564f8d26557ab26c3971201592e77a8ee1282d592608d8f74a5c72c6c58e93a91dba4b8aadbcb4d2b6d591e2d888eeac8b3b8483b5633a80e354cb1956439ede2d345c595b796ae50b45b095b6ac8331e4a34563f912e2242b1ecb8b1edd58ee80b8b4d16c158e603f9142ac6f29ac47288e715024de48595635a92647cca0396339a163474b18d1c526b9445688a88f09b8f23a40c18dc7232558be3e592dea97f23c411494bf26de444aa41c8f10452520aa97c1cd2a5d58b698595d8a22b445448d9112ac5756f47675629a3e6501c95ed2bd2109589e22c90ceac4b344cadd8d14ac270eb4b09561d8f965872978c10125e1582e34988572c15588e0eb8f22ac43229c94c561fa40a11a29a0c89d2681587644b93dcac3758248d456198f0e1af43c056179f220bd2b0ac26d22b1584e47585b111dd432e1888857114e4344865849f2ac239c2b08cecd282b12eca0a560f8d26215c45387f29edb3db479091b12c1b431c60553e18fb622cc9f0560b8ada1ff2b04cf6b2361581e34393daac0b1d748ab56038d221ff27eecfc71fb958067f88f4321a957fe22b853b232957f62bc916cabf7167447455f9a3421ec485755f78d3a404aafac69320c157ce2f395ee9d073b449298e8320c5577e58395df11d557c67318f98a61730844788c0d218e4c2aaf7c4bd29bd57b61279192abbf46ecaef55eb9f1e129481f55cb89ae138cae555e9a6461e2417c55d189525742af3c45f2bcb1e74349910caa83401486a9540abc737ac76755e183364322a90c6f52a41577e80b934b2b254d7e6108c1718524d7a776c7b31dd9577624e8fdcabb74b1480955858d2256128dcd4c31f053d26345903aa5c717442e98ed0a59352b432695bc9deb2db4acb8b6ea71741349c5846d28e325bc8795527a94e1ec43c050c98232454294ac8f705424a52ae6cedd1da14bd637a869f25e93f867f095ccab9f23d4ae78eccab8b571447a55419fa63fc497c53a3897e22f4a6e552591ea33fc6839524a39347247f8556baad64e8aad1d5a32a8154c6ad194b52a624322ad0d5a32b42549aac9d5932ad651c27fed5a12b2655ac7fe51cfab4255acac991cf1dea4b249718f492372327a9aad5a326a94dc6ac9956b26e14216ad19084a347564cab595a1239e468a8d8d5a123614236ac9956b239e42328d6d56b2b2646b28f1d5a123c53ffead08ffea10755ac84151b3ab4255acac991cf23653db6ab595931ed942ceab59593216546aeab59593235546dead095932ad6473c8db51bbaad646ea9cdd56b2b264e6a7a9d56b2b263d4a7add56b1eb53d66ab58f58a02f564c80b51a7ab2655ac8d351d5ab2647528e8d59323a22cfc5aa5217ab42564cab591cf242d3f4ead18fd29fe3568c7f855d9ab423152aebd59316795756ac98b3aaba7568462b55d18f3a4a4aae7d01b0afa45baae6c0432269572e473832b05e9572617b893305fd571e47a8577104e5552a41d4bf29054ac630f92b0ab8b22f4a645213806602ec90955c38066)) (q (ReplayFast.packedGroup 6 0x23a447593012bba476c5c18b8f1ee23d7467f8f0314da5a541db83a52d1e3fa45a195b717163dbca598c21185a477c9b295d323c63b5496f8c9b082a430c69288ed16ae467425e91b521ea466cb708f6712b649b41fc872b2c3a066c1e992e7217258547654f6798b631a48f38f672b1a302c60a8c292a1230fcaec8c6518fe324ca498ef92c613d9e74788ed097a22f45ab8c9b168639042d888eb260216ec58490c31a4a239c540866523023d9c848935f2bb2319463f8c9329263be4b1856fdadfa2bd49ce91f123a6575c5a891d70b763a3c2d88b091c8223a447593012bba476c6108b83171e3dc47ae95b717163dbca598c2d23be4d94ae991e311d23a3c05788e7282a4a3c7358c9b097624bc72085bb25ea430c47688bd0cca576c62d8c6923ce5b62b7ed2df19365becadb8c5b17223dc47ae8c7117062e2c7b794b3185a477c9b28fff2ba6479463496d9a186349467594792c6231c496655db9dde0a841fc872b2c3a066c9ac91a128493fa695384bd11d95a3e57a939d23e2474caeb8b5123ae16c45848e4111d223ac98095dd23b62e0c5c78f711eba30848618d25015e239c94794152b6e2e2c7b794b3185a477c9b295d323c65a3c77783f90e561c84b0e8fe92bb55a3e62d8c6923ce23a405788e7282a2d0c25d82f319362a045c184151c824c048618af511da2d5c45e8665236a46047b3909126be57646328c7f1926524c77c96309ecf3d9c9cd8b6d20f65a3cad7561d839606b47b2cef12dc9576e05788e705de256c0cd83d32bb64a2297ac8f725ea3d9482a52dfa9621af496f54bf91de3a5447a88ed2be63a3ab7dc2a1061a4ab2a41c0af28b24582747c5b90b765b4a781ce9511de3c0c47284dd09c223d480d85b92da54fae47684bf27d55be66498c7118f93c0e74a88ef11ea52c4b1786bb11ca3d34af988ec9ecb17cc7a6563199d640cca0391f31a1658c2b7bc20522b13a5647a87cb1d29412e7c48f229d2b23d474a88f71166412aae1c2332b855bc63328e749fa302e4b1cc0952c71515e3d09456a703050409f8ecaa2634e6c8484e9591e223a4a588e9500760c441149131222a5404134884f27023c043bf8fd0a70323d447488f11d2a00ec1889131206623bca808229222a09fc9c090c72de20e941db8c2115ea4e748f891d32bae5bdc7b295d516a2475c6068cff2186349478188ed11e23a54a5888ef11d200ec18891312a025be4ac688e70bb223d445e94b1282a199425f8eed1e9a1a7c8ba88212486458432590a11d1e3fba781cb431dea2d2ca0d91db23ba478478188f111d2072ca58884f050e0c4401d8777288a23b436386c511ea517ca4184bd233a466c85588e70cca39d492996fb2d8d3c0eac68f032d2a46f45bb8b911ee24e646168c432ba6478ca5f8d532c3a23b2a5fcb43297e2d5c8da56fb8af25552ac6c22906225634985c95b2afd5be642796f911d946bea428f4ca90757cca2256f9a8fa511274ace9511ca23bc47a94852df216e49ca56f9984223c48638c0d15ea4e748f891d32bae5bdc7b295d516a2475c5358f632d2a2d34a0d91db23ba4784b7883b7074a5be4a5888ef1d2a213ca8088e92d02520c5a191bd16ee2e447b89399185a310cae991e311ea521447290c31a4a16ec7a695f316b246d48d78f6f2616576463591e711e25a04a4188f5206633fc8618b831ece4244b4c8c6718fe31c46498c79191e3d1477c91f32c62342c6759406ab870504ae156f991da23bc47a8e9511ca5214a1b8f4c9d2b23b447a903311ca23bc74a84d71506138c61088f1218e303457a939d23e2474caeb96f71eca57545a891d714d63d8cb4a8b4d2836476c8ee91e12df22d0cadb8b911ee24e646168c432ba6478cb7883a5076e2c24474930119fe430ca588d252c3a354cb7d8827104a41dcb6c91ab082a52fca4196fcadf723d445e955522ea15f434f93949d2b23b4a5888ef2de25bdc58483b7074a29ac7b196952df23d94aea8b4d2b6e23c48638c21181a2bd49ce91f12bae2d44a0d8b911ee24e646168c432ba6474c8eb91db23ba47848f18e94adb3326c6a995bf1ede4c2caec8c6b2db2479c64994931df25b52b7ec8f5206633fc413882519d641dc8d596fc9d2b23d4b0e8d5311ca57cc45e9033168623c453588e9260233fc8618af51a4a51147a6869f1d2a45d42bc882520ee5bec47a88bd11ca57cc7a6869f22ea58746a99033168633fc8618d250cca3bb4b7f860716ae2dbc8da8ceb2df95bfe25f8665104222f48b094410ca64e248508e8eadf72a0c8d594bf2d02520c67596fc9d1f1eb43aa53898ca619147f7548396da2dbc83d81bb290552fe4788397123633acb7e8b6d16de41ec0dd94beadf35be447788e5095223c411485b927123c0426b939511ce3a3c19596ed2de6229c81d5389907a23bc2dd85b9296223b44728649114e4e2447a88bd286e3b3434f8e8f22ea208441185d90c9212a48b094410cce5bec48156fd993646bc7b7930b2bb231ac8f396d92c6b51e46499634a9031e84a4056fba1421e5c39c56f991de1dfc3628f4d28fa23b2b18d0331f9e34746a99630adef16c447756f5970658f27e8cfd105f157b612695ecade70c4c7e895e8ade323bc2d888eaaddf2ddcad656ed85425adab75cc7118f15b1e7c792532d8e3b427e7cfcf2a415ba677881aca717) (q (ReplayFast.packedGroup 6 0x5dee7058270a06b067481a5779810e44fabbbc23925755dd6a538780aee70ca417c5099a132414abb8c267186a4d1a9a2ce751ce64d1270dce731da1385670a8e1b04ed5d661a89758a4e349c4432927111421fca795c82110463caabb7d46f00aa43c2bb6c8a71d295dae7df8276aed30e4484d530fa37e59e498795d49e1719947854f9b9f364f6abb3c8e720de412abb2ce151c3609cabb1ce0b1d95570619595c0aec3052c765575f91e2116c42e956122195d760289232aeb71f4c9f95759a5123e4a749d101135243fa74bce971d26213ababcb771ee15d56316951d2b2d5d4e8b085fb24a95d46a8087cb109d3cf67ac8f6315065af45364fe5a2ea25fc7f252d791da22f496b561fac3e3cf2ba7cb4b169a2d0cb4a866325e93a164138e8520c55c2e723856d2e155cce47688bd0d825cccab0945f2e9d5bfe47284e12dfd5d3e96b88e6ae9b135c97a574b80760c4489d5255a4aa23b2ba4c4bf23015d1ea308eceae8b11648b1574391ee17a445a959caaf72394536957aaacb2664ab257419886574aa98cc792a6158de53588e511ce2a04b1b93792e7f3aa486295beae7b3f1c73e8fa4ae7756fc85990c51d515ce60bf943eae6f1b344275495a92a4432b9ad2f3216f4e0c85b5733aac2467c76b90e0ae6359bc89f572fa5463b42b96d39525e95cae2539060ae53548c76e9508a65f4cbc7c156939842431cb495327846a4c9a997c68d265d5156a2a9674a36346c47b58ea91ee7505c76d8ef49fa73f4c7b9572789da39aab92c49f25255c8e25c90f0ad53229cb0255adab5a5aa48d655158cd216ac93a94e72a2958162539604a5db4bb49d8900ea717391c9c55721991e3d12b8fc85f10421fea988d31120ed5c760579010ae3752cc616571999223d12b55d6ab2a114a963ae92a4ae2f3b548244ead9d5a43c2b8acfef1206217c3fb4ff992e23fe2b89d0e120215b4625296d0ae23308460b8f6f1852302c86396749d2b3b3492d85690fe5584eb098e94ae1f13c427793f924b65c3634593daa50723c41189282ae17176495886049eaf413c44b90f89ed33da47ab51e3a1c2484c8f152b791de178c32492b6ae1300cc8245707a33631f29f8c89727e15c1647387b12db954c66498c8f292654c2b81d42d2c795c0654c94f7152d5bfe472879d08a64f928afc4a7096e457ab6cd29512be3f5aaedc95f21f14a3e1149010ac2b492c7c9561d8396068c8554f679eb247028cdcc432bad4b7e63891a89fd30a8418495c89faf0a847eb51c399ea341c68f91c5200a3da48e18f569c5f38bc632568f80760c4489e56fd87f202340d84e959d2a0ecc47585b111dd55ae7a28ef8aa63519ca98563199ea341c68f91c5200a3f4c7b991c3acba470c68d95d999d6486a9afcc0b1edd424663f8c92a68f4d1cb3a539b91763bb2a9dcb1b032a2c727b7d08f2d7e30847b550d59a324352adfcb4316ae44c2a6bc40107e64642aadd55b036e4dbaaf9c4dd2be556be5b68b6f20f656ba85bd0b716355526aa48d18a7c7344c9f18d14abbb22dc99d51d3a83a3dfc76556dfa96a4d528f1c32b21473e44851532785564c9a7aeced11f1e457ab79c7892de53f767208e391fb9534e35c8e4329a5514e71e8e4128a5476e8ed8f5c9e3f3c7c7ae51dda3b647727b0cf1f23b93f4e7e98f609ed33f4c7b455d3aba6478a781d5d318d5575eae98c689e0b3c14aeb51f1a3e2575a7b8cb911ee1575659395d4ab973c04ae55683ad0623ba97ad68311dd57be37b95eeabff57fc4725589ab1223c2965c4e3259556a643495a8a7ab46843d893d504e95346a6888e6a8a338f4a2852a79c724a9aa46cda52919510ea568658ab3349ac1a954818caa5202b5ed6bd11dd59de37f9676ad030e5cb4055d1aba223caacdd59b11c9567e780959eaaab555447a4e639cc656629c3d38711d53ceea378f3a9e7351bc79c4e8fa8de238c2394f37a8de3cda79fcef11e7d3a56a5888f51d2a3a3c360962ea97f00d40788183008e4472868c30d21a13a3e74a88ef11ea3a3c47a88ef1d2a52fca2192f51e065b7c473958d18162bd49ce91f123a6575caee8b43169e475c5ab8b6511da2a0c7ac94d72baa4bdc8ed91dd18424cfc67f88e91c8213747e68a6d11d62c24b4a93012b6e2e44adf8f711ede4e6460a8c2d2a76477cae991e32602510c97a96df11ce56346058c21267e2a0c5ab8c9b218634945c1939b21224d7c7b595d92cb631ac63391e718fe324ca498ef92c613a3e80d8e8eadbf23b427396df0bca5b4aaeed4b111ea23bc74a94bf28864bd478188ed0bb25b7c473832b1e025774b7d87cb2ad6127c74755dda96223d44778e95297e4bd4781895b28861a4cb1787cb114e557c11e8e8f104e16e427395dcada7406cb6956df91da22f427393eb20365b7aaeec8e72afa0c348655443a88613c427785b92da5558e1509562a97f23d43e594beac47239c924962312013f3647685e7097a198c7e652d78afa4faab53ca99152e5a9c96b556bac5e434411e82f8a97f23d44778e951d1e52fc2f388eca97f2bd49ce91f123a6575c47a88ef1d2a4bd4a5f956b29ae57545a891d70b763a3c2d88b091c8223a447593012bba476cb4a8c211e0633fc86196fd15ea4e748f891d32bae52c447a88ef1d2a4bd4a5f956b29ae57545a891d70b763a3c2d88b091c82) (ReplayFast.packedGroup 6 0x1dec78094490d8e1b14476967f28be239c8708ed72bde529aa24cf0111da3b6447786c728be5124472849d284148f691e88e8b0fb3bbc24e9634a0d33e54834587b9e8a323c64890c318ba46a2c31d86311e55f5ebeb88f6b0f316944775877a99a3d12c3acedf21d159ce44f88a11205577eaef9672b0e73dd4c38c279124209ea749ce9311ed5ba694382b12dd21fcaa3ac23d2ed251d2c37c8f72ce24a52801c7610f5a400aaa6c8ef0bc65532bf7c32b2fdd61b6386870b1e9a23bac35c8f3011a45f4c34c7d330615b5e73e96d6b0cf0c2c18194e2a573321ca2d92b8aa27393472488f510e2544a82cc8e708de13ac82c5865828623a2c06c64d25926032c31c1f722f961867a688eeb0bb08e4c2e585f80963e7274cce991d364422c2ec3ad29c9616e473832b00aa4eeac2cc1251d9545ae20b916ab0af23cc186808330aa44e48a68deb27096156479830d010645f2a76c1f529d9614e4b591089b7f48e47678dbf1f394ef647983fd05964ef2c28ced12086589ab1ac8f307f20a848be57278de25c9aba6d74d11dd445e0eb80f9222d388e7118ceb190a58d2bcac32b2f29613e9439146b09b5e147ccc9412245458e32491631f3211642519252b0973c0427182fcb0930c34abe5847a7d6037c0708efb1e3560fec1f88f6b08b216442b88e9007623c2c21cf0109c64d9a78ec3b300aa3c74a83514ba1e203dc29b530fa61e5b026e6cde71b9a452ac20c8f70e0a60fea5089a526f960f67df8270b0773dd4aad808b2cd160e647692d30bb24952c1bcc7f23d651e48f991fb1fa647248e298359a3a342ca03949330675bac64a5831a09e0fe488352239c8a391c8219222b05f4684822892104f1506676d9418a0bb215c82e582d91de135caa6582bacf24364b6051878b6623bab39cb0711d623a457990d92ce55466a8c9186b053169447456538e9e594c3a658278ec61d9c48158259f2a22dc8c558238d124f6a988d73b26223aa28d9d1b32432473cc10d0c318b9607e0f994ec9e87486c7a1513b91ca00dc078913ab03b56dcb1e581ba7064ea2c0ccc9128cd4f662f193d8b02f542c13a8049009e3b3c1028ecab02b1ec47d050fd91de3b3c6f48de111da17a487e581391d63b3c91c8df727a55fe604597f92cd160462d888eea98b072ca62580f91d648e4767812327a560369278ece9bcb3794bfc580b91ca05fc91c8f892797022489c540fa81e4472871d0e3279537b66f68ecea59f02549675809810644e2c03c0831d95601644c98038e0a4f02c00c8ef0c82197c8b057ffa2663bec476866526b55b2e91c93d2aa4b33fc67a8d072a4a347cb6557fd82de05b41384f1d92a209ca7f5c8f110ae3faabe5d7cb0dba3c72a00c8f32802453abfcc8f31bda5004bfc530fa39a23ac5848b11261d5fee5a588ed16ce4bdabfccded1bca453abfbc23d0d7a4002bfacf0105e95fce254879d0e715fc68d087b105f55fbe4738ecb21c2013c9dd55b79ec6473458896792b6d5fb668e97eba38a4d72bf4c30d2e395f9e2f090f4afcb386491c52db91da199496d57e399fe201468056a591d2060c01a96a4afc31e7c18692ecafbf2e0c7b055ada35656b2beecb59226148b6765922d2a7d5f6e4738a83267e46ea815c8e50f3a40aabcdc4b121e95a461a19690a6af0c5c9ab53138b4a051447453a996362c749d488e921b223ac989979aafb33ec429390faa75b23dc2f493ac9be737cc6fd93d2afaf17a488257d591ee1c1482a50238f1e1c14811553991ee22cca9c4eeb8ca6225477555038542540abe9c23925955f46472808d039653a28d6ca6d11ca239c541933f2b7d405e7b191cd162259e48e090172b6e2d0c5ab91aca0af36b46d78db120ad4a5e8d0832b252d5f3eab094511d995766aec8d1aaf9b52e4b5352c1a5de4b02be5d2d30dbe3c72be4c0ef1f124c641048272af8f4094aa357c5a21e5dfe372977eaf874c8cae45777883a5dda98cc29726315b4e7c296d2af833b2cb38940d2c714d3e9a790d6af7f09d470b8270af7b3bec7d257bb9f7e09c2bc2cf112f095ee67c895c0af6f1ec47d357b591ca072cb4757b390b21f2cbc457b19ffe4792bd7c5e92a415eb667f83651a015eae1888f912e39556e13f82852ab55ea60ec9096af4f1994bd3529f841209fc13e4fa79cea3e9a9e5d4eb1d9541ee5b68b6f20f63bd40dd828f27953a267448ff9253d5e9e2f392789def4a2417b57898ad6209c8315271a4e2227cbc4555baf06556a85fc055217d594e7df9044ae2359d4b8896531dee3bd475457a58cbe4282af5d3052bd64dcab86c7cf2e195e8e54c854f152d4a6e94d88f0a52323c43ce929111e15e867df94e4abef3e3cafb8ed0af3f23b4a2f93eaaf3b08247674fdb89ae29b2ac2d2530ff256147ed50efa1de25d487552fb9e224beaa50c8f70bd25282bcdc18b1d9d5e660258274af2f040c0848eceaf2b438417e54a391ee178ca51579383122402b2bd4672cae323abc8d28905f93c3e47886bf1e1d5d7e3ce975eaf1f37fc0d5578daf0606aabc5d1a106565092bc4d3df104649c2bc3cecf1eea012c13e547d89de51f2701cefb27d558467c29610aec30534bb04df99bf2380c9e957859df6171c78d5783838206f47675781833649a2987d30f261a59e2bbfc6e912055df68bf9183131623b2a31d4631a25))))) (q (q (q (ReplayFast.packedGroup 6 0x47c7e059218952147a711d1e518fa388ab35c6ff2cd5647ea5796aca02f2c2447588e915ea405a883c5e9220d41b645a906cb23b413cad9917c9fdb3fb448188931121646e9298fe4b23359dc2dc94a69e4b1af4b1753f59de24fd44d287f6b21f643c47a53e7a95e3bec7894e9d91ea1a7474e93e71e4956aec2295012b5623c26fecdfd1c0244629efd5b927be1feca80923cb1d71924c7559178416541ac8acefb27d56426c8488eaa8af194ca2b59138d1e614abdbc8e70cca12fcbdb591191da199425f92eeb21f15e447a88270f9645cac86c8eb00aa642e475812532130ecc78d513782164502ad5d5ab226d641e2dd9422a637199498d548f87fe523ab7bc1f52ded63b6c7688f4b20b114caf258af830e175447450259d9a4094c575903990a0b1464357999eea0eccbcc936cb2033dd410482769ecb06c40da904f1ec95796af288f0b1bb08f411498dca31f23cca30808b1bca463ac7fd50110b2493a889c27f222544dea809845226d63f6479808d07f2618ac7dc8550ca61e4c44a910ab1f33084a9191e0b1ef239c29f87ad21ed63d63fd89790fed43b687688e6b1e71d143a090f69b9b54f46e658f183f24452776c8b90cda21bc77658adb15a23daa63d4b1298d63bec138c86a02f4c0480b58ed90e2571ac39c22930e538467088dbd1d9563ae251959ab1d3063448058a38936459a923d2473145639e08280892281617e475818330bd639677d98e391da17a49f558e19c9a392472788bd2bed637e22994a4b1bb58bc47858db91ce468425f94d0b1b316c447597690b4a23a29a6c3432699635e63890c318f2324c64798aba926519c77c96de9e0f3c1c1bc837f24916356bc198d52f0606dcc5558d5b15606e476758d38b4a23bac68c991219d633e8fc9630b19b3cf4b4a58cb91d20e440bf9192afdb342c8fa97eca22707e488958c996123c149878b51283623b45a693772d29631ec1b90b198ca5aacb3a4e6da30a39b485858c599fe0d9c680515fa5623e3c8af8ed0ac0f1f74b0358c3896e1d743aa58c1a61e1674b6050a991d642a44908fc0b17f16944775815897e22f4c0a58bd8fba1b1442758bb91ce12fc3d8866509da43dac5cc5a511dd573698395cd27515dce1149772b16f0be48d093a29fcb3f9447a58ad8fa662b2c5ac8a70c461dac4178ee8b16743a476d92b8b1633f0c9f9534d87224d327fdd4af116e3feac57d42328314d36115934cb15b226487f53cb861a4f2aa39c24328e562ae1cf83ab120162a61a88f90b14f33fc4018d00b14b23c43c394949d4715bc42c8ea2b14723b47e388b728494db69b68ecea10b1694bb488e8b06b319463f91eb28f247ccc1a9084b14302bc9b4589fa8ce4b7e96f8c90b13b1074c4dc2393125626645b963eabb723dcaed905aac7f1bd43e9963eb12f413c99d58959df642c2c49c2a12fd14f2e4728f8927963b3ac29c8f130a645528d2d1a511e162469958ecab11f23dc7e19054ab27050c99455df9ec6577a9b8d3712b2623a2873d0e722c223ac78880551e3641440a288e8b11b3934725933f2e02239ac45d2f311d9622626b84a50f3a14e422d864d0a3d621e37a88ef112e0d0c47a926b27ba23b2782cf05163647c49ce8af515e6251458e522d91ea23b445f8406ab6f23c4434839a9e6723c48d28f329e6b23948698f34ae671aecb99580d8c9260326dfcdbf11d15f8618897e0a197432c47956e985665ba2c2bd85711c9513ea22944eb0a3614447855adab5a405abd5c2292f554cbe479879d265d5d3eb60974eae1f1bc4b8755278de2549abf7d7ef11cd3d4e7a995b6aec35d8491652c98c924b22c0ecf53303949d693a88eeb10b3d3447755ebabd623cab96d72d11dd42664d19098ae17393cb854f9b9c823e6ab0ed61d11c94fc62f493f0aa2b54544734e6b8de239aaaeec7052bb9520e7809482ac17229cb0558839c723d32a0cc7cf30453bae3d28eea9d133a0474457a7af4e23baba5d74b11c93c2e78588e6aed308acbb4575187225d42b47d68f11c93f5e7eb88f6adb35b6447b56d1ada223cab02d60511e55aa6b5488f2a1fb16c447752698b6223baa6bd4d711ed581e3799606a7c31bd49f05881a96221d27fdc8f71ff6462a87fc8f7220e267c87f5439a87223b2c3fc88f11ed60f611e983ca59f02ac9674ff991da3fe48c257d99e225f62bddd1a12f7543be87788e6a58f08ec96357558c625d52a75c23f29d54e6e339939aa64f0d2499355f38dee57caa0ac6f72829534e71e94d2a5734ae4642582bb0564c3a7cac41d04623fa2b3fcdb11b5a4ea2c3ecdb71b664ea2a27c5bb1e9a16e4779944ea4fb21b493e5351a1a644f2892c295224961e682788992b664f426e1c27b1b8609c26e8cdd11bae59a2a24d4490ef623bcc1f88eca89323b4a2488e530f21b1447786c728be1af447888f30eee1dec0cd944511de0b74780935103ee61f4a105351a1c2239c9a884b90cca3f7c8b05879b0f250d4b3f58799e0223b4a3b88eb0d8a23bc363945f0d7a23c4a2488f307f22394c3c88e90eee0bb43bd82f305ce0b741f792951f2a59fc804987f310249a408c92631df6047c7db88f307f23bbcc3e81ad2cd207e4a5690fd10825062c40c2dd21c207dcc3e8fb6b0ff23bc473901f26a212e43328fdeacff5114477579b892a5e6aa24c8ef11ca) (ReplayFast.packedGroup 6 0x5fd604693a4a8ef0c44b8e509786660ebc84b5969b2d223ca923c8f332d259c2aa1d54330c551268028f689d2f3a5ca24823d11de491c47888ed07b21c341f083df078e564499c9477313223caa3bc8ed29763fa479688e71e021994a3b52479d2e1c349238a831eb247348f891d107c2512411e83d911ce0cacbfa88ef2b224aec47298d32d822d448eb8e97233e02ec476974f28362e0cb4291db329652cc8ef93652ba623a4b2388eb26020154b4a8b0916ae2bd453595c926ae30844cb8c9b07be0f1cbcd84bd286e4ce4af790f5168623cc62e8eef2ce246d484e94bb0616575cc8b8c0b11ea33fc60a87db18525c446328c7f23d660cca498ef92dee3af4a5685010a122a648988f6b2cb648547de92871c16443c138987129625b848214fbda58a453c638874d059e46a43b387632d563244a3394b51a1647e47de886f20cd3ef6475923918163bbc5a1930116122d5cb70916f1f7a3bec76d8ef51d9e473c08d952503563494c6a925127a53af647a88ed2c8e23acc6988e9132e08f442096e11d7a4a1c70598712086443c22c98c91da13af60a288f32dee4b148a7874d22de0b3c77d9239277d419e4368dbab1931a74c8d52479d2e1c344778e9709ce56449c788eb248e2394c69994b170629ac7b198c92d0a4d9447684b920ce3174aeb819b16123c148e898c116a2475c8ed94b323be574cb4a8b4d11d205144268d251082211ca2483d907c20f7c1e38fdd092a23bc476901f0a121434777823d11e642745ab96bd168646d462e865328821994c6988e911d630844cb8b8319364b6c9cd933927e63e94a3b91811d7a3bec17f82f529760c2c6058c1518525c446328c7f23d660cca498ef91dce611cae080e1076e5f148548fbf1c16619c3a682cd229d5f168ac9871250e5f12773cc0b2a124ce428485010a1a317447786651842265c5c198f721e636eca378ee720263ef472f8e61221e1fbc8bc5013990e31c4809983d076e0eccad795a0a48f3a5c2738e411c7251241ec83e1047a42bc95d91a109761c349234e979d2e23ccac8989911d93a5e42688ef28920f6411e8841107a3d3474b86bb1d2223c47f496cd11ce468498b88eca8ef23b425f978aa8931af4478877707be08f4477944911da51dc47583e1330e23a447786bd11e20c4496396710fa64fc4c7e544991ca5124a2288ed11de0f641f0959120120c24af988f2a01323b48048301251e636c473853b0cca12e47e559878b4a23bacc2c8f70e1a60facc1c5b111dd660647280812f6965fe2d288eeaab322f4aac597d904245e2cbdc4bf0e95454e8a6914f26ae4a1c8a95979858e0b04a71516b87fe0734185916ab2ef08c420e838a9fab01547ea5975828636dc6d98daf0752603a864c351219138ce8be91471c5238ca78dc62d11d94d966109364a94723dc37a94a2a81f00e4a074f999f323c6acb9c351069e4382cb8c0851d9565ae1ad996ab2df30848ef91e12c1a4e629b2d4b326c965b611e822920ba23c2cb5c35d04e14d966169364afdb501cbf659078f621af4aa385b9320d40f681e911ab2d30c74c7e54a5a94a23c2cb3c0f132cb00d40675749916e5d2270bd4e51c2e09d2cb1c311045255facb0c32b322d546e077951ab2bf617411c832b00aa385c7f950bb91e200ec1c88311046242eacaec5b111dd656e4758b0721b264dacacd7fb2d09406642b86892031655e35d9418abcf23c499a91352bce2392c8dd91b11e941e6a33962d20f165569ab92aca80b050ca0257a591da3fe433397a4ae87413c1fc9742b2a73b5cab055dfabbe46d2ca8c71b2aa53ca67788f28a05723c4472845b0c9a4a4481595609b77191432989029b7b36f46dd55778d3e55dac3ad875257163bec778c84af030d2cbc0568982fe046cb44594f861a3bda8efd1df184230b2b21d2e73125652eca58a811eb25b04b2196472d2965365bd8b5716c9652eca58a831eb25b04b2196950b6223baca1d5f32da54a3619580af2c2d651e02a83ad04e1652eca58a6d1ec65b04b219695328e23d4ac8928cb297652cb6196432d2a3d8c53588ed11de650c47588e9329a652cb6196432d2a3d8c53588ed11de199426b88eb2b224584287994f11d23b649639670b29f4ebc7a6594da58e59c47c88da91db264d447995f31e9948ee47481cb1dea00d491d594bb28e564494688f4a3833d8c8e0533d854264d2ca3d9472b2a23a2ca3c19b033a4b9cb239947033a066c474933d1d96082c47583b329c95c2e32484a9114e5c2aca4d59122c1651eb6096432d2a16c44775945882a106c48059439b4636acb3850a3ab86428ab0bd2e7258e585aca0c4e32d0564f657a939d32796456a579914b27f4b5ca1150bd8d1e2094c7a58d1b1a242f2c9ec5c50b7e2c1c58e9936b2772d0c5a58b8311da2d5c5b0963d2c962dda95dc23d0d7a4aeac9ccfbf1fc948ee4748b6d2706067c91d5937962259e2b91c8e729ce5c8c7664ebb86223bdab7acb832d0950b6a1696f4ac872e0cb214ebf9d7e3abc75d8902aa731f34a9c5935a5ce61228a1c083228541067779040b2670bd48d0832b2746239ac98c8f30de2403a8bbc8f522e6269c8bb592f91de19948b0592d8d321a14abb592b96ca2deac94c82b1062240ac93cff12c95649635e905cab57215cad54dbb9b7609c2c6ec23931b95736a9995ccb247)) (q (ReplayFast.packedGroup 6 0x542486388f0a6fb23dc385937cb36b66b4ae956b389ae1914b5959b391e6538cc3382c322994e8605993a0b2b73d8ccad8af4b3633d9cb3155d1960e5742cd7d5d7335b308461459ab84ee255413950ad91e24dbc85659a9a35658229a5d667269646fa774d0a11dd1669e8c097852ef953f6472830d207157566d58da925ce65826e2d2391d9e37148c951a588be46927b1cf632cf25754a7e91c0b34b16c447759a3834e06a489e56df99d631f48f594791a0231e4c1998372926344c68a93052dbe424cccc4f999f3223aa82dd04f1132416acd0c82724a63e3c253915aac073b449299602b33f239c19588e711d6616c814599d8b4a23baccdd6cf262e58f2cccd4673166323accbc8e715024de48dd5995acf24c348bc5355a96a4d52cc9c7ab33231e0c3c0598facc64c348da5349868a082c9a453dd912e1bd49ee567d98ca59f28adc8f3114e456acc6d26f11dd41ce9ca864d20e5662ebb28e32a17f42fcbb74ea59d423a948845459a1ce51648b05989ad0a65ba804ce51314959f66758c5d233658248f392df28f231fcc199467292659f2878ce5521e14fc68e09662b30f1a4c3c39154a62f2d5cb314e9191de13b480f55a1860e588a88bc1c7222d60f65b097569ba7375c6e951799eb259e4aea94fd1ecd5746c608b112baa656c57a8f66ad2b559447950d9a37e599c57a90d92d2a2bcaab2c693114e5594ae851dfb1824734af3ca83239e29b2cacd1d532b1404e8de95ad23ae611c8094fed8f9a3fb2990d3212bcd420ec609082abaf3114aeb4f03988a3c0aae9cc452ba552cea5991dea5ef52cc6175399a732477a987d399185d3dc65bc8f70ac7b2de4b1e4f059e0a2d3aad8cf0516a1474678291d0a3e347c45a755ada3e22d428ded1f123a14dc69b891bca36b4dc48da51bfa6e22d327b1cf63237d47367b191cc9eb33d648df5163a2c623926dfcdbf11d5432e18690caa2a750048a9592db25a3b32c04cda9301145968b288e4b2f74684cbd4f539ea656b2a4fd049293d531e43894c69f7b1af47de55f5abea23ca8a8c14b22a165b611c996ca80b50144754fd59faa23aaa3bc22928ed43260a390c8b1a363444785941b28223baa9cd53911ed647644b991cb1d763ac4725189a31223c2c6dc32b31b5500e4519402aa1b1bdca865019a03223c2cbad97511d564f6c9e96c2a46312e42f39230ac0f1aecb0358839c7a620a744ce8911d95c36379970cad831ec4a1187809dcf169487e98ccb0572e0c7b191cd23e2239c541906d267e60ac7738f1f2d0a5b04ad89371244e2bd2806c7590d32403279ec6b90e0650627edcfdb150556c658488eb11ce2a0c99f95b0a0cf2e0c5848f0511da2d5c8338f3d1e3e4c3c97b58cd96123c14b618ee717063c7cb4288ed319a5b02a1bc70d286d65668eb9958a0275a1478f5959b2b23c7a97bd2f72d0963067ac91ccad832d445a6941aab270d0cac957c597063d84be291d11dce23b48eb8b4f16865b0447786652e9a29b47b198c0ad832a0c7ac96c1244e4c3abe2c8ef23e23c149ce8b090b362bd2c23c8ed16ae4314c954ee7a3a22d448eb52f796a22d9497b506d91ce2a0c99f9082a93f23dc935949f20da23d2c64cf89019d635677e82f8aa4b23bc8e7c6652e9963967828b4323a22d3c8eb506796ae23b48e891d923ae43145a18b4eb0cb1694c3257dd87e607140d951aba3565f72c2aca990aa22a5aac7c8e5213e563c8b44fbb847255faa63cf19296223ac8918941298d61364758f111df6613272cce5911ca138c26b84dd1e0218f47a6952111ce1c2c19588f32dda655c47856ed84525bb2a94d52922b95b8604683f9312d61e6ad998792a863b2a72cc7db116618f42dc8e591f86224482785a511d25b844738fbb2a424f64ad988f3312e4cf4277944527f2610ca0c88f0b12f066c9e857ddae7e5f72b70d6e109da625c478831109d616e42738ecd1f7622cc780822930aa419c76c92c71d9604fcc7295e0a0cf169447456e18b6223aab2dc2fd07ae0be2c2ac3d507ba0bdac4bc4eb09ce16e47668fc332ad3e6e1188f92af5f392c72295169f773eec47997af11d95a36a5c98b29f773eecb468ed51e0208f4a2292be9f7723b4bd78ed51f7613c47cd8da11b4e3ddc4598fbb11da17a43829897250e61527cdcf9b1e993eeeb468f012df55a364598f0107b20f5c1e0968d09ae138447392cf0b4a23a47dd88f330aa020c186914d1c3a44c43ed85b92cb53ef611e9848adc75b8c478565b9f864f62898d4c50396046c76799659f1265927ddd7af11d95a36b4685a511d15a363ed83c107ae0f644598f012d1a1f6c76a93d90e163d32b46c08103965a349d28ef103960204bda88f110ae3eec4799857061a4c0ab2ec08d27a139be9638eca9cd339a47379180a78b23c488490cf250e4f12a66d21529993d0e7a1965ca7933bc4777860127915bc647394e72de157d645395f4a02b1bcc80a5283a50e1a4c941587f91ee1bd445b987ea2a3045c08f835122a13e6e7218fc31f353af625f87b10e914b7e62e921525bd602647292893011459647884591cc6459292bc8ed0bb2199492b58a1b1422392c8bcd131a2a20d49fd8b1b163a59fcae6962511d2174cb4ad30111d54bb674392eca6cb23aca71814327a55d3e38788f69ed70fe420e834307dd5afeb5f8c211ed5) (q (ReplayFast.packedGroup 6 0x31c47f48d532f864c042d28af51ece599ca0d96852ace5d04c908c9b1f8223c4476866511ce6484ac68c9b218e308460685cd16124744cfb98c116226654ad891d733fa2e0c7b091e12f864c047888f830b4a2bd47b3966728365a14ab3974128de3e641d98cff2c3e19247f48d53117a16e4195822912b6199ccfc8d250612612c72a8e8f24161ee4cf684a92e164f947c28f8d0f2e4844a8b59eda06623c48638c5d233633acc1b99ed18c93f064798c5b2186466c8f28c7d1926524c77c935528ce323c63c8c652e0658b2c90c8ed0cca239c78888f133fa5f0c7c194c70b7208a42e6946f05e60b6ca1a8145294e6484c2d8fc12ea2462491c4f8391e223b4be1866511ce0cac77d8f832be622f40a28f4d23c61a7cb8688412a553e0e77d88ed0cca239c47899fd2f8619247f48d53117a1f2c5c1832b0452256ccfc8d2533ee1734788946f11e60c24c2585a515ea05148f194871f0656348c188f12b1a29ac64d8c21181a2c24c608b11332a56c49808f672cce506cb429567117a3bec3e59487218e47448eb8f6123c231747ff8ed90d3e5e54c87992320ee62cc5ab97032e7658b4b3e51839e9a126c25e8f8d2562460a7c1c8f111da1994473832b33fa5f0c324814523c6395477d88bd0b721f2c333865f28de0bcca1a94a72846679c76695771f421a7c3b887a929fe45dc7c1938d0fde442abe1c5a511d1658e7cc812502464384c2d97989f071f2c33288e70cce197c7888f4d0656478cd00544d98e231f48f58ceb23de3404a4994071a1647e447a8c712dbe5fac6328d1d2cea51348324fe991324f0472a85b91f85680eb209354b3fb23c42e68f1128de67f4476866511ce680c4768fe911e63e0c9f08d532e16229c25490c533fa67e469286490b4a199447388f132c629ac11495c3193667dc2e68b0915ea587cbe182ad05563e448d39381283d469e63888f32186316c61088f1218e4744c608b11332a56c48eb8c0d26023d9cb33941b23ba47847ff91e50df2530c83b91a72eae559c8cd8c7d1926524c77c96d4b40723d4d0198058b4a23a2d01c3b304525754ae18f99024a5ee2be1d5cb2f853e0e2d288e89fd323b433288e733fa23c41148fe8b3fb23b4cfe9920abbb2264aee57a988060cbcbd4592189c623cc45386f10f125c2ca6199211f0567f62e688ed33fa0514478866511ce3c44a379a03184223c486385cd16124744cfb98c116226654ad891d7181a23b4cfc943533fa611c8ee91e116ae0514980866511ce43146928c710f9640ccc0285b9117a16946a994a715ea3d9cb338b612eae559cba08e551e9a64b45c194850d3e5c0c62e962d2bae319463e97ed0656478abf6d1eb19d623c467f990f2fda41dcb4c8229312667fad01c8f507665074c8592b530be0cac78e82091d9e43849dd5a0191ea22f47f7869f22ea45dc77d94c6b3ff29acb9d59fd8b4a23a2acdc30904525c4a799d71b2bad555664282cd190d459e60a99aeaf875f0c8b351e38cca239c85383671e3967e620e814f11e267e447991e333f223cc478946f09c608ac1d6978505420c2472a85b931b2212c426884506860d3c1a8955511ea5c4c473866d0cc24a14b6051e39f2a239c33288ecb3f323c42e6946f33f208c484285a5069e0d4447491e311ce25d42918f332b3567e6478946f09c61bc43c49921075a4214bc2926b068623d442688452e1a5554cfc8f4cb1d332146439875059a0b14c7459fbacce5b3a7c6ce5d1f1967e6bcd9252b3ef2a0c2948a809b9b092c1408dccb3eb22649dc59f39042208c81b908b280567c6a0a96d2b3df4dd4a915205a0ee5ceab0dd61b2431621644c94372eb61c2cc4253418dea4d02b0fce512c3d3cce9449614ab37192425491952b36394472d8f3308d2481479c59afa5ee66bac91c17f324560d662e9834b3db5c0cb1659219cba396cc9058eba87663aab0fce5b2c3d5d1672e9744b3d750d4ce74f8d9cb63e32b9bc6cb2e6d587eb0f8f32af97199cbe553db8f9651147a6884f0fda4f6acf4c36106ce3e62cf3c8e72fb24bd2b32cefb2cc941ce71d8e3d20e54f763e693dcb05b60b4536922715ea3d8a7acd8c11eb22c4457a92271611465eae89196b3cb1bd44485197960e23ac54088e514d64de48dd9196b3c70a84184928eaad731c48618c791926323cab55999b33233cacf0cc933066516c85855d7a3364d8caeb540b98fa502cbf559df9686666aa4ac4030802240289fd69326bd5fb690a94cd192a3d148f797ecaef323940779778a73f02349cf509f91ca427c89f958f21a65252ceed5612949676e1768c9ab3b3150408588e4b3af09cc9dbc3b3276d67560c1804b2239674ec238b432ff54c3e60a930eb2431924c90503f865602bcab1957f2aea4d5c81f59d191ee59c4b6c59cf9d9a508c34f93ceb39b4d5c17c59cba6ae0c2481d59c9982e423ace3ce5b2211671633288eeb38708c418899c2b19f52d468598cea99b533496f512f91ea44bc4af9128b387107477b5113a22623c2ce0c8e70f6213b4cdfc66529dd66f62d292c711d15e3e702978eb37758243b496aaa53f0ecc02a832b253d4d2e6da8db704520cacbcc5187829e461c4755439a30250e4c269182a32f599c58e8b1b11ce2a048cb934aa49f23a40a18391249d66e668988331a2965de1c89976b36f23dc7e1983eaa13) (ReplayFast.packedGroup 6 0x44cac8fd28b217a647c82d549b9f7e646ab13d6271322526a82ac78f32a94f8647a93e111ee178c82a870d0e163d329f0d3e10bb223b29f0d9f727c2107447a85b116123ebc9808c2110ae1924c4285b9170634946388c5d11e63fa48b08d531e02135c27184dd272a5a2c2d288e71506326cab08689327a2bd4c66980531823d9cad68c0b30a6599c730941b2d0a65bc7ff8c5d11da5674b8188bd21d230548b392a323ca30a463e950933c259d4a498c651df2680aa5bd6bf18c966565889994a7c34f8426e85e1310a19248b0559d91da22f493f5069854241a493f53e191ea4f8447b85e3113222ccace53e1a7c2176447653e191e64f84a5b926b054267dc47a988510ae42f4a168f0109c2572ccaa823d0452589c47685b9117a4e1cb97542db10a19248b054b7854223d4c4294b7285a572c11a823b30dd50b63249160a96f16e47a68e3d33e94d063249160a7c323d4cfb87cb30463d32ce5c7cb3395608e35c87033045672e72a99cea9373984a4d56279cc2589acfbd9f711e623d4ce593e111ed672ecfb8c5b339623b493485a5319a30345c191df2d7a2a0c5848b11332a56b4474930115ea3d9cb33941b2d0a4e647ff88f511e64d046a9841d1a4a52dc63890c323ca430c6388c9b181a23c461090c72ace466c63e8c9329263be49aa942d20f1672e47699f7296e23c4c4295b191e65c2c45384a9045256c434586f322b6672c7c78e5d31b60be478092f4ab6316e4b965745a37e4c34b3359f791da23d4cfb88ed11e252dcc4296832d7a3c04c0288e6b3ef176472a988ea96f23b427192f5310b18e4c42544d99d631c40bf818325724794a3c81811a023174479971b233631f46499493289a501c6148d0b182a47e460597eb06123474a9b83f901164ef4cd9540ba336354ca05588f8b72623acbcce511f09537e11c909a9bab239c19592e701723752c75cc5d233538ceb3a8f029bab375487d576d8d265db270bd2892df54e1e47688bd20173bfcc8784bd201562162e68f1128de16944748145310a4e1c2e685a511d251bcc4283ad309a3c44422884b1c2e19944764e1784720eb4473832b2f424a9c8b788bd11d94e1e47a938711da1994473999f2baa4382c42d8850cca23b28e8c78f2fed6216c4288f723a2385c20d841512b6169447481450b9a3c44a3788e7065638cc8e888e70656621447b8e17083610544ad85cd0b4a23a40a285b91caa18ec788946f31d60bbc16b985b2fb2537c47998dd296241bc7ce985f1d9e65e4bb294b6b1d7385c8e898eb05e6326c47380af28de3c442e685a511d20cac95385b90c7619243e588ed0cbe199c45e99f7096e12f43068f4d2ac2521c34f927d321e45dc76888232e8967de5c185cd161267dcc608b11332a56c42d288e926022bd47b3966728365a1461097032e3639548e885b911da650c62e95d7319a65bc7ff8c7118fa47ac45e8b570f9629ac69281450c7662146a98f110c9251bc77f94ff09363e348748c9329263be49aa9467191e31e463296512e764dd4b329076a9ff23b445e86670cbe1f2c2d288e90b7218ec7a695612d161a7c93e94b1309a53fc8bb908b33e538ce47a83b32baa401cc868181030a4384c2d8f2321f648e4bdf934b2eca082411e82d725ce09cc76a8dcf051238841468f4d1c665254343902d30a620e4b485745a1165d12cf9d9f322c563ae8e888e7065616e472a863b28de5f64a6f88f31e2251bc8e888e706563c8cbec985b0b9a169447492a7310a23dc70b895b028a16e472a863b0f9623b445e8eff2cca67ac32482fd30924c8cc7597451da159967709665290d385e70b866511d9385e8e88e17047608d44aa85a511d20514c4288f70b9a3c44a3788e72f86239c8e88e17310a5f2cab28f110b4a23a411a90e131ba531c6f78df125295596ab288f2af973c44a3791d11c2e255447397d930b608a411e85a511d217340a288ed0cbe199c45e8eff0f96215cc6e927d296261347ce943929fe48e4310908b1dc2500c76897cb2c4d5f0e47a83b32f52401cc8692e721c23e44c2d90fb2472375410495db04e60a24a9e9694a9bf5b4c7c294de9c2f385c33288ec9c2f169447481450b9a3c444738e172f864744950946f1e2217342d288e911ce474419592a71c2e02bc5358e551a4a63345c18b0933ee630458899952b624c0457a8f672cce506cb42996f028a16e431d98851aa623dc6108c710c920a84ab7974511da2d5cb81865f0cce22f4ca1971b28063174c908fff2bae12f4a1a8c7d1dfe326ca5d91eb21d2302c6498c15292630a477c95a3240a5a7ac90c8570f960cac2d288e90b723d34ab0968b339e3b6434494b1297643848aa827532161b94d0052a1aaca23cabe1c8f52baa5f0abfbc6bd2d814a9ecf49506a40b59d4b2892252409385e473832b0b4a23a40a285cd1e2251bcc2d8e1723a2239c195946f2fb216e472a863b254e4744473832b2fee39542dc9001284618eca3797d9254250647a652a7a54e23caccfc239333d385e47a83b3200e385c91c52a7a54e5b4abe1d90d21c16216476863b310947468e898acb3f348e4870985ab00b0cacb765963a83a5e528e8c8ed0cca239c47885cd1e2251bc114832b23a223d4aea83b332c660128e8cc2111e2431c60685cd16124744cfb98c116226654ad891d717063d848f099f91a4a)))) (q (q (ReplayFast.packedGroup 6 0x13b433292412626239401d8311258e08a4ad288e5247e4a04cc055a5b04a3e4417082ed2b4a4a62960c4bf0cca17643d886f1258162162ec88e509da19949209313076600eca3799a5256a0cac18880af04524a669d59798afd3169447456b5ad6a5fa447988e5327a23c4ac696cd2df6468478088ed337f66fc47357e9b27a5ad447288f311da23c4a7499c0a0d361f4b53570799265424b8356b5ad6a169447456b5ad6a2394c9e88f120d25fa492b925311da19942ec96b50f962394c9e88f1007623cc45e84bf2d5a495434e96cd2df64684c8f874b295a17e475093dea0d3563447356b5afd223cc472993d11e2447c47388f329d223c288fc8ed117a16e42ec87cb11ca00ec92b85a50f6264449298ed11dc21a7488f95011caa5ad2a74c2a128ed5ad6c7a94231d4255627fdc3432ed15fa6bf4993d11e2239c47288f3054251da75dc8f30542239418e9781011a63f447292892f6965de1d4834332ed5fa647a88f3327a23c4a0e88e52fd25b34ac696fb04520a8475d91a1064a0ca478092811caa23d415083b3024a3b5ca3788ed0bb2199425f992f1ff6191ca1293eb11d23f0c2e4813f2d6a576a88fc8e909da239418e85d90cca4c4c920911f24720224a749141020a62eabf4ce55327a51bc47a88f311e20a8447282292fd213b4a0e831d11da17642d2866511d24904963803b1efe3df47fd8ed7322241a2c9ed93d25321a4cc4288f510ae2394b039621270e239c23594152ed9588694c988511ea64f4b1088e4a70f396c730958d065602bcce396e3047a43728abc46b33e15306b0594c0ae1f229c3e5970f2da6494c8ab960b1f1d588645387cb2c425b942b48e552e1f67c47c288e72d520cacab1593da532621472a993d11ea1af42dc8ef32da65c3c9c35299b10a4a64ce197453386215c472982311ce1af447982a1061a51dcce39287273d5d167228e472a1223d447288f32df62e0c53691cd1cbe169457a8f632b5a397454c80af15023d6cba2941b2d0a308458e88e708da2c24c0e971b237a475c8ed996f2e8211ac67f8ceb18ba3914723950918422a04c0e971b2336326c692981d206623b45ab99f52e76354cb289834b0474a64c4288f511ca23cc18682a109da3954792886f0f961af493e85b930461ec4bfb99cb284655743c6878309764ebc7cf8eef2486497475f9827309e557ac8fc5d92905670ec4288f511e6670c47282a12df602bc47387cb10ae647ace1d88511ea39542dc99cb284613bc9c354ab91da22f425e92d328714e1e2f088f50f96215c85e88ed270e52ac768522f9cb6398434988a7327a66f4917834f06a262a494499c332aa5b8a917d08510ae53ecce3910f2c0e15a4917593d8d261e1c7308e5b10ae1af436d5299a53261941d688ed0bb21a4c453988511ea2394a3788bd293e64f47308e5b21e266f411c8e9524d60d3c1a898a92abe5ee494488e73266201c9f54e959cb63984349908510ae671cb7185b92c0e48be72b922f2c223eec47350f18d26229c3c3947d21e249acc1188571d2964f6b1088f4b2631e1cc984e959d2a395c36d50f18b4a23a4842947510ae6292a4fc8ed0bb212dc31099a6b3eb17642dc99f4a4bb4974a018feeb23f23b492b85d90cca647a94cc8ed11e6239415093e111ce19942ec8239310a23d425f88bd2532621447a88e505424f8447387b109da51bca4f88e7097e1994878549f85424f84a4f5299adf642bc78091a11cea215c3e590bd2d5941a6a1197b6a93f670447387b109da22f425f86650bb21f2c2dc85a5339e508c4748ed529563e9c925949f20d24a62bd2c4bd284217dca1c59c79cc2671ac42d88511d95a8660a91e11ffe559caeb91e518fa5a82740c3110d26229c42b9561294a39447c297e11d02582aa3fc7d328fd3a0674088311056187c34988a70bb23a2432f866720d6403ca0197a4a7b341aca525157893e1bdc8ab5885b10a4f64472993d20121f54b9292bb11ce0cac05782ad2f02585ac42c5a511d15c96a0a8f4ca57751f47a650098fae1f5480492bb282a3d3295dc8e7015e4aeca3b96fb32aa529472890531f0a5c92804c8572e4e1af4a3e88e71d9a51dc80453d9a7b25b64479593d91ca64f445386932dca50cc77888e9310a0ab41559381258e3e4491f9266b10b2394c9e88a710ae1a4c74396e51de215a4a1988e9310a239c05792bb28ee4a94b7d995532f24bb2952c8a70d263a1c3c386f125364a9492f5885a58e621415682ab1f2248fc9c09266b10b5054b938693114e215cab08e55028a3d347c28ed92fc24ab49409267251165e6cbc94a49dc73b8c832593da7b25b6447953e184725fa2b5ad53d22654f6645b87d327b21c343858f4cb2ef050ccbb524b8486492a7bfc8e5007619942ec928106964c4c9208f7f2d6a48fa80dd01b27c264f4476901b09ae239c2718f01310a23c4cf195b0a683570c7c8501ba036176447659b191d22bcc98399b0a03762143249160a7c34f8426b88e709ba13842718f01310a23b42ec88bd2546567447982a133ee406c9a0919f0b72215c76690bd0d123b44c7a8e611006614c7bd962ea6834f8426b84e311ce3c04479980511e14f86c4288ed0bb219248b059f7b3ee4f849a088f5327b137427088572c0e5db29a0d88511da17649a056199de658627f4c68f0ff9416ea378efb0b92) (ReplayFast.packedGroup 6 0x64f4ac888e52c4223ccb7d8f01097e5d4ab10c8ed270e1994aee92572c4223c42dc993d2b223bb48ab9415117a12fccf8959d2d8e5584b5698b524aa394436f861d27b14a6e47693870cca577492b962111e2215c3e5993d2b222394276929b245e23cc11c90bd31261ec445e99bf2d5948be47888a7245e4a2a94dd62111e2500c9c388ed2bba13b43e586bd0cca16e47928e5524fa21bc25f96c10f0660e2a01c78d28053a569ba96aaa70f588447888572bba23b42dc87cb327a239447393871d2a4e1c473962111ca4a6cc4d88f29d2b3eecbbb830d055e0f6c85e88f321965aa474a8e8322894e1e473962111e2215caee88ed0b721f2c4729387327a23b4472962111e2577447385b90f965644a37929b26a623cc45e99cb1daa13bcbd296431bde439a9c3c32b015e558c47988a70d264e1c45e970f1cae39442e1962f294a3cdc437879532aa482c15787b92c0a668490894c0ac43239447696210cca577492b87cb327a5644ac588f329d23cac472993d2bba5884ac588f329d223b4ce0911e9e575becb668f01323e468477688bd097e190432599bf21ee3cacb5692550d3a188c3a587611d4263d294cc4ed325d63d69c698f4ab1723b433292570b721f2cac888a72b164a64476558bab16455c25f959d10ae581c92a960329ce17d4c97562191da577447288e72b1a53a4b1088f2abbb64f447295dd11da3cec47996fb323e569425f866511ea564472a85b91efe54c279dc8ed2b4a64f425f8f3b0cca23d4ac888e5282a51fc8ff991f2a62492a8ffd5a5327a5774a0a8f3b11e21a4c47690c511ca4c0453691cd2df647fc95699552e5623c434988a732964264a19572bae56396c7b1967915ea2c4484c8b090b5a3a02b95d93d2bba3cec478869311ca5bec8ff995510ae3984b958c5b11da51fc6a990c32b4a12fc605866514da47348de8b57218a476447a83b31842326c6809591182a459cca68c29068608e46388ceb215e31f464994932fbe501c9cc8d0b1ffe34748f3947923f24d7484a8d191a0e33cca338c8f18f23194b3a977124496536aee91ff32aa569479d941511e21a4c453994d15ea15bc84c96e4b29b34948ff88e52bba5bec62d993d11da51fc6a990c32b4a3cec605866514da47348de8b57218a47649638c21193623d4ac88f632b5a65348ee819d129248fc99c8c7132224a8ca8496a09cb756b4ca696f4ae57229c98293731f1e5caa730ce611cb6443a912d22525623fe47c592aea3ff64f447292c7055659c2925c8f10d26215c72a85b91e9a414c7c2956128a25aa4ce393e18d323b44b05ce892c153cee47288f52b4a4b1cc9e8e551d7616e4b088ed92ce1569647292c711ea64f447395d52ce154c615095312b494c766898d1528c64dcc419931caa6317ec7c5556b98e266bc6328c7d2ad654c2ad2cfe724da0d24ce84f7f91323f0cbad55dd91da64f4ac895dd1efe12fc3d895a51e7613b4472866511e651bc72a85b928460a849f0924b284a52bc8c655a59a4a5694605993d1efe13b42d2994b182a308461488f507663cec62e8a6d239a46f457a8f632b5a475c862994d23ba5bd49cc8fff22ce5644472866524824c4c47886bd11e63404a378e550b8616e495a87b1097e5774b6094231aa60c343c191ff11ca4b1c47a95d52ce147fece098bb1e7211f48ff8c71284a31f445d88af23d633ac92192b92c4a324c8f792bd280e3d146478c7918ca59d49cb95231d62647c90f52438cca564447281830216416c7fc92430c42157ab14d4931aa658a27bfc8ed327a239479d88e711ea23ccac895dd2baa4b1cce855a591da3cecc9e946f11e62394ad284ed00760c74ac8866524824c4c47a941d076639542e185b90f6212fca118f7f29d24b1ca1298bb1efa52bcc738def2fca44caad2c8e529d2239ac73d8e711c93cee79d88ed2b4a1f54a3e8f4cab4b23d4472803b327a5644a3795a509da1994989924106224b1c6e992c111ca5eac0578def2e96657406d9908a5834b0491f9677076652bca278f4d1db261649e652c1b3824b0279dc8f12e4e4a6e47886bd10ae6294728878725363cec23e8f0d0b4a3cd2ad2c8f50766239ca3e822929ca3efca27593db27a5694476593d8b4a23a2ad2c8e52b4a64f4b5a8e5d1dee562e45e84bf0cca16e42ec8eed11e208a401d87cb0622495c92a861d2b16398472f846b32fa584434f9015316e4284325991eab17567445388f12d5a5b1c348958b2a893bde77b961511d93bde2d288e8ac2b5ad4a3795a511ea64f447888e51cba5634453947f2f0223d411484bf0cca17641d992c700760c447c8961505fe3bdc780991f25024684a46820b295a191c8c5928704ee64547c5824722524d14adc923c9cbb2394c9e88f12b4a563447357e98b4a23a2ad2d5a52fd25ad4a0a91aeb2fb21b4428997ca5334a64c8c970cafd323b447a97e9327a23c4ad285a511d23974c4298baab4b23b4ad296b52c4351f48d755a5ab4a588447655a58b4a23a2b10c8e5327a23c4b1096b4afd35fa447695a52d6a51f48d755a591da2394c9e88f12b4a5884b5a576db3463e44aed562191ea51f4b105227acce46fc8dd8af5244e2c22b10c8e70de2570c19597ab1e3a3b5c7df94a728a23d3294cd6771e995696b5a94152b4a46bea2291aeab4b23b447a96b5327a23c496085d911ca)) (q (ReplayFast.packedGroup 6 0xcac1d98ebb11e21af482e8145256a65b4a51d3cb061a48e47c494a330123b2acb6c8f305420c34bb2939e9d77624cc568ebb11e9477e8ef80af15026304c4993012f4a239c78099a516122c44b3c95ad11ea0ecc5c1996d0fa6354c4d1926b193662b447982a1061a317469288ed20ce611c2ec8665097e473cc9785a52d0a29b4325883f15ea4e6caf396672e0652ccb6f8fff335e4b0c60598ab20265e049cf85fb0c064a249438e0b1f165464c2a56df982a3aec60551dfaf4a62b45c1996d0fa6354c3eb87d51936317468098932602349447685d923be5b7ca738665097e16ecb5e98bf271e4f64920931320a629b441f8af5319a5d34584864b1daa4e6caf395ad2cce611cc1e970329663ffcc4688f311ea0ecc64d82a118ba340402a93cb2442603cc9a97d1256a54dc1048125335e4ae46388e23225d62365408ceb18423cccc4688f32df6106c20a88f507664b1c64d82a1218e00ecb7691d3289a4684092976f226562364788c0b182a30a4c55901315322a5c9ba988d0a9a4c74c6356df91da1764c5688f311ea0ecccb687d70faa0a8447396df0c924e548738f4d024a3b54c9a56df91da43145ab97a5315a23ccb7d91df237a47645c188e7300a302c7b082a1309208d499f8a830836105447a9893258e65b43e98d5324d6326c1868c5d26023494536906d2cf256b49139847307a5c0c9cc9167182a3ffc6108c29011a59c489c96df29ae03cca2a501391da2d5c5c190fd16125cec2d28af4b2db65b4476582d84d64442961cebb11e965b6cb688e7315a473c47a9893258631742ec996d11ce5e94c5f982d150263045c190132b5a611cb42996f1ffe2d5c8e78a6d15ea16ec6108c9b1a02624c9808d250b622c24af396672e063ccccb28c0b182a30a42dc8f7f1aa662acb9d8a99152e4dd4c4699d92a6e5aacb3a8c6519d660da961cebb11e16596c56996d11ce624c8e78ebb11e965b647a83b331264b1cc5688f305420c34057832b00aa612411a996d028a4ad4bc081cb273e0234be0976532ca603aba6caf52d8645e47b186632e9a2a0aaf3cf672bce4702ba6d74d14d94a6ebad85b90b763f0a7fdc8e7097e43baa51c13f024a4f4ac49c5a511d15e96bd2841d31595e9647685d92f4a229c2d288e92506624c47386650472528c7fd88f110ae4a6ca0a972725865a54bf4957511da5e94a5198931ff623c447382392e4e4b0cb4a97e90bb2229c2d288e92506199442b929b1e02555c42587f2aaeb55d4b0785692d52558447896952fd2239cb9388ed0cca12fc45385d92aea583c2b4955709d6539c7c2917b2fc21a6417c8ed12342399c87556a98eba129cb5495f50df26552abac6650faa1f5ca738efd31aa55d48654ffb91ce16944748ffb2eb267dc9055893af4a1694474928330ca0eb411c88ed2946229c057832b00aa624c77288ed31260cac05797a50b4a23a494199bd30ca08e4a5188a706864ca49a6952d11e24374cb093e929f60cac05782390d7a21247dd95752f723a1c76b90caa9f74554a7d875d094e64c481f54fba086212c7434ee591ea22f4bd0949f1dca23c486e93e910ae53ec96c856920865b1c887844f1f0a4a4c24f97ce9dcb66f484283512f55528e47b88b7294564a64768e890cce64a2bd2c8ed11e6624c473866525861ec427699cb25ea5fa2c49c239061a3eecc499840aeb366f411c9085069e5d628adc30d05424afc17f8f011df9555e47988ed11ce12fc77e90af0df264bc2fa86012302555c8ad52c3b15a0c34332823905424afc17f8f01239e5fa477e4e679cce4b0c954529b8ada3a243f8501ba0364a6ac55cc5d184259446328c7f306647acc5592df2c1264f4bd28c7118f166e6276866524f1425e20181d9212d518ea3199b91dca41929add1331f3a3bec788935aa4171ec4ce556df98ca31c4b6f4f3791e6316c63298d6ae1f51f48d757a5a5be323cb04962130e9672e47384ed1e155ade11496b6b07b23b45ab90c5307963c6478830931e167e6122827ca53f239c7418229065623cc94f84a9114e57cccfc8f0109c25bcc2dc93951f0a3d22741c8e706120a843248229283a0cac1d9929f3096439c09288ed2f2a50d4cfcd2690766239c02a864925ea439c78881451e9a04948038ed933f1626e27b84f520314d1e2dc8f8525d15a9e93d921f1d9d668e832810127c567decfb97e8af475cec7b75855b0aa5e8ccd196a6a48317643329240b05b60b4b61551da63209caa99cb572d354c1e98395332a3966b6cd68f029d5b2d5c476935f1d5a5aac9a353cb9b6a36cc6d688e5015e4f2a74aca990aba2a5a902cb5711da5944b3a92052e76392c74a528b90ae661a917d4633372240a9ecd4e7325d3ab69ba973ab34715b4c9487f0b3032394057803b062223dcb0e9981334648fc8c859d59eea675476757238cca5c8ac48d2e7312160e6c1c8ead21e53946b1096089efb239418881f71ef962d690c9630a5634ac4a1c59f196de3c6c5b651579b6e36d4a9156219c8a391ca844e4f9c9a393ca84593d9b5a36bca9155dda53662b2bf4d29b315b23dc2f198acafa33054be88c0ab30f661c478551daa3a4ea2becd66717065c0a847cc0b26be423c781524791e6066c7bb9246ab3b5674bec8efea5374a6cbf4538791e6538ca9e923901120b2c8a6529ba53623b49c386652bba) (q (ReplayFast.packedGroup 6 0x1f2cc56989311e60154b8e85b106564f2c057830d18ba23b42dc88bd1a4a58bc6109651296205142dd8c2918ca527ccfa8c7f2d56354c8f599e1299a0bc4ce797bf097a602c9ad54cd9842317464d958d2926302c77c9609299a519c9aa571d815e62b4150830d11da16e42ec87cb2df65c74a7498dd11e249f4a58886f1e7a500c2dd93f91e9a508ca5587a93321588eb1191df11ea624cc5688ed0bb23a0c4ad96bd11ce4a7c47886932d2a620c7de85b911e21e74453929d2e163e147c797f29d07588c4768e8311e251448e788e69d07588c32485d9290623d4c5696951d065beab11d1df2c4623c43498857114e23b42ec947f282a1994bf485bb20a6582cbf095610ad25b92bf0c5b91f0a5f82bf4d47f2c4623c48ef9415114e16ec82997e92ac215a4b7257e9b15a5fa4476962311e251fcc4991df0bb21994a0a85bb20a6582c4ad903b2e4e12fcc1e8857258e23d47a693471db21a64bc092892f223b2c8d092450102434c89c92a929ee4acc8af57e9a07623b4a3f86652c4623c48ef9727282a60f4c4992c7315a5fa48ad9953307a62b4b1188f123be51fcb9388ed0cca5fa4c4992c711ea3c0477e90af2f023e42ca9c2f732a623b425f866511e25c9ca0a85d910ae62b417c82f72d5263548d086f91f2213ac7fd8ed72c22414c73393e12f9d654eca98f90a8ff5e948ef88ed28fe354c53691cd237a43145ab91d92c46302c8618d0131264c0469288e7150641b499f96792b5a611c8ee90b31706489cb4297032732305497b99b520760c3416d8c5b1936459c8f38c21185231c463e8c931e6e524cb3a8ef9327a5884b1291f32fd634746858ceb280d40eec5690b312b660f48ef962311e21a4c42b98932afa1bc43c386bd2cde40ea859d83d312623d4c5690b30656477cb1188f1307a015447688f507661bc4a3e82711f7e16e42dd97cea1670cac96390af2f023e42c1ed7a523be23b4a3f8d5314da47348de90c516ae47642ec962311e2215c60588f50766624c8619301315a349411e8955028a16942dc85b10b762bd458496c31f0a4704ad69667308e60f48ee939921665054b9386652c22414cbe78c9b18421a64b058fbf2ace5c045c19703182a66d4614926521a64aa4ada805504ca2a0461a973b2cea423cb0491e718ce31fcc6b5265914e08f447888570d26582cbf088f52f02499497350b394da47348de88ed218a2d5c8ec962318165e942d285b12d8656b4c2391dd31264c0457a8b092382599cc1e939916c2477c0a28955047a51fc6a988f110ae23d41d990c31a4a239c541933f015e015485992b52dde305497b99b52c3a0bc416b8b8319365cec847935f2ac600d4869891525524d3c98c980f041209caab1d1e72ac602bc81c556398b6319463f8f36ac3b29b48e691bd11da43145ab91d92c46302cbd285a50b625b0cad6984723ba624c9808af516124704b33983d27322d8454188e7267e42ccb778c1525ee66d40578955047a477ca3f8d5311e2215c86198ad1a4a2e0cb9d908f26be479cb0e8c0b182a434cc528c9b2ac6316cab5561dac3a0b647c9561da3be23b4c4988e7258e62b4057947f2c3a23d2adad2b504e656d498c503b815e23c434988a7207602bc81c503ba076072c7d4534f91ce03bc9a74f93982a5bec62d8c9b2ad5588e47696231f261ec49d580af05e65fa4ce553ab91da588cc498f9309da49043328145097e42fc3d8822900760c4447a83b32e964eac8a595dd05ca657495a97989f27588c8ef94150452624c18888f5315a3e4c4ad974d05c63d3476c97812f215d36bd298ad1f262e0c53691cd11da588cc5f974d2b5a611cb4291df282a16ec8298af512b656345408c9b0cca51fc6a985d916ae08a48638ee70622430c45398932602349417e8c71234216e42d88f4d1f0a2c24345900d184265bc8e096672e065c6cba091e51eb25c042b68e890fe93d666388a6d2e76305cb2899ad18fa4d9c79b4f93af4a62b4ac68a81193623b4b11866523be5054a3f8d530bb208a4c49803b218e3b9c53691cd2186229c9808d252fd2456c62d8c7118423e4c780991f17063d642dd8f0b334a60042d292410c963d34b3c90530f5a2c2457a868b2b5a4704c2396672d0a5c0c9ef96a132523034aab960e9f2708a4c569893258e23d4bc08f92ac47477c476947f045223d4c4992c7315a239c057832b00aa514420a841b1f6a0a04141962308026602a28d1df315a5634a3e86f1045223d41d99893258e5eac76b94a729ca3efca288f4caedb372c1149110ac3b5e04b0e976c9d773ffc8f351df91ea23cc8ef8ebb11da3a0e32498930bb2520c8e794350bb2138c1d998ad11ce0cac02a99e71d06620c82988f10f1e1af4a1a85d909c616e4a118ecd325a5dd480c93cf08b21d1c9584ebb91da657475d866523be13b425f90bf2626624c92087b111ea0ecc479830d315a4ad4b5388f507664b1c47982a1061a02bc19593cb2442603caea82092eca675c7108e1f225e451c0929806ad4f672cc5d95dd05e20b9417997bf2d4d3aee87e98ad23be3aec93593ef11ea239caea80550766624c96388f329465654c4954a3a56a528a9f7c8e700aa0cac05788f5076623cc15082092f7e5d9413982f11c420a241458e1f212e40b49f7840107ea588a75dc8f511ce5754c4991df2f4a62b496388f300aa) (ReplayFast.packedGroup 6 0x61d4aa4506b99d64bfa77fd339284951f68e5947cb3cf33accf350d1ab0e40cc868598bb23e51a4cc5516f909621148b751f5a3ea406ac5ad1f73169679e6388d0118f25c3ca49958723ee6664cf34e519ca246a2a15cfd32d3a50aacddcc0b11e24d7c6328c792e1e524c77c91f3323e3da480d91c51a3a5a74a349819190e516ccdd91a8a93f46a47aa50d1a3e64f6acc5d69d3315666668088f51a3a347c6898d15260a341c1c29998a8cb204ca6e56ad87664ad27c3d30d326d646680d8fd2b1d363a476d9792b3cf647ccf3547da0363da2b19d1e918f251e4b879632ad775aeca1094a6a82b31e4b109654a10745e49869082ac6747cca499632a163459c60a91e9185251e48f9991f1ed2406c8e28d1d2b0e524c96891d9190e31e43b490b0ac53479496894792c514f6ec8f998b9a3a679ecf38f68a3eb47d48e2542ba856406a9adcd1d1fa6679e8e2901aa3eb3474b00ccf331255e4e6428c8725720b3416297929ffb46dc6488ffc9eab323c7aa51a3a346580290dd21b1a3552d6a5a91f4a53f52d46865407a80e47d2c49d4071a195c3e63f8c94a3d331f48f451d998fa32528ded1bd23b147568ea91d8a3af46f48eb57a5a3aa475a8fdcd5123f547266a891c8b23f354c8fd51cb9aa6472a80dcd53239143d677790f4b4031f54d005447a88e23aaad0c92f2b4161e6827889730f1474626c91d0aaef55dc7664dc59b8a23a2a2cd45911dd64162dc88eea743369c9d0518f9bba378c8c755e7abce23bab13d62711e15ea620d97a8a73f4e7c47956798b7223ba839d07311c9465e8cb88e6a6934d2447a56b3ad6623ba8a8c19b22a141b62d888eea6e346fc9b8516b871e45aa864c19b219146fe7b191beab3b23b445e959cac47588c8369679320a23b4af991aeb20b59e4836962311da16e4af9990520da59e432488ed0bb2520cc5682292035641647888572ac26414ca15679a0da59e4c8f97a511d9647eb3c823d315a23cc150906d3092239cb5e88ecaf4b16e4a1a94a6acf341b4b1187cb2cf223c42dc85bb2f4a67ac47657a5a0da1924bd2991f11d95e96c5688f32df65e94c56841b20da59e4b1188f10b725c3cc4981452c5e52c42d888f305420c34476929f117a239c195805511da5af4b4199e71e224d6c791976703020614060998aae1f13ec27e9019272959e683686492cf2647c4765679a0da59e4271970f253f41b432488ed0bb264bab87c8f3061a08a4c49803b2c4641b4b3c970f222616c4476906d2f4a62b4b1188e700aa0cac27187cb3126176445e929f286a5a0c0a28f4d1e225d9c381869f29624f6c8ba570f8f9616e42dd99eb11d959e6c56906d2b1a239cb5e88eca037563480d88e6a107420cb3c506dac461f2cc5688ed0bb222f42dc906d114e5c3ca0a8eed0cca12fc92a86230c3a51f411e99192ac223c4ac6901b1e02647c32585f51f0e5ab4cdf87ad271a5192a3ed623282a5c347a6570fa0da23b42dc98ad11ce5c3ca3e90d0ae1f41b4b1188ed2e1e239c02a97a52c4660acc4998ad2b1a23c4b1794b110de23c4b8688ed0b7222f42ec81450b763d34a4f8f85093e12f477f94390c46187483593b3292d406e18896230b7262b480d895b05fa16ec8d096110d3e4e8a80dc665203662dcc6a869f29cd51f6a3e94a6a1a308f4ac688f10d8255847c2849f21a24c2cabe506dac4623b42dc85d9312623cc8368665097e4954b62925709da1af43bd94a7248223c4b36803b0bee520c7bc5257ac4641b447685d9097e199492b8f012ea5495ec49962320da62b447982a12d8a08f4c2488ed0bb212fc3329255117a644492b830d05fa46849ec936711e14f662dc85d90f96215c35d93d92de217e42fa92531fd23b42b62c8ed0bb241b425f96230cca495445e991124ae5e9477688f3061a16e43e5982b2d8a23b42dd85d9097e199492a8eed0f6213b494c96c1327e192c2fb97e725a63d347579558ad8b5b140578f01323e192c2fc85f525a61eb473a90f724a63b4475a8eb30d3a45c494395ab0ff15b1662e8a6d239a624c980962320da5b145848b112cf256b4c2397a5315a23ccc1c8b832d0a419c47698bf15ea579cb33970329663ffc2dd99f51aa6106c20a85d9097e22f49f582a1061a40cc6928c9b270e3ab4c49962320da62b447988ed0bb222f49f58efb05420c34c2498dd298e036c04691389d5b2a0464d8c5d14da4734c4993012c4641b4b628b09162259e4ad698472f4a2e0cb42906711da62fc57a95e72cce5c0ca598fff0b7667d46a985d9097e199492a88bd3222495ca8493eb16ae1f2c69288572c5e30844008f331d5a624c9b388f29d5b302c60a8ead18ca31fcc1991eb29263be49aa946725be5824b9d97010d1e17fc2fe87fca70f23c4606803b04525bb460a916719d6444c19293872d263194c1b8cff07662044aca9751305a5ffaaacc69f2ab160e6bd29623305623b425f86651dda62b480d98392c465e94c56901b11da12fc33282a1061a624cb7d97f109da672cbb7971cb0571f2c428886d109d60e647680af1e02647c3259838a0db62b447982a13126239c057906d1f7a4d9c478506d94da4734c49930120da59e4ad6984711e6239c057933f150631744768b57305616c42d28b83244e2c2457a96852e065cecbe894b325ee66d4cd793cb26ce23c29e5d7a52c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bd48e096cf2bae47a4cef8d2511e640cc67f8a8319d651e48f98f6f18ca31e497c970f2352524ccd490d49edf302c60a8c29168629ac7b788e4b35f2a0c6108c0b182a30a44788a6b11ca2d5c90296a318ca48548d4970f2e32606477c969d335e58c2c36ceeb0f1e1af47928705305621bc3c087a91fd9600e47799e13006239447a8e590cca23c4753961b075a12fcc7b8eed0bd208e49ee88f3054222d43e5885725b664bc4268845271261b4a0c96dd1e9a3f94bc5979b0d3a45bc866580398e208e447788f527ba23cc1508c5d0bd2396447288f11dd640cc67f99e1181629ac8e68b431d6647c4473832b20da55bc4758b0926020eb4bd08f8719d62e0cc69944116965fec7b0968515ea4e648e08fff33be459c8f49803193651e48f98f42a2df55bcc284ea7a04608e447a93dd11e622d4195906d200223ac07080df075a5e84753916e9e872d5c6058c151506239c6388c5d11e623d48198cff11e229ac4728c2118524814b518c65242a46a4b8797193032561c6798d1d262a42548028f69335e3d0ac01c8f50f961c14c0186bd0f02224c3d787a91f2e3fbc4368fe49d4f3beca0256cb91d6657cc2e8fbf2a56646c77d8edd2d954bf678d92fcaa8323d48198cff2b0e34748f3946928f252d4aa0569b91da43a4c3a857931225df40428f1b2cd154ee5a189012b5e54ecb4d5365a6ca23aa823d04711d54d961d68055280a07649b25645817241d2a24d31528915d4e54188e7168629ac472975333365914aa55629a1626084b1450b1981623c48b390b12c51455647888f30f3a1a4c42b929d22aa3e3c75393ff20c1637e478879d0faa1f5c766956131bd3a7647a88bd0f9623cc3ce869311ce3a74a64904d1da263ccb6850478306012c8994e499c923984a3856279c8e3924b139470a13b08e484e904729bd465e47288e726f22a045358b4b2106465ace7caf5237e2d0cb369016aa835504a66ccf3262967867d788eea797561c6798d1d262a51f2abec4a520c1662ea4991e71df247cccc5513f91ea40cc67f913f211e47a4b1494792186434462e957ca62b23d467f903326293f1e7e38fc32f3566a694c99a8a5f331e4b87971925f166be90c929927515f467e88ecaa44f135cc97571d8b4a23ba9a0d78126815fc65358a81332e663aaffc8e509ae1934aff5117a9c6445ac0fd81f1d955ffe2f9870d22095d26ba488ecac8b59148dd5839864e60e27bcca8311ce29ac8e68b4323e22394bfd992b1ef2420cb22d9f12c8960b66d68daf2f313e067c096b69dd330549b08ff11dd15a3647696072d1a650a75acc2118164f6460a8c2915062d0c53597111d6a4dd48da4eb5968629ac7b18b4b16c2302c47888e51fe259d48da8e4f1d6960de105822704ed6406c808ecea2a723cc76782092f7e66ac11e823b25ce4c6470f8f81010a454a9ddc8e700aa3c749dd979cad27169447452dfabaa0a8411c95c0a8cf4ddc91b8145287d46ce5a18af31ec62d2c47493711eb646ca9aad55b2cd147ae3868fdcb06708a4ae197b8a367552c9c18b433336552cc459306ad1b517c96b4e6b89b239aac47c5bb311d66a660588f118423214643945b05921da4cd453a9981623c46108b4324323214643945b05921da49d496ab2d1a46ca90dca81184258dc90d52f9ab0e3474c0c92f89fe33084b1e93092e213de68e68b4323e25fecc958f7921054f665a18a8322f22d2c5b088e714d64f64aa5963d1dc23bd47f891b49d5b23b4bbf90430c5e12dc92a538796865b3c85b53d9a2f22d2c53588e516c2552cb1e99f127b1511e6428c8732064ae4166906f076e511a759d1f123ad50eea3797bea23352b43269118b3df2a0c4738b4318163054614908f335a56fccf7967515322a5c76f943b2a113dbe7b7967533de3accadf56a395065a8c47359ef9816305461499eeb3eb12f487a58bfa50e3bbc394914eb0730c0c18055ab865643848005171ab224faacf7d9ef26bd5a8e988921ab3df59d4cf791aaa4372d0c53588e52c12486c7278edf29725a8a759cedf1c9e41da75ad6ab1c9641dab0dc5b111d5486e5a1960922ae64f4a918ef52435575e8cd95d722ae64f477a954a9d5f29ac47288e715023aba90dd3751e41665e535999711c966a69d496ab33514d86ba099b5218e4d82988cb4314d64704b31931111c951ae90e946aa1a323d467f90d0aa9351a4ccc8cf328fa341caa4921b327a586a774d9ad2c514676779919ca16f4c5c7b857e7afce42da997cf8f265d649e7f891aaa6234c447249926a16f2c1c85b88eaa04340847745559aa9251f29d6c7cd27593abe9bc8f20a5a733acb0050b7ac6e42dc75457e7b1163aa294ccff11d2a61d2ccccd1d206666627f4d40723ee40cc68053d9a0ee46d2728ce5130e93cb61188f2caea7666caa591bb1ef33fc477a568db3e25a32b18d1f72c61649e5a18ea9324e46aab36cb5716c223b4aa597353335656e8e6995aa483588c477525791ce2a0c99f9370ad8b4b44b90557d98ca524c63c91d8a61747247e9535ba80e33ccc8f929f26b54f6eac38d2527b55846788976ea38747dc8e150d5ab0e34748e291e728d251e467994b51a0e4352a77c7b129dd512684a8f4328913e1e7c38f62a92f34948e258158e0660529d9d7292ca950aec8f942aa1633214a2d90b0a8fb4254a3e5549ac4a) (ReplayFast.packedGroup 6 0x302c53591cd16863acc8f899e125f2465ca0d91dd11ca23bc4739711260223d4c6e88711612665c9c3939911e208e4610956733be4d8467f903318e2349411e8fd719363054b67937916ae5fc47f899ad19d658a26f8c8f110ae37c27ebc4d70f1e16e4708c5bb2d8152f6a5e8c9b11ea23bc4788e1118423494cf088e530064be4473971126023f5ca5782a1181629ac8e68b431d6647c48cb941b23ba135c9bc87cb10ae40cc67f85b11612665c9c393992ace31c4cc588ef11e21b0435d945f18e2302c7088c211686678497c919714d647348f8941b11ca600c4739711260216c45849997270e559c75991dd273252f464d8d250cca135c9bc8a8117064584cef864d182a4d8457a96972e7e33ac89f598b909e52c4cc58c0b14d647345a18eb323e2678497c91972836477447288ef3006239cb8893011c2223d42d88b09332e4e1c9cc8c212ace52f433284d728de2e0c02590ed0a7661d46388c9b1a4a40cc67f8b5719d63ba2cc5cb572fe2662c8d099bf1706677c9b0991b3375662e6058c2114d647345a191f12836665c9c395671d6647749cc96cf1936239c33288e509ae23d48198cff11e255bc138962717063efccef8ff1321e30549b099ad21d24b44cc58c7918ca319c62e8dbb243566ee5a196cf1842302ccef8ff12bae305463291e918f25c3ccc599bb190952f647788f111ca4be447384d70f1e1af42dc85bb2d81384647288ef25f2239c478885711ea2134c8d88e525f223bc47384d70cca600ccf082a12e22384442694bd1fae52bc6388c2119d64c046058a6b239a2d0c75991f1232e506c8ee937911ea1f2c5ab8b612ae223d42da857f2d9155c658499972fe24e1c9cc95671ffe55c48d088452db955c66108c9b11ea40cc67f8c0b11e255bcab88b832c4e3efcaeb8ff1321e47a463290e928f2424463c91f3292651a49e5591b9be23172a66cc2111ea40cc67f95d71fe24b44a6656c9ad925e7aa5ec3f90542239cb888e11097e3f5ca57866509ae23d43e5946f0096014477e90ed26625274800853b1ba25d548c0917f297a1a74422991a9c23239c47a866509ae1f2c4229704ae2316c447552f991de239497c88f32be623c447a96071e994be6c01929505424be447a88f110ae23bccf088e52e2208f4c6e8e1120aa37c453591cd16863acc60599e11fda2e0c7b091f111ea23bcc018f1b32e616c45848f872ff65a149cc8c5d1ffe4be46388c211696349464d9301206633fcc268af52382677c67590b09dd32d845a199df2cc63ba26f8d5e508a65a32708c0b901c238446f894c6b37766ec87499f11d515c4660588f511de23c4c018f1b32e63084cf08fed170629ac8e68b4323e216c45848f872ff65a14ab38eb31ec24e645a592f91a4a326c1509301065640cc67f88e52ade33ac638984d15ea4704cef8c1526c230a4b1499ad2e222d5cb31584d91ca135c478845b0c9a4064c97988328bd65ce195823932e53c6e47788f111ea1af4472878f25f2135c3d88f3d0f021c1c7a64fed91de16c447554cda9263194ac38c791a3a51a4a66947ca5f331c4c0188e533c223bc97c8fed1e36326c60588f518422e0c53591cd168647c42d88b091f0e5fecb4295671d663d849cc8d25260240cc67f8ceb309a2d0c53591cd16123e1c5a593012ea62d5c5b0584da6c258a485899ef18ba36ee57a902b8b3e40aa78dc8f111ea1f2c2d888bd00aa0cac42b878f09c61af49a98f251e7a16e4c15886f0b763d34a2f942332863b5425e87812f3643d447987a907f24a54b3494391e3618cc0df81c31b764584a2c984d1be2521c9739851302d3fb647a88bd14d647345a18eb31816678497c8b831ec24c04541832b30061f2c8198cff11de47c44728239075a5e8467594c916123e1c5a597fb2d0a4e646388fed11ea1f2c45e8239075a5e84a64990f00aa0cac47888570f1e1af4cbf8ff32da26174caf8239065601547f983ad028623d43e582a11fae4a541a88389069e5c4c6e390e11e620c0cccf82131fee07647a5840b245a38dc14d9223108a5b2ab68c8f30d261bc4cc396d120853fb664d997311e6316c86185a51ffe479457a9479238247cccef916725a2524cac38d1d28fa4c54679946918f231946108f6eb2e74a54cb99000a5f323bc2d888eab00723d43e588ef33c2302c4788a6b239a2d0c75991f111ca3bac72c85e927ba3174c018d250b6230844758b0926023e1c5a597fb23ba31c497c88e71502665c9bc86650b4a408c77684bf202e4e1c57a8c9b31ee30548b393992ace66d45c194411ede3fbc2dc85bb18ca3f0c63c8fed2e1e33ac43694932dba3f94aa0873b190d633e47288e726f22a046108c0b14d63dbc90d8c65242a46a4b87971930324ea477c98cea5f331c46058a6b239a2d0c75991f111ea23c447798030b6223ac5848f872ff647745a599e12602308469293dd11e60fe462e85e9116a39644728eeb0f9640cc67f8b8331a65104b428af52732559c8e08fff2d9e677caeb8c15185261b464d92f9246e3bb425f85b90b764ee47e1889332ae59847a6967521ea31949d28c7919d65c3ca4990d531de62cc410886d2bf94be647288f111de23d472c85e9300667842d888eb288261b464d93dd18ba302c53591cd16863acc8f88b091f0e5fec8ee8b832d0a4e647ff8c711842559c9808b4b31a6)) (q (ReplayFast.packedGroup 6 0x66b4c1798a718ba1a4c3ce968d253a57cc7c298531a023d349748fbf0d32505cb878a812436319cb7594931df233acc4958a794d647345a18eb31816467c5c18f6123e2239447688ef0b4a2bd47b197fb2d0a4e645a599e126022c248e0999b182a4bdccda8b5716c2598c7f899ad305e308425f93792f02107469283f918ca629c02a95d52d5a5baca498ef919d64feac49cc0b11e2561c7f4991f1fa6406c8e28d1d3332344c68a9305242e424cb94570f87660154a7296ad33564b9c7e89318add75bacb8753fb91da302c47893fb21c2561cc498d0119e620348d898b31c8e5a6a8d8d46918e231e29fdcfe9323e3f4c80d91c51a3a66646898d15260a485441a93fb2e5246c2c53cb57168629ac7b18b4b16c2302c8e096631fe231944768a81243648546758f1598163d8c5a591c1333630548e691f12ff65a1497b8b5716c2598c7f899ad18ca5c3c7598f61273266d4c1794931df2308447688f11e2a344c68a9305106a424cc5393fb2e523dccc599587236e51a4c5a4f1598163d8c5a591c1333630548e691f12ff65a1497b8b5716c2598c7f899ad18ca5c3c7598f61273266d4c1794931df2308447688f126b6501c6428c8728b6647c3b487651e2a5aac6388ffca8c729ac8e68b431d66302c8cf8b831ec247c447288ed11de135c2d28af51ec65fecb429399169667849808b092382666c60a92f7336a2d5cb318b610cca0eccbc0841d1a4a105420d83f911e208f435e86bb0d82326c7f8945f1e9a66b4aca88412d66458476a95f32736194c62e8c65272e0cac02a95d521c231c4b5697bf312231e495c8ecf2e1e5c840459669037233aca31935aa72f2d5c5a18a6b1ec62d2c5b08c0b233e2e0ccf0930116124704b318ff111ca23b447795f318ba31948e68eb31ec247c4bfd96852732666c60a92f7336a66b4c17866509ae308425f9379083a3494540921b31ee4854917970f29263be467598efa39a3acc7b091f11ec65fecb42939916964704ccd8c1525ee66d45ab88ed26b6501c6428c8731de647c3b28f1518e24e5c7fecfd31ee63ff48fa54e1abe63d32c17cc7123d14d6e8f3946928f24d6aa61c8f30dea23c43ce8693112e403ca6187d310ae239cc1786bb0d82538439e873f1d0e46e48268e6121dd60be47986f511e21e7434988970fa6215c97658bf91ce12fc33286891e9a3b548f592e7317e3f7c70f982ea33f467c47288f111e623bca5e99e111da3dac9009155055e0aac15695f310ae4cbcbc083b31f224e049738ed300a255f499082df1b7a3efc2dc97cea65f23bc2d888eaaafb23c447995f30d763d328aac8f311da57ccc6f88e7097e199426b88f10f3a1a4c42b95db22aa413c35d86c12ac255f4b2796e51d0e39e47248f8f265e3b44bcf90611fc61d0c27f90f6a4032394cf088ef297a23b48cf8f6b24025754baa520191de16c44755755af0223cc47888572be6637cce395e522aa46941568f9125ce4e04a9f59c791e657cc47885b92ac1455647888f30d26215caed904f1d0e4554b274f6b91e617a4c4c519fa97a5b6447288ef20da23ac47685e933c2467c4738665028a135cbc088f12cf60fe442b88b7097e5d24c4a90471ed608f49738ed5010a3d34b348689338e5d527b5d9e111ca23bca5e96d91ed641b447588ed0bd2467c4738665028a23c4b3d88b7097e625482397491f4a4b6c26b87d30542215c90099e111ca23bca5e96d91ed641b447588ed0bd2467c4738665028a23c4b3d88b7097e62548239749313216949bc8a6b1502405c26b92372f022c2469283f90d7631c4a138c0b14d647345a18eb323e23e1cbfd91dd16964c04ccb938727323084ab38c15336a23b42f4989918ba459c8f488f10d76239c47290231936199425f88b70b4a2bd426b8b5717066184c9798cf0e1a47acbd6978b0a0243b41385427a84e64bc7a68ed50e1a47ac87a923f2f161424b3493a500a2070c8a95201909e16e440885bb31623f0c7a088932f16161c2c5956f2d66480490796271e725d549988634ae475c8c47359c7b38e14ec87950eda8de43b28cfd06d11d65e04b3d82a107f216e42dd88f12baa43848cf905500aa23b4b6c85e90fa6215c45b98b11f86224c77592e71daa021483a8f4d2cd23ec4344917b2872399434c92fc9dd723b445b88f12baa43848cf905500aa0cac2f48eeb10ae572cae094e51f6a51043c08fbf0f5e4f5cbbf950530a6433c25e90f50d1e1164a1c92fd2cd13dae47794bd11e26784472834305423dac200840322d65b641fc83a720da23acbc093eb11d608e4195985d2baa4fa41b197131c4e4d929f5c8eb02865f4ca5788ed0bd2239c9f59023322a1994c889749246e427482381810376416c797966928e2046c04590b4aafb23cc3ae957ca97b52f44764e51ae423944b8c4eaf91ea40cc67f8ceb11e223944739023193631c48f4947923e64de45408c0b168629ac6328c792e1e524cac38d1d0b4a2bd475791a930324ea46799448a97b2e0c47a903319fe52f447990c311e223bcc0192f911ce5c9c472866509ae31c462d8c0b168667848cb8a6b239a47c4a0d902b15ea55b4b0d9301270e2a049bc971111ea1f2cc76938b1d395c4680b916725a23acc8ee93991ffe479464d94931df247ccb4b8c212ace4dc467594cc9be323c46f886c12d1952f65c19803297a) (q (ReplayFast.packedGroup 6 0x467eb5e88e4a7cf51a4b4e91f7323e3f4c80d91c519d66662b19c8f519fe40ccb1959b598e266d447793e711e6467c47288f128c66784735895b25d223d42dd85b9328623b2cdac8ef0b6223aa974d781312623c447388ed2be64ba435d8f4ca5d323b42dc92e89cd74f9c47990c311ca23c462d919f14d647345a18eb323e2302c735841d11de2e0c64d8d251ec216ec61099b516123f3c9f38c5b14d647345a18eb3181623cc8cf88f117063d848f88b091f0e5fecb4293991ffe2d2ccf0978111ca23bca31895b26023084ab38e43332e5b3cccd95d71ede1aec9ec88ec9edf4f9c47990c325a22394478919f1cd6326ca498a811842107447785bb1a4a2e0c3ce8c5b25224a742dc8af51f0a3dbcaf58c6518f2530c675935a9f9f3e1c47a8cff16965fec81996072d0a4f647e793992ace2d647ff8b6123ca575c96894931df247ccc8f8fd32036471468e8ceb2b0d66d62d888eea7b353844774e4391e223bc47695f31e9a390c35d92e8a8c723ccc6f95f311d94f9e9f388e5233e518c3ea88ef0f9623d41fc926b0fa6464447685a515ea340420e8d25170623c442b99e12b2a16c42dd88471e9a23ac584945f1daa57cc25e93012f02317453591cd16863acc6058f6123e23d8cbfd968527322d5c9ec8c1525ee66d44768a8311ce4c44847982f25ce52bc1d98055334e0cac63888f111ca5754a838275335e3b2c7df8363193654fcabc90a70f1e469473b8ea525de61429f3d4630f9623d41fc926b0fa6464447684bf11de199447287d50fae4e542d28af5295e23c4cf095950b6216ec41f8f4d28be47449cd93e72d6664bc8c08ec10ca6326c475919f0836256ccf09909272d627e90a989ea8c7302c8cf841d11de23c4a3188f518422e0c53591cd168647c42d888eb16123e1cbfd96852ace3acc7b09399169667849808cff1a4a23944768b5716c25d4c2f4999d1cb24f7457a944118ba4704c368fff2bae666cb318c9b305e3fc463299072dd6524c47688ef0bd23964478903307f212fc91b92db25ae16ec7e199571e9a43d49d28ceb316643546388c78b20f239c63899aeaea72d0c8cf88f1083a23bca3188f50b6223ac53591cd16123e1c5a58b5716c2302c6108b8323e25fecb4295671d663d849cc99e1260233fc69297531686467c478841d11de518c47a85b111d629ac8e68b091f0e2d2c5ab8b61181630845c191f12ff65a14ab38eb31ec24e64cf09301206633fc69288e5320e37c42d28c9b18ba2bd47ff95d7238260bcb318ff118ca5baca498ef923e6647c7e9901b238a34746759586aea75d4c9b0979b0d7a1b0464d88ed184223c453588e50b4a16e457a994333de3174c179866af3729ac8e68b431d66302c7b091f111e2215c47a85b111d62c247c397fb2d0a4e64610956716962d5c5b0975326c2239c02a88ed117a33fc69288e50b4a213c2dc8af5296216ecca199ef18ba60bcc338c9b0f1e138ca11878105e240949ea97bb0bce643cbcd9913a086644cc28586791da239c63899aea8c7624c47588e511e2467c20e88ed31262c245ab8a6b239a2d0c7598c0b17063d8469288ef12b60fe48f899e126025e041d98f8716965fec5b096852732518c2f488b7313231747ff986711da23bca3185e931262d5c3329749233e23bc47285bb0b723f0ccf085e90cca05141d984bf116e625482385a515ea23c48118c9b09ae64bc91b989918ba5e049808b09083a34945c1841b12b60fe442b990931ee5914776995727123d3487a9669035a565c9fa8209317d619e4739753065601548b3982f30ce08f435e86bb0d825394bdf8c9b2d1a31c457a99af1a02631472c81450b723d34b5690471f8612f487a8ecf2fba50e2c33d5d521c2015419588ed116e17a41d988f110ae16e4aca85bb1f86619c478868924b2629cc2958679e9a4e5476a84bd21ea4b9cc48943930ce59a2beec1c32cd1619ebdf9596ac8b29ac8e68b431d66302c7b091f11f0e5fecb4293991ffe2d2c8e0999b22ce60bc6808c71319d64261d9978100aa4f4caea990901c659149738ecb2f2a54fcc3381552fb9518ec498a6b239a2d0c7598c0b233e2e0c7b08b5728c63de4b42939933c24c045848f8716962d84ba98c1525ee66d4473805506560ecc476841d1a4a23bc4ad83f911e2239461093fb047a1af435d94e5193631c49e78d012f5a65ac7d653cfad1a2bd4cf7982f335e3174af98f4ca7f76784bc0946311ce5754870805506560ecc476919f11de10744ad83f911e2215c47285a5109e16e457a95950b765ab497493fb19361e3c16d84e328461e0417897bf2f764f3ca2f8f4d28423b5477798912cd237b48a653fb96ae467c5c18eb511da2c24cf093011842302cb518c6714d647345a18eb31ec23de4b4293991f0e2d2c5b09753182a4bdccda99ef11ce0154b5697811506107469288ef07f2317490a8ceb2dd660bca498ef926022d5c5a18a6b2382598caea8c2111da23949fd8f15096e4a6474a937326b5624e2d888eead1b169447752e98b76565447888570d2657cc7c2985325d2629e7df970ea8c723bc2d8919f11ca23c44778857083a518c2dd85b923a2326ccf09595109e29ac8e68b431d66302c5c18f6123e223b42d28af51ec65fecb42939916964c0458491c13336305497b99b516ae598c5b093792f0234944ad8c211fe2) (ReplayFast.packedGroup 6 0x559cc4c8c0b11d629ac8e68b091f0e66d4c1f8b4323e25fecb7a88ef033649dca318c212ace23b447a88bd206633fc1d6841d1d662e0c7b0939916ae2d2c5b08c9b2b2223941508eaf00aa56acbd095c9069e0c2c63885a511d22bd4ca593010286537c8e08c1526c233acb31990f071a30a47f88e871e064b448f2949323de561ca038d1d1e8637c4b518c6718f24c527a1d9b5307e066c20e92771d5e56ac477946311d631c453591cd16863acc6058b831ec22c247c391f12ff65bd49cc8c212ace23b447a88bd054223941d697a1069e1694ca5936100aa572418588e90286643ca6f838d1d0e47946758b5716962d8457a91c12602598c7f88c1518523c0c96891ef2066326ca49940711e231747a18ea7299962664798c5b218616947ff95d711d22bd48f39301238233acb3194791fe247cc63290912926561c68e90c311ea66d45ab88ed1706326c4779591181623946f896a3242a4c56a348cf3262a6264a3e4eaf981623ac53591cd16123e1ccda983f168647c4bfd96f511de49dca318c212ace23b447a88bd075a10747598b831ec24e645ab8b4b16c2564447288e726f245c4c8897f11df63b84b1e8ff1182a4d84cd68eaf11da5f4cac8864d325d3abe4748af52602050c823921b1dea23d48198cff19d6326c63396eb2926561c68e982f28f247cc473983f083a2d5c5c188ef11ca37c462e989f19e64c54757947ca8c760fc20e99b524ee29ac8e68b431d66302c5c18f6111d62c247c391f12ff65bd49cc8b5716962d84476819b193623bc47888e51842559c2d288e915ea652c9808143238230549b08ceb10ae598c6148ff11e06518c478983f083a2394cda959111de066c47688eb24ee169447488572b26050c1a183ad12920a8496f97d32672239c33284bf22e264bcc88884d312a4604a568ee1208e565cccc8c5d2bca140cc6d90f305fe416c15a81570355666664d8c0b11d629ac8e68b091f0e66d4c1f8b4323e25fecb7a88e511de3084ab38b8316ae2d2c5b0819b11da1694474930115ea4704b318ff1329630546148f03083a4b7c90d8c672dd6524c473937919d63acc7b0939926c260bca3c8a81242a627c679929f1fd26664a35983f11d62394cda959111de066c47692770b4a23a46758c9b16ae302c5848b8326022bd420e92df24362d0c53591cd1f0e2d2c5b091c12cc63fc46339215313e47c4bfd96f51842559cca58c1518523c0cb75949319e64a7cccc8eb31ec24e649b0982f28f23fa40a183ad12920d0c150933911ce12fc3329895208e64447708ef52fa664bc32998f711e22134b59937915021f4c42285b90b765cf49cd98b12f1648bc449956f2cc2589c8db90e92432487468c9095200a3da463891a2a8d751f463893a928d5518e4798c5b218631948f3909128f2524ca3180552baa5ee4ce39104a8c723cc86188e511e21e74477946318b6215c6758c21307e10745ab88ed1706326c60588e7243658dc26b8665109a37c490a900f2c4e3404ac391f718e25522882d0e1264160fe47b88ed11de60fc38599851e99440647b91012209542e7df950aac435894a9b96212706560aa1bc8ed272323dc9c888f7116e5ffc9be8f4ca7234e443f394371e9966d6cda88f711de23b43e9937d330a3d32770c8e70cca135c770904d28e2636ca1d53ada75a23dac93ca8326216776cee88f09c9366149be8f4cb0ff23dc44b987e9d0f23ac6428c87320662cc166906f03ae07644805101934a44027e3cfc71d99403e47888f30f3a1bd444b8693201e3a1c7248f8ea75346a49d452e3a5c65822b9ec8ed0e165cf47e1567f9506239cb3f9926b04351a4c10989ea637176430f85792635402e47a85b911da1764805514591d623b42ec88bd228a49fcc8898af1e223f54473532591e21a3c9929852a537226494d52e3a2ae4b8acdad9b511da467cb7fc8f10d26229c472879d095223bc32496ff2e1645947c787390b723e12868cc21181623c453588e52e0630548b38c29305e4814a3c8c6521a25baca49519fb36a467cbb288eea33f23b48cf88e7336a23b4b5e88e4a33f23c48cf88f3083a66d447288ef32e65b6447a87cb0b72620ccf55973a33e23cc20e9972a33f467c4774e2ba5a231e4a498ef927cd467ecda919f2ecb16ec2dc8fc30fa622649f988eca1f70eccbd48055065616c4aca88f3054251648b081251e22401cc2f95d521c2616c79190fb301e0824bdf976533564b9c7158e1f1b9e54f48a7519f91ca66d44788faf11e623b4b2388eb10ae467c47382a1237a326c0a286bd286a59e42dd8f4d20a6409434493c311ea614c7df97812e1d46f65c18c7111ca66d44788faf260229ac8e688ed11e6215c8cf88e724d22c247c380550b4a2bd4af396672b5a674c1958a83184243145ab91bd0bb20fe43248c5d18163d84b4293992ace3ffcb818c15185248146328c79285633fc68096d92f020eccaea85b921c263a4ace84dd272a558434498532b2a56d41ae97ad232163a61d98415083649a4473805511e6349462e968321ce3c44aca812330b6401cc2f9523030a63a4a9b919b19d65b149ad542b98f2317447690c514d647345ab91bd18163d84ad699d32d0a4e647ff88e524d22c2469288f12bce599cb81916723d25baca498ef927ce3214643945b25321da4b55973b27c658248f9989f2855)))) (q (q (ReplayFast.packedGroup 6 0x23bc32499b52b2223c420e97d322c20154bc2832b04720a84ab7884b228a107496f514591ea22f4bd09145217a4fa4a95884330a144d6472946311ce549447658918b6223ba708d67923a15f9ea3198ad11dd5f56bea97e6a20b1f4cc9257d594d623944738a8126f246d28e2d91f238a6462cefd9df260246ca9f8d30127e1518eb2388eb11ca23bca3184e311e21e3ccda959110ae1af4b4997d528c623bcb4988f10d7a239442b88eb09c61e3ccda91051292066c0ce92e70766384447395d506560154b3890e127026244bdf8fb5226a4c84c0791a531a25fbc7f5829503ae4a1cce3895b05b6379ace3c19b2baa43841d997a9033a4b9c4a499c7054260e4808830b01162404165914eafab23d4bea87cb033606744768e11117a239c195805525ce4d4c13a97a1321e644c25b94391cee55e2c89d91311e138462dc8e10a20b61044765463ac8e518ace3c19b033a4b9c478885711e623b402a95d52702671c8829670aec35754bb05463b36a2d5c4768a6b239a2d0c7598c0b17063d8464d88ef23e2564447288eb16123e1c5a597fb16c25bd49cc94631a4a679c47a8cff1842559c8158c0b11d629ac8e68b091f0e66d4c1f8b4323e25fecb7a88ef28c6679c47a8c212ace23b46928eb317063d849cc8b5716962d8464d88e5319e0f647e393010b4a2bd4ca591c1182a4d84b318ff1335a60bc6f896a318e2319cb19582f91de518c47899e711ea29ac8e68b431d66302c5c18f6111d62c247c399b5307e47c4bfd96f527323084ab388e52b2223b4c6785a532964d8460a8b5716962d847e3930115ea4704b318ff1335a60bc1ec88bd206633fc6928c9b18ba3194c3396eb09ae1994b59992f1dda6444a4986531df247ccc8f8fd32036471468e969d313e3ad461a8ead186d3ad6b048ea9297262cc6388e2aa05723cc62d90c31be240ac7ff95d711d22bd48f393011d6a5a8c63292152122524c77c952127cd3f1e2d288e8b19f66d4c1f819b11de518c47899e711ea067497398cf2b560a8419588e52ade4b2c4758c0b14d647345848f87168647c4bfd96f51842559c4768d251d662e0c7b0939916ae2d2c5b08c9b0b4a23a457a994b2602470460a93612cc63fc4cd68fc729aa31746f896a318e2319cb1954d591ca66d4477983f11da23aca3199e70336067447888f525ce633c96595ab05420cacab78fc714d647345a18eb318162e0c7b08b091f0e47c4bfd96f527323084ab385a532964d8460a8b5716962d8457a91c111d24c04b318ff1335a60bcae4830b29aa015445e8cff1a4a326cc33917101c2051477d90a91f3206140c183b72f2631c4715563399d658ca7e3c8f111ea215c2dd8ed900aa0cac45e8e972b4e16e4a588f4d1f8e3f0cbd08275097a643c9929850b19f23bccf388f519fe23944738df118ba633acf3c8eb336a60fc476819d033623bc47888e525ce679c479879d2fe25754b3885a511d24e04a9f91a51f495fc653591cd16863acc6058b831ec223ac5848f87336a60fc8f897fb2dea4e64cf38c5b1ffe23cc8618c212ace2d5c5a58b612bae479c472946311de34944768c9b2b22239c9bc84d7325e37c4bf8864d1a023fc44748af518ca4c04848921b2926485477c94692d3a470c1ec93e6a387430c8e1921918e246a2cf3cc0b11d629ac8e68b091f0e66d4c1f8b4323e25fecb7a8c212ace0ecc0cd819d25ce518c6928eb317063d849cc8b5716962d844768949193623bc47282a133ce0f6420d84152c7e5394aea832b00aa0824638967121c25e547da932320f6552c9b085a511d22bd498093812382598cb568fe12a7e3fc495c8ecf234a022c7d28c5d1c5663149e999b302b20554bc6563fb36a60fccf383d9181623ac53591cd16123e1c5a191f12ff65bd4610956728c634947598b831ec24e645ab8b4b16c223b464d88ef2b2223944738a8126f2135cb59992f2fe21694329963d1fe223a457a8c1526c266b4980982f2436319cb7594931df258fc68090331be23bb462e921519d663bab1fcc0b11d629ac8e68b091f0e66d4c1f8b4323e25fecb7a8c212ace2d5c5a58b611706239447393792fe258f460a8ff1335a23b4cf3946311de169457a88e92602486c63396eb1d663d849cc9361305e326ca498ef907b23494c678c5d21864f9c6388c789f4b57cc2dc99dc9c57459cc178c651c55633e60588eb14d647345848f87168647c4bfd96f51842559c5ab8b4b16c22e0c47288e726f25fc4b1e8c151fe266b4476946311de169457a88e926023acc7b0939926c260bc64d8d2518e2633acf3d9b5307e066c0ce92e711d6679caea95aab3cf23bccda983f0336067497388e52596302c4758a6b239a2c247c38b4323e25fecb7a8c212ace518c6928eb317063d849cc8b5716962d844768c9b2b22239c5409379325e5fc4326963d1fe223a457a8c1526c266b4980982f2436319cb7594931df2679ccda983f11da239c477866528c6349458488eb16ae2e0c64d959111e222dc74b95a71f4a58fc4088c5d2c89679ecf38c5d218637c468093e718e231e2cf3d6eb305e524c77c989f33ce40cca5a991f1ed2406c8e28d1d253e33d463893a8b3cf5bacc1794931df2679aa31d83f083a29ac8e68b431d66302c5c18f6111d62c247c391f12ff65bd49cc8b5716962d8464d88ef28c623d467f90331842) (ReplayFast.packedGroup 6 0x4d569aa88e90b4a23ba9aac8f511d63924bc0980f07f266d420a841b2b8657541d98055065608a4b388ecb04ea02149aa58339daa12f438385e71d9643d4c31580f91de603c78ec5a511d1603e477980f0b6223aac07c8f51c92603c78e99b52baa60cc476813f283e3b5c114832b24d2239432485d911e612a48b0972d1e021bccaf48f4991e6229c7a44f1da4d223b42d888eb11ea0cac02a81452d5a66d482b88e50b6223ac78e820b2a4a6504788941f21c24eeaaaccd1d2ab157666808cf51a0e347caec947ca4d3591c477926911ea23ac7249781301e66d4cbb95d52b863494c19967119d642b2934c5a511d1448e1a19084b01f23bcc0788e511ea23b4724912324d2549447999b520ae23ac9a5985b218631c462d8c21218e419c8f08fff23ca2e0c53591cd16123e1cad698472d0a4c044ad841b082a2a0c78b88ef114e5c2cb4a8c0d2ace466c968962d2e06599caf391bb2c722bd483b926b1d4558b6472864911e612a472490c318b63404453970b2d2a58b46328c792e423be4af88c9b083a34949f3580f8b4a23a2c2dc8eb076665040a282f31e22616cc0755f191e623943c486f109c657c48dc5123ac8e392447988ed11de4fcc53591cd168647c45c190c318e266d48638c2118b6340447a88eb16120ecc02a8f872ff66564b4291e11ffe4794891896107a60d241a583d11a4a33ac8568c9b065608a4a7294791f6a5e541ab82511a2630348f995672815448e47999b51c9223b447793f311ea448c47990c318e2316c61099b5218e2d0c53591cd23e22e0c4758b091f0e65648f08fff23ca5fecb428b4b1c9223b447793f311ca1e24cbf86f111d22bd419593012382666c5ab8f3325a259446328c79324e067447a88eb336a3c7410488e900aa392447990c31a025c8477c95eb07e60fdc6759587238a349411584191fe6445ccba55eb91d223ac7248d0111ea66d4af588eb1e3a08244748055045610642098ff332ea556c03f9668abd734948e28ceb2b0d448e20a841b12b658e42d288e8a15b23cc8618c7118b63084cda90c7168629ac8e691f1170623ac5848f8732b247847ff91e52ff65a145a588ed11de4fcc68088e50f1265fc378992711d22bd498091c133362d5c799965125a231948f78c792e42561c8e2563991d6015419582291f6a57549a583b32f02570c87097951d9659c4b1c8245049e093412894d72f3248e4856812303ae448ac93d97f11d623a447a99b506563c741058e492f024e049098ecaaca32e0c477962d2ca25c9cc935117aab60a0488b936ea38b34048fb8e4911ea66d447291c51a3a4d047e895eaa91b0cac11498332b920ecc02a948d041667e29f9c6f50fa6225c9f94f1791de57cc2dd8f16abd74f8c72295eaa72b3e149ca96aea0e741cc7c24e4991ee1f4c4778e4911d93e5e7cb87850f014b8e9718f20adff2d0c4758a6b239a2c247c38b4b1502665ccef507fa8de5eeab08c8eb07664ad4b08907ea107420ccad597591d223accba9463a49e3b3a94cd29928d14fc64758b0927e139466388e50b36b66d4a3196ff11d966d647785b111de3ebc475814511d64c04cda88e528c623b4a929905200e67a467f8c7111d6518cb3c99b511de2394bf388ed2a4a239c478939107b22a0cb498c9b170629ac8e68b091f0e317460585a515ea652c6108c15185250ac9028c64b3d3239c19588eb00aa6434cf48dd52a0d401ec8288eb2602317453591cd16123e1cad691d7181659e4cda88ef17063d84ce9968527323ffc47297e728c623b4a9288e700aa4e4420a841b07920f4c1ec8a832d26326c5ab8d2511ea34041d9907f200e617c95c8c711bea46ecbec8c150b4a38ac57a97a29beb060447a83b315322a5c9ba80ff247208246fa590591d666d447788e528c623b4a9288e70656015432495911e22567cc8299492e5a1374c4d959d117a4a8cbf388f10d762394477946311d666d4476952511ce0cac02a939110ae5a2c34494b130a6410c0cd819d25ce09d2c4dcc0b336a239447797e728c623ac47693910c9259e4a9288e70b4a652c60a8af51e226414b9699492602317453591cd16123e1c5c183d915065a4c64d8b571a0231c4c4d8a992e7630849af8e10acf323bc2d888ef1f5e23bc476967911ea5f9c47888e528c623acc4188bd20161f2c94d885718ba29ac8e68b091f0e56b48eb8c0b17063d84ce996f527323ffca928a832602510464d8d2519d642f483b91bb21b243442d28af49c233194a155679b36a59e447288ef28c623cc47694411c2254947cc8f1125ea4b2c11a823b2ce13e6647583b300aa3e646f78dd52baa56aa708d46311ca239ca9288eca77322642dc93b8acf323bcc569462a88323bc476969391ca518c47599b52b225a4ca1a8f4d09c6510447886bd0f1e59e42dd94230f021ea43d78e1111ce19248b08f11286e500c87d9a00afcf23bc7d788e528c623bc32497e711e666d4ac8841d2fa645847889135312223cc47786492b221074be99161230e5494476518784720a841958f11230e16c447599472052667c1d68dd705ba439c6f797ef1c160fe46f35891b12223ac80080551bde5012800c8e511de66d4a3182a104720cac20e90011bae02ec82490e12dee1924ac897d322c23c4447583ad0286015484d907d20de54047678edd11da23ac1d688e528c6)) (q (ReplayFast.packedGroup 6 0x16e47a48eccaa2716e4b868eccab8f594c43888e50f96571ca899470a96f3be4b3653db99fe4f6a724d4791c914c2ea3c9493261564666759033280e561cc8f91e920363f4ab2fcceb2066597a846ce332e823c0ca3c8c5d23e6430c8465821add6524cba08c7928f26084c8c59c9b39252da8d5d6012355479e86191e69c934b44a4993daa617561ca0391fb23d24c2ac8cd4072c0264629edcceb20664f6a7cbc3a1050609ea764d567261238ccba08ec928f231748f990c31f2d627ea49989f2b0e597e97f8d192cbd3b26b2a95552dd63b22b2fd1f7292e597ab29d65311d93c0e71996552aaa5bac78151c798ba5952885c8a322155ace2d288eeb2e31f4ccb896b31205597eb2f91c71fa5594eb298e4932b60a849aa980f11ce23d4cda88e511de5494836866509ae17a42d29227045223ac2dd85b911d252b41fc83b3028a12fc45b8fc3312a411ca1283df2ff256f4c808f7526da09bc822976ea84b23d445b88e7097e62541d982a1284a0fe447483cb07b23864bfc962aa84b5094bc596cca84b239c25f87b12849594e9aa93f311dd5736ae690db04fe594acadc8f326aa4fcc4775355a6aa656c47788f51c920d0cc6c99b4a12b346484a555598e2574acadd95b301e239c472952511de135c33288f51c924d54aaa99b5283a3b4cb669297234266fc9b98b5733a2636c2a084bf1e4e0ca46388c9b170629ac8e693791502420cad68b432ff65a14cac90c71a0223a457a948f1eb6673ca59990318425c6c8f28f69301e2a0453588e511ce4de47ad998f1d523b84bea4f69acb238cc96894931df247ccc8f8f69203647a467595869da7239c47798bb11de135cb6c99d12b223b4cc9785050a0216e4b5d96c09dc33924cda96811dc15556aef88e5301e239caaa84d711dd5556472980f26aa5554cda88e711e65bfc6388c9b0ce24e2c53591cd26f22a0484195ad15ea46fc7ad8c212186316c86391d71a022e0ca929685339e476ccb78f332f624b4483594931df260b48f9991f1ed2406c8f48ceb2b0d60b6cda822911ca603c4739379150223d4535991726e65894adf9297305a2c1ab7fd80f11ce2394a9388f29d9351e476453dba3e64f6a764d1f31d9141ae97b919b25a2524c77c96592caa31e4a34969d23ee647c8358f68aaab5554b8e88e8aaab603c584999714d6239447393791502420c8e695ad11d64c04b3388f32aaa430c64d8c5b336a431c8eb8d0117065af4b4296ff2bbe476ca598af52c6e4bdc8cd8ebb18e24b44a498ef92cda51a463c965518425962aaac8e511e6603ca9388e6a6ab4d5420e8e48b207640caaa9875050a503ababd7572e6a42daa77d2d11e0751e4a498f02a6ab23bc2d89354b03316c447750bf85ca42fc13a5355a6aa3174724841b082a66d41148c71170629ac8e688e5301e239c9bc8a81210656b4b5e8b432ff65a14cac88ef09ae577c57a8f5b339e52cc4748665218e340447a88eb161258dc98092f723363ffc6108ee12cb25954b758c79303246a45ab8f6ca3a316ec2dc91d0b0335c6477c966d30323d5464d82e529de60b4c3a5355a6aa66d486390c318e22e0c53591cd11ca603c47393791502420cad68e492d7a2d0cbfd968532b223bcaef8af51eb6673ca598c212e364794a938c9b083610544748d0111d62c24b1b93012cb238cc96894931df259b4a348c792cea3b845ab8f6c9dc323d41d999b50452603c47388e516da67c4a5c93832ab63b84bcc8ecf2472636c02580390a82447295bd58723d158de4758b092c6d4d562d888eeacdb5a748fb991f1fa641ae80d906b292d549e47795f30b72549a846d2d1323e524c8468fd2ac6f4c04adf50d9968643648d94f03ab0e501cc8cd1cb23d26462cadc5a511dd3e5e9688ec9b23e524c7b4908dab0e46ae8f4901a9ea73d4c8d58c1721193b1e7638ec91f2d523e18d81cd291d4e866d093a09f0f47347c3995ab32b5744c609994a92f347ca4b50959a3e42528e5cd1d239547a668e9496a5ef305c97b565f9a4a597ac8fcd25323d47ee69291faa38f34948e35741ae8247a2ae9d5d323d13ffe7ff91e8a3cb5d048f2541baba647928f3d5d323cd46fe8df941aaccf599ca0d56bfad7e3c0ab5cd6bf18cd59d6b3a8c66a6a34d4447252e3a5c65ae2988d3112c6d436686c966cab430c54ad0530d9e9a23bacefd0d933bd673ece788e8a63722f498d55df8b4a23babffd7ff11ed5ab6b5688eaa9df53bc47359b9b37223bacc7d98f2bbd5ea61d897a8a1b3420c86c56cfa1062c248dd90d911d65b3c9869370b01f3924c0782a120da23ac47a997f11d23924cda980f2f0250749aa959aa6970cacb665971912622ac4485355a6aa3924c0799b511ca65c49a592b72a9a3c04c02534b91da2394cb8952532e24d2c82b88e8b2e365c42d888eeb2e323ac02a980f11ea3924cda941d26aa0f641e0841508360cac1148fb531a6556c47496692f02570ccb859f587ae0f042f493f333ea618a885c79310aa442a9aad80f1c920a849aa5273a4e64d329aad80f11ea66d49aa8e4907f2576cb2398d311d623a4a0e95c32ce14d569aa85b111dd4d569aa934b8b4a23ba9aad35511ca23a4476952520af23bc47a88ed0bb223ac1d9980f1c9266d4a0e88e50c920a84184905726960cac114985b30965e54b4190a528b14d569aa85b111dd) (q (ReplayFast.packedGroup 6 0x65bc67f90c72ca6326c819930927115ac662e8f3319d63c0cb2c96b125723aec63894eead630154cda8a6b2d62034cb3f596385420c24bc09962b12723bc2d888eaaa5729ac8e6995b168647c457a8f632ff6442c474975b11ee54ac5c1968532b223cc980805518e20cac8618c5b2ca6326c8198c2132de5ec4c498b09238267ec8368f3325a2524c77c948d12b6106ccb58cff23e6647c7e9901b23d233acac3548da18629ac8e6995b168647c47b197fb11ee2e0cb428c211e666564cb78c9b336a594ca468cff1c91571647696530f9666d4ae28fbf2f4261c4bfe81712bda572415796130492091c8c9596bb36a23dcb40965332d658e2be8d5c32f025754be89798a91b4d04bc0948caa5723ac2d888eea0db2e0c98bd3172c79540e477865f0c8a4582badd75b0b4a23babadd65311da23bc2f4988f221666d4bad88f3061223bcb29995b0f9623b445a85e92a06572483688eb2e8623a4b40841b07b20f5472c97f900aa0cacc1d979904ea61c4a588fbf2a563bec2be92632f2a67d42dd8fc2b3eb3b642dd99f52b9d5d6e47686f5112e5d6c477510ba21616944775401a39a2d0c8f890832ff65a1464d91ab2b7e5962885d10b303223ba7f7cceb1fdd442ecda910b19fe5004479941d32b60fe447288e72dda136447488ed097e0a841848ed311d2500447988e72dda23b425f9653117a442c67f995b336a1c1475e881311de16c47ef907311d60b94bcc4ed39da623bc17282f30cca407c1d99799217e5fe46f382492ce25654a48540191ce5bb4472952711d95bb647488e711da12fcb2988bd221633fccad99b511ca5bb447388ed097e594c45e910b19fe1f2c47288ef0cca135c77695f331ee50048d098db1dfa4a5ccdf93a30a7a494c34e869f101e41342dc8ecd1cae213cc158855271a59cc810540191d2656c5a18a6b11ca239c9bc8a8115ea4dc4ab691cd23e2420cbfd88ef28024c0485b8eb323b665bc8858cff11da57ccafb90c318e2308464d99b5218e12fcb2988bd20665e645c199cf2e3647942d896372cb246ac62d907310225a2c6758feea80316c447556ed91e60fe415088ef0cca135c80f83b32dda4684c6d976f0a825ac4c8090730116204ca0082cf0e955bb68858cff076666d4479830905425074cad83f92d02239c47684bf2ca622f4bcc96ed2d9a41cc04597f91bca4ef46e8841b1df615fcb3899b327020144899507381160fe48b8966903865df28d5cf3325a2524c77c965518f251a48d555f791da4fcc4775585a2ae64f477a510b91de16948855789abfe594cbc495852bee1c5438c9072a217442c477981991ee23b4b2985e9311d442e53588e511ce4de4540995b16862bd49b8956d11d247348f890832ff6594c8198eb3336a3084863910b11de407c98090b723b665bc5c199cf332e5c6c719955518e2471cc0c96372712326c8e8969919d661eca53538999d6423280fc5b111d5442e88582a132b60fe447488e711da12fcb2987cb336a2394477866509ae3bb49ee85e931ee41b44758fdf07b2407cbfc85bb0b72194c9c48fc332e221b4c9c91a1299d64e6bcc993930e53f7e47388e511da199425f84d731ee17a4b298eed336a407c2dd85b90ca63f0ccb8982b299e46843bb96cca99f23b44738665097e594c45e88e5299e3f7c8f58f4ca217239447388f311da442c6388c212a4e66d447488f3218e239447390c318b629ac9bc8a8132b62d0c57a9371239a47c484197fb1d66326cb4b85b111dd5a5e80b96971ee2476ca598f332f624b44a498ef92cda51a463c96552cb22e0cb1b510b91e623b49f988eeb32f23945358af52ada656c54088e726f2673cccb88e8a94f47bcc8c5997acb216c4b1b51c7a5a25bac86191c6b0f759d4b758c7930f552dea4994b6b15b29ac472956d315a665aa1aca6b1ec63e1cc56caf50b3a2c228d5d4b5323e3f4c67591aab2b7656c47588ef315a23b498d805511ca1764b2987cb286a16e4a5385a511d20514c1588bd0c92442c27199b504520cacb4198010b763d3478886672aee508c34f917529625e1495391773402208c76351758d3e1f2c2d288e911d6213c3f692a722e94c6e47294352ca616e4a5388e731764c6c7a6904d0e06514acadc5b111dd62b647798ad336a2394cad88ed2a4a239caf38f013009579eaf388ef11ca594c47692f50b7656b42dc99432b2a198c4758f112a4a239ccad82a1336a0c24b9b94b11e3208a49a5832b20de3e7413a841b1b99579eaef88e8ab5b303453591cd11da23bc47292f50cc62c247c395ad23ae2e0c7b088eb2602577c57a95e72cce5a149cc95950cce197c788952511ce594c862995b193666d4675903327722d5cb1d954b261e431c114832b00aa544c62e948104520a84184941d321a5e52a40ccff1e0630849845513aca61f2c2dd88eb11ca57cc95395131e9a20f4420869f2902437c7f256b1850a00e4b5853b98b764ee2b9bd6530f9623944778649336a58bc364973731465a2a7f7ce33181a5a64b5c9820a773178c9dc50a39b4e02e4851595b91de16eccad50dfaca6239481b90df1fdd656e47788ed32b62394a9288e711e657cc2549653336a16e4a898f1d1f0a3b3411e8f491db21e5c3d0832b00aa5bcc78080b921c24bd49c08f110cc6197c333990b3401656eb2388ea9c9333ac75d8e489e93) (ReplayFast.packedGroup 6 0x428a80fc8ef2c4616c447550919d764244a3c949323e6561cc8f91e92147406c7e95477883a51da818d659282b6724b069654a617468419588e7097e5bc28e3c8e709da5eda7e5d33333b9632e8e498cb292d4b7696e8fcaadd7466cb7555559c6655548e3930aa7b74f6c47a5559ac4a55628eccc5b22ce4c2462d88f325a24764a0a9030b31f3d9cc0256ebaaaa5954b75930aa0d3430c84859b195022bcc7b399b120d165ee80e997aa0d32a04473966320d2663ac65cceb25fd5c26bad99b511d2050cbb4970931956066477966b1e994676a2f919d1d995d6ebad822933695d6ebad981911dd5d6ebad90a3203e23bccbf85b111d223ac8e8983316ae01546108145286a29ac8e6995b168647c45c199592ff65a14c3e96530f9623b447284e30b622c24cbf8af523826014a5994b92cc63aa497b99b5218e59647199555117a56446d98db711d623a491c811b1b5e3b7ca1f96ad295a07340e38ec119fe489c9df916d1e222a0c77d8c5d288e41bca43965526a641dcb758c0d236e485cb8c8f551df25a74b2f583391de16c4cbf88e911d60514cda88ed2eb6407c85188ef11ca138cb2987cb0b6265fc47491d111d636cc6db923907f216e42dd916d06120a84ae1983332b65d6ca5c90a3203e23bc5c18b432ca616c45848a6b32fe2bd48e0987d23a223a4475805516ae598c7549435300a3084b2c99b5218e45b462e9655239a47c4cac97fb2d0a52cc97b8e332aaa4b2467f83f931f65bac6388c791b5e30347288ef9323160ce9a9902527a6047cc19516d91da594c47295f3235d4b2647581452d5963ee47288ed09c617a4a81995b31f6594c45a8db31b6e1f2c2d888eb32fe23a491c811b336a50fc9648ec11fea4efc33394b11df637dc8b681af206e4a14ab451d1aeb6428c47788e511da65fc27185b111d223ac47387b1097e474467f81452c21474653591cd32b62d0c8f894352ff62e0cb42987d2ca623b447285b1161265fc57a91c1300a239c8e88c0d2a4e31748b39379150256fcce496eb338236bcc3a995929663aec47595ff18425a6490a8e511df2646280fd0a311da594c47288f311de57cc8d750a3b2b65d6ca5c987d2ca640cc53591cd168647c4cda8c9b218e428c5c188ef203e50d4aef97fb32b223a457a9685315a658c67f999716124704c0294b318425c6c638934132b62d0ca1a987d11da577c57a8a6b16124704c02965327ba57fc62e8a8316ae4c44b2c8ceb14d64734cad8b4323e250d4cac97fb2d0a61f48e0980529663ccc7ff94b92ca640cc47291c72caa524c63c8ef92b0e627cb2f92991ed94d065ab96631d525964675908cb32f16c447758ad91de16c4475501fb36a23bc5c1995b218e326cbad987d2ca640cc53591cd168647c447288e715024de484197fb32b25a1480f95ff18e262b4b8e980529663084b8d9997268229ac47288ed336a23bc473971d11d22e0c9bc8af532b62a04bad84d70cca594c2d8963718e247345a191f121065fecb42987d315a601480f8c212e36431cccb8e3332b252ccae995ff19363b7c8198fef261a31748d58c85190e1d94a38946f028a5ab27f7d0c71fdd4d0667f8ceb21194c3647288ed2be6594cb03930cabff239426b8db71b6623b4cda85a511d2046c91c9466a03f407c47750a391de169447788f311da430cb2990a32bfe0154cad93dd0656316c64d975b30fa40cc53591cd168647c44748af51ec62e0cbfd99592d0a31c49a0895b08363084cb797b132d616c4477596b961265ac8e08cff300a3ccc96894931df247ccc8f8fd3203647a46759586a68331c4cad95ff2eb62e0c53591cd168647c457a8f632ff65a14cac90a311d223cc861965311da23bc9ee832b18b6326cc3e934119fe3084cb795c516124704c028f331c9157fe47785b111d5428e479975b1dbe23b4b2987cb11ca239c47784d7117a57cc85188590c9a167caff8f8f202a3b3422891950a725e22851c8ed2eb623cc47388ef18e2430c851965332b64f746108a6b239a2d0c8f888e526f22a0484197fb18b666d4863987d20662bd4ab693711706677c85b99590b6252cc58497b128015b6eb2988e52342636cb6d93a2a14723bc2d888eaa68366d49a095c9060a5e0409197a92d02570c08d8db31b6e48e4b2982f52146438491f8fe708020d641af8365224e45640db8253048a55cabadd97f2eb55b9eb738274aeb75d6c47688ef308241b4885989300aa54acb29995b11da23bcba1975b11d21f2ccda95c306560c2415098631eea09d49a9910b0656624c02a99b532b654ac474965311da23bcba1906d2b860c2415098631eea09d4a5887cb2fa261cc7df8fe511ca5d6c27198f11d9e3b6cac492532a025d44c5e85bb288a517c24a9420b0c7022cbfc98632ce141b6bad88ef2ca6239447695f3235d624e47785b111d56016cfd9316aa575d6c47788f311ca594c47695f3235d5f46ae195d5268259c4be8575baeb61694477575baeb623dc64d910b2ca6656c8198a6b239a2d0c8f899b511d22bd47b197fb2a562e0ccac9685218e6014c49930132c633fc610996f2c8e2c248e099fb20da5c6cb5888e511de23b4b2995f327123034b038f4ca71331c4885975b11ee66d4a958a6b239a656c5a191f115ea3d8cbfd8b832d0a308447498932602658cb238b09238267ec836971b32b2))))) (q (q (q (ReplayFast.packedGroup 6 0x51849c2533b8bd24cea7e5ceef0a16427a71dce3b1f95398e7318e611ff55e7e25f84e70bce57cc87a913ca0c30abc37892ac9f3f1d5c3d68f9e9f8b0c447e253b1a76241827e2c22929953a5e47388ed097e3a5c82c8fc49f4723b445e8fa32f3d3a5e47388ed097e4164bcf4e358f0e6552ac7c79d2b1d6226c448a6ca5db23c435e92ec9c5b381c7168e35120160a647b88b72fad441e88388f69bef54dc0819064a20f22dc883586991de519ea3394f511d5494611c88b7083a12fcae45129b22a44a2a33c5e9116e519cb1192512eb60234c348df729620ecc47a87db30525f5c38887131e9937de2d28df6b0531f6cbad962330524e9474b884f29b6540447481451d1937de2d888b70bd2588c928975b011a23a40e5811b1bee3ee40bf88e7028a4f4a6fbd623024637dc47a937d0355588eb1192e2a4a30eb4a338fb911ce01542f48db71b6622dc92883ad28ce3ee447380550bd222dc046953907f2107484083ad00aa36dc6d98daf1e02612447481cb0236050c0d5936b30254206840984909c6396447a81230686425cab681d10392512c9a483cf1bf641429a4c8f50686048c1fc83ad26924ff46ff8e0506fe0de47838df9205e4d0c9b48db92ce155b6bc7956d1e9d42061fc808d075a23a40e5811b028655b40d590811bf954e6c209466a4a32394cda965324a24df4a9c841d26f623a4b84817f07220674c068ff4a6f7138c2cd937b20dd37ee6fd8e01205d414682893d2b09317a49bd98490cc649e2c24d05120dd42066db8db31b5e072c08d8143035606fc8409812a8cf3ee4473832b0bd222dca33975b015e6124ac696b70e1e4402c24c5e928ce3ee445b88f130924dac11e975b248260a404688e71b6e36cc6d787d32b4e1694c1894b111d2046caca9813035560a60e59828b093519cbad830d1f72239c057832b0bd222dcc24965b0e1e4402a33cfb911ce17a445b823928ce3ee44738f95065608e41d680550bd222dc9bb88e50bd24944b2993ad330a1c2ca1e927527da37cc83788e92b3e05fc1c89118a8cf66d4c4e98490e1e44029bbcf9504720cac057943d22013ee67dc88e509ae66d49bb88e9023605fca3355c985fe57248d08fa6a6fb1f34c184fb98bd222dc7dc866526fa17a472c988ea6fb4df493c88e92f7a588c04687db30625e3cb4497489f73594c7dc85e9116e4de43e99830a6f34de4b299623011a5e3c2f4866511ea55b4bff81230e1a1c2cba4968924de23a2ab6c3bf079e4e92bffc8b722014df6a569160a6f322dc47a96532c46023409185e91f724de47a7926b30624e941ef937d2ffe3d329bcd8692f1d6116a80885710b261149d3512b91e2303486397c523c150c6c388dc328613ee60e58fb911d1606e8f897fb3256606cc9b58cbad3a47dc8fd98cb1fa537f66fe8df71c0a0e241c3912aa5db23cc3c392ecaf9b2a044738b43300a552c8dd99f1b3e25f32976c8f10d264bb2af6d65311d200d40e588f51b7e372408c9289019d3f462839136ab8723a40e59501308a48f2b1dcf63255658ec5a195c323814a3e057951aa6d716c44775137806a44da9abc0f1006a072c9c9936926ae4daa88dd0d311d2072c88d94f2a1c302bc1869168ab87588c583519391d22404a718395232540f676c9722a74f23c447491111eea046c9d3903d03694fa6479830d273d588eb1188eea49f493c2d888eea49f5d6c92799b511d6448c477524fa49e23ac2d888eea49f23bc927975b336a08c4caf832b0b4a4214c3293e911d20d3c1a895c32ce243847658f91251e3f4491c95eca49f493c477937927e623b29bccb8314d647349718b4323e2239447393791502420cbfd96851842493c477975b0b4a2bd4ab699df2e3666d467588e9075a6564cb784d7218633fc1189653206623b4a93866519365324b1b9659212a479ca3c91f32146239c25f86652ca622f43e588e509ae5d6ccda96cd23425b6cb6e85791d09428e62d903120d2524cac390a325fe51a46388c789d0b20ec742977ca993594c45e87cb11ca21c4a6495c720fe5b72927d75b336a08c447788f306120a849279011017602e482498d8a49f594c92787cd11de23cc79682a1336a0c24bad823111ca239cb59975b11e6493c47396530f9a23bc79688e511da19944229704ad670bfc8d088ed0cca2114b6e524fa49e23cc15099b506125d6c118997f11d20e44ae190112d66426a927cceb2ca64b8c3e588ef11e63cb415099b50612317467f975b04622e0c8198a6b239a2d0c8f888e511ce2a049bc908332b25fecb4288ed0cca3084cb790c72e3a23a457a924f260255b4c02971b1e6661d4bad88e511de239c33296530f962114b82587599360bfc8d08c71337e5b74ba08b5730ea592c438947925a22c24b1b91f329263db48189587242a5562796d75b336a239478084e31e595ace05c9048a5c723bc2d8975b25c65acc20e99b511d6169484288e9069e0d44ae088e711ca5af447651cbab0e472ab59c8e50c925acc47984a9114e57c4b8588ecad6716c4971975b083a5d6cb5988eb336a4b8cbb48351069e23b4acd931aad675acc47455c1b36a5d6c11595c12f72553c909559b8542566a971c8ef11ee178cc4796529c9f582472792e2a12b5964b06ce332c1a5afa9b1d1e526c6506a88dc9432235472e8e592ff2129428e8e59095a12a) (ReplayFast.packedGroup 6 0xfe48a6933b110622149f495e111d200eca8796e12512033c6f58e2903f20bdc1ec96691c625ba49d28e09328a540442b93c6abc31694477533ba7e65d6c99d81cb11d14cee2d288eeaf6f5edc47988ed0dea4cec477576d98e2430cb2057b791de5edc37a933b11d95ede47790bb27e65d6c1fc82a1011a5edcbb699b1273e57840e59897220a4fccbad90bb07f20234af0989703960a84bdb976d3362550c01d98c92819441647886bd220a569c47594b100aa4b847c4832b31c600bc01a8ecf2f823834bbd58e3aeb602bc06752e1a8ce23b2af0c8ef0b4a23a2ba3d3a52e8d5db69f9830d2eb55fe6478808d07f2072c9d298973362550cbfc803b1d9e4a24bb680ceaf6f5edc47758c991de519c476540da81a6322b1ec8f3011a58f28c2d18523023bec25c95e125c153c647394f111d94fce47793f311e623b42f488b733cb225c3e999e4a7e766d49f988ef2f6e4fcc47388ed11de19942f488b7083a5bec18682a104723c0485798e33222494477e870d0e165b5abdbc8ed0bd222dc38297b69ce7239c47684b31ce646029f9d9b511de627447993f311d966c6cd8914cac4358848d457b791ce13b4bdb4da39b463694121994ea70b4e949c25463a8c623a285dd01f25c553aea758f909f3766d46d08da701663e6ac7ed81111d1543ea8798fcaf6f23b447399112f6d61de1fc82a1267223b290ad21530ed527e4798c5b2186527ac08c8ef20834104c0888eaa66b052405a9334aa5f0e3ca97513d819e150489e5987815e659a820d04111da661cb1181cb21761c2437887070eea1df438188f3011a0c34ce5904121761bc4cc388f3313a23dace5c8e73176672c33291610a0e44dc93688f311ee1074cc3918d295e615cb6b9170b0af23dc47983f9011a10740e5949d274a02ccc2b5161a2c23954a2f50bba08223dc20e88ed330e42eccbf9781068665dca3a88f110ae3bfc05794732f523e447f394af0802537c75e8fbf30b9537ea6f9781330e51cc7c897a9015e65dc478841d068651d41d481cb24521e3c3c3922b11e602348b583f921c24fdc7839249278a602c1c69124a9bf1e048d0823900aa537c808838d2b4165fe85d88f532fe48cc79e998711da410447b88e731761ec493d86652a8e141c8139160a4f7672ca3788bd083a588c0e58239258e0eb493d86bf28ea5c5c7d1527b8f0248a43c388f3011a5b8415083f92c6a4fdc93d82e72ef64a2293dd27b243e3b3c76f91c6a46723b4cbf88e70f62672ca3788f5208223dc20e99872c46072c478823107220c4401d923321360d3c1a898a9209259c49448ed5010240d4c0a998d019e377c9d34eff91ee23b447387b10cca12fc3c0878711e65b6415083f92b223bfacbfd987039602bccbf998728e602bc82088f7083a072c0a18e5305aa3e44c5482a10232215ca3a88f31cc2546ccaf92390b4a4482729d041330e23d479e80af11da22f447b8e5325066174caf8239065601542d294771f7e215c7f9909f02361e1ccc392830396050c76f817f2242446c730910f0eee630c821509f9f12427caf990711f463b34a2f8f2321ae15f497d509f90ae657ccc39283015e427ca3980af11ee10740e58143030600d49c993572242020482781a12939427e0e58ecf1f12021c35e909e9ca7661c47b989d11e565fe47883110076546ccbf9462a177661c78084ed09c6239c85d998709da239ca39904111ee23b4cbb8e5311ee1074aea99d09ca7394c47950bba17613bc27888f524b623b445e998709da239ca3984e30efe1dcc780904111ee072c8128ed70afa3e4411c97a122e6215cc2188bd0efe1dcc3bc99872506630c9298e65083a493c47784ed28ee239ac21c8f327d202341869843250e4d4285dc1cb028623c485d8391062200eca36913b247256047675351a6a24432bd0c3ad2f4141064769041330e23b4c6988e7313a6102820d3f311e5634ec6988ed116e1c14cc3962303961ec4c7184ed1df66104820841d21923a4473e99c1310e23cc18682a122fa5d241ef834f274a4a249c2850f1f6e5f1aba4d8d30f6213b44769841083a6704cc398872c46410447982a1061a45f494385e90cca5d247488e8b116e638c73e85c133726444382947533261e04aa3878d2886196c32e9207241a3d0479f93c10f9a224c7769714b10f621c7af59c187f20f144798f5fa8ea3d7ac69c8ed0bd222dcc6988e733821ec433292dcb1a723c4cc383110076072c057951b31a6518e0e5814311e2518c08d90e4a8c723c485d9462b30f66d4477984111d966d620e924e9ca71dfc3b994a51ca666d4869998711de13b427788e7336a440c45b94af083a23c442b989d117a23d41a18fe723220aac156819b2ec2438c475859b11d1661e3bf8773294a394c88188ef09de13b447399b511e2215ccc384fb21a61a4c94e87791e0208e4c4e9337276e414c2dc9576a76f23d49db8f8f0b72542cbe797791f7e072ca7295fb11d5542e76f85b92632542cbe74f8f9f1e54a47685191a322413c82992ecb05323dc3e99828a677225c45b933aab872164ae14f7791e63ddccb454f9a9f23874c8e4e3191e60ff40d88e31229966c670e939eac7b4e149cf55bbab76418abe6d62316862a04cca92ab2f9a58f498099b0b3e358f4aa599f123694b764768705097e4b72730d0d3007662929c2d14d2606)) (q (ReplayFast.packedGroup 6 0xec11491131f36565480f81cb011a43fc82781ab1bca3b3c2d885a52d0e23aa87fd59121fd550e478975b11e6023418e81f7053e550cc3593f3249961a66d588f330d223b26d5d75b203e072c4788dab11d63ddc8be92c72eb53dde47982a1203e3ddcbad88f1248e06746d588eb11e65b846d283f92b2a072c046831d00764534cd8928926fe033c99595e29eef407c47983f92eb653147788dab11d65b844788da52b2a072c046831d00763ddc9cf914d336238c48c792871d9e3b6cc7f96fd21f2576c935959911ea1fdc1aa882723fa4074cea810905a15bf6bad88f3203e02340e588f11b4a5b8401d831d07f23ddccd8918f1d9e36ac4758e31298a5bf4aca96812512106c06781091c12464c0ad97f89eef0a844794dab8b6223ba8bec8f3011a0fe492393a4a93b23cc04683f905420c34cd85841b08223b26d1cefb0b96411a898ccff2dd559062d281cb11d1672675492d133925904a5b56878396060cb4352cf833a4b3c055808507f266c4898552fb36a0c54a9753a1883a66d49d08da2a06b40d4cda4da3883a66d415083f91b46527281ac0b320694e169c2917c9b4b36946d58f76a4e749ccc8f91fab39b1e1cce65169a95a144c8b455edabda3b3aaaad5552c7a4232b75d6eb2c7a3c0abcfc6f72f3d61ae9cf986aa0c34184a444df79bee594a8ced3f92339668ecd19652ac87590ccda57abaf5666d2ad9d5b329f223da913d22711dd677ecef91baa49b0fe492688f6aa5f104ca975869b0d223dac4ed89d33694fa69f499b4a8af2154a2b58cbb19658f4b365281a50266d6cda975ab3135feccac9988a25344a489652e39bb20aac4778fb3053e23cc97192349bb33764150957e9bb355fccedc2eb33b60ba46ec92e311de493c05a90fd2f664b8c175924f015e239c87e84bf11e63e7c47792892c6a3c0486c85bb2da55ece47897b32092421486c57b3a49e02bc477928917063c0486c88e71502630480f8b4323e231c462d88f32186308489597b111e2431c60688bd2f66630480f8b4323e223c4863912b181a5e049808cff1c92466cab396852ff645e4c9b8af50b3a2c22bd9c8e915e65ecc8bc90152ff6436cb4295670b3a466c58492d11ece3f4ca5a57b39502630480f8b4323e231c462d88f32186308489597b111e2431c6068ed715e645e4bfd96852ace466c968949323da52d4bb6965526122a04579917911d22d0c47398e1117a12fc33297b327b65c041d991b32b9a29b4c0295f328e23d9c766846f16113f4ec028e2f9c5e5db2a5ad49323da40cca5a991f1fa6472496991e89ddb5ecc76856d39dae23bcb1196072da6517cc9794ad1dda22f425f923121ea62dc34988570f964f2482783c3034a5c7c3fd88232a3e23a47019260a7934f449e488e90c8649c2c5bc7cb1ec943662d888eaa1fb0bac47790fd0b4a23a2b10d6ab256f47cc8cd991f25a23f4ca4992b723915d7e47895f32ebd486690c8edb2c414ece68088f518b623cc675958723ee647c7e991c923d2525c6898d15260a4bfc1c293b32ed943f6927928911ea5e0487e88eaa3772c1c47591bb21b14cd68f9991f23d249ce8e48fd2ac6b0bacabf82ab249e066c944557f91de4b8cc144e1383363e42971c2af2e9d5da6bb4926b11de4b8c37c97691c2608c418898112afe239cb1a82ad24e60d44c5488f525124cd496398b71f8a51bc475869f2a2958d693596352fad4b8e47982a1054a58d4beb5769aed223ac2d888eeb1cb2c24475962331c93c1658488eb2c462d0c782501fa03e4b8ab29d0332ca547268e4963d20354106b1e88ef2082169447451cbac7a472aa33c8b711ed4246b1e9090a7b758f49ed54b7ac7a52daaecd63d2bb1647eb1e991e9d9358f47645821ac7a6082724d63d1c916466b1e9918aa9358f4aa459d1ac7a6742c3cd87911ed576eb1e95dab0d761ac47b56d9ac7a5b62a6bd63d29ad4a56b1e9294ab6756cc47b543da87a23daa4ed63d29394636b1e918c9fcf58f47f3518bac7a462ab1ac8b711ed679638588f6a7e7267c47b58d98e1a23da7cdc7d311ed43e6b1e90f8a08323dc20e88ef20823e6c82498d8af6f5954bb64e9391ee17cc3808e92ac7b23bcb1e85a511d158f6b1e97b711de23b42f488b727e6679447982a12c6a0fe4bad830d011a4534cd8939f28ce5b842dd81cb258e412cb748f01015e02cc944814511ce4b9c2dc8ed91c1e3d348c28f13097239fc714946107b23f0cae44e2991da22dc9f9975b11de17a4cf288f328ce58d41fc830d011a0a84cd8904b2dd202bc47396e125123b647a68f131df63c040a292791c524e7c94395e111e2215c3e981cb1d9e48e476d80352d4a411c89088832cf64fd491888f51cd2494ab1ece2911d55ba6bdb88ef11da17a445b93f333ca23cc150963507f25d6c186808d229a66c49cf94672bc223c442b87d303965bec1ec96e92c7a5184441913111ce489c28985110a1e40647ee8f4ca0973c4433288e7065602bc02a904aac6b23bcb1185b111d5578647795e10bd223b2af0d3f32eb6407c9f9975b2bc2225c18895b32c6a543c827933b0b6223ba99dc8eb11da4fccbad97b72b1a239c11488f305424cec18888ef0b4a23a401d9897258e4a24bc88f7d227a636aaf0c7d32bc2224445b88ec9c5316c447755e184524fccbad86f511e60234bdb82af0622) (q (ReplayFast.packedGroup 6 0x107411c88ed1f2242bcbbb90f91fce4ce48d083250652239cac8819d2ce21004c8a91710cca3b64105932729c6416c9438efd1e02139c27594e724da65548298e971cf2519473190472b75398635e8e60a8cb56441d99781251a42bc47391a1097e45c4a329128aaab4c24aaa5731ab1e5cc2a5bd76d296d47968f29741218663aa7ffcc5d18e23ffa7edd1c11fb63d9ac59d47929b154ce5a18ef52a6566decdb88e90b4a23bab94d7293166595a978d8bd1e9944be47a820b225d36aeaca85a5224166decdb8dab2eb623cc18688ef05422e0c97888eb16123c14b119301168602340e583f927d252748a699d132ce08f435e8fbd0d761b0464d8a81332a4b1cbfd99892d0a4c7c6d599672eb623cccdb82a11f7a239c47788ed0cca66dc47988ef1b56659c36086bb2eb6215c97888eb2c460a849f4928733a21f2c71888ed28be64f476d903317063c145a18b091f7a2a04cca97fb2d0a66249638c2111ce1af464d83f9039602346758c5d1e5223bc47684b91e993ca692a8f2907a60f24b3892471c16302cab395950b4a5a1cca58ef126121fdcb75882919fe5f8cc4a83b306e94c7ec97974716ae0f4cb3892471c16302c98f592f91d623d41d9975b258e588c0e5808d2dc223bc18688ed11ce5d6c332945f097e16e47a694e71daa64bc7658fd11c1643dc8d08dc29e5359a40d68f2925f938c697888eb2eb636accb388f3336e0a847de88e72c460fe4186808d229a52740e588ef2e8e23b4ac886651c6236accb38c21336e2e0cbad92f111d6588ca4e8ef516862c2447982a11f7a2a04cca81cb16ae4aacaa592c7011a0fe4186914d2e8e491c60593091e0a5fecb4295672b2223b43e590333312239c35e8c9b0d821aec9f4928719d6215c4778c5d2b2e06ac778811b117a3e8c3fb99111e265ca440591309c6312fc92a5967b36e23cc15092f111d6588c9f4928707f25d6c186808d229a52740e58dab10ae23bcaca996711ce38c43e5962f0b4a4b1c6d1974711da5644b3886651db23d3425e92552b2e06ac77888bd0fee20047894e31b36e2e0c9788f0511d6588c5a18b0932ce2a04cca97fb2d0a6564473959511e623bcce88dab10ae16e415093e9250e0fe4bad830d011a4534a4e81cb260223d47188ed91b4a38347078e0b29ce302c4768b5727321994ca482f305c6326c98f8dad1b5e50c2ca4c8eb2c46106c20a975b0396652447a975b11d6072c6d68daf006a033cb8e8dcb1b82041c6e48dc52332077c84395b7074666aaca4d74707926524816978f1d9e37ac06791692cdd38c647a99672b2a66dcce8841b082a23cc15092f111d6588c1fc975b061a02348a6949d27d2072cb7092892e3a4b1c1d996712cd24e94718974728c257b401a8e072332033c0ef97971e8d368ea5888eb2c463b6c6d1968730be23b47788f110fee1ffc92984b31cda45fcac886312cd150c61d99430a63f588c5a199952556340447983f92eb6023462e8ef52e8e552c1e485a522ce40b457a978f263e3d9c75d966318e26722cb3d9b711e60a8497888eb2c460fe4bad830d011a4534a4e81cb015e659cba394e51b5666dc47992f111d65d6cb1196e105424fa418692cf2ec6575447a54e5a58e59c2bb1d75b2c5e52c496392e72ec65392ce8d9b711e60a8497888eb2c465d6c18696e133a2239c9679642b3a366dc97888eb2c465d6c93699b711e60a8497888eb2c464fa41fc975b2dc223bc6d592c733a223d479e8f4d1daa590c7658e0f21f223b4ac899b717064bc4475962316864c0447988ef0b4a5b0c57a8b0915023d9cc0284bf33a223d445e903319fe3c14cac97fb2d0a65bc61091930b765d6cb708ceb25de3b24c9f923aa4db23cc15093e907f2072c04688ef061a3c0426b84ed24da4e1495f8e0d2ce13cf676c8f3d1c2d48ee3d894f09d9323cc150975b061a326c70b93591b4a46846058e7318e2542476459d1a5e223acbad92c7336e2e0cb118b431e0a23cc47785a52d866564bfd968532de3084aca919315ea16e42dd949d05424fa41fc9301161233ac6d58c5d2bb66744ac8994b2476491c7068e0f2baa23b45ab971b1e66302cafc9877150266fc25f8c7126125844a788e7332223d9cb94942326e6598cb2a8c9b1d525824c10519391de199447652f18b6223baa6cd4d9266966de47688ef0b7216eccdb5797af2e4bc48c94dab9b565d6c0e588f3011a23c418e803b1f3643fc8a188ef30d2033c05a88ed220e4b8cc3c586991e65d6c478803b30d236ac477831d2f22444c96a936711e636acc3490ff2f2223bca47975b11e2450c7cd80b505d661e488388eca6cf4d9c476982931b650f2a47d8412eb623c4a4793b5016a02fcc1d832929760a7c6ec88eca76b5d6cc2093b5305223b2c1dc8f1063a00ec88992f12f2e407c0e5983b28264454b268f7d07fa5972c1dd36f07fa60eabc8c22911e1450ebad8dab21fe61a48a1984111dd450e6d48da7203e072c479808d11e20c7401d8229054602cc88991431c625e440678ddf1c4a0ca47ba8ecf2826041cb26c3952c9943fe6d588f32eb63e6cc3481cb011a23c418e803b21fe36846d38dd71bb6374c47788ed019e61048838f812b664b54c6d50ffab2236acbad90ff0232550c76592c729ea23aa87fcdab11de43fcba7982911d943fe6d5986911de23ccbad88f1063a) (ReplayFast.packedGroup 6 0x12fc3328edd1b6a36ccca5892f1e024a04a418e7521ee4ce496a8507322253748a094291da2434c74c594b99d65d6c0e5808711da66dc947972719363c7c6808c7126ea516c76e8dad30fe6554605929d27324dccbd89479266a561ca4992d122ce64ecca59083252229b29cad39514d94d66c9d9090adf75d6c04398971f224b1c2d888eaadb366dc9478693336e4a3cb938f1f11ea5b640ce95912eb60c341508087312e072c47684bf0cca3b74b7d8e1726b24cf47809281290650748d08e7521ee4ce428398e732225374a7890d31da23a6c38b96e2a9434c24968949327655d1eb11917111d54a3ecdb928f11ea3404ba3904f11da528480f8b4311e2526454098c123e24e0c5ab992b11da12fc332928f11ea3404ba3975b0396021c60697c5336e0c4401d8c7128b636b4b4083f9170633ac62d968527323084bd890c70452559c8cd92d123de62ec06794291e024b8ca2b952731ee326ca499587266a344c68a93052c4a20d4a38853b1cea51bcc6d87b32bf23ed4917841b05023b8aa50d489294162ee1148dad2eb6041408098bb1936524cac393351bee106c19492872ee540d67c890351d955d1ebad88f10622407c0e58087007636d46d682292e8e5d6c610912b11e208a4863831119d6407c5a19499150263048f881cb010e4e0c01d8c0d26ea516c76e88ed16ae199425f992b1f365a045c196852c8e3b64155941d18b661fc780931714da4504841810502064aacc5d90f72a96326cafc90910836668aba3cde32cd25d1c9e888ed019e5e0c0dc8f9b25c64a24b4095db0416106c1718f9722914c5ecdb95f31e9961fe11499b72eb60c4401d968f227a549cc6d82fcac8f59c4963964711d53e6ecdb8f9b30fd4a3e2d28f1f11e25264473975b1e3e23c401d81cb06224a3c78f88f1218e30848958c0d24da3c14475962316865b0cbfd8b832d0a559c8f2903319d62bd4638930128b636d46d68b09336e2a047b399fb262e4c2471992d123de47a478f88f1336e5d6c188803b0396021c6da8db311da62eca9394c4a3d3326ca49940724e647a4b00976d2cea54ccb4c5499aeb600ec0e58311251d531696a91409e3f66dcb038f1eb2a366dcbad995129893c7e78f85a511d15be686196f89e3f3c7c7a6975b24da23ac963962303964c04cdb949917063084349885720661f2cb278ceb1c723b5471f8b431e0a2c242d2959515ea5b0cbfd96852e0223b4cdb972723815c064738a83015e3d9cc0288ed28be650c67f97010f0e1af437f84ef2c32467479293531cc25eecc15886f2dc2046462d91211e6662248f79919235a1274a2b950322ba3aac48151ad91d6239c02a832b26023084b118b09235a5de4b2c94152d5648e490a97bf2c1208a460557bb9daa4b9ccdb926d11d6239c02a832b2eb602bc42b87cb1c7238fc35e86ff09de58649a997bb2f7e5d9c78884bd2be622f4a1090f52af24bbcbda8e70b11323acb118b09311241a2b80c8e711d64c0476a9623336e5d6c64d933d28f2316c99a97012811650eaea97811d955c0679988eb2c462c248349889b11240c28e0cf4d336e52645c1926d11d64c04b118b430b4a5b0c57a8b0923822a047b398051e0a5fecb428f1f2eb630848198ceb193651e4b8096e12f02316c67f8f33266a561ca4990c318e24b42b80c6651e9a12e471c945f09ce56542d2975b24da23ac9639623039666dca4c869310ae1f2c76a8f911d964b9cb808c5b07f2023418699432aa65a94a6281ab25d6495437b88bd2b2e5bdcae457019e9a49b44758ceb1e3e326ca3c8e3928be2e0c980962316861694b618af5161247045408f67300a3c14bfd968518423ccc5c1903319d649b44759623336e31c486186f72be622f496898e114da524ca03927323d25804bb690312c6e6444b8056f787a65bdaca1c72b0e3648c28e0cf4d336e52645c1926d1e0a23acb118b430b4a5b0cbfd968515ea3c7cbad92c7260230848198ceb1c723b5458488ed28be47047a699b71c7238fcca151c194da4704c02950d2e4e66daa86cc9b2b1a51e4605933d18b63ccca868ecb2baa31c467f90c329b15436799930909ce49b447599b72f0233fc99a9587292641a445e950d2caa6444a84533dadc24cf278fd26d11d6588c9808f4d336e2e0c71c8b4316123c7c2d28af52d8623b4c02945f23823f6caf78a6c9e3f23b45ab926d11d6588c5a18f0517063c7cb4297fb0b4a5b0a78fcb83184249b4c728f1f32de5c6c82f8c0b218e479282fcc212e363d34cdb905f170649b4c728f1f32de23ac9808ed52c462d0c584975b2612479cb5f930722ce561462d8ea905425b84b3185a515ea3d9c9f88a83150229b4b359934a93352647495889abe646b28f2cc7123c93e1e579939d11d266547c3993731122a0a983ce3323cd593e3e599b71046593a848d3092caa3ccc848575f961266dcb618f872ebe29b2c44d889260d593e44f964ea4db16c447758d59dfa6354943d2e3215d416e2d888eea98b0fe4a6254e399d634049d9958726124cd4c8b9804a2e316c447759158b6223ba897d12f2ce14a2e47886bd251666dac59c0f1021662eabdbcc5b2f6d5d5e5a1975711d94c3e9cc930f26125afca0d98b2b2ef5ae496894b6ae7323a408d97389fcf23a47f3997711e13f9e474814307665e04b11885711de65dca9792c73022)))) (q (q (ReplayFast.packedGroup 6 0x23d42d288e90076072c18888ed336e62f47a696bb11ea62f4cdb87cb0b7223b42dd919d109e1ddc7a6905b11d65904bad85a511d200ec0e583112e8e606425c97b521560b9cb78949b30e55aee47395f32155517ea2f96baaa035d6c01d95012b8659248885845b08242ecba3975b1daa067404083110452169447481cb308a36a4a58905b11d60ecc97888f49b531694474975b0622610485d8081007602cc0e580cf2d0236a46d08da7206a3e440ce88ed30fe08a4473832b01aa035cbd596e707e64e92bd5c22906565eac079827508364dba91fd23f303d5906bad85a52c8223a4aca9738a933595461093089d77430c75d5747ae8e16944745489835625240da574791da5d1ca4488e7293223c478f88f5246a5d6c077832b251e435c963809532854a3e638974729124a3c473949911e23c7c91a951b18b65f046058b43150663048f897a517063d849c1945b1dba66dc58395d12ff65a149cc97b11ea22c1ccdb974711ce4a3ca4c88f1246a546c42b8b832eb603bc04381cb2b1e2a0c9ba948b14da5de48dd97db1cc2308464d974711ce4a3ca4c8c0b28b631c462d948917062a0cc608b4323e25744bfd968522ce4b44bd28f6127325ec44788f1f292647b4a714f5195ea3d9c7a895f331be3084c929567193633aca3c94a129c667eca4992e52e0d3d465838af51ece31c462d945b168663048f897a517063d84ae897fb2d0a4e64bd899b710ae5d6c0e5937514da5de48dd8e6122ce326c61092d1292647b4a71548bb36e23c434995f329161aec7a857c1aeb65d1c473949911e23c7c47a948911d65e049638f912baa5f02a8dd75b2e8e239c0778087293223c40e599b7246a563ca44830d0542546c7de90d3294948d6057975aa51f588c2d888eaa91366dca44928f24695d1ecdb9747291248d4947cfb311d95556b8d9554ae8f5d1c47699b7251e2e0cbad8b432706072cbd3894907ee0fe4b4780af1e024b8c54098c123e25e9484195f323b663048f88b573255476eb4291db2dca2d5c9558c21336e5c9c5c193832a962d0c54098c123e2316c6758c9b1e3e3404638945b2e363ccc96894932b0e625cbad8087336e5c9c64d8f1f1a0231c4a2d8dad218e4784bd89479266a66dc11495f30cca3c7c47a975b1a2634549829625106a51c4cdf846b28de4684afc90531f6a106caad8f64b12f66246059896a1074a3c4768b432f4e5d6ccdb97272d1e24bc0578a81318247c478f88f507f2316c67583f7010e4e0c5c18c9b1a0231c49ba945b14da420ccac97fb2d0a62ec9ba85b12d9d62eeaa594b32f6251e4610971b1e6652849688c0b317650a2b72d75b015e2a0478f88f52ba245e4bc08af525123b647a8568faf4e0fe44a4904f11da12fc33299b7251e5a3caf996e52eb6072c04384bf00760c44a4c987f045244f44ad94cb29a15b96cdb879d0d26215cbad81cb010e3b746da8dad31be5b949758f652b2e37a473d99dd2ac23f2c9d8568f968629b48e691f12eb6021ccdb928f2e4e072cb478c0b2f4e0fe462d8ceb27062e0c64d8f1f18e2516c61085a515ea3d8cbfd99892d0a5ec4ab3947929422d5c9555897af6251e4a50cc5b18e2552caeb94a0af4f23b4cdb928f10ae5e9cc4b95f329c238f46ee947b11d5625ebd399b7251e1a4c42b975b010e625c0e596d91c8238f476c947b251223acb9892c72ce2378ab6cc5bb251e215cb6c97a70b72539c9c1975b03962d5c5a18a6d239a47c4c9591d5336e5c9c5c1968523b6105420d869319d6021cc4b88ed0cca326c78f8d0111ea31c4a2d8dad1f0a517c766938f24f248c44758b0915ea4c049f8963b2dde3aa46fb8b8327062d0c8e691f132565a1497b91d523b652cc6758c7126ea516cbad80af25122a047a9941b28f233ac68088f518e2516c6d699b72c1a4b44a4993b32b0e1c9ca0e9335253a58926fbd68f2e62302c0808df718424c3a913c64d244d3776bad8087312e072c76c92c72ce2377481a57a7adb24e0c5a1975b16ae4754043989711da1994cdb928f2e4e2e0c64d8f1f1a0223d4638937528b608f435d86c11842517ca708a6d239a47c4c9596852f4e476ccb780af1e020b8c9448a8124f264541059327202e2bd44758b092e364d8cb1b930130e2596484a8f6d04964b4460596b9296d5e9ecdb928f2e4e2e0c9c1975b03962d5c5a188ed2db21aec36094e114da47348f8992b2d0a30844ad869323aa021c64d8f1f1a0223d4638937528b661fc6058f6132de559c2dc8ecd271e539c76a97a711d62c24baf8af5258e4aac9f899432a963aa4540930926c6393c84a9976a9c35384cdb56d9b36e4a3c349885719d64e0c5a1975b03962d5c8ea8087312e23b425f97271706326c78f8d0111ea31c49ba945b1dba36b4b6c8c5b2df6576cac8819d25ce42bcafc832b150263048f8992b2d0a476cca586bb0d823084cb797b128f265545c193832eb62d5c5a18a81318247c4c9596852bf2576cac88ceb010e12fc332937528b63b746da8db31b5a24bc78092811cea43dc99c931726e64b54c888a6d285254248418c0b26b16556c3f99551816398c9b993352b0e524c96891673276420c2dc9394b2974e0cbad81cb16ae2d0ccdb928f2e4e5bec04398971e3e23d4aed819d25ce42bc1958a81318247c4c9591d517065a148ed95f92b225b6462d885711da) (q (ReplayFast.packedGroup 6 0x31c447788f11e3e340460593f919365d1c72593052d565552913d78126fd473647791cd244e6302a4bd7cd212147de8fb949724e5663e4758b092602663abbbd77711d6107447799b5313a6044c32959124ee06740cd928d2eee23acc32894911de66d41a185a51fcd4a3647a85a511d24a3496388e725ae384cafc586598425ddc475989d11de169447483ad083a619411c98a907160e34b118ceb3022326ccda90c3252a316c6388b8331ca5d746058f611e0a5b0cce9968527325ec4a3c8b4316ae4aaca9792c726022bd44788b0911da5274ab395d725a2524ca7599b52c4623bc2d288e9039660446388ceb30ca4a5462d8c9b293a2e0cbc09151023223d467f968720661f2c8f98ef51d9e472caa5942f2612413c9759728a9d753ac7c8928311ce2a04c12918b215e43e425f95f91ece0ca419283f329ba598cc02953b258a40c4a54976d040258048448fe9245a55243e588092b514a0ebbb88eb313a23bc2d288e9075a1074c32823931520e2c1c6975d11e2588c42b99b52506072ca9792c7302223b4a4e94eb1f224a24765903511ce462c85790f91eae38d4aa899c51daa02047d895f906520fcc71d90531eca2404aa98de11c5a06dc6df58a9aeee23accda989d11de169447492c73022107411c975d11e223b41a88343069e62a482494eb11ea4a2481a90af1daa239cb99970d1c6a67147d891a11c763e8ac08c8ef302216944745295883a23bccda929506a20d3c2d298fd1c2d6276bbb88eb11de66d4c4e92c70b4a23a2c4ecb832eee3c1447988eb2c462d0c584989d15026654cc48c2118ba2d5c955975d18165274c60981b2d0a559caeb8fff11da23bc4738665075a08e41fc82a1336a0c34046914d27d223c420e918d295e4e84ac89671079a382c67592bf302262e447452bf99364afc857947918e23c04c6a9483234212fcc88946f295a39d473990f7230243a4cbd8fd91da24dcc28392d128221a74a49993b2b2e34048949407261252246ff8db4a74323bc4798239274260442d288e8aebb5ddc47599b52eba4102aa4cd012b0e31c463c90c32eda55248e592192bb15dde2d888eea9d766d4a759776b1ab3c0449798d49b6b5ca48e5549da93a23ac2d888eea44f2a0c9138a6ca93b66d4a4e88ef0b4a23a49638db528c6657c4739865075a08e492a841d11da5efccda9623293a23bc2d28af532be2a048bc8b4316ae4aac47388ed0cca12fc5c198c123e25fecb4299891b6a36c4a9b8ceb24aa107463882391842326c6db92b922ae468470a946f2ede3f2478084eb09ce29b495f99f118b65ec4799947925a2524ca0396f111ea340489191cb181638ba70acb832c462d0ccaf8a81318247c4cda949d11de169457a91792ff65a14cc48db51b6254dc4749301250608e41d6841d28c6215c675925518e2308464d8db72572455c70a971b234223bc2d28af5150245e4b118b4316ae4aac47388ed097e2e0cc6091f12ff65a14cda88e9258e41648428343209223d476a96f0a10b0c9419488ef0b4a23a4a978ceb083a31c4c3283ad0472326c5c190850716302c1c695672b5e4794aa59479261238cc9689493280e5edc7e696071f455c6e5848f67300a5c6c8f29479259a4684caf88e711da199425f83ad047236d46db92d72746179c2f28fbf0d3e5daca7395111f460a3477e8e5726664422966c8f51a02448c8f98c0b261238cc96697b6af7f42bcbdf82a10556676cc548f911c265da4ce68ed72f02498c08c88f51df605aca7988bd1e266772b78d3a30d3e3e8abdbcc9b336a23d46809781264e472c70b97b6a4ab23bcc0885a511d14b5e47388ed097e19949d192d7117a495434f869d3222539cb788e1aa6ff4dfc91f53f9a7f24a2cbad905b11e2215ccdb86bd314a434c0e5811b0b6236ac0bf88eaa7f31694474528ba0b623c442b99b71e3e23d43c3869325165d1c9fc8e391e1e5a2c47494b12e4e239c99f975b26320cac02a94bf2f3a09ca99fd75b2e4e239c99f99b720b623c43c3869310ae4fe47878af520e229b4c2090bb1686495cabd8a83273a47c48eb8c0b1ec65fec8ee88e92e8e548c78f8ceb0d7a62948698d0111d62c1cbab8c2131f2559c63891e5218648d4a7e8b8318b6677c799949925a231e48f797213196561ca4f93352c1259fca9b5727b36e416cb9388f0a7f34fe482d88f1336e16e4b0c87b13306416c4788f1f11ea0ecc82d88f125161af49fc99b710ae16e4b0c8ef311ce5f3cbad91a1314a434c78f88f52e8e015498c97c91f6a0b6447695f331415f3e8d085b92e8e66dcbe78fbf00aa5472cc1d98311d54fe682d88f10d7a215c2dc99b70d261e1c73298a51e3e23d4945974709c613b427884ef27f2239c829968b28f6534c2d294b11d7223ac74d88e91e6a56542348055256a480c904931931023b14376505ba0b616c447557f587f25fd282dc5a520b6611447697472eb623a42dc85bb2c823eac474959530825d6cbc0811911ea5a1c11496410b7616e482d88ed2e8e4f547ba946f00aa239cc0a97229f573eac9ea98b3207a36c47bad7471eea416c47699b7320209dc47a8fbf2a6a46ba81ed46f00a2015481e8ecab16700eccea98b31d9d4f567ba93d4a0b752c447697472eb60c44114905b11d60ecc47a8f1f0f9616944749501317a213cb5d85b90b763bbca2f56bbaeb6) (ReplayFast.packedGroup 5 0x239c64d97472f3e23a457a81cb2e9633aca3c8b57255667c48b396f92926561c99a9537020e4192848cc2121215e7e2d288eea81366d497f88ef2eee4fe4ac68a81332a502458453a3aeee66d497f88ef27f25634473831111da66dc9d1869f0b4a23a401d81cb2f3e3d32956d9b525fe08a4477977727f2316cac68a813182588c5a191f111ce431c18899b717064ab4a65906105f245c4477956711de5ddc9fc99b525fe0c449568f1f11ea39bc2d288e8aacf16c44755171981a30848b897fb2d0a559c8cd96f911da2d5c25f92ab23c233fc680926d117a638496b8fa12f5e23ac2f28e6f26163bb447451e1aeee66dc8618c7125fe431c60697c523c25ec447793f91936524c77c974717065a74bb696552612552cc4593e3266a33acac3517191de5ddc9fc99b525fe5634540999524da2c22737c2ab055a66d4bc08e6eac47588c8b888eaa5ff308497f88eb11de63949808faeb1cb639447785a511d1639697f88eb31ca0a848fb977711de23c478f88f52e8e5fd47c38ed9069208d499395d529da64bc7674f87aeee66dc478869325fe23b47c388eb2c462d0c4778f1f31ca0fe45ab92ab11ea66d40e592c72f02023418691f71612215c9fc8b832ce24a2481a8ecb035a3ec476a8ef120a61fcca2e906332a25a2c4509669300a552c89c81cb011a0c34478964b1d6e3b6ccc3941711ce400c74f8ec32181592eb258e651e1208f4c6d90b8a27329b489c97cd01b25f6ab34d8e52eee66dc478885711de3c7c47a92ff11d61a4c8fb99b5258e5e047658ed520a6588c04681cb07f259c40d68ef10fe61cac81a8fb12cd24a2467597472fea548c1868b831e0a2d0c4768f872ff65a14cc48c711a02302c9fc8c9b2d565424aaa8e451c9a18c4a9b8f5d006a4c0c2ab80ceafeb66d4b1181cb258e02341fc88f50766048cbfa978f225d63965c192ff1e0a23acb118b432eee66dc478869311da3e1cbfd968519d6316c47692ff11d6588c5a18b83181663947b09777336e430c63888f10d2623bc78f8d0127f2326c9cc95672f6251e4b10987d1c964bcc8ec954b2ebe2d5c9554f87961223ac47888ef2e8e66dc7c393012ebf2c24477975f2d8664dc2f291cca3ef16ec47752ff8b6223bab4ec8ef2eee4fe464d94931df25a7467592ff23ed5886bbb88ef1e3e34049fc8c9b2e8e4f8cb10587d91de5ddc9fc8c9b2e8e61f4c8b9523256d50262d888eeaa1323bcbbb93f9193631c460596ab11e23c7c680974727c65424aaa51d998164c24638977711de23c478f8d0127f2326c62d91d928125ddc4778f1f1a024fe464d933523ee344c68a930525fe424cb9456abaeee))) (q (ReplayFast.packedGroup 4 0x5a0447583b311de5ddc11497471e024684bc34f01b36a23bcbbb93f925fe5634ba392ad016a5f140cd92e301664dfcb4088e7097e23ac3328f0121ee1694b2092d511d15e1eb209786ad0316c447757c5a55a4b8c477977727f266d497f958d2c462d0c540974717065f144748af500765a048bc93a3322a0514b20998f29664a04a6b9781244e4a24cea979704160ca4c3954b39706588c5a188ef2eee4fe4cda92ff2b1a2a04c6091f115ea45e4bfd968532b252cc6758c5b193666dc47a8cff1e3e40cc60691671d7651e499a95872df2524a913d9b5016602d491392fea5ab00ec96a99d4a74723bc2d888eaaf8b169447752ad98b64ab447697772f8a4bfc11499b5062223bc9fc895b05fa46849d188f52b1a239ca0485a511dd502647481cb30fe5024cda808111d2072c97f803b11de5ddcba383b3258e5e049bf8ecb264e0954125923d02363b3c0259836a81316c447557c5a5fe08a4cda831111de5ddc9fc895b05fa46849d18d01064a105420d99b72186563454098c12c462d0c8f888e7218e326cba38b83181a5f14476866528125fecb4293992f62135cb8e932d11d22bd49f185b119d6663c84857b194da5ddccdb99b525fe23bc9fc90c318e23034be28b832c462d0cac68a81318247c4bfd968527325ec49d18d0111ea) (q (ReplayFast.packedGroup 3 0xa84ac688e730fe1694477587f91d2072cc3f88ecac474ab4b1192ff1e3e507447799b525125b842d288e89e3f3084bbb88ef11ea3c7c6068b832c462d0c9fc99b525fe563454098c123e249b458499952ff65a148958cff218e326c638971d19d640ccaaa571d91de5ddc9fc99b525fe5634540926d2c462d0c5c1971d161266544748af5331d4ab647692ad19d666d405a8c5b11de5ddc9fc92ff2b1a2a04c609623168647c48638c9b336e2e0c5ab97c52ce23b64b4088eb16126654bfd99592d0a4b8c47a8cff1e3e40cc606939921864c5c6108a6d292d4b8ecda92ad016a5f14b38820b03364b8c05992ff26fe) (ReplayFast.packedGroup 1 0x47688ef1f664bfc88098d933ca3d3297fd2ff28cd440697f9100b3cb4bfccf258d9a5fe63627d9cfb325ff4bfc95688ef2eee4fe4b1199b5011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082000804000000008000000000000000010084080000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082000804000000008000000000000000010084080000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082000804000000008000000000000000010084080000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 79, 86, 91, 100, 171, 206, 215, 229, 235, 250] 0x400082000804000000008000000000000000010084080000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
