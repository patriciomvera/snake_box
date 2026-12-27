import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021fc3783f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xf05d9256)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb8569236)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x122e3e272)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2744a893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x109e0c416)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x124898)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13de74282)) (leaf 0x1de39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2744680d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xfedf625e)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xc8589310)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13e8cc)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de39c578a7)) (leaf 0x11419b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x114621440)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe2dbe37a)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14c69128a)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 32 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 25 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 22 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(bitC h 12 1 3 (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x20238460881)) (.fork (leaf 0x13623445883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf85e925a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc157b2f4)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12a64d276)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xee1cc33863)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x134838)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdd5b3364)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x145683286)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1a224446889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x103e00260)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x122894)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x137e6827e)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac738e3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11ae2e26e)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1298a2)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1546a128e)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x110a1f)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf45e1258)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xbd5732e4)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x126645274)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2744a815) (leaf 0x2b5))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x10ce12266)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdb5af24a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c284)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x12222408809)) (.fork (leaf 0x11018f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1308b0)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x121812)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x134e6227c)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da394668c5)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11762726c)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe65c5250)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x14fe9828c)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 37 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x5702e)) (.fork (leaf 0x15a2744688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfbdf025c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc4d82302)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13d84a)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2d44e895)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11161b434)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xe05b924c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x148689288)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a625449883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x106e06262)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x123896)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x13ae6e280)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb4561234)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11ee36270)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xecdd2254)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1498e2)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 43 4 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xf25dd256)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xba56d236)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124e42274)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xda14426845) (leaf 0x10ae0e41a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd95ab248)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13f6774ec)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x11620c05803)) (.fork (leaf 0x15e2444788b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x102145) (leaf 0xffdf825e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xca58d240)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x133e6027c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f63ac5d8ab)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x115623444)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xe45c124e)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14d693524)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 40 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x87)) (.fork (leaf 0x19626c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12e8ac)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc357f23c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12c651278)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023f44087d)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x110619430)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xdf5b724c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x146685286)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xea1541a815)) (.fork (leaf 0x340580a012223846010) (leaf 0x1538f6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x105603262)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd1d9c336)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x140850)) (leaf 0x1ea3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb255d2b8)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x138840)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xeadce252)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x156ea6290)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023e470881)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x12d82a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xbf57723a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x128649276)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2bd))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10de14266)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdc5b1360)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x142e7e284)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16224447889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x102dfe260)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xce595242)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x136e6627e)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63ac6d8cb)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xb615429813) (leaf 0x118e2a26c)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe75c738c)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1478de)) (leaf 0x2023c4778b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x6a054)) (.fork (leaf 0x19a2744888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfcdf23e2)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc6d8623e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13065927a)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec4e89b)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11361f26a)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12781e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x149e8c288)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x15a29416825)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x108e0a264)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xd5da4246)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13be70280)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb6565234)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1398c2)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee5d53a8)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x104a07) (leaf 0x15b6af292)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x20220430841) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xf15db256)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xb956b236)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13a844)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15787e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10a60d418)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd85a9248)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x10316d) (leaf 0x13ee76282)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xff5f725e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x120890)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13365f27c)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1622bc568ab)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x114e22442)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe3dc024e)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14ce92522)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 18 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 11 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 40 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x85)) (.fork (leaf 0x13623c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf95eb25a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11e88c)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x13c8c8)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023c440871)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xde14427847) (leaf 0x10fe18268)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12689c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x145e84286)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a228448889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x131832)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd159b244)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13866927e)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb155b2b4)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11be3026e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x1488e0)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 42 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023fc70881)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf55e3258)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11d80a)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13b846)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xba16c2684b)) (.fork (leaf 0x1ae2644b893) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x10d613266)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdbdb035e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14267d284)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15222414809)) (.fork (leaf 0x12223c46889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1025fd260)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xcd593242)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x13f8ce)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee39c6b8c7)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb615429843) (leaf 0x117e2826c)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xe6dc6250)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x150e9a28c)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 26 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x5d03a)) (.fork (leaf 0x19a2b44688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11f88e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12f65727a)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3545a895)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x111e1c436)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xe0dba24c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x14968b288)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1422741081d)) (.fork (leaf 0x16625c49883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x10760740c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13b66f280)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xb5563234)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11fe38270)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xeddd4254)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x15a6ad292)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 43 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14624c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x12c8a8)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xbc5712e0)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x125643484)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2d44c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1338b6)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12581a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1428d4)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14620c11803)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x105145) (leaf 0x1005f93f0)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xcb58f240)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x13466127c)) (leaf 0x1101df)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f63cc5d8b3)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1368bc)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1288a0)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1468dc)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x4f01e)) (.fork (leaf 0x13a2444688b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfb5ef25c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc3d802fe)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12d653278)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2b44e88d)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x110e1a432)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdfdb824c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x144858)) (leaf 0x1f63ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x4207c0e81b)) (.fork (leaf 0x13625449883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105e04406)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13a66d280)) (leaf 0x1ea394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb355f2bc)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11de34270)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12a824)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x157ea8290)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023c470881)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf75e725a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xc05792f0)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12964b276)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xf61cc2d853)) (.fork (leaf 0x13225c4a889) (leaf 0x63e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10e615266)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xdcdb2362)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x143856)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xda1341680d)) (.fork (leaf 0x14224446889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x104147) (leaf 0x1035ff260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xcf597242)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x13766727e)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6a8d3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1378be)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xe7dc838e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x15369f28e)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(finish h)⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 46 5 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44e88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12f8ae)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc758730c)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13165b27a)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3945a8a5)) (leaf 0x3343684f09c1362484501a)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x113e2043e)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe25bd24e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1458da)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2644a893) (leaf 0x15687c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10960b414)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd65a5348)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x141852)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x11b806)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x121e3c272)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x12b826)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15d6b3294)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 32 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023e4748b9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xf0dda256)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb8d6a236)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12363f272)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2744a893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10a60d264)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd7da8248)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13e675282)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2b44680d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xfedf63ea)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x120810)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x132e5e27c)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee39c5b8a7)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x114e2226a)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe35bf24e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14ce9228a)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 32 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 11 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 22 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x5)) (.fork (leaf 0x19623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf8dea25a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x11e80c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13c848)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xf61cc35863)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1348b8)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x12681c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x108a0f) (leaf 0x145683504)) (leaf 0x1f63b4758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xde13c1780f)) (.fork (leaf 0x16228448889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xa212423809) (leaf 0x103e003fe)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd0d9a244)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x137e684ce)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xb0d5a2b2)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11b62f26e)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x106a0b) (leaf 0x148860)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 42 5 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023fc7d8df)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf4de2258)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xbdd742e6)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x126e46274)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2644b893) (leaf 0x2b7))) (.fork (.fork (leaf 0xda17426845) (leaf 0x10ce12422)) (leaf 0x394368670cc1963084504a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdbdb024a)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x141e7c4f6)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1322240c809)) (.fork (leaf 0x11318f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x101dfc260)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x121892)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x134e624c2)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3946a8c5)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11762744c)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe65c5388)) (leaf 0x1722dc59897)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x15069928c)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 26 4 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x5b036)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xfbdf03de)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11f80e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13d8ca)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3544e895)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x111e1c268)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xe05b9370)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x148e8a288)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13625c49883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x107607262)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xd45a1246)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13ae6e4da)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb4d62234)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f637270)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xed5d3254)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x159eac292)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x18622c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x12c828)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbbd702de)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x125643274)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722d41c835)) (.fork (leaf 0x1aa2744c895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x133836)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd9dac248)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x142854)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x12620c09803)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x150870))) (.fork (.fork (leaf 0x103145) (leaf 0xffdf83ee)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xcad8e240)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x133e604be)) (leaf 0x3bc3f8700df1b43384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17e2ec5b8b3)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xc214427811) (leaf 0x13683c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x128820)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14685c)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 3 3 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 37 5 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x4e01c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xfadee25c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc357f2fc)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12ce52278)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023fc4087f)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x110e1a268)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xdf5b736c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x146685508)) (leaf 0x1de3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x12e25449883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x105e04262)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xd259d338)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1408d0)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xb2d5e2ba)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1388c0)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xeb5cf252)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x1576a7290)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 7 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023e460881)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12d8aa)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xbfd782ee)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x128e4a276)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba16c2a853)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x2bf))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10de14426)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0xdcdb224a)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x142e7e4fa)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xba1340e80d)) (.fork (leaf 0x1a224447889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x101147) (leaf 0x102dfe3fa)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xced96242)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x136e664ca)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1b235c6a8d3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13783e)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe7dc8250)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x152e9e28e)) (leaf 0x2023c4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 46 4 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x79072)) (.fork (leaf 0x19a2b44888d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12f82e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc758723e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x130e5a27a)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da394568a5)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x113e2026a)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12789e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x149e8c516)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x7e0dc17827)) (.fork (leaf 0x13a2644a893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10960b264)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd5da4346)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x13be704de)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb6d66234)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12163b272)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xeedd63aa)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x14a864)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 6 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 32 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x12622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf1ddc256)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb9d6c236)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13a8c4)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xea1cc1a833)) (.fork (leaf 0x1aa25449815) (leaf 0x1578fe))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ae0e264)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd8daa248)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10616d) (leaf 0x13f677282)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f18d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xff5f73ec)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc9d8c240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13365f4bc)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2ec568ab)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11562326a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xe3dc037e)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14d69328a)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 11 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 40 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 22 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x7)) (.fork (leaf 0x19623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12e82c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc2d7e23c)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12be50278)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023e440879)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x110619268)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xdedb624c)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x145e84506)) (leaf 0x1f63bc758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x13a2540e815)) (.fork (leaf 0x1a22c448889) (leaf 0x153876))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1318b2)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd1d9c244)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1386694d0)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb1d5c2b6)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11c63126e)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xea5cd252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x1566a5290)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 35 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 42 6 (by decide))⟩,(up h 117 [119, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 30 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023fc60881)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf5de4258)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11d88a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13b8c6)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2bb))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10d613424)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdc5b124a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x14267d4f8)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19222424809)) (.fork (leaf 0x14224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1025fd3f8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xcdd94242)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x13666527e)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3ac668cb)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11862926c)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe6dc638a)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14785e)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 46 0 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x6604c)) (.fork (leaf 0x15a2744888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc658523e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12fe5827a)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee35c5b897)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13583a)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xe0dba372)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x14968b514)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x7a0d416825)) (.fork (leaf 0x1a62cc49883) (leaf 0x15587a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1328b4)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xd55a3246)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb5d64234)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x139842)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee5d5254)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x102a03) (leaf 0x15aeae292)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 1 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf3de0258)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xbcd722e2)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x125e44274)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b3))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x10c611266)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12589a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14167b284)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x18620c21803)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x10c145) (leaf 0x130830)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xcbd9031e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1346614c0)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba354668c5)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xe214427811) (leaf 0x116e2626c)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xe5dc4250)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x14f69728c)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 37 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x5602c)) (.fork (leaf 0x19a2444688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xfb5ef3dc)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc4581300)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12de54278)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3344e88d)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11161b268)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdfdb836e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x1448d8)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xba16c0e81b)) (.fork (leaf 0x16625449883) (leaf 0x154878))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x106605262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x123816)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13a66d4d8)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x11a804)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12a8a4)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x149862)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023c460881)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf7de825a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc0d7a2f2)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x129e4c276)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x20238440861)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10e615428)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdd5b324a)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x144e82286)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16224446889) (leaf 0x152874))) (.fork (.fork (leaf 0x107147) (leaf 0x1035ff3fc)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x122814)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x1376674cc)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239c728e3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11a62d26e)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x129822)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x153ea028e)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 46 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744680d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xfe5f525e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc7d8830e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13e84c)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17e2dc578a7)) (leaf 0x10f19b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11462126a)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe2dbe24e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14be9028a)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2644a893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x109e0c264)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x124818)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1418d2)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xb7d68236)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12263d272)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x12b8a6)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x15deb4294)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 22 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(bitC h 12 1 1 (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 32 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2792739ce2113c539c671989da9cdf387c4c44e6d9c3e261a735ce1f130939a670f89829ccf38ac4b34e259c4a255a732ce2512a9389e71389489c37389c4a34e2f927238bc70d892a9cc738bc4934e61904a142a72fc829089d3976414844c9cb720a42254e59904a111272bc82704b1395641182469ca7208c1224e519046046a727c8270125393618d83089c9714542c44e498cb61e5c3ba4e478cb61e5c3404cf999f237b2722cdf7090a1b3c23c4e4381c620b2720cb150cd62c5a71fcaf71bf62be271ec5eb0bda17bc2f88df31c771ae435e88469c7305ec4184e378f9e016c4184e17905e15c4456856e9c23257c4b08e138922021c41c4e2193be37e44f04e1d93fa27fc70cc521106204cc29188329c2b27b443c89ee9c47282c7008a0c9c5312e441a4e35939a272c4d18875134938ce71989bb139138ce7198e351c3e262c716897d1c5225b4712895d1c46385470c8e1d1c42384c7088c9b193223b2708ce1111f5384e70989089c4338844894e1d9c3a248270cce191261385670a89409c47388c4a74e359c3e38b47158e251c4e267c4d0898d131e26244bc897b12de25a44ab89491c6a386c70b89291256249448c8d53122d38d649c893301ba20b2719ce1f1c5a38ac4da89b713462694718899b131225ec4b3895f10ce2582718c9a513462634438898e9c5f38bc48a8df5122d38be70b89189c3f25fc6ff89809c5b38ac714896a9c5738ac7168e1f1c36385c49d893d126a24a449589251232354448b4e2d9c4e252a715ce2512b138a67148e271c462532714ce2512b5389e4a18dfd128938964a88df712a5388e70a8e1f127d385670c8e15125d386670e8e19123d38767108e1d122138867108e231932325c4754e239c2223e2710ce13120d387e70a8e1b1259385670c8e151239386670e8e19121d387670e8e1f192e32544744e1f9c2223da70ece131209386e70a8e171235385670c8e151219386670c8e1b192a324c4734e1b9c2223d270cce131205385e70a890b1c2e38646488c8f11c5386670888f09c2f384c47f4e159c2a385c6498c9111c9385e70888f29c2b2404709c82711f9384641188ee9c1f0024455800a9c1b0024454800a9c170024453800a9c130024452800a9c0f002444f800a9c0b0024447800a9c07001442b80069c03001442a80069bff001442980069bfb001442880069bf7000442780029bf3000442680029bef000442580029beb000442480029be720a441288429be3209c41188409bdf2094414883e9bdb208c413883c9bd7002c41080089bd3002c40f80089bcf002c40e80089bcb002c40d80089bc7002c40c80089bc3002c40b80089bbf002c40a80089bbb204c0054ddb9006002a6ecc8010015375e3ee800a9bab1f6c0054dd38fb2002a6e8c74f0015373e33f80069b9b19f40034dcb8cf6001a6e4c679000d371e33b80069b8b19d40034dc38ce6001a6e0c671000d36fe33780069b7b19b40034dbb8c9e000a6dcc64d000536de32580029b6b19240014db38c8a002a6d8c643001536be320800a9b5b18fc0054dab8a72001a6d4c537000d369e29a80069b4b14cc0034da38a62001a6d0c52f000d367e29680069b3b14ac0034d9b8a52001a6ccc4f50005365e27980029b2b13c40014d9389de000a6c8c4af000d363e25680069b1b12ac0034d8b8952001a6c4c4a7000d361e25280069b0b128c0034d838942001a6c0c49f000d35fe24e80069afb11dc0014d7b88ea000a6bcc473000535de23880029aeb11bc0014d7388da000a6b8c46b000535be23380069adb11940034d6b88c6001a6b4c461000d359e22f80069acb11740034d6388b6001a6b0c459000d357e22b80069abb11540034d5b8852000a6acc4270005355e21280029aab108c0014d538842000a6a8c41f0005353e003841d00093536003841b0009352e00384190009352600384170009351e00384150009351600384130009350e001841100013506001840f000134fe001840d000134f6001840b000134ee0018409000134e60018407000134de0048405001534d620080089a670ffc0044d3187f60022697c3e7001134b61f280089a570ea40044d29874e0022693c3a50011349619f80089a470cf40044d2184ce001268fc2650009347613180049a3709840024d19846e000268bc2350001345611980009a2708c40004d11845e0002687c22b0011343611480089a17050c0024d0982820012683c13f0009341609e80049a0704ec0024d018272001267fc137000933f609a800499f704340004cf98216000267bc109000133d6083800099e704140004cf182060002677c101000133b6054800499d7029c0024ce9814a0012673c0a300093396050800499c7027c0024ce1813a001266fc09b0009337604c800499b7025c0024cd980e2000266bc06f00013356036800099a701ac0004cd180d20002667c0670009333603280049997018c0024cc980c20012663c05f000933160198000998700c40004cc1805e000265fc02d000132f60158000997700a40004cb9804e000265bc025000132d60028023000d32ce0028021000d32c6002801f000d32be002801d000d32b6002801b000d32ae0028019000d32a600080170005329e00080150005329600080130005328e000801100053286000800f0005327e000800d0005) (ReplayFast.packedGroup 6 0x20dc14f885b053533be6788cef1c713f767178633106220b41ce805b1c713f6e097812d106618cc4184fd9861a22541834f8384d60ccc7c14fd78e121c144234fd58d8e1b2c75cceb910753f4e18a832f06213f461ca814b06e53f3e3458fcd886a1a9a7e5c5470a9a37ba717c835105a089431c88309ce30ccc4164eff9dfe20ea718c8310a3e3d2270fce211e9538b641b8d651ada1a92715c2f70e1a20e2719c55d0abe37ba736cdf5085539be2ac85511bdd388608c8509105d387641985170bda1782711c6cf0d9a37ba70acb6905a62daa7e3cfc71c2a388c70e8e7913f638847378e6d1c6638ac7168e1f13b627747188e71131e26344e689cb12be258405e84c3105539c64b3897b1ce226344e5896f01b220b2738c98912ee261c4ce89b113762712736ce6d132e39c471a89ac9cdf39c471a8e6f1362271c71989dc9c2b3ed45124fc7947228dc7e38a271c2a28a27e3ce7913ee3a047448e279f6a288a73cce791c4e38944e38fc71cde26ca713c9d91c4a26ec4e14e259f8e26bc4d68e311f9339ac4c94fc79cd639b44cc4e6b9cd63f1c7e48e251c4e3f147174fc99c2225927e3cfab12e93f16416893300ba24d27e1cae91c0a2baa7e0cb231c062c927dfcb3104fe2cca7dec82d17ae0cdc5ec4fbb9f7630e43e28c369f7720dc7dd8c370f8e30e27ddc82f186e0e0461c4fb998c23de462f4e6798fa383463f4fb7990a383c6434e6f9cda26747378fab1c5a25e2736ce6d1f6e38447334fb79f5625da708c95f1c2220ac04289609f6b286441a856114353ece0ef88329f6320cc28f86330bc93ebe418818b009e3afa7d6caa104162a8a7d5c96f1da225c27d4c9cb139a3e9e27584e51be53e9603e80729f4710c426a4fa1906205ec67f817e9f3f19743774f9d886e15ca7cdc5150b0d3e6639c8733108d3e5e24485d09e7320ac192831b1e723af27cac7bd0f693e4e3dd87b49f233b146f74f8f906216147c48d6f1be53e363ba88d30eed3e2e37288389f1320c47a48d9d0b093e1e0f388329f0b0f0c41d4f839d2a37c40288ed49f031d6c3ae8dee9eff15b44174f7d864620da7bdc05705613de63f583d310753dde0cf81a11bd93dd619183251ee7136c4154f7190d2070a7b7c82f029620bc08b818702c93db60f6811703893dae1ea81f103813da60d080729ecf0d2c1a48dec9ecb0adc15d886110593d8e35b86c11be53d8641c86eb11a61bb27afc6e710713d760f681e49a03077c0f18d011eb707bc6f84f5989ce13a44234f578f321e543c987971be6138427188469eab306c3cd8c1c9ea71c6438e8df29ea33a5415c4f4f907237cc23f8eab0dd93d362cf88469e9706fc43281c29e9316044184f4781d237cc7018ea29e8b2a840fd8aa29e87120c26a4f418b56169c4234f3f8b5216bc4234f3d90623c241ca8eed056205ec68e8cff1be13c9e3418dee997b1c543888df2996f21ec0c04cc9999232dc65c8cbd1e4e3cba79dc7630ec237ba79cc48b10713cde52a8a6a9e6b2a840f98aa29e673b7441c4f318cb237ca797c0e710593cb641a853f0c313cae37788389e5335d46ca8dee9e4f0ccc4164f258e0622dc3804f238cd237ba790c82b1b1a36242694f1f89fe13da78ec82f0aee15e42b64f1b989638246264eef81d220b265eccbd197232dc6648eef1e293c6631188349e2f37cc32c86ee9e2b20b443580e29e2723343f24edd8616226c1834cbd9da23bbc6658caf195632f465b8ca3193e3b72768ced110593c465c38b989c9f2f8c7038be49e0731ac7814edd9dba393a787c80f060d3c362f388329dbb3b7404a8f0b8746097a784c39505693c1e36986d7060d3c166de8efd0f153b9e7738c749e073b9c6394f018f2a1e4c4234eff878e221c1de4efd906e37246e686a49b7b20dc6de8dbf0d493bee41786230a963be6417856d1b4615aa6e3cd8b1b8e37ca77bc5031be53bd61e881a30785371e41b8dc71b961a92779c5b709ed3bc61e883c29ddf0ccc4164ee38ff23b8a6e3cd8b1b8d3bb641883951d7d3bae2b68ee98b2216544234ee798de382c6384ee5913a0c3a771c51f0bb93b6e3978eda9dc3060c4184edf8b0223142c14edd85723b5472bc66b1cad3b6e39d874510720b5c1844dc79b8e37ca76ccd8f1b9e37ca76bcaa103ea2a8a756cead107136e66dc8dee9dab0ae444882b49da7382c1f44ed18122126c4194ecb905e188c2a58eca9d9f0f0441d4ecd9066126c7274ecb905e10f43df856a9d9309bc1348dec9d8f20c409883911c713b16418851b0b013b0e6fc84fd0a8e13da760c70111aa1bfa75fc17f10613af626c882a9d770d0475cc3df07793ade3a38749108d3ad61f087ff10653aae3838eaa9d670c8c1848eb185c20b8c6f64eaf8fea199c3ce87869d5b3a6c3758eab8e1637ca754c4dd10553a9e04781de9d4b20c42c588c10b093a8e07680ef1be13a8644585d09d3f1b143648dee9d3b20cc0f3887d03c53a6e41c86e71b8e1baa74cc2d905aa37b274bc2df05ba37b274ac2bf058a37c2749cc8d193938fe71f8b029d2338fc5804e8f9c7e2bfa746ce3f15f93a2e71f8afa9c47388c50b4e899c462852743ce2314253a167118a109d07388c5074e1d9c3a2822740ce1d140d39fe70e8a049cfb38745014e7b9c3a2802710ce2113d539e671089e89cef38844f34e759c42)) (q (ReplayFast.packedGroup 6 0x328464f8df500ae3b2401a5109a16a1d2a7f6c59d032a3fb2779c54f0eb237e428d85011de5441e3eb8452a20b20443a651039022181a880c8110a4d43fe4088450a1fb089c08e4fb987c60932733c3f904b93eee1fc819c9cd70fdc1244e819d0239aa7d5ce81137e3eac7dd89d29d073a047418e6713813c6e78d8fb8a1973c6c86550c7a18e432a87dcc19185143e660b8c28a1ef306461350f5982e309a879cbf9181143c65fc8c06a1df2f1c70d50ed97562eea875cba9177543a65d58bb8a1cf2ea45dc50e5970e2e6a871cb89173143865b28b78a1bf2d9c5bc50dd96ce2dea86dce7516a138fe5638e3ea1b32b2471f50d7953e2aca86aca9d1565434e54f8ab4a1a329cc5434e7994ea2a227e3cfc714c539de7e38a609cd726fc7414e819d0239ac4ca4e81932226aa749cc771d253a2663b8c7aa19f433c5254e27a19e29227e3d0cf1f8e2932742ce851461433e8678e271d123a0473b8e7913f1433e7428a34a19b3a145194e9398f23a4a773cc6d1dcd3ee662e8fb8a197316c7dc500198b24002864cc5720013c6e61a8f1aa18f30cc78d4fc598623f127decc2f1f89398e6168e629c372f5470d4e6597a63992727cbd11c9e3ef45ee4e4f9c9e2fa27f4cb571c833efc5a14e75962639d273ecb111cf939fe5878e7e9f832c2c7434fbf9d163efc7e08b091c822c627e0cfc1164d3efe7df8b349c7f2b6471f4e9195ae3a42747cad51d1d3f0e5688e8c9d1743147458fc3159e3fa456f4fc39f862bb2862cab921872a94860ca8f217f29e485eca692177294c739ca3f1cf73ed45154e8393a23eaa7dacfbb1f6a3a0c73d89f1139e39ca7dacfb514393eee4de8e679322269a734c9251cd13ede4918e689d273a4c7db8e6719053ede7db8c8a9d273a4c7dd8e6719013eee7db8c889e373c6c6248fbb187d3c6e78d8c529f8b3f146238fbb18793f1678d8c509cc7398c6228fbb1875398e78d8c4e9c37386c7de8be09c37393c5f64e659cca3ef45ef4e659c9e2faa708ce111f7a2f6a708ce4f17cd39d673a8e111c822c82708cfc1165d39d67df8b3c9cfb39f473a8e41163d39d67e08b2c9cfb3efc59d4e7f9cfe39f47208b1c9cfb3f045954e7f9f7e2ce2743ce871cfe390458d4e7f9f822ca2743cfbf166d38fe71f8e871fd22b9a743cfc315e93a467488e871fd22b92743cfc315e53a3e7478e871fd22b8a743cfc315e13a367468e871fd22b82743cfc315dd3a167428e871cee27d473f4e859f6a28827d5cfab1d0a39f473a89f29f573ed450f4e699cd23eac7088e651c36398c7e250b9887e389441550b7979a0c945e550b5867620b27a3c82d1da2125c7a34f4d8e121c147a68eaaa1671a1c3468333060d340668088329ed337dc0478f68a16337e40a9812b021d3fe618f8ff8a15f37dc23f8478a15b37dc24384789f3720c42c78f9aa15737dc03c80729e730c8c79c4f9d905e164c7ce50a99bee02b404780729eaf20bc3de85090ae13dc60f681171ee23db2706ce0d04320ff278fcdf91e3d3d7641981251eb93d663c987951eb23d5a7a1c82b09663d0a853ce2f0c75391e7018e469d773aec41d4e45897616e472250a59056135c4598ea8a14720bc0b0887702c5428641d83c5113a0f0278acf151e5d427e6ff80aaa13b1614418509b8b1620c284cc3c51075425e1de883aa12b0f1c41d50938bca20ca848c5e11065423e2f18832a11b177c419508b9c0a191a844c5871061421e2c48830a10b15cc41750839bf61942704ce090fbd42067058804a0ff380c340507d9c1a0ff283dc4d5105541e6269882aa0ef135c41550759bfe12c2839c6ed107141c63748838a0df38644148524a0db37ec11c506b8dd620e2834cdfd08d1419e7038750a0cb1abc41b50638d5a20da830cdf9021d417e1788838a0bb380429d505b9bee01ca82cc0d71055415e068882aa0ab034c415505381aa20aa828c299106d413e6fa8034a09b0604418504b852e20da824ce010289411e70483aaa08b05f4418504382ce20ba820c15d105d40fe0b1882ea07b0594417503b9bf213da81cc1e1106540de0f18832a06b3814116503383ca20ca818c29f106d40be14e8836a05b15bc417502b8ad220ba814c571105d409e3528836a04b15ac41750238d4e20da810c6ab106d407e070882ca03b037c416501b877e20ea80ccdf708f13f2630c88349c1f383c20150178f863de43b84e25808e011441b8443105d39de73b8e2513aa275c4e689cb1c6a405c71289d51c6a275c4dd89bf13523f244c68e29131d405e41580f5137226fc4d48fc9131a02dc4c74e259376389265ecbad197a2eba80ac15f105d404e13c82811bd9404605d80b91bd9403e4158621091e3af2806c3290e520c2a805c83102a604ac71c5009906204940c38ee0a00f293c2cb8a50a00b03944164e4b9062163c72550038e2e1c6c4234fc59f8a24da712ce2513853ee67dc8c64a0033ee46314e119c22258a7d5cfab12e53ffe41c865f0e7a1b9a7fec58310613fee35488369ff320e41918329106e197c3774ff798821f446214ff596d20b1c5b54fa59bee0b647d24ff3954217cc5514ff1975a1c345d74fef954217dc5514fed8b4606646f98feb9c0637c27f4cadd1c5e2b6a7f3caaf15622a845518a95111a2a327f2c5dd10653f8e183886f06213f8614d88369fbf) (ReplayFast.packedGroup 6 0x389e7348e26a4a339a47424fb5a38639a47da50cf9cd2433a746d1c3236239a47465113a38639a48d89112a21739a48e1910aa17f39a48e190be9c83470c73491b11c822e02927d1c31cd23a1a861ce692386430a926d1c31cd2430455d524b9cd2470c7394e7b9cd2470c73d4e839cd2470c7414e819cd2470c74050bb9cd2470c85d8a96a1a339dc8684e799cee39e2863cff7218d3c6e7fb8f1aa1973fdc8654fc59fee3f127decff71f7943ce7db90f2a1e33edc8784e65a16e399270dd0b71792386a924cfb717e9491e7db8bf6a48b12cc25a8deea48704bc8305241826240ca91ecf35155d3e764178f9d086e164c91e4dbb8b7a16fc41886330a3e36ec6f791551ab238c291fd071119e41aa842c82f210a48f645d8f7ea47741144408ee0a47320ac191803920ad48de5508209154548d641b82c5007e40ba919c27104ea37b2918c4970df948be7108507038948b67aa8c22a457470c7348e7b1e6e39cc8038a3ca4530b041618844a44f3a5412982baa0a7020c0428f5ea0ab20ac82a886520a5489603f81ef0389488e5aa8b7516ee48867fa8b5d243f2cfc5a4521d96e22dcc7fa8b3f2221374e6e98dd50f193f1e188919b04ee459a90bc3f31076203441a521b822a071273bce691cee486c51d9129242e3f1a90dce271f8d44a68f08a269f6f2fbc3b28bf09cd327b471089eea387470c73490b91f6d470e41791c31cd247a441584411f6d470e41b8fb7009239a28d8d1b1238620da85bcbcd1796486485b9129106d48668f9882aa42f3a14867517ba2f620e290ac38f06e5484e7b18ed4a423401c514520f9062144c2ce908699930134664904ea41b273407a89ca9b87370c3c6520b9ae6354c6f751a7a34e20c28c6d18d1065482602b9204a40f20bc6f78fcb09fa46a2902c037209d480e3608ed4a40322c483b51ff9072198c2478f5ea3fb22cc79551fb9992012c82751f987220dca6e2cffb1b8a408a8fbc25520d947d66e58dbf0df947ce8f98745065620da8f9c741107147c601d904e9dbf3b7c4184dc39b861e128f7c2c91be146de04591b6a3db163c6f951eb981e307a7d5ca4f0326294271acaa10bf22a8a740ce811c6a3eaa8f4cfb71c4a39a28f3cb7123cb2d245ae51e3949e169452851e1949e063c52851df9e9a419c42351dd906214543c68da9210d476e5ff8c0ea383470441851d99d123a4a8dfc8311c62147c8df51d7949e168c52851d594ee29fa8e9c8311066144c8438da71e19474641888330a26424c6d39086a39f360c6f951cd954217f45514f53975a3d4c5d74d9fa11e367c7f251cb9e56362c7af51c98cbe1eec8c351c784fa09dc6f651c5949e167452851c3960a19845835129979644a45e651c18a3e1f3c71891bf9ac2421a8ddc5eb2375456e41985ed22b546f681d8deea37717c442351b9974a2ed28dbc07520b546d65da8bc29f1f35246a28d631f1d46ce199882ca3632c148b28b06a35f016489b51ad84ae41b28d5c31f061146a68128d672051469e3e78e30a34b300c8d1cc13184546861998fe29c5738ac6f8519fa18e3ef477390c91d123c0c749519d8bde37ca8cdc30d112e0c228ccc53d0a8237ba8cbca7f1529464e41b843b232546563df8ffaa3271efc8c8cffb119e40828c7c485203146362f78497211d462e415883708723fec8b68d6d11623dca8c4c4812031461e3b88da50ef1461621d8ffb1ade3dfa8c1c42f1cd9460641985130bda424a6d0cdab1b42424a8bfc8370f7645f632f8d69a04635a48324f1790723ab4755848d1e2d45ee7558df30cb241ca8bcc7bb0ea6450a8bbc3d1203545d641c865f0fe63d7a8b9c837087a1f0c811517187120dca8b7c82b0e7610f4415848f0c5641ea8b6cd6d1ad241da8a1d13b228545ae41c87f31ffd45a630f8f2ca2cf02cc05a8deca2cb198c11f8838a2c720dc1bc804320a1458681c887b206d457e05980b5225945766f791551cd9456e28b9092a2b306ac0d39126a2af10cc73651558aa6153c6f75153829e37b28a8c82b1eb244ec21b90a4a29f158c2b28770a29b10d47364f779bda3ddc8a3514b822a45260969060a28f04540a39060a28b151478f51438ef21ddc32d91418a0a37ca6e4c7771b921dc289fc7570eb237ba89ecded1eee42c289dc7970f3237ca709ce13105532de4188cb71d7d44e611e906ca26f00dc05a8149209d44d641d83d11dea3e142e18832a26720ec1e881ab1f093bd677a883aa26306bc0d68deca25f04ac830512d868e0d146f65041a08221fc80a512b830e062c6f85129865a1cf441c512785060a146f65125835204540de5123a2461cb41958838a2471cc441b4dbb9b6e36ec3c251218d6e0b1c41b511f97fa304288ecbfd181938465f98bcf1c21446e5d88bbea2332e3c5d15117971e2e7a88acb6d1701444e7df8b58a2232d145ac4fc1968a2d7a746ce8d1f813f0e7e18fc0a21f2a9c55d510d954e2b02885d0bb152142f653d8a90a18b29ec54b4e739ce629aa7dacfb5148d3a2e5168a469d0f3ed45204fe9945a2902720ce411fd22dba720cfbf1c822d6a7dfcfbf1d1a3a1c7458b0c9f7f3efc5a34e8da1863a348628ad2a18743048618abca18342fc8608aa8a17f42ec85f8a92a17742ec85e8a7ca17739cc85d8a6c9ce739ec7398a569cf73ed473d8a429f6b3a0c7da8a2e9d93))) (q (q (ReplayFast.packedGroup 6 0x4c8c1cb82b0a2f735246a6917aa6e3186c3128846a6d74dac41c536f886237ba9b6ce031be54c5e7559317092e3b029b5d2731d594c6641c870726314da689d86670f1d4d9e0f881eb10894d960468eeea6c712548575361906607b40949038a6bf0aec43082b6a6bb2da47b18b6aa6b70e7402d82b0a6b318cc41a53578a3a40ea9aac3810f7a20ba867cacd260e2b2a879d0f3219e4d4c52250cfa19e29729a9ca4f14a228f44428a3aa2af12d48ab535187e246ae16b91aaa69f141c32f934d8ede237c3b8534b8c6620d29a4cd6b1be5343e0de8d0f037d490e0cf834324854d1e4068834a68b08448215343905e187c899534182a2482299fc05b06660ac299ec18d0312211284fc4832031336e37c88db0df5339e6f88f5b0102338e6718ce719b6427a99dca59200e4cd299ccb9518464cde5d28c13176a4bc493c533594523a2c4178a5914b6478451d8fe8a6671e0c6055331a0d648fc997c325106d4cb619991c71db94c461359310a6570dd48b85329906239bc7a453279fe22eca98ac82f086e4c52992c82f0b1e140c814532380ba20b2990c51f0f9e1e1298fce371c714c7604181bca6373d6485253198cba47f298bceab1be6199c38153159ac24212989c32110894c4618d8310a5d339d497452c1981e4b02987caa1040a2a8a869cf790379435e86b90d315422a8c54c8a8d111a2a2a73ad0771b0e41ea6ecc7711bb21dd273fcf790fce4a3a923cb6916d63fd435f8836a16f42dc9234e1b9c36491a878ce1b21e13a3e7478e7e9c4f389c52e50f3a19e297a923d24721e546c69238c049cfb39f48d88e7516a54c3673e8b4ea61739f45a64e65978a3992984c7cf074220c2983c215105e085c316882aa4cb3b5493252b18f1a1e243ea866b05614b9e6a392e6a5df3e0497752ed994e4bb26a0cd412561463e69f918ea5eb1cec97a52dd9a824b72904c0af241145a68b48834a297051c8a54fcf9f9e20da962c055258945261a19148a47f48fc41c523ba47620c28c8d191106d4c161f98f790fc23e12729d1651ca54c0e8b2882304854c068b2882304813a2e8668e8aa00b20b40469004a51716d494552ff8d221a3c6f752fd8f7e371297dc65f0f76408a97ccd2710894bde41d8f6720354bd6247865f0fe61bc2979c65f106d4bc65e18e649f1320c43e78f88a5df37bc73785190b664b8a976d12d23ed4bae21e90b920a14ba66e28df2a5cf44ec2828772a5cb20bc2189132a5c7140481d52e18f2e199c3c452df9b8637ca96ecd3d0d8a19a495852dba45240c296cc0571e5d4b5e33391c11be54b568df91dd1be54b4e2168e6ca517121494552d186660c4a967c7651ece3f2c7ca52cda1724092714c0b71c5220aa965c65f22e54b26416900510be3cba963d0b721e14b16057814924094b0e73d924b1e6e478451d52b9a5723fc441c4eef905a40144308eee99b7336c66f81c09cab459472a52c1983e33a67e290c89c9f2ecc924d2491782393a8b0ccb3195620cc7ad808d22c13cfe5278f3f14a133b607c882c99cf339c67681c099c7338c67481c0a57f20ac75e88ad1ee547b62c991eca57b16fc2de8deea57736a46f952b9975a0bec5d752b7939a272c07c882ca56b2e948dad1b51cc94ace5b482d116d54ac67c0865721054abe6b08df29f6f0b341688844a237446c7db52ad96d63fd434d8836a5572d043518b3ea5531a3c7194f278d123c9a953c82f2086217481e52a581ea139441552a3a11e22fc84852a18b6a12648c4529f8a0e1ef43b8518f9d3e463a94ecd211be133960de8ce503854a6e4198a8b1fe64a6654a8aaa9d0720ac4d28e82a34b491c8d252979e8a3b5c4224f5b83da3d6a94ac5030ee14a4e418858f2523144c843528f90760f7c0d190a09dc73b8c419528d8da21b546f7528b8daa126480c52899fb63f727f7caa115463fbc2ff88469fcf2ac47f38a8b15294a1e89d878ca50b08f41505283886239b2940ce35239a37ca93fc11502d149f65da8c2324f72f0c6098e6524f3491c6015277905e053c9305275872a38e2939c48b1be549c608a882ea4df4074436901ea293054c8a4526d8b2e3a928b2d1650cc220da935c05b1e11333e3c788c10f113cf64188f3d1062014c1ca82b5199e3bb2934c0511e29499e310848f20f5384e0428e12a4c320bc1bc9260a4cb0ad415c83970cd61e12931ce95206149860219014a4bf044c0f68f4aa4bb0144797525b8cd2420a81cc833206621ac81c525980b620b292bc115042206f279ec05b1e7949561678844a4a7087c71c4cdd9c86337480e4dcba0ca35a46e54fbf906e197c3dd906522fe372e6e58df29c23293c5288195033237c2682c1bd1a0a0702739c0f101e62112743c11302464182899c82f0a0e1ef48124e9790763a5c1a591331ecd3a5e41d83d1213242540d38e96a2673a5c8994e839d023a0c90689b89d333a648d551e99c5e18cc819519f816220ac7148fc8a45b1cdc3a18846a3fb20e48fe90709fef3fdc60a90fb245a467a734ce69147620ac8f489a51d0e20c479b92111ce53a167348a3d106220bc51491e11d0a291452c50ef9fee467a85bd0b721dd3ede7db90b71c21398e7fb8e629c9f42dc72750cd9cd243327e1d1b11f85470e73491b123863efc5af4e7fa36239fa860ce69238643045604e7da36239f286dd1b121b5) (ReplayFast.packedGroup 6 0x458c41b883510764f04714836706ca0db41b4930922ee20b443980bb1d3647cc395873f20620c44758811520c24c6470c8395106215541c78753284a4e84a2493070c4618249c68f49210e3584a278df29d3702ec1b48367278245dc1b59163106e20ec714836526123a6c7af906b0cae0e544188555272604548088eb1212e41b433583570ea63494304909d2525513e6ff8e94a89320d4a0e88091eb14276a268f731aba359c84e4d25a83a41ec6c78d651be644ec28a878aa72720c42aa836906ce4f041b59163106e38a41b2836d26124e4c6928609071e1d4ca2692929a4b20dc714836506d6458c1b6939327820d9c1b4930920f64f7c6b2905105fa0c84692820d202a10c495e88331d761d4ca24544d9abe35ac84e544b9d623bfa692c83b20a20bf480d9097079634cc692517790760b5c8bb52939076512416b9292a89320ec80d83d125273a6ca12936aa41f483c949903ca88f37fc6f954458a3a3c7aa0ed0a527be4feca0e8ebca5f34fa41885261906e4cac1c9926125f1348e99583931a453fde2d08e08a1c7357c83c5437a86e37baa01c6c91d3e3cec6fc851b0f0a46b46f64e83906e00ec82782a91fc14f667e290cb21923b9c78191d8a6eb302c6079374a7bb43247814d23906e348c97cd3132061348e6938d229a4b41447f08d2525f1348e98988451a460c42930c3932451405680a926127b94fbe9f793d8a7934f247415401a802500c871538ba8064e2a9c0d40323624e047fb52c3a7de4f249614e3fa802500c71f51c3a8063fda734d3c927de39a2915d3ef279248aa877d40321dd4456a009114a19f4fbc9e490cf238543069e493ef21814396a0090e49e2350047884fb5a7923ed2746d3ef27923a32889d3c927de444a885d3c927de442a85fd3c927de42fa927d3c9249d430e9e493ef218549369e493ef2499492e9e493ef249539ee9e48e7a9d034f247404f37a7de3cda85dd3ef279242ea868d3ef21a139de9f78e7714e62a22773d4031dcd3c0ea018f02a88750045c15441a7de29c2a1fd3ef14dd50a6a008b849a1b20cc9b388451a1a065c8198e19210d50f6a1e8837285240c2a1ec73b088241ea8bac73b22e950ee81891f3106e458c9ee8fe0a83f20dc310900f283e4292a1cc7b31f9150de79d851d0f0950d621c84331be63cec6e154339bf23ac2a18c36706ca0dac1b6836926123f4490a88310a3e1d4c9d0509590764254444901aa85f20b41998306a85b03d419980b11e2950ae1848873062150a68f993dca84f14546d593a0a84b14543cc93a0a847506475852dba6264b6a8cec5ed23395086046901ea83f4f7ca0ed1f320a1506e3fc9320a83300ec05d8ec8a82f00ec9c45005843603dc802541582424182a09d011060d458e41b832322c539069f7940127922d547205411a7de4f2453b90bf221a4304a07cf35151534264178117254e34240e14d999b2a36643b8540d955a29dc85e540b84022112a04d10d1d1d501e7109148a53b3de432f877899d733ac666929ca80b048c0889060a807319c3fd8c68a8032df4a008b7d0d962dfaa00c83905b62dfa73cd3ef14e239e29ffca9b1fcd4ff6406883aa7f73af44578ea8a7f338a48d98edca7ef17cc0fc8832a7eb20dc7168d6d11ae418a9f9c209040a37c29f8c55b029a20c29f7ca652782299a91ec833151a2a6491e53c1906a170c0d28832a77f4efc9e08836a7db2da48908b6aa77f20e47f1831110560c949df53eb86464f529f4c2a720614f9e93c8c12a7cb4f7c82853e38f2e1de28a9c15122a54f868878fc2a7bf42e4024882ea7bb012483d53db9b7e373466753d9a792401c4178e11256e4b0a6e7ca771e6a29fc94c4dc19b82373c66753d7866602c418553d5866602c418753d3a79220b44dd920d1cf54f461728306a79f4f2406c89bb139639ea823d04710894f361ca827b05614f2e39791f306214eae9d593c9931a38a44c753c795022a549c153c5a6162d829e1c8390e764efa9e0c83906223f8c39e882b277f123c7c553bd8cce333c6a68d4922754eee7398f14a7730c7c058830ca76f1a143458deea76b384c0de53b38f761de29d8c5b70b7237ba9d7ce9503fe48a29d6c8391f16237483853ab93763a029d4c8d90f694e9e3e787530f694e9634f86a120f54e8e2ae903aa7431e2c46a878ca73f38843b8539d9b123d829cdc15302aa3ac29ccc32f06320c2a9cbc151029e3ac29cac83b06824a3a9c9cf731d7a4afc024930720294c4e18b9312a6733a3c5558abe9d23147c3c84e8fa19e3a3a71fd0cf21ae2a6c71f8aaf21b62b0c8708e911e224c2c8738b61258e2dd487a8b85267243ba7e1d0cf1f854e468678e90a1b3433c86c538fa19e38fa889d0cf222539068678e40a6ab1f149aa8836a71b33fc67e903ca717302c8d88c1321f643bc7aa8c22a71302ec02a904ea34b0f241e6933ca1c72d245b1938721ba2e148718b9521ce2e949638bb521ea4bc48d290eea70f2d8c911537d8eba4b8a8eacaaf1fce3fcc8ea4d8b9b161b7c36e8dcaa6ff4dfc46f937ca3a720cc8e988b723a14e1652785ad14a14e0e79a8aaaa7032fec5ff52bba3524aec814507d879e41f29bfc6e10dbe1dba9bec6e10dbe1dc29bdc37b0f8a20da9bcc78511be1e1a9bbc70b1afe1bfa9bacf55183d4dce5b48b6b1c2a47ba84dd09b210e)) (q (ReplayFast.packedGroup 6 0x51226ccd0a11b323de42ec8d089b330db41b4836706d60d9490a883b277a0b949e09177272620d41ca8831261242847bc83cf0796366441b92611d064cac10681eb1d6238bc30491e9022a40dc4168121011a3a54696943aa6570db41b4836706d60d9490a875307264cac4189393106a15549e09309106e458c9308e831a6e08347588809100e183c686938d24fe38649ef931b27414b5641988cb28621fe48e093171d5644ec85a848b1ec240568f9872b06153fde3828eab1fae3c0435e8ff69d8b20b419983ad1d063ac408a938d0396076480e82a92876384c24781bea5a737bc96984331be64f6c3584f299aea1eec3a9868b0d0a4edc7948d979b2e3b147249403a55e421a7bac7bb0e763d847558f8f213a513421c86b1204e3dd434393d71059342698488310ea65094172855527824c646cc9263906e3a0c758938d1c3204848438f491ac234bc6f991f31bfe498a6ccc7530e76197c6978f5f1aea36629dec36906d64e4c41a882d0666203c1835175891e45d2a25c4411d371cec32f9022a72720d4406882d01764e4c41d8eb1034e20d41ca88310aaa0b9474d836706da0da49848753289650949de836b06ca38a474d882d01620e5441893090ea60db41b380bb272620ec75881a7271a38641b4944b27425074a128115106a0b9416b82fd1c1a3de43f890c921324c1c106821307b2072c40492611a1206fa9dec83326961fe48df93171dc635f637b93209a133d6470993faa83b20d42478621283a20244038f589c1b0e4c1b3836d06d20dac99587950f2620d4418836526123834983820d042650e440488070c623d64423941d1c0e384c9b38845079606fa706c7950f261e5c41a88310aaa41f440488071eb238343058631283a211c7098e0726ce0712706c8351f923d24843861d1ac2211c39a936aa1933de43f990990396070a9c9d393106934b6709848f03894e4e406883506d20d9c77f883b1d6a4c241ac8753072a20c4a1285551d360dac1b6939326424d2c8d692d7092e3b8c0d181db1a5a20b29c9c36706da0da41b58b551dfe20ec75a930906b21d4c1ca8831284a3fc45ce8a3b181631547aa8e2917f620cc54681a31e6a45dc5c5882d017202c405d8ab713464eac86690f3148a39e4a20933b21aa50fc9c78a85247a2b0c9c88e7d13764e4c3cb8fa9249e203c4048807177a50ac7ac91f3201e29dc6e78abf1d1e4c345b090dd24463c44a1490e7172a4b1c5d290f5176a4bc493c8c131846432c77391d91e0643247e28c1f181e2ffc9248bb317422e44a218e0d24394e4e9d0878f1c3246b49c951cfa3a23ec46e191cf1fc938367e1910f217a4b0679b9211258548765aa8b4b16ba487274dce9b10694f8e32e93e29a5f5094687d31926d5449632b8f5ea5a711249694e9b919a3a6a699c59d0b4637ca970c11524853a6e41a930906da0d9c71493c110760da474d8f7921321fcc80d82e1071e1d4c75a83951062509417e82d705ca1fc4469836506d620b405890111bf204548308e1925c24e843c286691a66384c6ba848b224a06fc6878def1be6084c697844924c24edc9694d339062155469993c106ce0d941b5836d06d24c249608831278216fc41983d90396070c983820d042650749308f590e7618dc84e8f4ea58337bc960873b106e40c4a2493070c4638340e18d091a5e4eba960cf6125823aaaa0ed41d27f620da696d38d20213a6e41a93c106ce0da441d8e9b05ca406c1e79177072a20c42aa836d06d638a41c78753212e34b46be8c5506ca4c245ce86c311b63ad4a1293bd105a02e405880bb28562adca0191f3202a384c247848b25aa37cc6fe8d991a4a348a80ac9a3275643348798e79288220c451d8a45267650fc54290d7271e1d4c9de9309284a3ea45de8ff116aa2e2c2aa8f55181638a45fd836706ca0dac1b683691f16197c41b8b411a463fd410690db21c23c4487392c721ea26ec9279015119638c46a8860f20f540564198a8d247a2b0c9c8930b16c22dd4a148b95174a2ed497892791826308c8658ee723b23c0c8648fc5183e303c5ff924917662e845c8944316e22d745a48e8f157e373c9e381b90b8a3cdc8039014a5834274216860920f54a4e83690109d3720d41b4836727823a6c247917725264c649848d75072a0e3c3a98831284a22cc9b58305177a2e7417e8f5518162e2c62a8e2917f60d941b58d99106e2d048b1903113462adc6fe8b551fea0afca288ff114ee434451d883123ae389ca208a8321ae4eac8668a45267650fc53f93ff21b2436c8708f1121ce4b1c87a8fa915864e444dd930b249e2d8479b8b75218a50a45558b95157e2e947478bb516924bc45ae927916e2304ca218c231722432c5d08ee7176647649248f0317fe4b02a28caa127e62a8a949c835072a20c42aa8e9b091e20ec9e0836706d2406c1e783cb212e35d41c7875322ee22cc7098e2906ca0dac1b693092632509475a936b1bfa20b46cc92611a4a232c8e052d590621ff446593bd25a936663dd865f1b324edc96e92d3089237ba692c833041a086c0f58f6d038a0454808906d235a09443c28df11c3202347c35393a71a37b2969ce3325a637ba9f2c83726264f929c6c11520c1512e41d835928963bfc08a8eb0a89720ec1ae835920c2512a74dd3c106ce0da474d873b0cbe45dc7af4e9b86d6) (ReplayFast.packedGroup 6 0x385e329925aa4cb20cc4188ee3092e4b5e3fc883125ae4c82725d1bf1c96499478b90b5201949963fc8e4b237e4c5a6bec70b247d4fa641b832320a13c6632e877aa72749bc4164d759076203441a533186163b7499853f795424fdc5514ec38a363b0a9ecd3d9107635d4714836b06d220d49c982e5285d4e4e9c9839510614e4e9c9882f106a4f6441d854b1e324fa49e081a3106618cc3d287af28920e3c6be53e9871e4f641b48d75106a0d9c9f49177272620bc78c9309105e152c3de92650fda1fc42458e1710123baa9f4d3d9107620d49c9882f0a963c649f493c1034620cc31987a50f5e51241c78d7ca7d30e3c1b4836727b220d48bb8d7506d20dac9c9882f1e320d949f44d7d906632e477187f91afa4c5a9f4c4b509663cec417854b1c524c249f48f9d1a5d4fa68f9873b27d24052775c82f0e6a13247754d9d9ad641e29ecc39506d635d41b48835272612dc9fc882f106238a44168333202a1b1c311854b19721f9c7ce8d0ea82b044ca0a5375981630049ba8c0f27b140ee28c903a9f9720bc21e87bf1df132e641785430f7a4c926bacd75101a20d26bad393105e35d43118834a87349245da911b18024bc49ba8c0f1c3646c460990fb27b330949ec4d75907635d49e081a3287220cc41a8633072a20c26bac36906ce35d48bb883b272620bc1b2836b26120e3c65c82e50d8a1b2480d8fcb1ef21ef43a993e31b3a0e544188f9d1be64a4c8f9873b25f14a4e24588db1b2a4a4a65cccb9071e0da41b3917727260d941b593091b2e0e54418851f105e150c3fc87bd264a3e7493293170916125c85a8e1723e61cec80a92eb20a24d2c05f8ce92149365632f8f8aa4631c2c918541d8b7e507265cc36906ce35d48bb883b06ca0dac4198cb905ca3f546ca91f30e764be26cad30927261b1441786c91f9620ec1b4836710660b9484a87bd0ea636747bc93e31b2a122c6f98f9d072a20c26cad393105e20ec1b4836710660b9484a8f7911b635d41b2836b1f16197c9494cb990660e3c6cb5293906e0b9497c832320f620b421890b906663a7c7f093d11bf20a949494d97a7260e54418836906ce45dc9848d9727260e54418836906ce35d41b2836b06da20bc8f992eb0a8620ec98487bd1f3a1d4c8128e210e7620dc8f9903120a24be4153901519723ac48308e19024236549d04d979b2e122c9324d97a7260e54418836906ce45dc9848e16a4cb20bc2a187bd264a3e743a98df30cce49926cace951bfe44ea70bc82f0a861ef47ce8e16a4cb20ec6f9913b263249943c74e178ea63d847558d9d905e1e6428193a11b3a385a794c80f106935d64078834a89320bc2c984371efd3e3e17382ed2129499675a8f792131513ea27926499d3363484653bd9be644ec6d18f8c9b3328ec6cc8830a5a7359475e5393a72620d2787c331062e0c2a9c9c80d272620ec78792d3277a20d41b6836906ce0dac1b292150ea60e5441882e505ae4c2425b882d06660c2c8f987b125ba49146fc8f751d6234bca0c917e9c1b123c3f98ef321933d7c762c6572489479e5aa883716823fd48f352d39e1e4e4c1b58369285e20d2787cf0f10694df62a8851926f93a0e8bf9178a83b126484f5263851e428a787d3bd107650c40d18f0f06d60d9c1b283691fa220c42aa9263283a0dac1b3836506d23f4441885551e1e498c31b86311c5e4c241b692150ea620eca1282e505ae4ef49c98f7911a61fc484c8eb51d061cec3dd8ff71ec2120c2458f75276e4b749694e839ef2426441d8e831d8a3ac498390c8a83b18cc1b4836b06ce0d947e888310aaa3c3c93189bb0c6e18c441d82e505ae1d4c5aa941d0cbe4ecc8fe8793100e3f5aa0ed30906da0da41b3836b06ca48543a98fd1106220eca1282d705ca4c647d48ab71e6a2a3474090cd21e639e486a938f288228ec522933b287e2a1491e8ac3272239f47f88b8b173a3d5460593bd18aa4e4c5fd88371682458c7418ff52616268c75890e116c2493c08a938d1e222dd49608e1921ce50a49e393a1172a2afca0e8ba51d1e38345da8b4905fe43c45ae8bbd21ea2dc4978944324f22e446098ba118462ecc86592491dce2ffc8ec937519d23c0aa18c36b06ce0d941b48fd11062155498488332862147c3fc8633237e3f9424b913a9eeb1d4c28d93a10ed24e8a931d30906da0da41b3836b06ca48543a98fd1106220eca1282e505ae4ef49c992631ef21fcc4698d0921923ac4741873b0f763dd4709848b037a38847248df31f1e10e43d886b0a4c720ec17282d706da0da41b3836b06ca48543a98fd110624e4c98492630e761eec32f8d2f1f1e10e43d886b0a1930454864938c9a134c1c7e4526385ae4c64418942524c53c3e9c9836906d620b41998f0e9b33493c96053bd906a185c9de52d59d56122c7b0542f896e50ba9dec83b277a0b941ca883127260da441a855506ce4f048bb836506d60db498492150ea6509496a836d06d20d9c1b58365242a4ef49e09177272620ec41a83951b3220d4309883b277a3ad4984836d06d20d9c1b58365242a0e544188753284a0b949c988350aaa4f048bb8d0911a6512439d87bb1eea35d42458f2925ba4b4c6ca8d96a8931fc43f993bd10760eb41b6836906ce0dac1b292150ea64f049c99309106e458c7418eb1022a4e3470c81cb21924e840df93071c26)))) (q (q (q (ReplayFast.packedGroup 6 0x4b7e41a93090ea652baa5ac5b1296952be4188555106618cc8e091a72996147c3fc882b295e4b7c2de92bd092e122c9228d51211a183c6c68ea8a9c71eec32f8770a9c3418c46b90269b5720cc3fc8517274236ac84854dfa20e18f297cc2d706364be2673cb9d17493dc67b883d119cd53768ee92d69d070aac156901ca5eb0ccc39d92f522ea1fcc38582d7262242cc74154db98162fec7aa91a2a9b34edc70b8deea9af1c2c83954d59e6e4312a69d10b1e6a443aa68c83704d60b5c18d9311054e40c2a67c2d72621533634792dca9971fe4334876126415326333865d20fd40f681e8859207d531e742943ea98b4cd4a1f54c396e6510aa60c735201d52fea558aaaa97b0c6c18754bb939a03ec4e54e8d9d1a4872a5cc7f31d0552de4e5929781fa4a5aa5ac621296723247e454b1a13e37baa57c83310621554319851f239d47a6406883aa0071eec415848f0e76197c3f992f50ef21e4c7ac93fb1ee618a421c900323d152b67009372a9573fcc54654a98f761d4c9d453efa7de3f0aa53c7bb274d52968218e210ee1528e7d49112a28345047c64f45843e407276bc83704d63b5c7a2949f28c949be10f926ea7074e0c41954a19f524b0aa4fcaa1154607e40fb8e94a93b46c46094e5fa646397aa4dcfc324fe4fbea2f910ea69716cc9a55481934628a4a408f371c064fbaa4ccb41106e2d547fa8eeaa5a74b4c83d5497945220bc4188a3d23c251e2a4ad40d1e6a2aaaa49ca3d02ee28eaa48d213204d523e7008df0a91b00f4821548b976a2e449788ba11c36393c9c0548995864e42a43cc1b0f36307283ec3eb064241f2a42d12d251d4fa641b804327d1520e1ce8830a0a32964a1f504ba0964142940d1d7250152064d1882b145220bc79b92c3238a3ea2a3fd367038151f67f68a50a8f72dc4a21504b8546412a857c493215d51e67f48f36a8ef069c0d58deca8eb2afc7478b48a8e723243da54718f761d4c46487b4a8df2e2ca005463a5e22ecca31546d8a2e1e6428285ed20b949f65ba90e728524b1c5ca90f5174a49f2a35d3ab266a50fc4198a2924a243cca208a8515162a648ea8ab7158551a60df88770381518655b9460a8cf3cdc5405465a62640c2a31d249271551866969400a8bf3cdc85e524796d22dac92386bb108d5176a068aab1e6e48dc7084f9196962d72737c8311cde3e42a2dcba128b32dc4a218b90a8af2da41648b6aa8ab4874a2154538cbe4eca691d1bf25bd34961bf8844a63751447019280a4ff293c5288e111bfe34caa06ca81281949f693e90ee9a1b380c7d451cfa39e20c269bce8f15022afca06ca8b25362a54a06543b9742393a696cabf1d1d40d679b8a81152950e603b905aa64f20dc02082c51fc14a5e07f8844a06340c441b526d906e09ac9899229205d4b6e41b826b25b536c633582b8a0fb084c83e5031a062217481750c3a1863f0a96fd1dd25bd468e87a9279234643ba6c7c82b09163d846c790031b623af29bac4391ff5392e60d879b183943ee1c78d75872a35d29a5c51d25c540de32f87bb252550c610e8e42a4cb4b14758535189f214449d151e98fe645e299dd0ff088d3b2601c8ec89a6b20b478a926f1a6a39ca6bac835101e35d499d81a323d148260588333241233a67588306a6774f649e490cd21e639e4a2088311476291499d943f150a435c55b938f177a20d46ba89a510560dac1b4930910662a2c54c91d5105a26ec561920d016233a4734939126a20ca41918a811cfa2cfc54a930b24ca4f644158835106215544198633234e20b4058836b06da4c8c9028d7506d20ccc1838eb11bf220dc41987f91062155431991a7261250c43a9865f0f7616fc6dd90372696408a932cb3f106e2e2c4188555106618cc41680b1241a26ec9328c550ff246fc5458ff1173a28ec4178a27200e442c5568abf1d1e2d249c38b63285243748728b9521ce2e945da92f11c3643ec53b85b11c9617347d850fba49a3f0c6058b55243a4444a218b9117422ecc92491b1182643ec9ba911b24da445a9a5cd511bdd49b6889911527da4a028f4c83123d220b4936934b06d64f6441591631aea4d441b6836926124f5c1999209060e3ac46fc8753284a362e19187bb0fe645ac7fc8485276e362a9a5c36b27b220ac8b18d7506ce0d941b683690422197c8b8839327324f5c199920906520c9c1838eb126ce04547a581c51ef2414a936d3d9279243348798e79288220c451d8a45267650fc54290d7156e4e3c415882d241a26ec7348a8127fe2b0c9c88e7d1aea0dac8f49351171620d44d2836706ca0db41b4882f144e401c9368633151a4f1c8858abf1d1e4c344068c5526964a5a936d3d9105620b44188d7523d220d42aa880d105e0dac1b3836506da0da4975926ca52f3fc45ce8bbd181645c41c9939927ae0ccc19383231ce64a5c59f8f15221e2d241548fc3270e2d8c5b48b55243a50a486e9111288643945ca91151722439c5d29119222e4c9ca1c526d906245c41c9939927ae0ccc19393671ce6211478a821b041e4c8c9369034a06f1a1470b51e9a7b220ac058882ca657197c3dd87f30ee1444e8898e41222a49867fa8b3e99d30dac1b493d6a4cb20cc3fc88310aaa1d7c8ee8831106618cc2aa875f0b8249929a5c3d907964262975c3d91b2f0f2c84c52938a0a1dea775d1112229) (ReplayFast.packedGroup 6 0x3b5c7aa8c0b18562e7478d8b9329323f0c55b910e9e372e845d992492362304c6118fbd1e363b9c8ec8f032002398c60f8c0f17f62ffa950c80f10694c9e5aa88371fea2d04514925121e639e4a2090331d0a50fc54290d713464eaca4b8a8127fe436486d90e11a5e29dc8629495158a4e449858b6116ea50a4872882b1fc228f441791e1106a3fc49848c2b0ff220344649327100e20241f989bb254227347ac93a10f1e145c3338fa8a5432ef462a94111d1e479ca218b9719ce43a45da92f11c36536a993d32727515086313861d1e014b6e5508aa31f5a080496d4d2f9fc20e341cf8863106a20bc6979421254220dc415826b1c5220b419994eb297a356c310848f0fe63d847af870b0e12195c92293b10d264b8c280934b26a21a5470c85d11d4220cc7559103034640e478a860507b213ac702907900924f941bf926ca8df2ef441b8ff516aa2d04562939126162d845ba9429172a43a496390f521de308c609927925e2339c5da52a19a5e20d44068c55105620dc1358b41145249448798e79288240cc742943f150a435c9d5949715024ffc86c90db1fc20e341cf8863147a20bc8f08c0b1fe24c246158f550fe64a844198a8d1dae4f1c5629391261620b44dd8333043e201c40483f30f4651bc6768f59220220dc1358df51aaa499c192903106223a547588147201144068808db50ef1440641b826b0d261a54880882b1eb24e848378f8ca8df2ef44d18b41106e2734807910b064a44341888bfb1d1e0b5c5ce946ea0df364c282906ea54350846978835101a31544158621106e09ac8198e85287e4eaca4b8a81145249448799441150a2d0473c9309185616c49a583f3105a0ccc403880925420ccc1f98ff31eaa2ef41358ff516aa302c7f88d5524ce0c941888ab705ae2e745c58bfb1c7d4a869508f59201e1cd480a8f010c5e467aa35c517299150864648834a5431fe49508f230f1d33b64168ced284134be4078834a64f1a4434784b7283a4af497f93570a3a1d9c9d052a7a83a50da819c837105e40cc0218fe102da05e40b888350aaa4c2410890a3254e4d5408a947327520fcc13f913706463ac481882a71f8d40ce41a9033261215541f9880f0f6a4d5497c8fe1071a0e7c0ba816d02ee05e40b8932720664b7441b8835105609ac5aa880f1de64914697532797162d5441b8ff5168228a492890f31cf251049d59335287e2a1486b8a7714fe4ffc86c90db21c23c44417935504d64c9c4068c5507e6203c7f88c2b28d63b5ca7a935521463d541358ff516aa2ef46058c2b1b624f3c15f828f06220c2c5fd8cd8a9eb2a346e78ac527224c2c5b08b7528522e5487494f52886479c7478ab7157d51ae514925121e639e4a2093ab266a50fc54290d727fe436486d935521463d541358c0b185620cc545946b1b622a549c893cf057e0a3c985945117f62aac5de831105ae2e745c59460a3b3485c8ec4e0d968230ac5fd880d07e6315471f503396aa40cc5aa8e0d293e2ef49d59335287e29dc53f8f55106e3fd47f0838d073e09fc514925121e65104542816d02f205c45a0883518163fc473c882f18560c6c5c5880d07e631549318db110663b5c5ce8bfb156e38fa819c837105e09fc81882c51c1a0afca2882a7293e2ef49d59335287e29dc53f8f551fea28a492890f328822a145a0883518163fc473c8c2b101a31541f9831105ae2e745c58ab717f638fa66fcfb319be40ca772cee5061536c6a0d93cf1b61498e1469262a79f0ccc416549f901e20d2706c27f105620dc41a8e0d101e20d2706cd2f1c5220b419994bd1c1a53ae1928ee5202934be5de8835101a31544158f55106e3fd47f0817502ee05c45a08c0b1fe220bc9848c2b1a5e40c416282bf054e53aca4f83f306160c445fd83f319b30b5c5c58b9d05c23364514925121e651044d193ab266a50fc542882f23c239e40d18f5b156e38fc540882d1e6e505c9e78f77076207a2a75c6210aaa20cc31985b11f9134be192831b1a5d53a64158eab1fae187427390769fc320d47f0880d10753f8641b8fe1106a203c19183f304d64f5c41651cf9062155441987f90c6647046dd91ce9fc320d47f0875329d13f86406883aa87b50f47f052df95565022a74d3ab266a50fc4188a3b14523fa441a94e9137652045408ab725be49448799441150a20341f98837105612dc1358e29105a2e74199901518aa2d0492890f31cf2435c9c790db27fe2b0c9c8930b297a2e2c5de883118163fc46158f551c1a29dc79a90c515562afc7478bfb28014016802882ca97b0b5ca5e54bfa97e4f1a7d2c08f1f4953ce5d394f2a9a33aac89d848b0de153a69848c2b145220d496f8ab729d220341f9882f29a24eac99a943f18aa53ac53b8f3514fe49448799441150a2d0492890f31cf220dc7fa880d18aa0fcc5de8c2b17f653b2a7acc55177a339c5c894f3976a4bc470d938b29e349245d994ef973a2e82a76cb8b1eaa302c7f88b55173a38faa75d4d117162ef441b826b1fea20c47aa8b4124a243cc73c9441150a28ec9d58fe91056302c7f894e51a5e0c94818949f057e49fc5aa8f3715022e745fd8e3e9a5f20ac933900f1aca34ba97cc83704d64be2a74c80f10695326755913b299237ca697c7f31a5d539e6f98e031eb5393616b8e4ca9cb1fcc98c50c1a1823a3a933d2671055)) (q (ReplayFast.packedGroup 6 0x3e945c5925121e639e4a208a8521ae4e3c79d94d90aba203462a883b242e20244038df91a862ef4415873b1346302c7f88c2b17f64bd43dd94711eaa29dc7c390b314fe3d643cb8b9d1d624ffc4e68ac325864e4486294951cfa2afc747930d28022cfc955941720f220c4737848b0a36500aa1ad3092646218c7374fa7905641e48bd8fa6a95f20b41998b5524a243cc73c9441150a435c9c793091e7636942ae880d18aa20ec90b8df91a8626ec5de882b0e76268c7f88c2b10662a2ca5787f9286e4d5c28e8a9923c2218c3338fe5212647547d48ed1092e172c56192c31e5e40746f99435173a29dc9c8940d292613ac73e8abf249a41e47478fc31c264c345a5921d16c24e1ca2190dd28522e5c87290e9174a2ed49788e1b271649245d98ba117222e2c16b932d0356416aa68c753106a34bc98494d128e1366e415873b24ce10cc9d84fa59f4a4cb2706c6b920cd534641a880f1a5e2024403930929a2183c342868b2762235c415873b1c1a4edc2418d7b1e864fec21c869b1eb24e847c68e211b363aaca648e6109c6143488291091d81534698488351a5e5344345868511ae09fc40692171012201c407904b1bde383498488351a5e1a2c342880d101e201c404921704fe235ca68904b1bde400c1c6839f10c620bc8f088c927564cd4a1f882b145218743058ab7254e20ec79a925121e639e4a208a8521ae29dc53f93ff21b22b0c9c88e7d105618749838bbd16aa268c7f88c2b0cbe3fdc7c387971e021e547d48e070e0a491c870882d13764b0c8629495157e3a3c9868b61244650a48728f7503460b5c1e8942b05de0c74a3f4f75971647f45ca8f750ed243a4a798a3d26ae2e445468e8d288538364158f871eb2383421c90a49b4b14449d08da527453e1e9d08d931f193fde3cc851127414a9e39d88330ff24a9c28e8fe50cd6199c37b86f32742125c6d0882d1be60ccc15c86c11eb2419c78050039012201c801504b90c62d54514925121e639e4a2093ab266a50fc54290d710564c24615941d0906427c4198a8d247a3b4441690d90666087c80f8ab715864e4473e90031b9e2afc747930d16c24374911942921ca412c30e84ed27f5412e41d88331e6a29dc5468bbd18aa4eac415873b1fe22fec825865f1066068c10f838d073e05d4a128ff71f0e41cc0f881eb05ae3f4ca748844a097525c85e904b1f864874a218b9721d24b1ca6d92f1176a2e745d254e9863a50aaa68c68b0d0a203c5de880d242e2024464880716aa28a492890f31cf251049d59335287e2a1486b8c2b106252bca6893b1257a2adc307861314ee2a3491e938f1586373c9c88abf1cfa3a3c9868b6121ba488ca1490e529d23cd49d58a2914763fa4418882b0e763fc47a192ad25562d245ae8b7128862e5c87494f3172644548888fc3221e42f44dd9480a9d337bc737851b2742421c6b08e0ca9a352bc418868b0d0a203441d8809100e400c0d194d1101a201c4049217295e235c464882b213e1254415848310621ceca1294e91062509441d882b0e7618743058ff7213a3d84a648df305ae3bd475a93daa9d33d0c21c869b299153466f7851b27424e8c7108da5101a20ec404880710561cec32f8f751eb21e4ca688439214a3dcca7493071c263cac1e881bc9c1b20ac7ac913b09164fea742ce2f296540ce128906c9a5f1d4c41a8d2f101a20eaa0bc275282d3da603e8f68a87302e40449438a54f1fe495354f398aa53ca772c149028e37b291ad24d1f85412e55b910e9a5f20dc41a882f261234bc021832304d6412c8189355054e51cc91a8e290e4a3b9291ac82f106e34bc191883504d640c415382bf246a2d54514925121e639e4a2090331d0a50fc5428c0b1fe2383441b8d2f261220d47f08863105e010c191904b26aa09ac81882a727524fac4164e0d94ee514453f880f177a20dc7aa8ff507e6533c5ce8b8b156e38329f5c26b06464fac9e3c89d27ad4ea6a3993a9278e4aa44198e45105a3b4493753c7a5164aa49a592fe9a5f34bc41b826b10563f8441a882f25ba4f1c71484b7248a20b46fc833307e63f64a0b8eb0a78f4c2441a8d2f28e64d545aa88371fea2d04514925121e639e4a2090331d0a50fc54290d72756525c54093ff21b2436c8708fe1071a0e7c4178c2b278e29dc83e90c525b62aac562939126162d845ba942921ca203440783f325f22e2c62a8f5518163fc45fd946ea82f0524a0b53c7a61220d469794731eaa4d5441b8b551fea2d04514925121e639e4a2090331d0a50fc54290d72756525c54093ff21b2436c8708c0b1fe230ac4068c55278e20d44068c55261234bca399355106e09ac415941f0f723d545aa8ff5168228a492890f31cf251048198e85287e2a1486b89a32756525c54093ff21b2436c8708a3d105e3f848f08c0b1fe230ac7f983f3101e202497c8f59171653949d08f110a2e3ea44dd90bb15562feca3753c790662a349e38ac527224c2c5b08b752852439440783f325f22e2c5fd946ea87b50f44154d2f9eaa302c7f88b55106e3fd45a08a2924a243cc73c944120663a14a1f8a8521ae4eaca4b8a8127fe436486d90e11a5e29dc8629495158a4e449858b6116ea50a4872882f1fc20e341cf932710663b5c54690bd221a3a3c8f39443172e43a49508ce7176a2ef49788e1b21ea2ef4419838d073e) (ReplayFast.packedGroup 6 0x20cc1ef81a3251e06d481c4e0b94ee42fc9f0940f2469373e1e8928ea86b22d483954d187ae0f2c850509f906640440979038a75f4ebc0fe9228a5eb32cc680c08d1a013f0e6a58d4526d55076259941ca8172a845518fad281551f6a3e8a4e9a67293c6998a509af7023407680eaa81b0ccc7ecceb11fb1439641b8325202a39f61539030a3ef0b848fb4f259fae3c92a75c72b29d54d463b185b726a1436686c8e7ca71f4e3c73e50dba1b2436a744d38f21b53b9e7738e88a85350a487253f5a8522e5aa20d4291729389e7139440a1e743cca205391958a4e42a1fca5b287d50be714942ea96b52d441a52eba5d620ea9fcc4b727f14a763e2929ca2f7353c8bd5259a16a496415a52e79a964b9a6a0cd3d1a81463e69c918ea5db328c976534b8eb24d2a83ec37f20f952cea598834a6fb16cc9be4ec9815e3b228bad17510714fee9fd882a9acb35949fa51458b7a1d6428e91449ca338847284e5da646397272dd3231cb552fea5f940c9a5f4c2441a8d2f1af61a2ca3854d3a9a63f0a6bdcd7b106a34bc97a880f1c52427ca688ff1105e203490b8615156e50d441a93091a5e373c41a92f529a24c24697880f1c52427c90b8fa51ae620b41998e0a9b9f3cec6e75435a86a28a492890f31cf2510453b8a8321ae4e3c4178e291f4a2e2c62a8bbd096620b44dd89a5279248349f592c3266a2cfca1f90db14fe4ffc8628ac3292a4e447415435a9b2350c6fc9435105a26ec85783331d02471c78a830706164e6406380c1064e269496081a30422218c1cf838d226e4d9c90d8eb0a39f0c7c8b54d7ba9a220d469792f5105a48344dd8d7b101e427c7f8882f18564fac59f880d242e315455b91cf1c523e945c58a2924a243cc73c944114ee2a0c86b8a8b153220cc7409335287e475486c90db15864e449858b5516c243747888bbd105e12cc93289a5106228f4a4b91e1249a50347e194111d1e488c90e942928862e545c890e927162e9c8da51cf9e76473a8dad1b5216d35ee41988351a5e4bd4a68882d2612203c714909f0666232490b8fa50ea6382c2428d7aa9b33ceca6c4e3f8c66469aa31cb91174e2ed488c9462a8670b5c9dc52f58ea64bd2a18c82d1ce650c44225265906616fc24c86331dc549a641680ef24d14bd641a8d2f29a220bc984909f25ea26949e4880f242e4994a199265106a34bc9848dcea8674b04431947104fe4edc89b8df91d623f8c199882ca58320d484f882f29a2485c514925121e639e4a209335287e2a1486b8a7714fe4ffc86c880f177a203462a8ff1106228ec7f4882d1376483405893eb25823e9459f90c5292a2e2c86d8ac527223a0e7418e8f156e2afa8e7d309105a02c48e7886328e209fc9db90b3226e50ca8e7c8331062147c8e79470a15f20b419980b105c606bc854919b1fc603041568f14a30711248c14fc7816602d44379167238e3ac483682af1f8d34d603c90a89b9f51c43f993b70a02538a9c5cbbd243a510c5c88ba7176a4bc49c5924917662e745d04d7ba8e24d2c9db5265906a203c5de880d18aa485c514925121e639e4a20909f25ea4f2499a943f150a435ca688ff1105e49949e085bf0b7235ec55b8833151a48f49c78ac31b9e4e4455f8e7d1d1e34d45c58e82a4cb20d4697909f25ea4f24a689265106a203c69792172612427ca688485105a02c41998fa51c15499640792172612427c4068c5524ca3e945c58a2924a243cc73c9441266a50fc54290d714ee29fc9ff90d9177a2d546058ff118562fec32f94711eaa09fc5ce90af1e6a20b419993eb201a2cfc86d8ab7158638fc9c88b6916d64fb474186c11d1e3d3c55f94251556525c86250afa612427c5ce8fa517162ef45aa8ff1106642bc24c8dab26ba20b49f58b3f21b6438478890e7256a2e54a148b7516c24c2c9c88ab7158534d618f80831a694996058882c9d072e745aa930d16c243749118f112852439c5ca92b4a9bb1fe4a6e52b598562fec96392b529b5382ea38916b04fe0c2a95acb9d25693bbe71094e2a13f203441d52f5a61220d469794d125ea427c40788071012485c30786131dde4f0441784830b72382c058882c9c173e9441687bb1c153bbe77794d1016220b2777c82d28e21a1434594351ddd382e108947304fe4f5c0658e85037a38847c68f590f32382a742cf791ffd34d616b83d11dea0bcc92b8eb50e1a3f1c85a86fea13f4c2441a8d2f29a24bd4417880f242e427c69a8df91d0a02c44164e85905a51c4199827f21664f5c9048eb1018e32fc78a4d35a76e51c2705c73b09be3d8421c8eaa9ddf0ccc13f93d7018e3c5284fd2171012201c407880d1fe228a492890f3288239e4615941d213e2a34768882d137602c419993eb1d022cfc99a943f150a48f486b90d921b63bbc41680b11f4a2e2c9f58b3f06662ef45aa86210c3a373c55b8ac5157e4e44747930b16922d849c38b5d21ba50a47888b9521d253cc5c8944316e22da4959924705460aa4705830b064e34d2777ceef018e0c2c7428e829ddf3a1477752f59066203441d9217105e4bd46fc851d105a51c4058827f216649948e752f5906650749db94709f4b0b5c18f919aa95f02c441654d19a5e20d4514882f27564cd4a1f94d11c5220ac25984b7096a22e479d94d92612185c30a8ab7295e203490b883b034620b44dd8da51bf2))) (q (q (ReplayFast.packedGroup 6 0x122ca6b52af89161c2c37852e1829e4b82a08cb5516964f245ae8b3f1fea51ea747cdef227e14043b850fba1f63a3a99ac1ad1d75480e32b925aa2c720dc1399162a73f16c48ce85d0a2d73de43f3901a9d27147c6e14ee79dce3a4aa06d01128325032977c8350b6218cc7e453b589063d7a747ce8f106a4ed49849470a76b34bc9da88331d1e20d4406880f07e609fc3d692ef22d61fcc28094e2a2d74edc6fb8485105a0ccc8b582d71dba50ac05d912d1f1d4bbe977882ca2d745d48b593d710554bbe1f98d2f1d1e20d4406880f276a20cc0d194d10f5a09fc1ef865f0f7620bc977833307160e64419865f27ae0844058900d064e0c649b3903906a239fc9cf905303894bbe41592ef1d1e20d44078d2f276a20cc1f9880d11221eb413f882b06a61cec6fc8333034653441ef865f0f7639fc8fb8eff29c64c648088eb109f64dac18580570872480c99a82b8a5df1cec9db84831ebe0d4c73f51819e1a22dc8c053b59d1e20d49da930928e14a6e94d8d2ca76b20d44078e8f1a5e0fcc13f93b525de5074242941110554ed6697883504fe203c1f993b5255e069c8af91ab171620b4514925121e629dc54192af03462a2c54c88351a5e0e7441883f31856203c4068ab707320e2c9da827f173a39dc86b8a3b148a2d5462a8bbd1fe220bc9f593d7167e0c9c18c8e8928162abca44930b16c2437478890e727563fa4a1f8a7f152a52546968b4924462d74a208ba5176a4bc470d938124922ecc5d0949b1721457e8af8fc6a55f20d46978e8f073a20c431988c90d161a1495e83f318564c24407880d156e1eb49da92af1f923f9c41653878b32166c4234fe7a9a22e2c13f8b9d105e0844514925121e639dc53b8a8321ae0e7451d8a45106218cc5aa8c55177a1eec984833327d64f5c058900d167e3a247f3868b0d0a4af4a0e84d101964edc742938703793f9e9d58fe9287e29fc54d8fe729124c2c5b090dd277a4f5c19380b129a208441c583991ff23d847bc8e1324ae06f4904815920b239cc1a98d96a55f09fc514925121e639dc53b8a8321ae28ec52288310c662d543458685257a31544178e2923564abc9d58fe9287e29fc54d8fe72912436486f81a31516474c54a94951a5a4c345b090dd105a09fc8d58b8b173a20c45aa868b177a0ccc9f5900d167e522c7b08d73276e14647a490871ac2397488384bca1bf28a492890f314ee2a0c51d8a4527563fa4a1f8e77105e08444168a7714fe2a6c7f390d72912436413f8e2923562e2c5ce88310c662d5462a8bbd0cbe1eec19993eb201a2cfc9858b6121ba4ef486f5107a20e13029dec7070e16522c6a38513277a421aa45c70b10623fc4755935d23ae522c79b9474a1bf1a2c34292bd1e563d847bc8e131ae606f49db93879c4214649d152af906218cc39d9245098e14647b0917b27463d24843870b09f64aba9dacd2f1d1e0e7441a88310c661a2c34292bd0f5a09fc406880f11921eec98483f310561ceca0e93b71bf214649d18f49210e388427d93231ac23aac9da873b0cbe38a49fc8f61105a122c26283330616484c99a8ed4a76b3f2468493b5270e20b29dad4d1276a343a9c3c73b0cbe0ccc76a93870522437c9265387a70e1cec24584cf29214e1e7b082d71dba4bb480850df81760c2a9dad3b51ec14cd61489026a90720ac39d843324cd4ed67bc93b4a0eb123424b9074a5df1a2c34292ef290553468bb88a11de1510e450901aa19309ac9684e8f905a20d4407883727d63a3a872ce811fd13c3e5b08e7d96ea5102747ce8f1cfa068c4194e7d9a5e0e744168a2924a243cc73b93ab1d1628ec7f4943f150a435c41a882b101a23244078e8f07e620bc61588310c662ef49e08b41106e09ac73e8b8b1e1e18848cf90e521913c3e7fa8b55106231547f88a77034629fc55b8a8b173a2a6c7f38a951d125224a4a90e1261634b45a4948aa49b06ac89681ab034e48cc6f68eb124994a0616b831b285551767588eb89de30b5c7785495a92a51745558f371c064a02747ce8f105939f641b826b299e0c6c73e5475a15e51d2747ca2924a243cc73b93ab1d1634bc1ce8a3b1fd250fc54290d707e620bc747883506a6203441b826b23ee3c3c4068c55106e0ccca678b8b177a0e744188ff507160e644158b411fe230ac3198ab71d12510c71494b514ee534453f8b9d17f64cd454d8fe71e6e5224857930b1a5a437c5a48f11270e439ca2092c7174a2ed4978927923862ffc9248bb317422e44a3d8b5516b9510e55b88370666533c5de839d106209ac8728b9d219231545c588371fea0e2c1cc8b411fe230aca688bfb266a3cdc5408a9b1fce522498590df1e22439c96390af1a5a2d249c39441174a2ed4978927923862ffc9248bb317422e44a3d8b5516b93c3e41983df1d723c3c84f82fd20620b1415f8f5a9e1f20dc199826b1e1e0c2c190883307be0e2c1cc936706ba40e290ec7f31a1d432631987f3091e4df486494b49d1f203c41a548b96c22dd4a1490e72915504641691cf27ad493683683571dfd486e1e88083038151961e58e729b2f0f5c6cb52298eba16f427d850f2745534641b826b20fa53449149464a9172d74a20947b174a522a960cb3f2791526ea3d93c927da515ca4d50af94ee29fc86294949d072e9c5da5335949e065c52853c99f82530c5aa91109cf3) (ReplayFast.packedGroup 6 0x16c80d92cb1cd620cc14a8f8d271244f26cfd0b9072a09ec41693030666016c9f58329018620dc78a865f1066409c8848f311f7f3d8c7844ee98e6a3ba26bcc8370e764b2a89ece212279482e65c8d0ea5974b2c41b5137a55620dc13d882d066602c480687a90f5e1ec43d2854b0c2a185c308883701624e6c17082d705ca016c13d83950cbe4cfc89b8fcf204619ac85c8d41271237bc9058eb11af23ffc7b08f790e163efca3b90a11d6a367c9ca821f0256509471c5193906e1fe479887850a2e3c247b19192a13320b405883df1e2a426406181ad1f1f4e247584f318ff248c28c9d06523263cc2a01c7a50f5e500c41692ab1d8220ac311827b06660c1c714942b23e6152c7c792ab105a3b04415827b285647cc19983071c52344441586231ef21b6c84a907b106610c48a28e9e9a23188c2a58d11266a10f421b8431106e3bdc74f8f391b0237e427f90111dfe3e348d68eb519b637744038e6a9f1f4dbc7c7833300b6406a7c7c833212a3e3c7bc93191f863bda6b9c6230ff235cc91884311df253246f9912124d54c0e335933ea6df20ac89184371fa21ec48e1501b8ff220ac31188070f522024735878f1fbb19ac9e653359056429483d8e750db23bdc8918d1f1c59500e41692ab1d8220ac311827b06660c1c05c8e290a9634448fb941328061ebc3d28df9266a04b44198fdd1f924f042df9147203645247bc8e210ee2409432b936e9ccf0b1c15a534f8fe64d3a94fc657253d4b367c68e212292418470c93a0a76720cc41b865f1cfe4eca89bcdf909fe3ac402c9137259a413a77bd13b0eee4f8c77b52bba5761dda9a7c7c3269d338e7ad8ce31be1394e0c88df09a233444406883a9d4f087c753545b80a60ad2924d24928b62eca7e6c8370d123f32683cd07037550d60628d04a51712ec9454f179e2e3aaca1a540382aa500a87ece190af638e2689c207040637c2688c27b07e2344468982e9072a20b402d90fd1a36394c1258e6726060b8c9cd92951a224e6c4168341242a0a2493552959cae0af4145828927123d9c1b9537f8366490287ec33310593ee61a08d96a607459441b87c3260610f439d90230d0e344441688370f864594981873b087a0ba402d8333204e0b94a6b8f091ec6140c31183f11f72152c7a185751f9e3e046d48774a6070fc498150559066087c7d95303905634441748d132606092c73388370f8620b402d9165072a3ee4394905510563ee41808d10a0ab346c1588e57068220ac41b939b060a0bfc343902321724e2482a8eb11d46069c7434fb99a220ba468993031f720e1c12790fd0496399c41b87c3105a016c8b2839527ae0ccc0588d1b26fe3c249eb832706664e6c41b87c3072a0dcc99f8d29252a395c8a58382a6ff4e6c17182e506960ee41d78f6726fe39428a5c1a7229534461f88d109cab1afc4234d1184f620b46888d15069639541a0805b072a457a6b9d145283a37ba891c437214a35ac8424e6ba2a23d6424592bea2bf0ccc8af8d1b05d60a1c7298e6b057939566888341105a345402d83950666346c72a824b1cce395c9e64d1184f620b468891230c4620b48b288370e7610f48b98d73105a459489188370e7645cc3438ec09ae73d0c6b94d1186660e5499f926b1a220a1c144915f02a60dca6b9c395267e34446b95123a24620aaa49d08d2122232c41950ab835642aa891c82d1d82203477f805b072a09ec19993810f7a346c1759123064e0c6419194932602092c733882d0162459475a92c90e3e496483282d1267e3444a1852c98d8620b4058870319b61c2c76892c91d4638043918dca9d8309ec8d051098a061e643ba4e6b9cae39ac12d54079bea10c475894072049441621890a49cc34f047e4529585c23ac48b38059209e44dc85c883706164034193902707060b4415a4e5180b244dc82780c9019a39429d9c753106e1f0c9d9929529361e547cc87b11f8d338e03f8ce2a92719ac1584e519a0a39440de4e8f8fe63a3a7d9c83307be04c47d9524190660f7c920529994fe4a646964d1f86f23f4268dcd1b1a3e0af29b2c82d01da4d92a09c3332825500e0a98deca863395c1eb83db28614aae1f9880d107550065559390a56b17e49b693f29b574d543a994729cbf1e3c461878a9e1f4c2c787533ba676397a85bca7f150229dca4b863329694e7e6a38505273d520e41584b5290546d621c9076a7a720ac4d293d2a787236c9e1538b96ea50a2697d3e11fe6382a6bacd751a5d442e705910b1fe64f828e1d37b06f24bce9799022a49b197c35853bd9fca424c6c193bca8eb473491b947ca20f4f648b1882a9ac30c8ca154d73a76e42cc6fc9010a91746346f950dfa48a52d29b5d3731bfe4d72a4aca77151620cca1f919729294826904936a9f274edc7c94e739d5616847eb51f784ee47da904c65923f94ef63c68dc31b4237ca8c0c8330c6616c48c04fe7a55e44ea9bfc7f3239e3fe42e7937ea96f52dc4e64d7d8fe635f2a55d409295643026bec48d1af93f1e8e58dcb1e5539965d98e64a9371f043c987789c6b38d47d4538181624b42911d30d16c146f601e90a29a6b068c1a58f671d6234d2a56d4ad26b942a60d790a8a30320cc28985ed23014e769ce908ca2ab45548de5465879e5192786c8b71e19502e3fb8eb51de1457e80892d0a27f44ec89f878ca9af)) (q (ReplayFast.packedGroup 6 0x20ea925d24b297d529692594a4a30b461441750dfa1be20d29cfcd4f273d40de3f99036a60334e4980543da87a20b292dc75724b53ee67dc883a9a3f09b468f4dab86f236aa778cef110755346a68883a9b2f365c41d54d7a9ae20e26becd7d10713f0e6a68fc29d0b0f447424dcf9b9e20ea70bc6c51c2d4a8e95188329e273c4c41d50a985be42a299ac27f26693c364198f0d212550267179408a53b42d494e51af84fa46ba95ac5fd25694d061409340a3ef0d148fb541d8d925072715ce2b1759425e1f8827325013e0e6578cab1c21340665a8cb11c2133e62a18f94998b34646628cf8999f44ec6f98667199d394e23d8e529fbb4d847ee88331a023e0a820d041105d3ad69e08eb50fc6425a7fbc7ed0fe2211aa3cc65f202d36666cc94789cd739ac41552a79d2a400e15c88630575412e3de8ef69cb720eca3b9176a9bf20bc3df843d1df5429e85394df1cb5372e2d68f7e9c572ebc95c8e2aa6d335346a487cf26d150c60a5882ea4b309ec92c5133905e18ac8995259872a4cfa964c82d0666016c66e5021915e4082980c68b1c66455a8afcdf31ec64dd2728c1a326ce070a94ad0fd224321fc8224ebd8c4241dc75e8439091244ea77cc31f27a938f61ce805b1c7a4d6a6eec82f0c4614fc7ce4cdb905e14fc99250a980f642a299ac66b056134469558834a27b308c609927925e253bc5db4ee98aae20d2a3cca3b106220bc513900728f13d967b286fc99df1c3c3898846a4b7195492d4e35a21638d49f04d739fe22e3281cc8331eb637c47a58cfd20715296a5f8d2ca87b087c9b24fdf9fbe50f2682ce131a0946f68de8df0a63b084498e5255a026495280dc12520354dee9bd94a49f1f18c431b8fd6a41738648444d8f84223d6c67181171e954426418839500b644226eac16d02d60ac27abd3091c6e0ac471ec893056546ee8dd86b31c79475653f923d15364752966c597032220c266ac27f0d0e3b72997c73d265d33466688cd5060d52fe9d590cd148a414454090bb297e42ba8a4c43d0f8615d2763c31f27014dfe2dc9018a55f1cec95754a5905e062c01e94a4a95742fca555235951a48d27a2c82d011e3d1281ed03d105d420e41689bb241a493a7a1c82b0e763d0a729c49520313eae15988990571486619492189c23293c5288e11105e401c4188fab1ca55026768901ca81f09ec9fc50c1934a20ac41689bb241a382a857d3ab219a29148288fe91e6e42bc53b90bf2182503ca044fdd995632b46578f82a80f0ccc4164d41a76e35046f75243887642129b7d15306f20dca8ddd1bb0d6a38f2965c8370f864bca72ac6bb1ca94b7621e8f7e9f7747cca154d0387e23b02858c82d1c8642c475151ef85a647baa6cce9f29b142c6858926a9a570ad4858cd1d05614a7633582b0a1fb38bc87e50599d62504a8a7c657229d42b63de8753275d4ece78890e69d0f17ec6f9509989fe1d643b84d13857e0b1468951378446383a8c9c253057e0af280dc14b1c2b44ac0c25255a68237b27d6caa115463eb4a28820105964952a2bd167061140a630f850720514ebe28187991f19539ea738e1e9a27344c9d74f658cd63d928c2d185106d5046a3d941128ae3854a2893e09f7f3d8c7fd5109843e402a6cfc3dd0672383a85cd1ed0b19480e3ab9202a737164c8165403a806203441d517da2fa20daa01c80f101a20b4199805b04f64aaca01876506920d2c80894131dba4f44185939b1d621ef49c490b91b3e20ac80a9109051e49aa884c8370cbe409ca6b91091f7d500e416833304f64aac1ca87a528060b94170939b05c61ec440387af0f52202480d940304f64aac3d487af0f620e549cd837305ca1e94416833300b64fac05893d7106e40341939193280620b49f5827b25564f5c89b87af0f621e9484c9403105a4fac13d92ab27ae44dc40487b10f4a4c1c311861b0c1e4fac41b827b066602c480682e127360b5c17283950cbe4cfc7e790230cd6094c85c8d4127123ac4a3b8df91d0e37bc9d98ea3093242b482c5099906e09ec4168333016240341ca939b06e60b5c172854b00b645fc32f933f1f9e408c33590b91a824e24758909925124af47e45099906639fc84c91cb22764a728c9d303232620cc10f92691e2a03c406193891d6204ac0d6900b030a42c40ad85971a56340c0cd8fbb070a0e0a80dc82b203620b496e882b04f64aac3d8839527360dcc416833300b638a4185901525960a3476a52dda5ba0b84808882b04f64aac3d787b127361e942a5936f0e7620dc68f924305c240446fc80bb0c460b94199805b283a51dca038def0cae3f7484152439066087c92181ad26fe4e529b7c82b0c4609ec95588090f521ebc40387b127360b5c17287a50a96016c9b792cb1a3e3b1c17090111bf220ac311939b05ae0b94a0e9289233e4f048a49407259a3d5c6f78da91baa195c84186651b1e37ca763c833043e3b1c73f920aa5bb20ac13d92ab105a0ccc1859015105609ec95587b1072a4e6c1b9833300b64b2c1468ed4a0374c0c80d839504f64e6c1b983331c520c2c80a92dd2596491414a8df91f1d406e80d80bb202220ac31183950a96016c96e8d791a3e448c6b9947710664b3410f90b11cd61e546778ee91ead406e415827b255620b4199830b202a20ac311827b255620243d788070f620e541b987a50666) (ReplayFast.packedGroup 6 0x1fe49de54a183a2075480e5181834620ca68ad3ab1fd133de16b94bca7d32adc696883527d233dc68a8a29105e4f040d181ab10662a2c8c08333238e52849f89347298a26ec7405347a7d220bc8c080b129420ccc0d58ab71a5a33dc69b9347105e4fac41b80b1035633dc8e38333034620d4514925125563dd46748edb27a228ec5228f171fd226ec740534790620fcc67453f1a75653147458d37292e4fc4319934725564b8c6608e291b063ac485b94b51a1209548fb942b1dfe2a54a4a83db15563fa45508aa3147606c402d839d057a346c7d693f31a62332c82052e3a756525c5148e8b035633dc8e38333034620bc76e830b27a20c1c90c8eb102924b8c51d88371fd23c5e78b8838a94306ac9f48cf72302471c19981a3156e34b4514882f10564fac05893ab106e53147458d37292e52841db82d705ca4f5c6748839243228ec7f48f16a94320ac0d58cf7238e0ccc1f98fe29e2f3cdca4a91c523ae197c78b5181901e20d29f4d3ab27d145ee8b29072a73f188424787f3273d4fa6514882f298a34dca4b93e914763fa44dd948122f609f40578057240945eea629477106a34dca4b8a2927d228ec7f48f3723ae3e0c88189bb2902483473490091bf63462962cca1195251da9f4d3e904fa09dca3b53e9a7d220bc41592c528ee09541ce933ea7d30ccc9f480bb28ee335c65491c723b14fa619994c5106a34dca4b81a3101e28a441792ab034e06ac7ec93e9106e268c8bd8eb105ae0b9441c91c719921cec8c091031a8e35247d489bb258545ee0d5880f2556069c8e383069fb3505c7ec5181907228a4417848f230226ec8bd94a0a7d34aac40781a719d3471c8d78ce89a3318cc9be90dea467016c19993929a2b3454a638d372756525a929c8310262494a93ed30b21c22d84788927c9b0740444164cfb8cb61e5c96d4d15906a20b468a8ca3193e0ee41da8cfb1b0648cc4168d831a2a4d0441752338aaa203c91988372342529a804c1a310654e0e9c18d2c9b0726ec74094c5106a34dc4168d1507720ed467d8a2929023fa451d8d8306de203c65194129b0720bc6c18555294e40226c1cca3282e40448598836a013505c41b4d159a2a20bc8048d832756531469b9477106a525c6fd83491a32155477993a7294e4d549f4882b0c4249148804d83a0120ecc1dc83bb076a360ca3b8d171dfd360e6c192a727565312953cab71a5a068c545883514ee34dc53f8a9515564c3c91b93ab145220bc74594970aaa5254a538fe9106e28ec4168333254d4026804827f07720ed441a882d234220dc4078d60a01351dc6fd83451376268c9d594c51a6e525c416883510561d94514882f278252049618fe9139a272ca5d8a3b09d6139489d91031de6491431087cf296615ec9d0510183464bbc419510394ee068c53f8ab710662a2c54a8d2d26362aaa8d0c27f0d0e468268acd1528ee440c68a83b9076a33ec64f882d106a203c80891c7060d523e95b94bb291e3ea29f2ca4520a1440e199882ca5c720bc41694971452505c51d8fe913765202919d2330646515a6adcab7291134de0d18ab71a6d415e41c8f2b265e415aa5ed1c71df1398e0e481c7030940063c488e10f0d4bf641b843d25f93f2e41b8687105e20dc3df8fcaa5d32a6455752dd8f7e4b728c2d4bb26353f2e41588370e5e10f47e5918525d13c0e3a987cf0f1942e629f90b89c8f35bc2c64fed84f63fb2a23d385288d3b8608f8ee0a7b7123c26f4e918f9e3a426e0c6671b824f6c72352a98c424aa28ecc25526b54096812882e9e37203441d4ce79be6467424b85e8a54313342658f60a3cf145c886c7990ea61e2276bc831025a0e7471c545da8ba20ea993c12b228d40ce11d9032a9cb5094418541f88663a6a707c3931c1d4a360c785a5105d3c9e6f78f272519489e5d682f5175d516e74a839d28b6489a777c1c1038a3de47774e9b9d3620da707c3dd1c1d3fb613f826b1fd951be1ee92f9873e383a96dc779117a1dd29a5c55d26954c7e984931ea4df33bc5d74e458f9e5092953c26b254d330e68c8cc31bd94aa624493faa04b10f48124ec38b6e1d8c76153a988664bea7f6d471106d39b63488e6ca21f0d0488753f794a2293c5508aa327ee18047f651efa3de3eaa8ccd199207540ae463902a9efb2e44a56947aa2ab37bc710875922a9360ea3b83491dfd424e8498d831fc94b2e21a92ca9eff35246a2882f23da51247bf882b08763df283ad19d1d5641d46f94e178ec2385a7f0c1a31e95511e8f194471c21496e65e8dfd1c55443e1bc910ea51b4a3492d51d3906620c477184970ff2147c8e991bf1be644ec3338790a21f09b490a511584e64dba831c8d120c54ab61a58eb0a9d31dfc6054dc98a0e1ef46e45057a0e247f47099056a1df0b5c41c5227a44e37c289ed4031a3e20ba876cb91174e43b496390f5227a43ba746c3f104f63dd2a21c83b28863e12926c73b087a1f0c926547f8c663cb29a4d0a51cea4d227bac2d71d8d52fe24093faa04320dc8109064a7bf4f7c41b51f9829647e26ccd3ab1b3148ae91592c3105d36166c88d852119473679a91cd1065389e7138a4f21e649445148a2711062942857ce290979396641b93df1cb1362e6c58838a2bf457c41b54aba95642ba904c8390e76482285bd4c5216d448e891882e9e2f3c5c41c4e799cf2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37fc3858497199a4d24058943f06661f3c41b91ef196a529c0588333106e09ec6f0900d1cd250d28f7d1ef0f7620da8f7c7b523de4642a1fcf15287e423491f8ddb1b6617f47bc88471f323d2c6e8919524e1455e2c68f4922ae45348ae882b105e38940c793449ce339c44158433105a0ccc7f68f031eb24f2c83b4e718f9e39c47f68fe2a68b3b9408a9344a6af20b4335883724b2529a815c82f23da37cc21d902a9c6737bc7199356a1234864185503fa4320c6c7af4cfd96963f0267fccff19fa40fa683c3f128ad342e6858d06a54742f4a2f92b728f933067bc8cc0a3270e7402d833323253ba60ab8ee9106139ce7398834a11f423c95192952121377e1bc8ddea6bb4d747fa8836a9fb4d4ca144e9981663a62a7dd3ab290228a2a7cd00721ca517aa25ca3b2895511ea23945ea9ef51049a9cb5516b949a6416833324d14b6641680bb25b148e691c8836a3b3423c87e9492a04b20bc3e19024995332a465391c723b1388e41c8e231ec14f7e22093dea87f35fc6c49492a7574eac828943f26a6345278bcf17106153b67bc87e91f093dde3fd83df0f1d527e3cc913b1d5612348384f199be644ec78c4f3d905a20c49648f3ca8c3535499c8d2d19b33cd495353cfa0a244a47404db1a8be44a485e507190721fcc8385055906644c482a54f580b63d22965d2cb106d39ce3118f2ca70f1c249c38e729f4749143118fa2a05340a4417506fa9124d1a7bdd4ab2479404e8098f7b1bd936d668a945ea0bb4b8c82e52a79516517a68bc833151a3cd486eca9528013a067409051287e4d4c872544b9a122914a1f9481145243928bad3c3107136a674594671452401c6d48a26a787197c3f993c322e93cde8688f36a92b4314a5590d7247a52528f8d1f128953ed66848fb4a8832ddca2053f596ee4fd2a14cb7728514c3698690dca0834c345b1530ba6164372665d30b16c54e4655693909a5b2ab46964e279c4e2a0a698ce27150939de7138e76a1e743cc54154aba1e62a12862d0f31ced48ae91590c4a17b48ac85e4e8ba4562a029d5d3ab1d1543369d590cc9d033a047454ebd9d7a20aa6c5c31f1b1541e683c882aa303460441d4d199a3220d2925d24b2955448e891882a9bcb1f3c6f24d959b2a20e26dcc1531b7149d693a88309ddb3bb4418538184d64e029c6c14f27193f6e0968fdaa46748cc4164fad901e20d298fc7cf263d4aa6954882a9a370ccc41653638d924d8a7b4c0b91ed1379e2748de6a40348044154ecf9d9e20ea993c19f264d385e3428e16a60334f498052038d8a480a79bd0d71e6d5256a44938e9e6f3cdc9c751f790662a3479a90d49a133a0486651f9868247e285bc833151a3cd49744d8390662a2c7f992e8a11720b44dd920d1f694dc67138a771cee2a0c86b502ba05620ba697c3dd26cd50c6a019430998f331c6f850bfa17e34ba97ec82f106e20ac73a94df25fa37ca7b4c2d91ed14d26415873b2691378613d93d69e8b20b41998f44a1c735748714de59c6e4c24418904510fe4c7a94ac8311c5e386494a5377a6ee41ca7f0cf5b1fc137ae3188deaa46b020c1e89256a5f3088c19c92f8a4af069c92b4d2f9a5e48d27f2c51d1fc950d675180c1286937a6681882c9e8b20b402d8f44999b352c6a29316a2431f348dd54e1a9c220da7f5d2b729763fac7d4525390620e740989253043e016c8904d958fe636529d6cf8b275a48641885163a2ca197c8b14db98226047c1a590609aef35dc6dc5079906e10e46b290789ceb20ac21e8e749b5347844185195906e4edc8ca4da39b4636a47c64fc7a30e3f1a957ce9f255d331e6638ccd1e29444636b883aa987530c5aa9110a7030c8c9c0531ba7c23e0e7c193852635494e418805b073a494a7cac7531f2937ae6f58de91bca37842c89371211540b63c98e08a05740ac8164cc18fd2510a706c6551bdd377e13983f106e53bb602d8eeca71b0d2c9c64f6b81063daa900d2011ee5378e3e193ae9bcf379c6f18ddf1bd648b470652e38bf207cc4194f17a24238e27bad12d28b940261a58349202134761a98d1ca58709ec41d917705ae0d2c1a49412a68f2d5486e90e124c24c2a68ec355056132de98487cf1c6e32dc1588831056a347489553f1822e3f8297dd2fb106d39a641b83d10f764bcc41c5103864609ac9eb51d986664762784d25904f60ccc02d8d1d1e1152064188a3b200e4f9279bd1d52911512e41b9205209e512c4154fe9a432466a767cf8511463b3a93ac14b24e946068988eb8a7a7459488353a38b7a4e8a9f4d30928e536666cc90bca92f20dc415843d0c4635e47a193b69f6f39547028fb69fb738647ed8f48a4df49bc5d6514b868e452a69bc31f28ad437686e8b5516c1531641694c5101e20d2a62c9bb1d02531469b949727d228a49e98a3b23023fa479b94811f06475c88189bb1a6e483473480b1106a18cc2aa91a726460ccca5093f0a58b5074a6c53d3945226ec74094c51a6e20bc8f08f3727a64b1441a934713763a04a6288351a6e525c2aa805b066628a441791e11e6e4f4c9f493c10c424b0c19992c5016246bca3b8eb104ee0fcc18352c393464b0c4e689cb09d64024319919f29424fc29a3c1ab255633a44d192c3139a272ca5d84eb220533a619980b119d14fc641a851f0c6618843e7855527824bbc25a84b31e76) (ReplayFast.packedGroup 6 0x20dc4078d270afe38bc9918833072a347c8058349281a20b272ad0fd0f09349e41b880f04e620bca018839250220b29ded467277943b6a3394d4a43b487441c4e599abe3962723ce0126e5509e098839d1e2d370e9d28dc29d7f2e3459f8a3d1cee342452293cf1a62435c7448d8329124c2c78893c5151620cc8f08fa11d7e063ca138a2921ca519c94d8b491f622d7472390ed221651ec99ad2b726e54f3641785071d95376e7d4910a9b23203441d4f198fe61d4c28387bd0ba217bc78c533b9aa24ceaa7bd04129ed4f6e39d93da9dc3061c77050ed971a43b26c6d2a52551509e2839148a677357499d51b59abe46d26e1cf5925b539666ae8ea8a6774cec72c51bb8c6a46ea663c35b06c63c5aa42d48510754bd64198cab25e93e8e69d8d3d1f45337666e8cc6a7df20cc5468f3527dd3ec673e922128814a6679a9298a77b2a546d3cf352671490e53b9460a64b20bc3e1932523da490c6f94ea79d4e20ca723cb3f1f824f24a2090eca97f1884a5f51839b0629dc8ea4ccb9692332a9edc62127b539c641b880f101a201c40492ab1ce2460c7238da70ea620ec31987cf0ff2147c9de88371f62370c8ce81a3284e37cc6c685f51b1236443c68ddb0bae1e1433593232996155441683330f764f3413f93350572349c72a87931e02381c6d9882b245a419c37a8f6105ae3b749fc8ef507a250ac8cf901907ba0c7498391551ca14f3619987850cd620dc3da93cd25863eac84388391caa374c7cc865f20c936ce19980b128664f5c9e892191ec13d269e893309b4f20b4955880d1012203c7d8851f0aaa18cc3e7858d1b4e3d243fc883b066653d46d980b10ea61e149de8dc30cd63c54a5081f3233a37cc92c8d8921de09fc9eb93d11d0a030406281c09b671d4c41592ab101a2024403880f0aaa18cc3e7851f29ea0ccc7d8858d1b66369c7a487f9299620ec3c293bd1b861e346e9866b1be6376c92c8d911b123634423922d03464afc3088e29248a3c847a291571bf210f477891c710720ac49e8917b1ae94afe335882b27f64afc7b99307105e4f7c0c78fed294e0ac434d817120ce410c37a8e5322a9391e955880d1012203c41b8e7123063ec43fc851f0f9e18cc41d85551c8e36bc7fd8fa5107242e42aa86330f9e147c955880d101e20dc41683331b5e20ec7fd8fa51072391c8e087f91aba46443c2866b24b243bc13f88d7201a197c81350b98b1a36cc6b385a123221e346ed8fa5107220dc7cc865f29c143be2aa94a6a3231eb43d091909ff702c44164dafa30639c441b880f101a20ec4038809255620ac6d78ffb1fd21cec8774ffba55620344048807101e39c48c18daf105620dc21c85550c661f3c28f8e470ff220ec7fd87850cd642e4991883708723fb476d8d1b1dba0ae441c86c10cbe538285cd2ab1012203c41b8e7123063ec428f85550c661f3c2c68db31a8a352485c87f91c8e20ac21c8ffb0f1a376ca7091651a36201c8ef8fed1e6536be2aa8633238236bc02d882c9b5f20dc41584390c6637f47d887f90a3e1f3ca65883b1c5239cca5994b5105a20bc9838daf06661d4c3c2878d0cd6376c71d8fed0f263d6415c922d29c23dcc8b2865f0ed6384c41c8e3305ae0f44932905f034634847b84ffb8f5a1e847fd51df8b4235ac2aa86330f9e147c72391c11a8e1fe4a65941d23be50dc6f786f70dea37e44168ee31aea3d148e393029c8f358c7234fb18ff2147c3e794cb0c6615547d885e91da2126424b882d1e7650dc6f7833329ea370c3c68da51a461bdc3798df3043e48cc80e882b233e379ca1051839ce21fe428f87cf0c6615548c1882d066653d47128837101a20ec8ee82e505ae20e42aa86330f9e147c34587f9100e20248a684491aa21eec8c893570ff2369c6d993171bae37444238eaf1d0d4d5e84393570f9e1d4ca135357a6ae199c8ae53579076112416b883905ca20dc3458df326ae3cc28a6c555106e1f3c738868b101a20ec8ee82d7107237d475891830a3e18cc2c6914d1aa637146b787bb23213716406883b106e39c48c191dd05c237d475885550f9e1a2c17282d7107220b428f86330b1a369c8a68d531e9253d405882e31a721fe44038809262e20dc31985551b8a51dc6d98da70ff21f3ca658147031e045481e92cf228e44bc08f81731e8e3b8a81ec51f207a4d548c88dd11e023c0a6e2c82f2806529a712cfb10bd23b4424b9393043e1d4ca6e515d9b9a40028a6c5550c661f3c28f8f490b1a1a2c69c8d3b299645348ae882f1c4a051c0c794b3260e045482151dd905a460c41b868b101e15549558ec1294d53d699194f4a30720dc345882b299634ec92284331ce21fe4406883b23060b5c41c873b25f5460e40788370d1620ac41683330aaa460c28f87cf0c66203441d92ab23ba20dc219868b1bea068ca3b9093277a09dc3b287a1279637148118df322ca36848d69000a3bb20dc219868b0f76529c74d92c31071455e0eb81dd203939c63fc851f0f9e532c41b880f100e202495586170c1e4af473894cb257a37d42df88370b7a4edc30b851f0f9e18cc406883b0aaa0b8c1708eb122ae20dc2aa85bf0b7a4edca6592bd0c2e1f3c28f87f90ea6370c3c2866b0f1a203c406883b05ae20e46fa8eb105ca16c430793c10c66201c40492ab26463544416833326ae421ca6e91dd1ba6)) (q (ReplayFast.packedGroup 6 0x4b047e093f4a26b44d4a048e1c9abb4adca56537f892a11f49bf5037a27640da6b1cd631aba409a8d1d2f118aa468a816c7c90f6e40b28ecc8330b62125c2f791d89c2b075c0ed8f169d8f09ec7634ddf8296377a66fccdf1c29453e7c0914ea8af09aca2b4dc9905e152c3de85071b924aea6cdc26b27f14ff6a0b8eb09d2344ec7484d619ac24ff46cd84b3096a1eec70b8e8ea24351cc89090649b37366c72a88330b624c426cdd3fd1ac2395431093231c2e366ca5993b11aa250b49ed4d9b9caa4ff46b086211c2e366ca59542da85a20b2849d0931be53b06a6a8da6a02b1cbc7f453fda5564ff2a5ed00b238d530ea618b90a15342a4a5e53cf948a4f3a9fed3fd096616e472a8621296544d641987f922b54ff69fe9135107240544078d61279a052c16b827b1fa60e54a0785b1106616ec9e09323105a3b04199821f260650ac76e93cb28de0c7405c80bb25524cf47b38ced24763ad465b9378a26b40542d8883310720b5c6b093cd226a38a46ed942ea26b35843dd90150b6e4edca38875319f64f344078621226a35842e49142a26b16ec2d8883310720b5c991882d0666087c2e391352866379472c81d91be6363480f50159072203c80a876505ae358472a93cd0f7633ec81f8e29096a50bc7f4827f04d6376c9ba883326961fe4853948aa07f395431094b2a02b0b5c72a880d202a50bc13b827d1cb5376e416821f1bb5405631094b2a4774c8c70c857d24754c4631094b2a6eb358c9ba51439a8e352c8a14d619ac2203441d4d61a55635829deca8d277a20ca6b0cd612622203c41b8e5510721fcc247826b202a195c362903f1a360c2c71494b4a02b4d2c86f4d61906e35844168e29262220e4247880f0c4209ac9f58333202a4f4487187f3243a3d7c9a88ec49ac320b46b08b9d05ca0b8417193111072123c40788370c424fac72c8ab710721fcc98c8f55106e4fac4d190cd06663fd41358b55101a31547f8848f17162ef45a08c0b13762fec8258d4b0e163ea49988fb520224f3c93e8c2b069644f2825cbfb0ea63d548668ff51fe220cc5de8c0b1be6412c722882f298e3b94a06927d221230aa6b0cd61105949f67bd9495291249f26b0c83704d64c4441c86211caa123c407942b1ac247cc6a894b30b6e4ec43f98e9f0cae3d7a7cbd19d1f2d4c46988880d10754cf68d2933d07b23e12988d2ab106e203c13592811059412e3a9904aa9db1feca764cd1a8ce345aa2ec83b06820fc4a2e4dad905a40447a28dec9cab184c72a4f3d84f63f42669c82d0666471c05c8cd29db72e3473e4f979f2e37ca80ed47b27e9334e669901c9d1f197c74753c3a2ce3e9272ace550afe38bc991882d06664f0c1ca827b0f5e1ea49818edb02964a546638f3d0f0a1fe44198dad22e93b6e41785071d954f0e72a93c3105a30ac76d8cd1101e02c44d180b906662adc5de88c92556203462a883b16aa39544dd857f1c5e188499182d7262246d413b91c71dca37e49ad8ed71066302c75e8f551fda4c245fd8ebea36b203441d82d7105a3b6c66880b1066618544038809255639542bf8e2f0c424c8c66393cb236a1d4c3dd8dad10661fe467d92a9233a3d6496d94bf1be612246c093a527d2423a9e1d3c310713af6a4192c4a97f1fe43a9851723ce52fc9d050a790661fe4791ce1d23ce12647914dad8ea6188441680b10c2a3954406883b05ae4aac19993cb236a201c404857f255236b47ac90a70ff2176c3c68789297f4c2498152a98ea61eec67d8621236a41dc95494bf1d7a35446f992db26a23832668d3cd1ca93b6e72a8edb101e3954406883b255618544168333264650247178e43203a4f34668826b04fe201c31082d71bb64ee47f48833236a36343fc8e1d1be61eec7f6865b261240848dd908e9db74f0c41c4cd199a23b6c1838edd06164f441708839018e462477294831f4d376e4168f45238e4d6e0958de51fd9331e663935aa7db51eca2a93ed1bb53e9e41c848f0c4253646fc93511d623e9c9ef93889cab3954406883a9cab4aac72a8e0710724c544068c55273e1fcc247882d1fe63ca46938c2b106e1884881933b1e32185472c533b905a20dc88189a304d6505c5de89bb0afe28f4514933b284e0b8c1708eb121763b9494450bb973a20e47f88b8b16aa20dc7fa8e771a1229149e78d3121ae2d048f090e528ce4ffc86d90e11e22439c36593191f5242eca0093c51cfa2e945da92f11c36536a6b0cd611f75509ea178fbaa62b4e7c2478621105e152c98a8f189c0f20b4794883704d64a0272ac57f147a39dc4dd8d09148a4f3c69890d716823dec86d88331e522ef46938c2b106e2e74717932316aa3fd48708e5510722e2c7f88f1121ce203462a8ab729124f1473e8ba5176a4bc470d8e07284e536a703cb9d16aa15fc51e8e771376342452293cf1a62435c5a08f7b21b620dc7fa90e11caa2e2c78888391fe2439c55b9489278a39f45d28bb51e522ef49788e1b101a31543f9848f1066349c6158e2f0c4220bc2838ea103464904a6d4e55906e3ca41359281105944de1ed8335226d49663fc8f010cd21e3c800d0011c323792805c12b1bc947e69118fb0a9ef2d24a7b4fbb9f7641ea693c3f1106e203c1398d27286220e4940882c9a4f20dc13987af0f524c8c693837923f2402c3fc882d24b20e543358e54a017) (ReplayFast.packedGroup 6 0x29dc5138a8b217a20cc417931b1c1548269048838a2e720dc8598fe922e54ff68a593fca5c7493c9718d0ca82320cc6f792bd0a323c32806cb55167e40345a48b5d137629dc4d1941127224adc85e539194ee268c9d58a7f152a2cfc41b882b297651ec85e931127213f2e415882f0c463f2a9c2cca905ae09eca09523794ee289c9d58a7f105e48ac73d9236a39b09aca0b9058a46f4ce491b8a7728c24ce48e69384a4df49bc8d154bb96aa34b48f29410a01b29dc4dd8e8114fe2a5441689a3201a4ce46968e0328a252ec85e52a59f6a29fa806ce8114fe268c4158a95267234b4971900ca66b43cc86b4fc1937620b453b8b3f16922d747e093531c164cd4a3d89cd13963804952935ca7934f24a3d9335230a382a71ac9bb1c6a20b299acb3f16922d7499a505fa2ca384c371905ea5830ccc8088edc9dfb36f477e8786a66b4cd49604e359c6a487a99ad47b266a42fa90fca77134620ac775921f2622380498794a29c8f2d245aa8b5d1c8d461670093111f514e46a568d4b1f51424e5aa93c4a43f29dc77593db195a4dcca28921e9f6339f47d893db195a514499c52a39c5e53d26daca3b1b6a20c2908ca3b106220bc5148d152421391e53b89a3105651eca0893111b323ea495b8e46a43f4adc7204e6fa64639baa7ed38b29fa3fd490f4e3594ee268c68a945f1c6a20aa96ad2d51be541466059050a423517c90892a2a1872e4487494f29c23384486151d1a3a2424a66cd40119b24e42a3ec9bb105a5184a3a89cd13964adc952947c9b6b20bc51390071b69482675592089c6b38d46a49184a547268c415945f238a42f49518d4d1f5133767aa8c22a8eb51d466e8ec1242248aa806cfa9217933766d394749c9b09cc72650dda8c24ce492794bb28a1461653b93e1230a42faa3aca8b152a20cc99c947528c153ee86694faa5174f9c8eccc2b23b1422e2a194a6a7ab4f549d54fbd98563ef27bec78118153c3e5aa8f0ea5732eb495c8f7ca3373f148cd4ef997f6476a8cdd0cb233541469f38f5520a1507e8638e4f283d414687a91d8a83f5274a0f5269905a02c493453d5a2524f928cdd3dd1dcd4b165d0942d28b13ed674091291f693df6a7b8b4921d62d7496390f5218e3b9c9ee8fbd18464f9c97891b921aa2ebc5d087151ef9468e87391b9258e468a8ecd0c7283f308c77390f79f7a4f72763cbff1d8d447688e8c20a36346c487b50a9a362305293cd27921ed3b1e93c8c14a42f2e9c5db50eb974a43aa86acba5176d431686290d4a1a3434486a50d7a18a435a863cc55218d432e62a90caa7bb31549ee52598eb64962719cf3b1c65527ea4f8838a70f1c149c34e99994a3a628ccc80d106951fea3f8834a26f0fbc89b519384d6464a6a1cd3f1a864662941c4b525053e8e7d1882a9b73069c6dc522b9d1648aa9c6c1a727193a2e9d58e8aa5bb4b74417513590661fe489a4f41975a2ebc65e87131e8137864078de1106e4aec9f5882c9bc34aec6f092171d8e45d4854882ca42f485c763883326965074a0f91d92575507e41b87bb276e507c9625217a57620e416b831f242e203c8cd80b110594e9e68493a6a3b34fac4164ec79d8e37848d791d9242e203c9ea8837220620b27dacfb520a14f5695d93d51bf23ac48d0882ca7ab4aec9ea882c9d8f20e418f91d904fe485c40793d71059476640792bb23b220dc9f5882ca3b3476476380b110593b1e7639471242e4aec6f0882d1e8a087c8058ce8a74f41447408a45145228f43de93a6a153087c16b90a91df2051c095931f1fd947668ec883326964aec416908b25164f52845d1d9134a203c416805b06663b1ca3990cd1bc2478484590512956360c058920d1376203462a8ff10fe6431454588331fe643543fc85b10ea64aec6158bbd27d620dc59f87bb0cbe51c486d8b5526121f3c3e68a3d2106519c86e9347242e201c7d28cdd171640345a48f1129ee40dc5ae90e928f62e445d38bb525e2386c7cc908f28123c3455b87810efa518c3bd8eeb0a0e4482945d28b25fd4f5613f93eb106e1a2c9db8e9f090a473c9e3d3c727a94486514910a9f3320dc2f885eb1f324482a39c7530f6e1f24a3951d9907220b495d83f301624aec4078fa4a0373c448744cdda3c2519c55b929a9bc3203c6f092bb19ba20dc9f5882c99bb4d3c4174de1a5760fcc95d883905ae0c7c8cd80b110593b1e76383f125753b1e4168ec71bc2087c058827b1e120ccc02d926b072a3374964901a9d8f3b1ca01882e9d8f20e495d82d71d8d4036385848d1afa36543658fe89bc320b441987f9101e0fd40588de104f60e54881833300b650c441b900d23b21ec4a5c4de1901e0fd441c831f1bc143764198a8b1fe643726d6c27704fa36b26aec287057947de1f792f987ba4be27e5c82b096e152c7e552838a924a0a73bce7723ed4506416920d1376420c6d85447a88e4f827cbc7ef1f2d52e6a5c8836a7c71fcc9f1913b22814db632e8f8aa70b478c9c2936ca06f1d4ca16903726b93a4e3e78e92a6a74d4c9fa53ed939a13ac4e55455951620cca2a947b27da442c6a58d5c9dc3051c770533d868e5012954cb411dd551be87f84bf215d4b8e55192e315414f6e65a8cb326e550b66a28d4726b94c466a68d4f26b932b66558cad26e54aee406883aa6db4db47084e1da8ce2adc94d4fc1967e))) (q (q (ReplayFast.packedGroup 6 0x20e4a0e93a9106218cc2aa87a723a53a6ea5388370f7620e474d84330cbe408439d917f275220c4199834104f63ee483282e5272e535c90a8fc706ee3de43f690a107b636fc3f887d31f6e09ec1c783331daa4d7c02b835f271a3ac26dfc8310f7636fc6d192909b7f484c6f994f51b7e146c6a05065906e20e432f87bb22d641929efd14b107220dc3dd941d2752538474d907b27be0b8c75891c71dca4e22a70c839283a404402d8333106e1cec32f827f0d0e4edc82c93d1245205249c494d727be538283dc8371072197c3dd94431ef241968c3906528a5538690994e0a64335cca68880d1069478e41c870b23c535ce6b988391fe22e2c9908b3f219a29dc99a90f320f642dc86d8a8d1eaa302c41a8f6918562d5468b8ab729124c2c9e28f1123462cfc8668a77266a43cc85b90db156e52249858f1116aa4f146158ff1151a1d4c4078e45177a3c145148b5513764a94874934929e5468e51e93d514fe2a547d8880f177a2e745fd91a29a2f20d47b48b55185635cc41c8ff117164c8459f90cd14ee4cd4879907b216e436c4198a8d29f6203c53f8bbd1a2e4c2c9e28f11156e26ec53b94fb14fe2a545aa8f3526723ec472390c2a69340345c84f058aaa1f3c41588370e761d4c3dd843d0c46525c27f851b1e3e4524782861726914a9653b89a3105639f47d89311152a3ea49524f699ae620e45c5932120f620d455b8f6928062fec5148b3f219a29dc99a90f3216e436ca44930b1e223fc44198f35151a4eac53f8a95267253dc8748f551816203c5de92c7173a43d48dc92f127ce308c8cd91eb17fe393c5d0900d17213da683d8ab71ae64c8441a8b3f101e2ef45ce89bb1eaa302c41c8ff11716433453b90f3216e52244198f35151a53ec53f8a95267253dc8dc933521b64c2c78890e725e2386c87a8e4717222e84727949d1846466c8f58bfb17fd35ce4168b3f219a29dc99a90f320f642dc86d8eeb106635cc55b948926164c848bb8a8d106a087c7b48cf5167e268c8668a77266a43cc83d90b721b63bac4198d73156e5224985940b26422a343a988351056203c3e78e4526d23fb47d49009152a29fc4dd8fb499eb28f49ea8a7f152a33144079008998b3fb48e38cc519ea4c7a6b9d07b10664c8459f90cd14ee4cd487990b721b62a3441a8eeb106253ec40787cf14fe3fb468b8a95261620b4804c2d71fa62ef45ce8ef107a23cd47aa8c0b167e0ccc804942b18562adc18e8b5526724f145a48bfb29fa2d7495c8d73171a4d4c177947b28d24acc6975321901a20d283dd07b10593f2e199827b201141ee8668a77266a2cfc775907b156e3a248f089bb1f9620d48799321185639c45aa8a3d27aa29fc8ea94892616203c5de93c91dd620d47e5907b2642203c5de8b3f16aa2adc8668a7721e639c451e93d523aa52249e293351d124c2c53f8c2b00b647847788b9d1b8e09fc7f693091c2a2a2c54a90dd29fa51845aa8f5518162cfc4d1882b1fe235e4514900d1c6a3f045c9931aa8c3433453b9335167e3bac83d8ab71d1243cc41a93211ce228f49ea91d529124c2c5aa93c523c229fc02d8fcb1de2371c7f693091c2a2a2c54a90dd29fa2e744078bbd18563d546058b8d17f64ae29e4c83917163fc478891731452345492194f7279243a45c894f29b8f2e747e58ef105ae3bac41a907b2642203c5de8b3f16aa2adc4d190cd14ee43cc7388a3d27aa4754a4493c5266a3a249858c2b23c23d54605942b063a2fec6e38a771346433451e93d514fe016c8f089bb21ba518454a924f151627344e592f91c2a0f6494b4dc7a9fa35cc95c8fc1171a28a48b9d145292d4a5e1c69296a6431fe48668a77266a2cfc775907b156e3a248f089bb06663f2c3a98f55181620d4879827b072a4c0c5fd9321147a4f5453f91d529124c2c5ce880f177a402441c8b8b1fe2500c78890e714524b1c68a90f5248653dc8dc92f127ce308c8cd91eb17fe393c5d08b9116aa4f22804d17720123b7283dc8351ce220c27e5c80d10694f2659f8b4916ba29dc4d193c910554b8e9ef9026a1bb26ec4168a77134620ac86e946125c64ce26b9d2b91ae6468a95ccb3f106e53dc95c91a2a4e7163c281853f2291419641b88390e76197c3dd917f20ca3aac6e692731f154ea641b873b0eb61d746f793b727515396984839529c93bae1f98eeb105e20dc4158fcb106a3b2c27f94d1292e20e27e5c837105620bc41a8fcb1d9613fca4b883905ae41ec7149245105a19548b9507b905a2cfc4d190cd14ee43cc51393ab23aa20ac41b88351f9620bc76584ff292e20e416b8eeb22ee41ec55b94891b8e2d549e2901518562e3499a90db26163c4439b874323e62ef42a5862325ba537c7aa8c0b017250ac662827f19863fb4a39908b101233d49848e37106228f48268e39259a036c10f936b1376272c4198a8b217a39f47f79113201a2e4c7a08e832232507a6e3c82b106e20d47e5882f1d9613fca4b883905ae3bac8bb907b23e60dbca15882ca0f73bac41a882f105620dc76584ff292e20e477887fb0a96188c96e94df0f8610f483b907b1cea35ac89d8df325fa371c32d8dbd0d164edc6bb907f1ae247d298dcba11d06507a8f1c48b1f15507e97890e91c3643d4a0f4eeb901a20d28f5cc0b1eaa47aa889ca27105e2cfc41b91131dd634048f1936aa17b) (ReplayFast.packedGroup 6 0x45648ad8b55278a20cc3fc8f5518160e541f89335156e3a249858a8b14fe2a545de882b05ae503c416833300b64b04981942b24d60d2418e8b9d1f7e20bc51494c523c2052c79e8d15169253f45fd945f23ce0dd45ae94bb244e4fd48dc90e725e243c49f39279184638d45c98ba123d5466e41c8b8b1fe2500c7888fb1105e28a487491e11a2a2feca2f92c7297643d45c88e8325e24f9c6118ff11d36397c0d18a8b10662adc5de8835167e38d488c91eb9c9e2ffc8f5880d23353efe74d915907e220dc41583332796068c419843d0c461f0c73a883723ce1ec47df515b9cbe0fc474d91591062068c41981a7106a20dc415915b105e052c3dd928d1cbe0fc474d81a710624e14416528d907220b402d8ca920b253848f8d01123e1456e1f8940310724e144164e5f906a203441d5001a002397a74dce9b1076203441a4ecb905e13fc7654f1390761fdc3aa87e70d8e3c4a913c831175a2ebc913925b05f23e8410e8223108933567148cd49d173a2c54a4f238c56141c7505351a6a220cc2d88f22a8db20c441985b10ff251b48ad928d1c5e3bb44164e9b906e20ac74d91751db220d41f99179226a39528bcc83710563a6c8ba883507e6395441b87651d363b64282917906821e644188395105620d431083f30f761dd432a917505ae42cc6b08d4b1a8e537c46494ed26a24c049d88def1bee3d9c6b98fc8a26b20ac8ba87651c8a0fcc40694d09cab20348bb50b3906e45d41f9940ea2f31d94418883710563a6c76c883522f223241f986170f7645d416b8e29105a42cc3da94df0666016c72a9134a2f320dc3dd8835119220ac76c94df0eca20c474d917505ae14146a58d470c420fcc3cc935122f21dd466093050caa35843fd9301276237bc6fb8481274a1ed4984882d00b63f247179295198a4c0c8864ed99db21ebc41a880f101a3a6c1f98837105a3f2c41c87f3276a36528b7d16f14513b663a9882b1d3620d476c918d1b0620dc3dd93cd17f60b5c40488071192203c615862107e63d1441a918d101a0fcca684f45981633ec5aa882d1b8620c451e8d611e8a4c0455b94bd20f247cc5c689a3219a20ac7d489bb1f6a52ac86b8b3f1d1220dc9e691e11eaa1eec4078bbd1012201c4068621249e519c9ff948926164f14788935d134643344dd8fb52956435c59f8e89249e519c9ff948926163c444158621106e39d451494a525714d769ae8df31cfa10e48c5916d24021e9c2738d6b1eb238245ce926e9e8b20b410f83331e8a3354996900b0f69370e3dd882b0c42529c77993b70902370c9fd54bd843e50ac05c94bd1fd9360e41b87bb279a0b5c46483f31c5220b485987b51cab0b5c714882d21664fe4a5388311b5a087c805518d905620dc8ba8e9a9db320d44158e9b106e4f3441a8e9b101a0fcc76c918d0eca45da8c6ce9b07e620d440788c910663b6416b88370f762fec41589bb105a3fcc4d190cd1516431459f8ab71d1216c45de8809100e20346158621231a52d4977862f106228f48f08e5527aa4c04a558d8329124c2c94d8e9b106a0fcc76c880d29a14a6e83c8cfb171a3ea45aa8f11249e519c94d9455169253dc5148b5d2642141c963905125e2485c5c8947b1f2f50b47cb9246a31b20dc3dd88330b6238a430a90b3250e33ec3fc8655231a37cc80a8d689db320ac8ba88369b2b20ac3108839091e1ceca29900f1b2a4b4c76c54ed8f5253b28d2d32123494bee41b87bb0fe64bea95ccb9d257132f6a168cbca5f720dc39d865f25f645f49959453204210cc6e692ae99cf1fe428f863319cd4abe32f87f30a0214149578df2a0f320dc32f87f310561cec24787bb1c2e41e43a992db1d1e1b247f35063906e197c3f9882b0e76123c3dd906327521dc48c385011d564edc37892fb08663a7a9dac27b07e220ac71491751dba0ccc4165287a6964912831c837105610e46b29200a31720dc8c5882aa8ab2d5459f8837134620ac94d8b4929ee2d749909455234b4b1c5c89051242e4bc297cd2f91fa6504c8d283492129462e21c918b22da418aa76c75322f253b49434d7380b24a5274dc3f31d35485ea779216a6432e748754e9b905620dc74d88390e76197c9908d73276a35cc990882b1dd620d474d880d106e20e439d865f0f7620b4199907b04fe3ae419983df073a04c410f805b19524f7c75392f524823ecc6958ee52256398a75cceb905ca0b84a6b8e4706824b84a2e93971cfe404402b904f230e484c9714e47905620dc41c873b0cbe535c53b89a329f629fc51d8ab70d0e2ef4345868504fe494c1998bfb17163cd461589bb0f4e391c99c947d152a34545468a29257a525c27f8d429c8f433453b9335167e3a2487994fb23aa52249858f111fe22e7487392c7105653dc8dc92f11c8e155441b873b0cbe1eeca0e8633257a37bc914903b1b2653d499492131ac65322723ca8d1c8e42a283dc835264235cc775882d24a615544158e9b101a20dc41c873b0cbe1eec83d82e51f8e3de49ca94a6a76b1d949d48e7f1faa4ed275cd0b31d72337605c80bb225942a65c88ba11eaa393c93c8bff218e42a47738cdd21ed3a6e6b98835101a5342990c82d10563bac41a8d7310664c844068e9b19524f7a74dc835106620c4319855510563bac6b99321101a20dc41c941d1d3620ac9908835106620dc3458685257a)) (q (ReplayFast.packedGroup 6 0x4fde96393f6a70728ec68a94fb10624ef48e28a3b13463454a7d8a8d10564e0c9de8cdd1d15343e67e94c29d331d4c9f151d99d8e46c48ec53ff9fe24ffa9fbd1b925e24a2e5fd8f55251533467639474a70f3aac2cf9386a47b43347da94ab247a2a3473d8e8b19a24fdca0054f1977a53c4a4e50cf971a516285fc80f106948dea7591249f7b307c7e24ef9901e20d28f8d2bd23e14a2e87a928aa083410473e91b925e2386c7c894591742393ca4e90f9218e3b9c9ee8ef91f7936a653b8da9246d492e92590bf1696433a64fcc9f1d314f5686693d529f54f3ea258d09279d432e61290ca9f7b30947de4fc5984a3f12915cc23219551d66118fbca1d73004607511f97fe447a820cb4b2081431e61590c6a7174e2c87550e7a716439aa14d42921cd43a69c590e8a7ff50a48745467a8ce4ffaa13d427105536a66d4947499cf16c467354578646515a921cda9248538ce95e8e32a9cb0e3ca7252738c4649ca894c555106936c66d88d98a26f0e6c89b4ee19dc220c26d4cfb51b5153567da8a3d249e36a441894d5225248aa950c333299d443e8a9910ea7471d7428c93a2a5cb1b0c9e85133905e152c41c939f22664b9421b86c52541449641c87f32249336e1a0913c9cdb10b42248e6c9f3b20bc3118f9d19b6343a96ad2d5107147c68f88deea5cb16c441c848f0c461fcc28385d1273e1ef4a0e854b26864b949038f811bde46747558f1f0cba3e2c2ea84c9296941d6199826b239a50ac6aec39d00b64bb412a8d5ca54320e475587f326324a8483a4cdd9a023faa6cecd671b393f563618fd4a9633a7c92294b09fab3f5466e93d0a0c726ec6cc4dcb905e10dc6e54d9ba3d2366c415515b96aa47e272fd32325394f36417862b27993ed67da94faa79b15349724e9b901a20ea8f4d1e907e647a474d93cd105620dc41a8e5f22ea456ca41941d105a3e04831833319aa4bea9e6c1a3106547a68f48834a2b720d4955883522b64f342aa882b1cbe188441c8e9b278220b48808edd035e06b47d6932d1c52467c31b88070aaa397c41b87531b853b76880882d106a4f342aa882b1cbe188441c8e9b278220cc319880f233e0ccc76e827d04ee51da880d2bb10694f3641a8e5f106e20ac9e68e9b2202068c41588351072440474d8f1727f209f413b94769e2f397c41588350c423a6c9e094b3106a20cc31a862f1e2e456c41b8b551056397c4188d6126021fe49a887531d3620343dd8b8d1346433451e93d52956435c59f8ab71d12460c6ad930b1e2226ec8f0940f177a188461593c117f633ec7d4924f1b523874a2a8b4929ee28a45ae91a50a0e51ec4038f969e2f3a6c880882b106a397c41c8833281e20b478b8e2f296a4fe413b827d28ed3c5e418839d00b63c5c6798cd319524b02880d2bb1069503e4078834a2b720d48ad882b106e4f3472f515b9056397c41a862122b620e474d93c107e2503ca598e2f105a3eb4880883119ae016c679927499af20ac41a8e9b1cbe0b5c13d833307e23b7466b80bb1ece404481986212782503ca598e2f10620e540a5805b1fa23ebc77692751f424d546f88dff25f220c41ca882b1cbe20d43108e9b278220dc1f8940f2966016c87e833304f60b5c9e587af03a651b41f89384a8db1fe4981946d19f649ac9bc87ab22bd4be6419880d25f144064158e5f106a188474d85552201456e95d8834a487490c8f09236a34b2e348d24e5f906a203c74d8e5f034620cc41a915b1ce220ac8ad917310723a6c72f81a3106a20cc3a99497278218cc2aa83f3105a53848cd51f18a323c7aa70c1a70356471c41b87bb1072068c419805b19523b94a7091f128ed525e41b882b105e3b2ca4b51739d36397c8ad83f3034620cc41a8e711cbe0b5c74d81a3106620d48ad86330356069c9e08555238e20b4a098ca90ea6466e3e791d2a2b73a6c72f81a3151620cc8668a77266a2cfc55b8e89177a20d48798831147a4f5453f91d5152a356c985915b1856466c6058f5516aa4f148b98e5f07e642128b9c83917163fc48b98f111f6220bc51491e1201a38d45c891191d0620341f9941ea10b20d48ad8837233620b41998e5f05ae2cfc41890cd147a4f5474d8a7721e647546ad8b55278a069c0d591c7034620cc3fc8f55181630ac99a8ab71d124c2c5458a7f152a221c5de882b27f24f2c464880d100e202484291e1298a0ccc41b882b27964fe43a987f91d364f0421e8623284e52cc73a90771c5e18bc7ac90010cd6199c981900326124e8428b85d51be63d8c6b28d6b09d240b482f9149108e33bc3b69080a98b28a4a628d151692517ca5d932129fa4d4c5c68ff11c6a2e4c90b94ef283d4c8659f94bb16aa2ef47888fb126422e4490b92f11c362fec82850859012201c4648753106e1eec415882f29be10f431190851cea41dc7ac8d6b25fa37cc3d38dbd0f1d466e4188e9b1cbe068c41981ab034e20d441591c7073a466c416933f195219aca3b8df507e6404402d8333106e20e432f941d0e761eec9e88d4129ae48a4765921329c240828cdce5f07e63a6c72f81a70356471c418882d19524b028adce5f07e23a6c8668a77266a2cfc55b8e89106228f49ea90f323aa356c98581a3151629fc54a8bbd106a456c6058f5516aa4f148cd8b3f1062433451e93d51d36397c53b90f323aa356c41a81a3034e) (ReplayFast.packedGroup 6 0x393c5d0945916aa479295dc4e5299142fe85f8835257620d495591e9246e4a844165237905620d491b8f3b22654d2e65280b91fb13cee4159237105a20d479d805b066647a41358ff523c220e49a5948316822adc4d190cd096a18842af92ef147a4f54a5590d71d12201c69d8d3d21be18d43178e2f0b620fcc4dd87f91fe620347f8848f17162ef43a9939f0fe62d5466390e118165304800866b0cce3d5c7d493a1249e176c2ea946715161744a4490350a0e4f1499c8fb11452406c8858b9d208153064158f5929823c029a5c835246e3cec415882d1072507424791e92696481c8998e9f1bde09fc7c08dfb0e6a1cfc199805b29d638a405c9011296a3b9471786330c5e18d476b92589e7720ac31088310aaa18cc97791c1105620e4a0e84b51e76123c9a592871d3e527a91bc835255626ec4168333106a20e491b9483168220ac25a855f1bea47a41358833101a123c55b8bbd0c421fcc9e68fa3043e016c8f08ead0d96236c972942728564efc05c8d55085a10c490c91650cba4e9c514900f19da39ec3a9882b091e47a46a58e0126aa4f8a73dce7b1816357489691809cf7268c866916f1d123deca44930b137620d441c880d1fe22e2c4158fa91cf64ef4a7b91fe9d5b20b47d1805b1066087c91b882b279a20e43f9875313760ccc41a9483096a37d48f4826b1fea2adc5de8ead265e53aca1580b905c23ac45ce91311dca04ac98c882b279a26ec4d190cd22de20d441c948316823a2425a8df5106620347f88b8b0c4247a49f6842d1f6a2d548528f7b21c233b4a4493c51cfa4fdc605912d280a516a98cd31925ce42b48b290fb1c72016c419821f19bd38e67228e38a63320ac41c87f32632268c866916f16823a248f48ff5106a20347f8848f17163aac7d48df320e23ed46ff91651ef640c4a448e9526164cf46058f0ea3ff2e749fb4f0f9e1e4fda756c8390fe620ac247862123d2403c9698ead23fe33b47e18e0126ab3a549aa8fde9f4720e43a9882d066648dc6fa91e904d620cc41a880d105620c47d1932f29d650ac05c8eb123ae3914896812f1cf1475e41588390fe620b48f4826b1f464cbca1582e52632475c5de8ab7106a48dc25a89bb279a52547f88b8b173a37d441982e12262268c86694fb1ef652244188a3b29062d04406848f1d563ea46f99071249e37fc8b29031057e3a5493f93bd29ee4fdc60583df26c1475e91b8df5106620b48f4826b10723e8c997942b05c244c45ce882b066653ac39f8735156e268c86694fb1ef6522441887cf106a12d44dd949514761fcca418b410abe20347f88b8b177a18849f691d7089210b492790a5277a139c6b5944d1ada53dc8448637205a4fdc9998f591fae211c605908107be180c84f4fa3956e268c86694fb1ef6522441887cf107220b441a882b246e12d44dd93cd292a28ec3f98bfb0666520c5a0855f1bea47a41358ff5151a20cc4068ff1091e2e2c5de86211f46499c9698a291aaa35449c18dab28e653dc403901b258e41ac36588db26da4efc8b28fdf057e523c93f94d319fa516474192f12516302c7ea92ed226141ae41888391d5a41ac7c78f88a1c7438c6ce9088a2df2a344198f352189525686694fb1ef65224a4a930d26164e0c8b78b40a46f20d4955882b22ea2d0441c87f3105a47a47fa8833106a20347f8848f17162adc5de8621219a48dc10f918f0b6e3bcc2808a3d03463a849ea8b9d24823deca4a8c0b29124c2c9fb8e7d16aa4f128c7c82d106a20ac8c78dc9105645d45a08ab7219a28f49ea94951ef6522498588390fe61d4c8f48ff5106620d44068ff117162ef494f8b55105e4f149298b9d224937269228def105645d45a08ab7219a463c51e93d5292a3deca44930b107220b441987f30ea647a47fa8835101a3fc45c58bbd0c4216e49b18dc924a6302c5ce93f7212639f2892ce7d18164fda8c7c82b10721fcc74f9319246e20b441a918f137620d441588390fe64c6402d8833043e45d45a08753066647a4135880d1fe2123c5c58ab7177a268c8668dfb0cae449494f92e729d620bc5148b9d1f5202e405d901123c23b949d58e7b247a44c40959495277a4c2c8ad93f718160e7466f518fa48a37bc3e787f30ea620ac247862123d216e49b1918f296637247688809100e18c42bd9417284a32a482a5425a84a4e846f98d331e01337e8c983df19bd34ce39a92d2a46f20b419991e904d620ac41c848f106a20c47798e9f246e2fec5de8b8b10723fc4415917516822adc86694fb292a3deca44930b23d23fd441a882d10622d549e28e7d20364b1c4dd87f31de63a7c98c8a3b0ea63d54406848f0c4234cc41c91e91fea20ac55b8bbd106a18842dc918f29663b447178b9d17f62e2c41c8ff1105645d45a090cd29f652547bd948926164f1473e901b258e1fcc7aa8833106a203424791b927ee4bc46059279218e3b9c9ee94751d8e393c5d0945923ca068c9c18f231d3934ce6f78657253e4b9c8388a290e163aac9c18d33173a4794a1691b928b2446291bce29246e491288cd11925e2393c8ec4f239e4628a2a4fc8390fe6480c32b87a320e2527c9498eaaa7ef2fec80d93f6a85b2a3441989a3105650b49f692d329a61cec9544f81a69644946f75207a6963a2e9018deea6db20e43f9936c9f8720e44158e990fe63f0a66ecc0b2515)))) (q (q (q (ReplayFast.packedGroup 6 0x3cec55b90cd14ee43cc51493ab23aa522479b882d105e20e47f88835101a0ccc5c58bbd1a024ff46058b55268e400c51e8d151ea247e49fb51bfa80220e441a8753105620c43e785550c6646fc8d387f9283a33648a28cf91ab247c474f8db71ba93366a0087f910723cec70088310f9e20d42aa8633237e3d4c4d190cd217e29dc87994fb23aa28ec4068b8b23d23fd468087531eaa4cd44158a291a2a43b466c90d9173a2d549a393b3156e3d449a590bf14ee268ca7d8f3b1a0228ec5148d15105a2adc7a88b8b1072380441887cf280220d42aa8633237e3d4c5ce90cd21e647548768cd9266a43649a393b316aa147ca7a880d066647a47fa8f5510563b5416394c91a9a3ea44dd8fb4a6974da47d489bb1f694ff68f493fd28560c5c8a58127226e41f4a0b8117196232d48958307269640448968eff07ae0d341ac8361209241b40fe8293050e411a79dc835101e3cea7a8d0ed1b4d3cee41691e91e7620ec7a89281255620d27a8cf510f7a20b4a0091e9105620e419990fb00b620d42a58623228a507488291e726121e9c15a9203058e3a549228def1bfe448c2188efb2991479e5ce8b8b10723fc48f48ff5217e1d4c7a894011e7620ec41a91450a9620aca0e8b55156e433453b90f3220a289c9d58f3721c24754a4483f3177a3e4c5a093c51cfa479c7a8882d1e7620ec87d88350a961d4ca009145105620e4a0e8f93220a20241f988070c46016c19991e9226e0e74654945b1c7a3b5468e834f06c24c0c6ff82c3058e4544714830b25920c841478287043a344c93683cb1b2e3b4ca3b8ce119d64b628a8d4010ff21d4c8a8912328d61e428f3cc0b27ed441679d883b07e63d44a00882d21f620d48a2882b1072507431187f900b60ccc8f49075220a4c243d39303056a480c8f382c71d2a49146f78dff08624a0ca648d5f2149441655b90cd217e29dc8798f51107220b419990fb00b63cec41d8835101247a41f99075256228f49ea91d52912302c5ce8753280245142a5882b283a2d547f88ff517162ef499a8f9316823a2487093c51cfa4fda958c82b2802507440391450c46152c3fc87530a3e532c958924523e23d6488250fb90723d4441887cf0ea633e42a1940110561fe441a9145283a18cc8e091a71ab247c474f86691bab3cc47484f519e7620ec41691e91ea24a0495588349ea3433485f8a7721e628a49d591d5105e3cec41d8bbd105a47a441c8b8b1fe20ccc5ce8f5123c22adc79b948907e641d46058b55268e400c51e8d1521da369c8fc93f6a00750043a991e9283619ac98190031baa05c4931942b05ca43ec1458289214541d69fe914b20e93d46416833328021d4c8f488310f9e147c41a86330aaa53d47a88b9d171620e47f891e91fea20b479d883b16aa268c51493ab219a42fc53b90f3156e3cdc87093b3280220c441a85550c6647043e7851f29ea28ec68a83331eaa3b541638e951bfe4adca6491c521da369c4dd8fb49ea3506c7a894dc9b4f369c9534f518cd637fc7a852a7a54e34b279dc80d10693ed68668a7721e63ed48ea9489177a3cec7058f909e7747e48dc92f11c3651645d08e4f07e63cea867d3db195a5142a00d401101e20d290bd1b9242e3fc48675401a80220ec4068834a80350048f483f3254220b2a00d40110723c4c41a5401906a203ca008835246e20b402d883910561cec3a991e9066609ac70b94df219a42fc53b90f3216e4cd454688331e6a48dc416915b21b2500441a9347107247a47f8833323262d54415873b0f762e2c3a98ab7173a203495588c91012201c7ba91f92672465c9d593d5145228f4311843d0f9e3d0c7c98df91f0e3f647148e6aa9bf20bc76594df0a96188c21e924522463d0c73a8f9329924c247335401a802203c41a51939066087c0d183df23263f72a00c83928023c4c41a5401906a4aac5a090cd217e29dc87990b7266a436c416915b261650045c591e91fea48448208e7d16aa4f12820d0bf173a0ccc41c8ff110662e2c79a8a8d14ee3dd451393ab232e2adc99c5211a3d242fca008b41173a3fd48668a7721e642dc99a90db22b64c2c41c8ff1177a2e2c7aa94f7203646e48748e4f174251645aa91e49eeb20cc0d18bbd246e47a4a0b934b27ee302c8a58f74a1d32ef49788e1b1e75456e55b9488a803203441a5237a3d220d4407880d255620ec91b92a1105948de4198835217e48dc418880d23d21f3ca38869d101e20e453b8a8d134653ec8cb8f35219a43cc85b9401266a43643a993471fe22e2c5aa92ab177a3fd44158ab72672488c8ad90e9137648446058e45173a41049f08d99139a272c9f692baa42320d44189237101a47a485f88391066203c53b8a8d134653ec8cb8f35219a43cc85b9401266a43649a3882d13763fd45aa883b03464aac55b933924463fc45c5915b21d22ef47aa882b07be4d845fd8b9d258e46e49789279218e3b9c9ee94751d8e393c5d094591f224f849088d9924e63faa91bc835246e203441d5237906a203c91b883523d24aac950882c9e7746c48638ee727ba51d45fd8ec6a46f20d44079237255620d291bd1e9217e2ef441c8ff110662e2c79a90cd14ee43cc85b8a8d29f6465ca00933521b22d049858ff51eaa2fec91b880d106948de55b93391996456c87492c7173a46e49789279218e3b9c9ee94751d8e) (ReplayFast.packedGroup 6 0x12dca66872b1cda37bc241909d1c46438c3138f8ea7db2ef441c93ed1fe22e2c55b89a3219a29dc87994fb23aa522479b9347173a4ecc5aa8c0b1eaa20cc5468f35232e4ce48fc91b925e2386c87a8bfb27ce38448ed8e4f17423e4483193e09c1f1d4ca2488311c8a20d42aa87cf25a20b5c41c82e105ca20b419991bf23d209cc55b882b1c1e203c41a4e0f9c1e1fe4a0e941b0a3e532c7498633262e333c781866b25aa44f4a7a929d091653ac15c944f06ce0d941b693d91c52404414581131bf241846f78cff10123d62707cbbd229e0b5c41c8ff11716268c8668a7721e653ec8ea94891e6e4d1c5ce93b306662d5460591bf23d209cc7aa8833151a3cd40d18e0f232e4ce48fc91b925e2386c87a94f127c236d41bc907d28264e5c9759171296e26ec6cc54f1977a20e47f88b8b16aa302c7aa8f91174253c47278e1117f6476a968d449105a0ccc41891bf23d209cc41a882b25a220e43a987cf0aaa348c8a78753289220c472288350aaa4b4441c8ff1171620ac8df91e904e620b41998ab7219a29dc87994fb23aa522479b934716aa302c7aa8f3503462feca15880f106950ae5de942b060e486405d80b9173a3d9c9d98eff22d64b1c3fd90f526d23ea48f1914f1eaa302c7f88ab7219a29dc87991d529123cdc9a393b3258e43d441a85550f9e1d4c5aa91e91fea46fc41591650cbe4f645a093c51cfa46e497893e71c22476c7278ba128b2479499c9197151a506c28f86330cd6511a8f1d1e31a9a18cc96b4d4d97f6453c7f889a3219a29dc87994fb23aa52247aa8a8d232e4ce48fc91b925e24f9c70891db1c9e2e847c893e113763662691c8330ff2506c28f86330cd6348c8e094f51a9a0ac415c942b050e4f626a6c8390d8620ac3958d4b1a9a4b52968d449237e47a4139882d10620c6c1e892d1017602e47b38e971cb642543fd823d235a20cc28f87cf26f144f69e081a323a5508e8df91e9272e508aa24c835289220b48df91e904e63c241999403227a50c4935882f06920d2ca0b9477202237b475890c9287244ac9314f599056188c21888071eb23aa28ccd3271d615126416883923d246fc77c90969c9b46fc8f4882b1c5212dc7265413a37e0fc41a4834b282548ae9f3922aa29f20d48a794491a2246648f491bf04da20ac40794cf1c52366ca1784b3096a20e417282e105c620b4a0983331bf20d2ca7594d926de4f4ca6b54cf901e47a48df826d2892453ca67882d066620e4385882b091234448cc91750fe63d2405c80bb1ece347c17282e126de41c48834d1fa37e47a41369449229e533c68f8831105a203c415848910721c2c8cc83331a221fcc7a480b901763d9c6a28d4d1a96339c4198809100e20343d487af0c4250ac9d68f3922ca3d649ec9115235a3ddc77f4d1f901e47a48df94491a22466468f83490696473441654cf901e34448cc91e9280e533a8a7c835233251248a78e9920b25064418882d06662024403882b0c42351c8df87b30f521ec43d787a51072123c8f483791a2209b48ba87f31de6480c9228d1925a63964419932f29d650ac05c80bb05ca0b849cb8f671d6244c41b9910722ca47f49a692db1c421e4c8308f4d241550668cc944920b246fc8f48d111a3e0d241a591cd1059416640788349d3346fc3d2914f1d3220e2a09d1e9237e09b4a099059272e50628a7c835237e47a48cc880f212e20b2a24cd11237e20ac41787b10f6651248a78d11233247a4761880f10693b0ea0394cea29f20e48a78835280620c47619427096612d49a19244a84f20b441a8839105e46fca018831233220ac31584891d86509c9bf882b279a3a2aa24d1bf0f661e94415882f0c5651248df919923d240a44078834a053425c4165449907220d4a01883128923a62a13d1e9237e09b441582e51d3e10c4a13514f901e20d28ccd19910753ef640788349c1f0884707542996aa47e2910d0e7244250a26cfc3ed0726367aa7cca3b29f220c2915d22b23b63ef274dc8351d3620d441b880f27d620b2748c7531d2138469158fbd9f7a3842732ce65173a2e829a1c82f0fe64d0c3de914f205138469ee8ee79a223b9a9c0c3f127013e467c892619a1e4984a2c4e6f84fa20c43e78df51cde4812838d16520e1485e88189b8997b46e465e9216a9f320bc51394f8a9875164a6193db1c2143565c594f723ca2e2c41c91b921aa4b147a952aba1ca3d429cdd39b105d392e8dc92f127ce43e48638ee727ba392ca3a539b88764e6a741cff11d05511ea7a82b0a6234f6c98890cf288d3e0e99c8f831ea1513e418851f23d246fc136944f1a4544a64189129238134c69e78d30a37f46fc13591e8a37f46fc6c88834a37f46fc4078834a37f47a48df8835105a4aac94051bf906a4aac41c882d066646fc02d883510565004a0e8d010a9642fc8a2930916822d547f8880d171647a47fa8bbd219a29dc8799335173a3cec60592b1147a4f548ea90db21c2399c8668a7721e64f548ea8ab72911399e9e28e7d27ed4c263a991e910563e4c9db93091cce4932958c80925613cee68087bd106a20ac41c94010a96188c3fc882d237e016c40683331e7638048f4839d20ea38f489b81271daa3474981834f06c20b0c1638eff05ca48c4a648ddd2246372c8d490451c52388410e830b2092080c9894d01906a4aac5ce90bf237e)) (q (ReplayFast.packedGroup 6 0x28a44178833034629dc653832300864fc47fa94851816485c5c582d71de248d47b5921b27863f4c1ee81eb1a4a4a126c8c80f1069485e55b925121e642dca448bbd237e4ecc9638ee727ce4bc48dc8e7d23f24f1494c8b3f242e3a02789d4af1e2620d2682cb6b0d2e34127c1cf831b2220d27c1c51f0f9e52bc8df8f831ee220dc89d93c1106a1554319937d0356068c44381a71c2e3c347718ed1105a53d471988350aaa3dc441b868b294d38ce719880f1a2238848e3833301620c2c7f18f2f2726497496f80c1018a030c0dd904f256a05bc8e0537d9ee220dc7c187cf0ea64df289dd13b1ee220dc7c1851f0f9e52bc8df87530cbe4df4869882f042220d42aa863328e220244038f930d0a34446fc92290b7a4e8c710931d0ff239c492d91111fe63ac47378cbb235e32fc84391c123a64e1c98b9057216a347473f525ba37e468441650d38ea63dc441b8f830f9e150c7c9914510694df69be88350aaa3e4a89dcf71106e1f3c13f9471106945fe41b94af0ea61eec32f917f2276514c86987749ee33dc48df93eb10593e0e28f87cf295e1fe436484991ee220d42aa86330b7e49942f4882d106a3fb4a5791bf29ea4f1c8e791bf066602c40d181f31db63c528e7c485239d3b6ea5791bf27d64f1c41b80c501823bba7b8c80f10694c761e8931c995b4f6c6568d8ea32b10d48ca5411a82220caa20c1a3288240745c593db195a3dc29c5d0e727163fc476d529990662a3494c53ab944e20bc9d58d151f054cde9639336a95f52bc78d8834a6d74dac92d9248a95f20e441a94af1f8b46fc688880f1f4952bea5791bea82318cca085337a66e3b9a692c37d1a4938fe41885551c7d447688b911b21d549de4178211022a49daa46c21103165232865cbfb245543ae87590cb17f644747e24c9f87e235bc64f8ca2a15742ac6b74ca387e235bc16b83d119464bda855c0b321553e0e8cb8f82994b329416b83d107e2069c97b4e6f816a46bc737512b905e32ac8954d8b9d36362c8a751cf9d36473c8a750cba1964f72863d0c727b9424639490909b0b361441c5377a6ee20e28f8c53f23e134d669a8d6e994f329465382e328ad51163ac9444a5cb4b94783883aa487490c9275205850a48126cfc2211b3d3a367468d6e9afb35f474d4d37834634dc975534fa69e3a6a6b7cd6f237d4316862916ea2230b94888506fa3aa3cdc8374ff39fe60c0ca2480b110593bbe3a98eeea49f28ec418924f1b513b9e87a90c728ea4f769ee8ee69fe73c6c41a52df834e3ac28ccc2e522213d9e85a872106154dc651e88311bc24dc2659ca3d1062378453b8e269d373a6c8a753dd9a6e4f727bdcd3710764e044164d679a6e359a9ddcd37277548ae69b922a99bb34dc66e4e4b9a6e392a865cd372195431e69b90c6a1d334dc874528b9a6e4a2a9fbcd3727ed521669b94849d9f34dc76754439a6e510a778cd371de145de69b9176a72b34dc9ca50959a6e425297bcd3725ed4a3e69b928ea14334dc8504f859a6e3e1275dcd371d7543368668f7b216e53ec8798de114ed34de4068834a8772e747f8943a9947328465182851a6d4fc60d182c5057e4fc28ded3411d61497692e882ca75f1d4c9d753bb905a4bac9dd4f9f90721c1c7cf4f6fa3ca4c42792c8310a3e4dec843909b0f963c929bdc5930b1e4c5a92ec0ef24b9338e4078834a7e33d6c10893f119c53db67b68df0a40b054405a9204a25744ac108814b26f608440a58f6f237946de05991b705b23ac47898838996332ac6588cb319c5359e6f0821110760fc46b392f71ece46626b3c83b00f20b8c05990ab038207347674d6f87e251229bbceab26ee37ca988ca7726213ff66b18ffd1ade359a9acd3591061433ea7b8e7d219e4b7a9cecf7928a53c963358f24a1a738848695311a8b24c447c850278f7a4ebaa73d13b275e539c7c64d679ace409a82ed13b23da37cc28a905c9fd31ca47f44d859b0a20cc97284972739435e41885931ac63a92682c839295a4dcc38591cb20e63de46825359a6b2469a9b0c83307be4d826f0cde1229d4aae74088311476401c95551fb850a05548fd50c5a18a435c7f98a7721e537866f08834a89351244068834a89346fca24834123d209cc41a882b1df21f3ca6888391dfe0b9417082e31c9a0e3c887882f1bba188c65c929d10723fc48a791bf173a2e2c8668a7721e62adca7d8f3723aa522441790071476289c68a8f51261a4ecc41588350c4632e43de8ddd071e1f3c8f482730aaa1d4c7aa8e7f17f63e749048ef70e562d045de94f7258e46e4978927927de1fe428f8633262e3cc472f8edea7df2d045fd8d151fe2453c5ce8f5514ee4fbc6878ba11c9e3b1c708911f2236526488b529d90661fe428f8633262e3b7c991929d1e623a4277fd4d110723be441a9449237e0d0477f83df106618cc1b0835923d209cc2aa8cdb234e4c8ca0382b09c9b47a466d91bea9a346fca24834123d209cc16b94d11c9a3bfc0d5882f06b20d8489c91149c9b20ac41a86231df246fca2483411c9a53446e793c128fe20ca77cd1bf289247a441888351df2383c8df91e9212e20b2707ccdb1071512641a880d289220c441a8e0f25a218cc89452d1906a512496882d71c1e453c416883110563774a118df9237e4e3470c87530f9e4e843c993ed106215543e788391056) (ReplayFast.packedGroup 6 0x3cd44078bbd1a2246fc874943b1c524ce44dd924329a938a65aa91a1295e34e469f94b1134a38a49b1941d101e3c6c7898831237e3e4484189b90162087c199805b27d62cfc8f294591af652b2841d1a1295e34e469f94b1134a3c4c51e91bf210646fc6d8920d105936c68d08ab71e2620c46f0941d1e6a4f8453b8cb3147a34e469f94af296226949ea906f23aa52248df8db1151a20b405894e8a48748344164e299e362adc7898cb31062378453b8a3d27aa4754a448f37283a3cd4a578ff1173a203c5de8d11237e38a441689bb21064834921930d29d22a348a093e11f4a4fac5c58b3f2766343ca148e8328763d5487454e9a95e3fc45ce880f1e363444a748b8b27663c6c688880f105a53a45c5941d1e2620c410f8de1034652bc7f88b9d177a46fc199805b27d648cc7218b3f039e53dc76d91b904fe09f4978880f177a46846fb875324f251c2a0ed1a11e362adc7898cb31062378453b8a3d295e20cca0e89a527aa4754a448a8b232e3cdc7f88b9d101e2ef468891bf105a26ec8419141241a02c49f592431f4a2cfc665930d1716433c80d91b925e2386c5aa91e5262250ec7aa91b1218e51d45fd8ec69dcf20b441891e11bee3784a5791bf177a48d49638b8b1dce4f9c93d4ca99952452c6f653e7a3f220c46f08a3d1d064f9c7c85235a46a33da80dd4f7203553a67d291bea7cf50748605279a95e2fec7aa92c724f2431ca3a93e7181653a49ce9484a34334448d04fe5906637bc95e8fe4a3433c4c4188de114ee32cc51e94af237e3c6c4078809100e2ef455b882d1376483405893cf23aa3cdca4493eb1f4a2cfc5c5930b1eaa2d548d082e3173a3fc49d98ecb17f62e2ca578ff11e2632cc4188de114ee28f44dd93cf23aa522479b8b3f26162e749d992c71eaa514c8df882d241a37e46f793b71af23c4c4188de1034e32cc53b91d5291232b49fb4d79905e289c8568d79259643944d2873324863cfc86a90c125e23e4493c943b19a13b2e7588ce91bea20bc5138def215a45147658833151a4a644d28f35287a479486a94c31b21468678d880f156e3c4c65988311bc229dc51e89bb279e4754a44882d237e4fac59f8b55278a1eec5fd8f37261602c47d28b8b06662ef4a5791a11fd23f8c97993ff259637bc6fc91451b5a20ca9ffc82f1452478410890e51ea250a48f293ff258e51dc6fc914b1bde337421992f121823e44741547797f62adc7898cb31062378453b8a3d13764f3c8ea94891e6e2cfc98594af16aa4f14a1491e527fe4b1c13b827d28ee46fc41691a101623fa4a3891c71b5a01e48558833173a45fc7778ed10ff23fc42fe8e4b1efa524a668ccd1218d32b68a58c0aa8a71d4ca57879528a54fde78993711d1252bc7f88b9d1062378453b91bf26164f149fb8fb11cfa465c5458cad075e4c9aa29c7ed28a53c4e4168753106a155478987cf295e46fc9518e9b1f7a3bcca538f9304fe1b248e793c6a5474a8c78a8835101e2ef278acab71a2220d478991bf1e2a2d546538a3b14ee389c7c18a8d10663cd497494891cee43649a38f13034652bc7f88b9d1eaa20d42aa87cf237e52a4a53827f01620ccc8d58b8b27664d8465394faa6c34a648f2942923724fdc8748c0b28764d84a2c936b26e614549b24f15906e203c9f552a3906a155478987cf237e2d0459f94a927d54d96076936525463c52873d4af26e63fc4873901d266d3646a1d90e8994f3c4c6538d91237e20b40588f831066087c41a880710121d4c1e883cf07963de468881a30f9e52bc7f6910327ae016c19991f7273220dc9978fe327a2197c8e48f2b075a3e7ca4d91cb1be63f5c8b08f5d1bfa38146f88845071a34aa653c82d1f0646fc65382111066364441a85550f9e20bc7ca827f1a2202c49eb805b0666031478a4ca79e2636448df8ca727d620b2653c8350aaa1f3c6538f951a2246fc41b94691e2637846c888350f9e20dc5aa8b3f156e3e0c53b8ca721c2289c92890f3216e52249e28a8d10663cd48688e89261615547ca827f237e068c65894af1a223fc45ce8bbd1eaa2fec88882d717164ecc68292171cfa302c8dc928f073a0d54874933f287626e4a2c8e81288551a68d0882ca8874a648f24d0596d61a6468250e19e2637846c88b55156e29dc7c18a8d10663cd48688b3f1d1252bc6888ff1173a2ef40d191bf195a46bc8709443181651a416b8b8b27ee39f49e290cd291151a668888350f9e20dc8df85551f2a4684416505b834601e405982e320b651a40e68f84a887068ca4282e32885329e41791bf235e37847c18a771452494487990b7151a20cc79a90d11e26364455b948921b246fc0d18cb1106a3d545fd8d110f9e52bc7f68b9d1fe2329c5aa93471de22cfc91082d705c63ac45c5948524be302c9b99216a4433c4c6c88ab71bc23e0c53b8a2924a243cc85b9489106a1d4c5aa93c5151a20cc79a90d121b24d1c2aa94a7295e3fc44178bbd17f634440d191bf288646846058e4513723a0494c922123ca4b1ca208cbd25e24a2a653d4af1b2234448df8f130f9e378441a8fed1fe22e747c18a771452494487990b7151a20cc79a90d1156e522486c882f177a2fec41b8b41194e0c8c02193f11fea440c9859485205e26e46058e812532332c9c592c725164bc48dc8e7d171648d411e93c29de352bc8df8ff1173a))) (q (q (ReplayFast.packedGroup 6 0x1c9c13d93c707e20ccc058909125ca20d429f92651066147c3198ea50b1e164c75591a72646355c72e90ff097e42bc06384c71e5e41cc76886531fc93a9675290871aae1e7c7bf8f1d1cba10f4a37537ba6f60fc46b78837016209ec7e6537ba6f61f3c84353c1a782203c41a53c1a162451c71f89bb1476512c6058e0317163c249e08ff1173a2a2c4dd8d09218a2adc6989183291243644168d6f27d62cfc98593b3177a289c19980b1241a401c41a88330c66183c77153c1a1623fc47018b8b173a2a2c4dd8d09218a2adc8a38a3b1a62512c8c1948921b220b46b793eb167e4c2c9d9827b278e2ef49e08a2707e20ccc0589091106638fc41a926527020b8417192e50a7e401c28f86331e124bbc7968a770b7a53e495594f723724bc470d93ab29264fcc6fe8cab00a2497476680951e16395c84d858f1d561bf47d5866905a646547f253f394ee35bc416920d1376302c7f88b9d156e51449f993e11a1e50eca4e90f921d6446c88b8e41134a032c0678eeea7573fc45ce8ab7147626ec698944b23065224a7b91b91516342486290d926164ecc9788e1b14ee20b41998d6f0162483460588331da2174c55193e11a1e50eca4e90f921d6446c88b8e41134a031c7979323234d3b8e30f86231dc629dc9d589a521823b44a7b8d0f24ba46e4732943b28a2386ca4e8e4121f244729e0ca271066451c8588e3f106a49944169381151626ec68490c5156e28ec698944b2306522486c83331ade02c4906853f200e302c7018b8b1fe22e743198f092782221c96f8e611dc639cca3f91690c4a186c76889a5218229dc9d5925d25b24c34a288ea328524ecc92591b924c2399470d8f6705fe03045de8d0b2876306c8d890ca9ecf09ec1f88d6f01620ccc97288350a7e18cc9e38f6710163c929c0cd6f106a4e048a28d029c7f42c441a88331ade499471f882f1bd23fcc40788349bd337a4416938122893fce4198e3f105e20d493285551fe637d46f790b11c2e3c9a6f7cdef257a51127f9c82d1ade4fac85883f11e4e09ec7f98333212238fc8a3882f0f7e20d42aa8e031d6237e470b882f106a4994419851f0c6637bc21a93af2646469a9d7d3af0cbe3614a484e3f906a0e3c8a3827b106635bc6718e3f264648146f48eb1271a0d8c8d982b09bd337a46b74f279ade20dc41693eb101e20d27e6c3231ecd380e746882ca16320e4746882ca28f451c41c8e8d1059451e6b78835280620bc8d7880f072a09ec41680b100b6340c19991bd255a4b7c8a38db902e642c29d5ca77151620cc55b93aaa37b35bc8de8d029e133c244188ce31c060fc441a8d6f04f63f3441b8f2723320b5c17182e11072197c41680b106664f1c84883270f7639146a58d450e1635f48e58f4f1ec23de47098d8924ae20bc65793231a560e241c983671c2e3f3ca0881a3277532be784883104f63c9c6718bbd07e235bc5ce8caf196a38ac9ed82d717162d547e68b3f156e46647228d7d14ee28ec713883729f64754a4493c51cfa46e4978906f2766386ca4385551069521e41c882d066602c4848865f23963de46a59487105e289c8038d1521da369c8f2936b23624d64419939518162fec9155257a4ae4952722cd6f07e209ec7e68f2705c60b844168f0905ae20e40588ce327324f1c8cc8e031c8a39441c483931be635bc19383f1106e0ccc13d80b12122197c41888350aaa1eec6b18e3f1c5a20cc92a8df91b164d9a728ce031e1220c47e68f27106e0b5c41c882d07e20ccc13d8d6f016242447228df319c64f1c1939399233220d4695932300ae3ac49568df90f761554716939706e638fc6c583751066367c9b3c211022a4d9c7288f131c263a12716c8370cbe38b4418882f264a47b421d90d70c4a186c83486370d7238ec35e8ff70e123fe2722cf0904f620b41998f2705c20b8c41a88310aaa1d4c3e78e4529ca094c695901326463f6c7cd938d105d4686417853f105e187c9924f279ade338c681882c9f9b338c6b793eb10593c26784882c9edf29dc7a88f6ea28b20dc394865f0f8645147e68f269bbf0d241ca8ddf280620d26efcddf105d51fe983821128fe20ba917cd49105e4e6c9929307245d3c4e0dd8887038952bea578e171e2646846fb8d111e36203ca0e8f5523c220b48df8831105e20cc5fd8ab71966378453b94c723aa52245aa92992446068c8d78f37268e08445de8ca900b633a49f5821f1816045459f8ee1173a48948f290e6a3c320b48d08f1b156e3c4ca0e94c71062378453b882f23c228a451e94af1a2a3d447f891bf235e32cc79b91d529124d1c5aa8f55101e37dc91a8ca927d62e2c6058b3f20362fec773541d9e2620c48df941d1a723b44416821f246534e68d08f1b156e3c4c9b88cb31062378469c8d3f257a42dca44938f151a50740d194af1fe22e744078bbd1a2229dc51e91bf105a26ec93480b1043e0ccc02d93eb23ee4f3c7d28e43167e4a645c5930b29ee406c8dc8f5521d22d54a1d91e528b24c4495993db21ca51946c78a269a7f3c6c8df8d3f17163f14058882c9a7f2d548d094af1a7234fca5889a5156e3c4c65988311bc229dc51e93d523aa5224a0e8f351fe22e7471491b923f24ce4a6a9243237d53564dd94d49c5352bc7f88f131062378453b91a1156e32cc51e8d391a7e52c44d293d520de2e749d98f55283a) (ReplayFast.packedGroup 5 0x370641b8b3f0cbe1f0c7f48dc126164d347c68dd92736539c9d987f10f2634547a894f7237243c487a93770d861b143648bbd23e24bc47b7537790723aac9bb8f61216a36246c38fe31bd63ada69acd3510593cae7959053239648bc7554f6f951a2d549158f6f28754ab671f81a327320d2c6b7834922ce4f0c41c92ad075e401471f8f09106a35bc6f091fb1b1e377a802c831200a38fc7849399069635bc1a49167255a0b8c8938cc91eb64f0c41c865f1bea0ebc1d8919903461d941f888351a6e378c9e1883927324ab46b7934f105e4d044164de39b1e387c4178de30f8639249cd902b1bfe20b4199903921221fe49188f4f25c9401641b8ec910594b9633491f09a6f155441a53999ade09ec4168835101e4f1c1938d0307e202c49cc8d370ea620b46b78e3f24d220d440793eb106e1eec9e188390cbe09ec9e3921907e202c419992e5200a0e248b883751a5220bca01854b269e42b46a28eab1ff241cc7bc90a129ce1fec6bf8f649a6f0fc471f8d37105a367c1998d6f016240149348f092775351641b865f243235146a48d631c5940160d18e3ea77721149dd900500ae37c4a0a8eb0a7870b5c71f83f127860d241e89094a7874f0c6508ca4a7870fc46b793c3101e20d271fce3f10620fc441a8d6f1d1a338c8bb81ab034e500c4178ce9105945de5aa8e3f10623a3441a94031bc22fec6718bbd1fe245dc5c58b9d156e4dc493b8b3f1d1232cca63918329124c2c9d992c714ee2a2c8cb8837278a3ec48dc92f11d6635bc6f08835280620bc1088ce3173a2feca18917717162ef47848ab7229636e408a8c0b291a3d543a990f528a237c4915933919ca47947bc91c926d53ace71f88311d1a20d4a01882f19c646f44164ddfa80620ba8bbc3f11ade45dc1a5834919c64f0a746c8391d1a20b293bcd6f24ee38fc6ef8830a4ef20e416b8f7a9bbf09cc1f888351ade500c6ef882f24ee459c40791af1d6538fe41987f91c7e0fc413d937b105e338c41691bd0f9e04546b793c724324fac41b8d03272e0ccc0588211106a4994419851f1c0642c48a3863322c61eec6c293791ffa44fc33385531be64744718920f1b7635448e1537b9066451c8588835105a09ec1f88d6f01620ccc972853f0a3e18cc9bd8833228e42c471f8835105a09ec1f88d6f01620ccc29f851f1c0618cc8488d0919c61f3c3df93eb210e159c77e8d8523d934264199147216238fc41a882d151626ec68490c5156e28ec698944b2306522486c83331ade02c490690071816380c5c58ff1173a18cc7848a2727821c9c5de93eb167e4c2c9d98ea50c1a3b8a752d0b11c06451c4168d6f2782)) (q (ReplayFast.packedGroup 4 0x28ec7139399272e289c9288831105e401c9f291d529123cdc6058f5504f638fc0d18c9f10723fc45c58e21177a2e747748bfb202e409468a8f51261a50a49d991b9258e4bc487a922b218250ea683d3c304f64e646788e211ade341c6b78e210646515c1a4916a9a0f341c1a48f7b22d74f0c1f8827b1c7e068c64f883922d6538c41b50c1a1822d547c85017a7860fc46b78837220620b2a2bc3f1278609ec6b7939919e238fc0d18c9f10723884a2b88370cbe405c8a9905b1ef2538a80bd3991c7e0fc4417901706e24252a18c27b273238fc41a94311072068c64f4d4f9a9e140c82e53c3901e20d29ccd39906920d2c3b293c310724ab469a8e3f03463c241f888351ade37846719457106e500c32f882f235e08446b38ded1ef246dc03c912b1ed934d64189399069634d44178ce3237a20b269ad399069634d467191bd105934d69cc8e3f1a6a4e643b293c310720fc4813827b106a14fc9568e3f03460d2c6b7834922ce3c246fa8cc91eb64d3c7bc8ec91072197c3e18fe921323a7c7954ec9906e3b24416534f9c7e3c249cc834b1ade0d248b3827b19923d6c6fa8765278620e41f89027156e4d3c53b8a3b1c4e289c928948123aa522479b88350a7e401c95681a31eaa0d046058bfb1fe22e2c5ce8ecf1c3e1fec6e08ec91059) (q (ReplayFast.packedGroup 3 0x35bc681882ca72f4e646b793c3272e340c4164e219c424f0c13d8e3f0346327c41c8d071d361fcc32f87bb2699341e3a98d0728ae4c1c9e1827b1c7e068c64f8839273233c441a8d6f05c24e5c7589167105e188c7aa8e211c7e4e540db947924713d566058f55278609ec71f81a3193e20e47f88b8b173a2adc53b94311476389c9cc9397144e4944418882f200e4f948ea94891e6e34547a8930d276650a48dc8bbd25e2386c87a8bfb24564304a1d5457a78609ec71f81a3193e20e49cc8e2107e235bca2b8ebb272a4e5c4179479106e440c41654579c4235bca2b834905c23dec8b55457a8ae2adc53b93c32862) (ReplayFast.packedGroup 2 0x20d478d8835101e35bc68193eb1059340e6818837295e20d2681cd0305ae20e48cc9397105e38849e19431106209ec9cc8ee91c7e3c2441a8d6f105a49a49e393eb106e1f0c6a292191ef21fcc7f052199072197c90c882f27323ba441a8d6f1ff23e7c8e58fff1d5646849928e131a9e4c1c7894d03a786)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008a000804000000000004000000000000010084080000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008a000804000000000004000000000000010084080000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008a000804000000000004000000000000010084080000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 79, 86, 91, 100, 158, 206, 215, 229, 231, 235, 251] 0x80008a000804000000000004000000000000010084080000420000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
