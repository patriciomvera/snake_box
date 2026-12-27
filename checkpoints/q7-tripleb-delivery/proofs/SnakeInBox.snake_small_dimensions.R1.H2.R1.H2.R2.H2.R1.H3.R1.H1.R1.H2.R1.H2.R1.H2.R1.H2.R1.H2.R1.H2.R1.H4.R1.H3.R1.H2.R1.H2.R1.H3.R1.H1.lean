import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746689d)) (.fork (leaf 0xee1a433827) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbdd742e6)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x5)) (.fork (leaf 0x19224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf5de4258)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdc5b124a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x13e2744d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x134838)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xda1ac3284d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x121892)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xde13c1780f)) (.fork (leaf 0x1a626c49883) (leaf 0x151872))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1468dc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe6dc638a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1de3ac678cb)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11ae2e26e)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 3 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 15 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d21e434867) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11f80e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19e2444788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12f82e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfa1d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba3544e895)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x114621440)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xde19c2782f) (leaf 0x141852))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd4da2246)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x109e0c264)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1021fc3d86f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xeddd4254)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb4d62234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x122e3e272)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21a433865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11e80c)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6704e)) (.fork (leaf 0x15626c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12e8ac)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1161ef)) (.fork (leaf 0xfa1d439835) (leaf 0x145683286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xee1cc33863)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11161b434)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1da1b43284d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd0d9a244)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2744c895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x102159) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb0d5a2b2)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11ee36270)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x120810)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x15222414809)) (.fork (leaf 0x16224447889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xffdf83ee)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xee1cc33837) (leaf 0x1458da))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe45c124e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x17e2ec5b8b3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x10c15f) (leaf 0x11762726c)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61d439853) (leaf 0x142854))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd85a9248)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x20230440841)) (.fork (leaf 0x1b22644b889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10ce12266)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12622c41803) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf1ddc256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb8d6a236)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x126645274)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xbfd782ee)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x4e01c)) (.fork (leaf 0x11e23445883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf7de825a)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdd5b324a)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62744d893) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x110619430)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21b43282d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xced96242)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xea1541a815)) (.fork (leaf 0x1aa2744a893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x131832)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe7dc838e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x138840)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61b43584b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc758723e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14620c11803)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ea1d432835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17e2ec4f89b)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x115623444)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd65a5348)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10ae0e264)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12b8a6)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb6d66234)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x124e42274)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21a433865) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc357f2fc)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2744688b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfbdf025c)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc71873)) (.fork (leaf 0xea1cc2a835) (leaf 0x146685286))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe05b924c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc4087f)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11361f26a)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3ac7186b)) (.fork (leaf 0xde1ac3382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2d44a815) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1328b4)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12a824)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1398c2)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcad8e240)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x16228448889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x101dfc260)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021e43b869) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3946a8c5)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x118e2a26c)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12581a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xde19c27847)) (.fork (leaf 0x1b22844c889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10de14266)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023fc60881)) (.fork (leaf 0x18624c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf3de0258)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbbd702de)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x128649276)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3546689d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11d88a)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x7)) (.fork (leaf 0x19226444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12d8aa)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdcdb224a)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xba16c2a853)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10fe18268)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1b43582d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xcdd94242)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xba1540e815)) (.fork (leaf 0x16a2644a893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x103e00260)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe75c738c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b235c6a8d3)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11be3026e)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 30 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc658523e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11620c05803)) (.fork (leaf 0x19e27c4788b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfe5f525e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xea1942a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c5b897)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x114e22442)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021c43786d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd5da4246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x720dc1a833)) (.fork (leaf 0x16e27c4b893) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10a60d264)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f63cc758db)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xeedd63aa)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb5d64234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13a844)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 17 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xd219c32849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc2d7e23c)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x6b056)) (.fork (leaf 0x13a2444688b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfb5ef25c)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x2023c4778d1)) (.fork (leaf 0xea1cc32835) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdfdb824c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023e440879)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x111e1c436)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de3b47586b)) (.fork (leaf 0xe21bc3382f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd1d9c244)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xda19416825)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153876))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x106e06262)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee35c5b877)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeadce252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb1d5c2b6)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xda19431845) (leaf 0x11fe38270)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc9d8c240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14224446889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x130830)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x128820)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63cc5d8b3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x117e2826c)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xee1cc29833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd95ab248)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xda19426845)) (.fork (leaf 0x1b22644a889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x10d613266)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x18622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12c828)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb9d6c236)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b846)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc0d7a2f2)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x5702e)) (.fork (leaf 0x13623c45883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf8dea25a)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf21d439835) (leaf 0x144e82286))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12689c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd219c32863)) (.fork (leaf 0x1b62744d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x110e1a432)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1b43282d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x122814)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a25449815) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x105603262)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x1478de))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1298a2)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc728e3)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11de34270)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 4 6 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xc7d8830e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12222408809)) (.fork (leaf 0x12223c46889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xff5f73ec)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21dc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722dc5a8b3)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1368bc)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x124898)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x133836)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1021fc3783f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf0dda256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb7d68236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125643484)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d21c434867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc4581300)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2744680d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfc5f13e0)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21d432835) (leaf 0x144858))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe0dba24c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be33c4f88f)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x113e2043e)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63b47586b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x123896)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2644b893) (leaf 0x154878))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10960b264)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1021f43d83d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xecdd2254)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11a804)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x121e3c272)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea39471865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xcbd9031e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1025fd3f8)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021e43b839) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe65c5388)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1a233c668cb)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1378be)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdbdb024a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xba16c2684b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10e615266)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c470881)) (.fork (leaf 0x13224444809) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf4de2258)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xbcd722e2)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12964b276)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee19c23827) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11d80a)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x85)) (.fork (leaf 0x15226444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12d82a)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdc5b1360)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b5))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1348b8)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3b472865)) (.fork (leaf 0xda1ac3282d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcd593242)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1035ff3fc)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe75c7250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63ac6d8cb)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b62f26e)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 12 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21a432829) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11f88e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4888f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12789e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be35c4f897)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x114e2226a)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x109e0c416)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x149862))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xee5d53a8)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb5563234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xd219422825) (leaf 0x12363f272)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21a433865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11e88c)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x6a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfadee25c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x2023c4778ed)) (.fork (leaf 0xea1cc32855) (leaf 0x145683504))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdf5b736c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c440871)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x111e1c268)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63bc768eb)) (.fork (leaf 0xfa1b42682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd159b244)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x106605262)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea5cd252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb155b2b4)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11f637270)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x120890)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19222424809)) (.fork (leaf 0x1a224447889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1005f93f0)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe45c1380)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3cc5b8b3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xee1cc31853) (leaf 0x1428d4))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd8daa248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba15426845)) (.fork (leaf 0x1722644a889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10ce12422)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc778bf)) (.fork (leaf 0x14622c41803) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf25dd256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb956b236)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x126e46274)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746689d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x102139) (leaf 0xc05792f0)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x4f01e)) (.fork (leaf 0x13623445883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf85e925a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21d439865) (leaf 0x144681286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12681c)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x20238440861)) (.fork (leaf 0x1762744d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x110e1a268)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xe21b42682d) (leaf 0x140850))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcf597242)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x129822)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac728e3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1388c0)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61bc35863) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc758730c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x18620c21803)) (.fork (leaf 0x11518f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b514))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63ac5d8ab)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13683c)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63ac6586b)) (.fork (leaf 0xf61dc3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x124818)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10ae0e41a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1021fc3785f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf05d9256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11b806)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125643274)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21a433849) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc3d802fe)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2744888d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfbdf03de)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf21d432855) (leaf 0x146685508))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe05b9370)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba3344e88d)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x113e2026a)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63b4758ab)) (.fork (leaf 0xde1ac2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x123816)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xde19c17827)) (.fork (leaf 0x13e2644b893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x108e0a264)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x102a03) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12a8a4)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xb355f2bc)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12163b272)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da39471865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xcb58f240)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xda1341680d)) (.fork (leaf 0x1a228448889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1025fd260)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021e43b859) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe65c5250)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be35c678c7)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13783e)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61cc29833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdb5af24a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22e44c889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10de14426)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023e470881)) (.fork (leaf 0x18628c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf45e1258)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xbc5712e0)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x128e4a276)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3546685d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbf57723a)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x87)) (.fork (leaf 0x1922a444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf75e725a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x143856))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdcdb2362)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762744d893) (leaf 0x2b9))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x110619268)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea39452865)) (.fork (leaf 0xda1ac2682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xce595242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2744a893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x103e003fe)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11c63126e)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x116a2b)) (.fork (leaf 0x1d61b435863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc6d8623e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12620c09803)) (.fork (leaf 0x19e27c4780f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfedf625e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x14227c4e89b)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11562326a)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1021c437831) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd5da4346)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10a60d418)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1021fc3b85f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x12b826)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb6565234)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13a8c4)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xd219c32829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc357f23c)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x79072)) (.fork (leaf 0x19a2444688b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfb5ef3dc)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ea1d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdfdb836e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023f44087d)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1358ba)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3ac718ab)) (.fork (leaf 0xde1ac3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd259d338)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2744a815) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x107607262)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x148860))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xeb5cf252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb255d2b8)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x139842)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xca58d240)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1a224446889) (leaf 0x150870))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1308b0)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1288a0)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba354668c5)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11862926c)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61dc39833) (leaf 0x14167b284))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd9dac248)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xea1942a845)) (.fork (leaf 0x1722844c889) (leaf 0x15787e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10d613424)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023fc70881)) (.fork (leaf 0x14624c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12c8a8)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xba56d236)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13b8c6)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 2 7 (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc157b2f4)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6604c)) (.fork (leaf 0x15623c45883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf95eb25a)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xfa1d439865) (leaf 0x144e82502))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xdedb624c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xea1cc32863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11161b268)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d239454869)) (.fork (leaf 0xda1942682d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x122894)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1422741081d)) (.fork (leaf 0x16a2744c895) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x105e04262)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe95cb252)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc758e3)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11e635270)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 4 7 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc8589310)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1322240c809)) (.fork (leaf 0x14224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb215429845) (leaf 0xffdf825e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc39867) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe3dc037e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x10115f) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd7da8248)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422644b889) (leaf 0x15687c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10c611266)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10ea1b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf15db256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb8569236)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x125e44274)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21a433849) (leaf 0x13e84c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc4d82302)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2444788b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x17a2d44e895)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11462126a)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x620bc1682b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10960b414)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb4561234)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12263d272)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21b43582d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x121812)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13625449883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe260)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021e42c839) (leaf 0x14685c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe6dc6250)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1da3ac668cb)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11a62d26e)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdbdb035e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbe16c2784b)) (.fork (leaf 0x13e2744d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10e615428)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x20238460881)) (.fork (leaf 0x15224444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf55e3258)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xbd5732e4)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x129e4c276)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c423e4f59901e205c4914f518faa3d427abc38b06e23d56194832b1d553d4e7a187af1ea31f647584f4f8b7624227a6c4b1096619727a5c0d301aa3aba7a4c7730eee3ab27a3c8d112293d163a689109e87244c3d58e910f5d3d06190831d1d553cfe48483931e7b01dc0594f3b855e3c0279cc9090726021c0594f37864e0c947554f3585f60c047574f339afe363a77ccef917c53cc677c8be09e5f3be45ef4f2d9df22f72795cef917b53bb67768b009e533bb457f4f279dda2bf2792ceed15f53c8e7768af89da73b4c5794f219da62bc278fced315dd3c767698aec9e373b4c5754ed79dae2b5a78cced715a93c5e76b8ad29e2b3b5c5684f139dae2b3a788ceef158d3b7676e8a749e1f3b745394f0d9dba29c2785cedd14dd3ba67748a549dc73b8c5224f099dc6290a772cee5146d3b667728a349dab289c76a8ed914313c1e76a8a149e0b241c3724f03920e1832780c38306e13bfe2cc88eb0d413bf62f085e312453bee064890a9df32f5c75c8bd89def199433386690cd63ac43b3876b12453bd60bb890c9de701dc0374ecf906a20dc7564ed191ca21ba76fca4d149e3b6e2ab808912253b5e5658eb715993b4e5738ae91dc304744864ee79606050c5824eed95ea3afc57b4ef1956e2ad4545894f15193bbe53c8eef1dd63b745588ef114ca29d45428eef1dba3ba45588ef115662a6454d8a8b151a2a045398eed14c53bc65518aa114b6253452e4eef9dde3bc476e8a771dd629a47738a591dc6292c7708ed31dae3b6c76f8ed11d9e36346c589da9d9f3b3c4f44ed19da227da76fcedf14013b6e76d8a0e9daf3b5c50f4ed39da628ba770cee114793bc653c8a889ddf3b747758ee9153a2a7c5458a8d14f22a1453a8a671ddb29545268947149d3b5676a8a031d66281276aced5140d3b765358ebd14d93bae7748ee714ad3ba67748eeb1dba3b6476a8a291456288c50b8a191426281c7258a049dd73b9451c4ee99dc6291a773cee71dca3b8451d4ee79dc62922772ca311d7628ca771ca3f1d6a2902770ced31dba28b2769ced71da6287276bcedb1dae283276dcedf1db627fa76fcedf1dc2362c6c489d89dc33b3c4f34edf9da227d276eced31db2286a769ced71da6282a76bcedb1dae27f276dcedb1dba36246c389d69dbb3b3c4f24edb9da227ca76cced31daa2822769ced71da627ea76bced71db2361c6c289d49db33b3c4f14ed79da227c276aced313f23b5476b8d831b02274276bcecf13bd3b5676889ec9da73b4c76a8d851b06274a76acecf13c13b4e4f78ed1920a27aa767c90113b93b36004899900153b2e004899700153b26004899500153b1e004899300153b16004898b00153b0e004897100153b060028933000d3afe0028931000d3af6002892f000d3aee002892d000d3ae6000892b00053ade000892900053ad6000892700053ace000892500053ac64838903123d3abe482890112393ab6481890712353aae480890512313aa600588ff00113a9e00588fd00113a9600588fb00113a8e00588f900113a8600588f700113a7e479800a9d3b235c0054e9b912e002a74cc89500153a5e449800a9d2b1bcc0034e938de2001a748c6ef000d3a3e37680069d1b1bac0034e8b8dd2001a744c6c500053a1e360800a9d0b1afc0054e838c2e001a740c615000d39fe30980069cfb18440034e7b8bfe000a73cc5fd000539de2fd80029ceb15ec0034e738af2001a738c577000d39be2ba80069cdb15cc0034e6b8ae2001a734c56f000d399e2a080029ccb14fc0014e638a76001a730c539000d397e29b80069cbb14d40034e5b8a66001a72cc531000d395e29780069cab14b40034e538a22000a728c50f0005393e28680029c9b142c0014e4b8a12000a724c0070a0e0012723c0070a0a0012722c0070a060012721c0070a020012720c00709fe001271fc00709fa001271ec00309f6000271dc00309f2000271cc00309ee000271bc00309ea000271ac00309e60002719c00309e20002718c4ed001138be27580089c5b13a40044e2b89ce0022714c4e50011389e27180089c4b13840044e2389ba0022710c4bf0011387e25e80089c3b12ec0044e1b8972002270cc4670011385e23280089c2b0ed40044e1387660022708c2a30009383e15080049c1b0a7c0024e0b853a0012704c29b0009381e14c80049c0b0a5c0024e03852a0012700c293000937fe14880049bfb09bc0004dfb84da00026fcc26b000137de13480009beb099c0004df384ca00026f8c263000137be12f80089bdb09740044deb825e00126f4c12d0009379e09580049bcb04a40024de3824e00126f0c1250009377e09180049bbb04840024ddb823e00126ecc0f70001375e05480049bab029c0024dd3814a00126e8c0a30009373e05080049b9b027c0024dcb813a00126e4c09b0009371e04c80049b8b025c0024dc380da00026e0c06b000136fe03480009b7b019c0004dbb80c600126dcc061000936de02f80049b6b01740024db380b600126d8c059000936be02b80049b5b01540024dab80a600126d4c0250001369e0028023000d36960028021000d368e002801f000d3686002801d000d367e002801b000d36760028019000d366e00080170005366600080150005365e00080130005365600080110005364e000800f00053646000800d0005) (ReplayFast.packedGroup 6 0x2e3c5c0896f1705438e625875b18994386167890ea1bf02cc48450dd8236103286dc90f05a624dc16750d99eaa122286bc27f12254146828852712154356488874f08161b8c48a508b9ebe422c75850d389a208aa868c17f1219433e08b890ca19b22d44578922a197152c2a68547122624241c380b2a1930dd44be836ea0d7244415483a120d5431e13f84a507d543163eb87d312453d6e7ad8916a18709ec20a83eea183242405d8937016d42fe4518775122542f61be839b06f142ee2b58f70a173116c09c843ca16f094c35e890aa16b08d411050b3837606e475550b187420e8c48590af8ad617127eacfd5122d3bbe0a082209e23243c72e8e630e3d3c3e1a387db12253b7617989109daf186430d8eac9da73acc2894eed88263e5a6fdc90f0df6220c3944dd99bb237ec7554ed598960c4c62650a9a1523b547768ed31e322b9476b8edd14f23c3c5408f111de22a5276ecf111de23b7454c8aaf1dde2b2276acee7161d42a65888b1e9dcb3b9c5864f199e323b947718aaf21523b7454d4ee5958a3b8c5558aa115462b0c55b895115693b8e8548a9714f242b67868a7ca1533c347878a829e1b3c3485490ad1dc63b948558ed4a15b3b7c52950a9a12a2982855d0ab2152242c5108527144542ae488890d1446014451050a99442414451150a797923b0c5e550a598063b0460250a39822428c60882b31825428e48790a318220aec60950a392221bfc60950a1a142242c66583a7199942866658fd919993ba6691902d1a493ef67de8d4f092e35327decfbd122d427e6b78ecb1ae13bae6bb8ecd1af13b767878a871dba42547758a649e1f3c3c84f8edf1dd1427e84a8a629dbf293476f8909010a293a84ec915213a2fdc1478bf4a13b24445fa86e317ed426e1dc8f74a13304440c2817ea12f24340c480411ecd3e3648b8fa91f1a227284aca5b1f022972849cab5156e17c42f68eb0a123311462c8c5b1896313461f89831869423e03c806e9bbb24340bb8ddd02f5423648b88b90c462292845c6d30e51422640187ff1245421e33486671ebd421674a8eb0a10721dc4e08870a103153c3275067a0ce41da83fc7810a92150a83ec57f0b023ab283dc3190eb6243a83cc90b0abe171c738865ca0ef1c3c38a8370a0eb342420e8d0aa0e71ea4489507186360c54757506f922e22744e388a4a0db120c48b506b92223cd475780431f1141a6416882f1d59419e37d838b121d419602482eca0c7242c2e4903b20c31754758505f833a067c755505d8b72242282dc94903a9416609c8103030a059a82bc1f30206075a82ac19f00dd414e38687131d594146027890ca09f110c1e283eaa09b0ef4825c3ed2093105420b8eaea08f10fc2228920a08b244417982f7127e410e7ec890aa0831d943b78eb0a07f244c36c87f10ef622dc81b503d92261ebc4dc87b0a077242c2e48e690b8940e66ef8deb081540de3d58912a06b07d47575033810602ca768c3bb07823b4448b503183a2250c0ea502f894e0a1442283eca05b1144443890ea05704147cb5029882e04141f85027849a04d47b45025881e256c20450239d623b047a550218be617d44914f8d8f263e3280fc5850fd53ef66a68d4f1f7a22f4489501d8fca1f84758501b894a0cca80cc95902f9405e33c8922a02b1f2448a50138e061c82808c2f11221403e59d8b4ea01b2e040fc8b82a017206c3f550098abe1972803c99d0b9d4016066890aa0071ecc48950018f9e26943e64fff921a3e8c4ad8f669ffb242c12680ce9feb1d847fa4ffb9a6e3b1c69c4ff992d608827d3c2491f4d3fde1e184869feb17644144ff3819e242a7f8ceb10da61eca7f7c90b129603227f6c8a1136a229a7f5c373130a0dba7f4cc6f19053f9e66b8ec519b13f6e6ac8fda9fcb242c12680c89f9f3f3c4874fe3930e12127f0c3c308fd3f7e488845b05e13f763c2878f06dd3ee67dc8d629fb73ee46b04fc59f8a244a7ecc82512293f5e1dd8fc69fab121c4b4847c9fa7088c4b3821e9fa3243c7458e8d0e3d3f3e39a872f0e453f362bf85429f9720343fc83709f9312642414fc7922e12c47c84fc5866e25dc19c4fc3921a116c7b34fc190ea273c4394fbf9a1210646854fbd9a9a129c6a74fbb921e1c844de871e9f7335747648d5e9f6f1e347674fad9f5a242a7dac63d0c763ab27d2c78d1f493ece485859f0b52172a7d8c8df11e93ebe48a87851ee223447b9865d1cfe3ac27d6c5c5134e171a7d5ce751d613ea631c86351d593e767ce89089f4f06cc10f4fa58f163ab27d1c18112193e860d382209f3f1d543ab89229f3b16cc4d385b09f3739cc7584f999192233c4914f9787de25dc1f84f91922e06847c84f95922a1f344e487c69f2724443a489bd0e8d3d4e7a989129f2312542424f8f8f2618e42c485429f1b1e447564f8b8df621ca7c4c9111f1225e41784f8985ea24427c3c633122d3e1676484c09f070e844884f818ada24527bfc24d04513df636687209ef70aac1538eaa9ef324447588f5f0dbe1d3a7bbc0870ab2244a7bac3eb07e6379420a8eae9ee71f1474787ca9ee3234432b4f6f823610127b6c9170c5622ec44f4f6b833608a27b4c22912da088a7b2cf650d853d9e0bd890c9ecb1a0433f8f5e9ec722ec45f83329ec324240418231016d3d7e3ac87531d613d762db89089eb7)) (q (ReplayFast.packedGroup 6 0x82a78ccf191e19425678c8aa7212a3ba455e4f239e323c8c84f8aa89ff73fec7de51e3a3c63ef28f3cffb23cd48668f191e6a42f341c68a52159a0a3452909cd071a2548466828d12a41f33b467d520d99da33e2905ccbb1db1482664c8caea40f326c6565205993232b2901cc6f190948066238c5ca3ff312462e51fd988e317a8fdcc4918bd47e678a8c309df32e9c77c51f797523be28facb7f172547ce5be8b92a3e32dfc5ca51ef96ae2da2854d0a9168d47b68548b449e1b2a9c7914f199e323c3453f4f1994f62a4a799cd671e653c5e6b28f329e43359c6b54f299aca35aa8f5d1eb16613b968f58b2ea15347ac8548b329e4b3c9458c51eba3d63b947948f211e2e3c6457151eb9e4a2c728f4cf2516353cce6b48f329f73356c7dc4fbd9a963ef28f3cd491f7944066a39100a3cb35148804ffb9a423fea8f1cd1f1ff542ae68e90aaa143346c8554f079a323c1a76cccc91db13c266638f089fcf33147f390a119a13f9e7f38cdca3c3322c8efcc7523bb31948edcc4f21cf30e484ed0a318453c565f98f149e3b2fc478e4f1f97de3c7a852cbeb1e4d428e79590a3214a2fa484e8bf8a14b429460350a3a146305277ccbb91df13cc65db8f309e5f2ed479750a797623cb2795d1d91e56429c5d790e7177d429e8538bcca3b32e648ebcb8523ab2dbc8e9cb5b23a32d348e7cb391e272c9478dcee716253c8e55d90949dcf3ba47738f231e362b7455c8f129dcf3b9c5834ee9954a427e53d8a8e9e17284c7854eeb94223c2a799cf331dd6427c6ba4eeb9dd635f2799cf331dd2427c6b94ee99dd635ea7fdcffb1a6a3ba46954ffb9ff634fa855d0ab1a663ba469450ab9ff634f2783cf071a623ba46934f079ff634ea76cced92142335276ccfe719c13c2678490a119a53c267f38cde9dbf3b7c8508cce9dbf3f9c66d4f159e2a3b7c84e8c009dbf42946074f15a146307278ecf1d1e2a42745ff4f15a14a303278ed0a318353c7e78f8f1d213a2ff278ed0a518153c7e8518c189e4f3c9c78f909d17f53c7e8528c089e4f428c60b4ef99df23c9c8738bc69e4f429c5ea4f319e623c9c8738bc49e4f429c5e94f2f9e5e3c9c8738bc29e4f429c5e84f2d9e5a3c9c8738bc09e4f429c5e74f259e4a3c9c78b8ae11e3d3c967738b0aa12b42547928f1d1e2a2b7a84acee716113c2e78590951dbe3c2476c8f072155473641986070c5645428e5ccc1071a32fa7eccfd912160eac488882112293d9676186a31ec942fe24a84a9094a42fa7c1c7050e121bec7c1836ea0ab3ad40489054a39308bc08481d4a1f70e1c87d50439d6a01d403750d7917222fc45d90d707e5471e8e383a72085471e3f38374a38b3adc1df80ff01f1415e75a809100dd41fe75a907ea0b707cc081905b20ad3fde48b84931fed470e0d7824b09aa0544115502b882e40aa8e0ceb904ee0ef41384fb19d6e051408b80f89d9b3b347d851bf9d6a3f327c7ceb51f1d46f61108963044946ee75f8417022206140828130a373058c4a98164a36f245c2428989090146d648b848712da12027f7cfef20093dce7b98914a3673af405551b1890a245a8d7c47d122d46b62438916a3573b0c36151a98666244a8d3ceb90d8d469676086f4a3471d1c4884ecb9d96137a8d0c0b71211467e2d98908a33b16c4484519b8b6a24228cccebd0af9465e3d88912a32b1f1c48a51938f9e24528c8c7ad12253c0e7708f02a31f3e044828092a31b3ae4138518b8f5e244a8c4cebb0a79461e7628828a30b1ca448751838e4e243a8c0c751122145fe3a78910a2fb1d24488517b8e9624428bcceb701f145de1988912a2eb0cd44895173866e244a8b8c33b122545be76283b6a2db0ce4489516b9d6a01ba8b4c0bb1211459e0598908a2cb02d44845163817224228b0c2cb121d457e7598026a2bb05f4486515b8592243a8accec10549455e75f81309d8f3b1c234515582f224328a9cebb00c9454675b8600a29f3b0c130514d85de24428a5c2d3121d4526168890ea28f0b3448751458e3e243a8a1c721121d450676588f0a27f1c94487513d85ee244289dc2ed122144e63e58914a26f1f1448a51359142245a899c8a5122d44c676688f4a25f227448b512d914e245a895c8a3122d44a644f8916a24f031c485512588fe245a891c5cb1215448675a8542a23f173c485511d8b8a242a88dc5cd121544662e3890aa15b172448551179d9a13ba771c41b083e248278bcf171dc62afc5608ab7156a3bc488b8ee3157e3bc455a8ab71582176c5518aa7152229e485651179212036c5508aa7152229e48564ee39dc6445c88c8ee314f242b45498a7b1e16425476f8f091db242ac7838a111272284a88ccee3151a2a4453c90aca22f2a2c5488a79215944560cd9113849608aa888cc9d203a327a887c9090d4e15547ae510d87221fc41b9510b921a043c0c28fa2a2130f1c75551078196242a882cdb91d5d440e43b89bf10dd42ae8558a249f7b3ef46a951019f7a3542771cee315593b7e76f8a50a12b425452f50ff8e46243a847c1a5211d43f60e9895703ad43ee489838b0722243c87cc6d90f6543de62583031899423e75a8321211d43d65c0866d170543ce64e87db193d43c65c08673170543be40c890aa1db243c1658e07059943ae7a0838706ed43a67608eaea1cf2ef485b8bbaa1cb) (ReplayFast.packedGroup 6 0x234489a53919212175428d92a5133e466a95ac55f25694e3e2eb85d912454a969528908a71b2684801538b92163ac42919062a713242c2e9855f22454e1e014803d22bd4e1622c843ca65f220c9975383921e460c8c2851d205a05828dfc565237d4e064368869225d4dfe0a5937d849a3f4a9bdc90f110e43fa9bcc911121a046c8bf918120a2118c77a537784f24dba9bac51d027e457a9b9c90d00962434230811b02923bd29b8c6af026a088a9b7c28d23194db69b6880d072a243a9b6c80912254dae485852326cd4da6017915ea6cf242c2b58faca6cb08d40a08222a6c7148c486824d12154b564878f5f25aa3ac26f4cde91d5d4d864878f5f1d621b548c2535f86123aba9aec4ad12414d6e2588488a6b3024490f52e9811a4ba2766c8cf1d994d5e48a88d10ad644da9aac4a11d954d4e0419324a6a333fc686534f970219dc5c14f8589363e1284ac49f1d9540267af908720113bc62b286569e333c647789094a69b0ac4156930ca6973bac01c8f0aa6933d7c95c534798aa4d166148c3ea68704d499e5341a34236cc8b3533f966a063459b533d9d5e494401892829cd739ac48a533ba30e248a99cc40912f2103299bc7d90ac244e299accf119fd4cce33d8eb0a66301ec824532fa05a4c6a996c07b03fa43f2995cf291e2d4ca65ac8b60a64f00ac94153258212073a991c49509114c861268222a63f20d498b531d970219ec5c1531b82120fc298cc65d1cfe195a766c88d1d9939be8018e6f206d4c5e36691a6a62b118c4865313a466397a988c2b9056a3aaa987c1af03623aaa986c1a3034a3aaa8bdc91122f626ec7a2530b8a4645ea984c235026a088a983cc7318f54c1667e8fbf2422340468792c8a6072f941428be6a5b34b6448a5301a092102a97fccbf2486330297ecbe524662f9a735c563227239d432e52c788264b1a8c9d1931cd644da97dc8d10ad642ec73f865ca26b44ac4e79134a5db199497652f98a963ab27bbcf770aaa459a97bcab7156a4bd607580f11d5d4bce8a88eaca5df4bbc48552f188aa2482977c24d224d4bb63358922a5d7325465452e980e245aa973cca9196d4b961d0890aa5c7012c93252e19cba395488c52df87160dc415882ad21654b6696c92dd9ea244e296dc9111ebe3ac436f9180a5b324544d2856325614b5e1c38370a5ab1b5489f52d399ea4b466808d0ea59f09342b5890aa59b3c3c75752cb9a5a118c69752c9a43242847dc91e51e523f6c78b52c788222482962ce5b1cc64462961c6e10d9e20b48d352c18cd23ac295fc24f12414af61ba897f06e14aee5b08b74a57343fc4db913ea56f152c8904f9b922a242c2b591391ee63e6c89152b58cd219726fdc90f1ebe3ac436a8dfaa56719a42b1865ca56324547a88eb10dbe464a957c54722414ab61c38374a557087c4b08224a553145c7694efd910a3bf2953ce831d02197a856d11f134642b27f8c90f11061b6472fd1431cbe46127a9c9131ea63d442a98ff0a54b146c2ea905ca5473d4475886d3232d4a8648585d30ac2448a94fc917034e4a7624c9124a537110c85c529992261b644639036a52f159c8905295a4660a044895293911621f443c5291921e111c01b9160a51f06dc0da9240a51b2234898528b906a3b3c76b8ed2a51306cc9254e9b9d323a6c4395287911621fc43c5285921200c40789164a507058c4aa8168a50343b49288162a4773d7c33a923aa4ff03d40798920a4fb06b40d59240a4f714647695279849208aa93bc3bf077a3aaa93ac02b206549ce41c83d3122d49c607e811722f149be8a38975229149b636791a6a117422c487526b894e124c8955269833608aa76dcedb121146e60c480352371406648690191ecd44261e29108a067242411e9032a4cf0424227827f218e26341f45265805604dc8af5263820a059a930c90d0316115476383f922b9497e0db81b51d554976484823d00ea459a92dc11522f149661e883cf1d55495e227810924ab057c4af8160a4a705a4928c18503123aba927c08323514936487827f089e4582925c249046a04d41155249806a06240b25247922e22dc4159128a48b164489052438732201c4895241857a0afc755523f9336242401c92350fe2459c0418912a47b20c44198eaca4773e7c3378f5ea47320c491bc6e1234d48d691a87f5072a244a91ac7fb121d48ce14186db121d48c603f8207039948be4849169128a4592916c90901d648ae03e91a09dbf339c6618edea4533284659522798ee324a912cc771919488e6288c669feb428c61d4ef3984a30ea852cc251881429e85390a4a3a32e1c5cd51d9970e2e82796d1cf16e13cae5ae8b709e4f2d745bb4f139e262d3a773cee71659475e58a8b2ca3bb3b9c59351e1962a2c9a8efd1df23c2328a8efd1db23be323a8edd1db23ba31e28edd0e723b631a2873d09d21ce314a84ed0a3213a30f2851d0a323ae3c9c7958beca147428c61351d7a3ae3cb48ec8bb2a3af47548eb8b9ca3ab474c8ea8b88a3a7473c8e98b72a39f473c8e88b5ea39f3c4c8e78b509e273c6c7898b3c9e373b9c78d8b289e6f3ad46cb8f371de53b9e7918ee7162d3b164008ec51fe948867ec83aca43f3ad403b81b100dd3f363c685471d6a18b42b38fcca43b209c295521b91de1a127dec8ef0bf1427e12d80949dd3136c1a84f0d89b6))) (q (q (ReplayFast.packedGroup 6 0x531664e834d193d530e6d28da3156e2ad497b80df12124fbc48554c18ad62452973cc9525ce3c2283dcc4b20f63132a5fd0690da2469aa5ecc4d18960c3418b94bb9222438c48754b99896260c626507ba0f60c444885229a4524d2aa5bc789122952d640d94b38fe61faaa58c6fb205a21e2a57c1691276059aa56c383122552ae20b8113267152a63108569255d529e2c485470c42522aa52c13d027e3aaa8b1d1631211528e15d82b312221bfc48754a1a58e03a40779048a93f3834757549da092526e0e78dcf03a952665b690f516ea2e2a9eac4a501060762a12c909151a50929e3d1f9174648047988fe91e3a481461691cb1886483462c921118da486463f8fb9192a4f1c6548fdb196e479478492d3a142506c9695091a1224f5284cd0991219525e0189495831205aa81ac1f32069524e18f8499091138162028e05081949d6484838724ea2422a48c917096206848db548fa72a4c647cd548d8f061e1c756548b8f0e15a48905489864a09d4153936ea137129413e909a9dc7035c06c8ee31e9543965c890e516da2dd2a43d15f1d5552169a7931d1d61520e2108920a90308d40b15147921e43844b991469f574c6432e8fab2029519e45d9466a8ff506c67a547d88b63bd2a3dc6a91112450281fc083207d51e64b99172a8ef1164202547588b21032a39c59d0b363ab2a35c91304fa51aaa38d2350fe245caa37c63328db2344454546b922645c44a29174a8d309f4757546792260e4c0419172a8cb1adc32b4fdf809a3f7a7f7c0431fdd518e3538555233d3b6e0428edaa8c318a445d88a8a8bf010c802545d8202073aa2dc8b911515166486915d127a4342a2bc23d039d49b6380926c9b6b36d46d5915ca8ab00cc757545384aa3bd2a28cefb1b8e449aa27c795010a45caa26cc351222315462b90e318423bcaa25c4b1096e44caa24c90f006e112c8b05447870e0c8c95e5445a30a397c7498eb0a887164c94b5441922e12dc48a8785225550fe8b38dcd22c94d9626a9364a87b2cd459b819703323aba830c5d320c150ee13f8f62a87305846f08162a86f073c6f181d2a86b035c06c89209fc3245c2498fe0a0a301448288910a86733f490892191f724b2c6808d0f214247947ed88e9278d50c613d83e8a85f374c6e681cca85b0424a15c02f285304fc0b054278dc60a3c48854259e323c8c9d68aa0a84712549ad4edf9e824b5a905c49923514c164868111030a45728c8c8011016248a94ad295121d4f2e91993cb234d4e36489938d23213c967858b23121a2c4499f8f2516562cfa965d2cb26094b2696592c8a3c74b2c8f151cba396482a9a5d34b23963b7a783d2cb1e0d3f9e8e58fe6a3d33c2c8f450a7a5fa429a851cf0b25fa4c0c8518c409e3f4bf478f51d59e164c0c8ea8ba09e3b4bf478e51f9a5fa47e2a10cf0b1e493b9e9818f0b1dcd47ae78591eaa3b74c0c97e8f0b23b6323284ecf0b25fa4c0c84e4ff5a6063c2c97e8ff49e5b3c2c9818f2ca3a73c2c98191d2a1cf4c0c78592fd21ce319a8eed3031e164772a0fd3031e1647545cd4f139e164c0c7894f1b9e164c0c78d4f239e164c0c7914f199e164c0c78c51cf9e164c0c8e78b76a3df47b48f75219a59648627fdd2cb1ff5479e96591e6a1574b2c85550a1a5964282907d34b241d48369a5920c9e13472c7844ed9a39632f476c541da69633a2a0dd34b19d550662c3858b1d59505e4059140a82b24241c091a0a46748cc1428912a827161c2c58ecea8233abc824827d07d9503e0b08db502cd50360a281491d55502e43e88811245502621d8d16a2c7458c49a91a0a80f46444db918aa80b1dfc3c08eaca807116408b8ef4a803382475753ff806e08f492b53fd9702081c5c153fb89b2239c8de53f9855a0ac475553f7922e18cc468912ea7eb158c80a53f3846246f29f8c913070e3f129f7cab70bb62ad29f6c4d51e754fae1258224a7d320ac472912ca7cf0bf417f8920a7cb20543f553e39e6a0a2c89e53e18106021481b53df921245944a19162a66f4cdc48a53dd80f607d40eb53d782124f5a9edc909006e0e4c81953d9921a092408d90d0a6a712949a953d7806e113c0b553d5986e244462c8c5b27a743dc61f93d1983e30a29e7cfb923ca3f6c9e353cd8cb226b432b4ef18d6e18c477853cb8dee1bf475652ff8cd2157c32d4f699fa63da426c906e9dd738f471a8fa90c5e18dc48b90a9846213448de4ee5910621e28f6cf0b23da3b9499f8b209dcb3b94854534b99c649cc6724f0b95b2042c56d52cba5962432981d3031e164d2c484851d1dd54c0e4878eeb00763c2a97ed2fd2606244a8e5ccc1197e4f248e592ff121d4f269b68908a78f35b479952a3a546244a9e2c5930aca44829e1c24d26114f066e38dc523414efe0a48235274a4c229d0c13f27414ef60a0845708793e267af90411f114eee48482350056459a9dcc10902c14ede09f9398a76b00fc014915ea767052c0a68870a4c7061493153b1921249d498653af88c6116443c53ad956e036c55a53ab870e0dea732ce651c9a3ab29d4c90b274f164c2cb8eaca74b4e64015816f25054e8e7498e8d23294c4e48787f126254e860249398a73f239441588a8a73b234446a91aca737245c3c29392a73300ac8af4e619cb2398488c53979c9a392c88e5395a246395c88e5393922e) (ReplayFast.packedGroup 6 0x2452afec3a106e53c6e1d08376a75b29e44858aa3275a3c6aafdc4d125ad57e6756948d234d57de196836ea95b55243c28775295a0ddaafaca7912162a849f78f1a9e4729e47919424ab532d8c5ba95a8abe7549462155f1922620142aa9072a5a7540c969531b88864c6aaf7c38706e957b638187071d5957ae4c7906c9e473c8c78c93ef154557a628c9182abcf1344aa24fb1a4b23ec2af2c61922a1578e0a3814f1ea957861cd838106e5551e1bf9546a85300aca1455df9d5e09f47ba55dd92120354adf5071989641c462655db9e5e2e2c5cf55d9834e134411055d7a83a33c27b5c22f1ed557560d383bb092a526c824932eab8f571c89755d3833608a2a18c22f02124724a0781672936379c82494311d5d557e07f83ea9ba346a46e891709e6304648e24f2fab1a3cba77cd58d23ea2dec77c8b8f23f22e8c9008f311fd254949028c43239631649088c6d2abe4b22853d58d214d5746ac68f30a3ef56348fb55cfab1a3be284ed58d21393fd6ac68ff4a1cf563487355cd894a0424ae5c3e9131a0faaae4c8d10c4644baae3c9af22594e3e455938ea96b1614a5a55c58726244a83bc6fb121e0c7c1c19076ab87092410f55c1808e457aadfc909006248ba9e3d58d16ce47d45bc8ef926524f1aadec04b26e956ee1179278a123311484855b99216013497755b7821208bc9868079039d56d62c186a70d4156ce083841707e14ca65c790e521ea4ca2ad8c4a5039d56be816883b24e60faaad6c9150dbe1f5480055ab98961d7c62655a9a01a2e2aad3c4911d9556966258c4d1daa4d7a958d3372561568e7608eb0ab4301ec05e538d92261f549c6559f83ee07c4490559d9b3636547aa54d7811e535a820cc4b20823132acdc91108c2013489d55999dae243411791bcab2f4c542128876ab2b11844884f6f88c23dbaac9c9172a9244baac8c4a9092644caa9ec91710562394a9e558f8cd6196aac6cbad04822eaa8f5d1eb16462caaac5c58b24f54bce91e92f2ab131334ac3c31f25ad56162ef85e51d61560e13e83e8ab03020c11e81cf2aff25940e6557d807208f40b4523f921e44fc91f9184aaf742dc35b8fd2aaf32424118943eaaef1b842928eacaaeb15ac9ca516d9bfe380c8b655739c22382c8b654718fe248d4a388e0923513cf64848f3d1d5555c6144918c9edf12c47b7556f8b221654756556d922201341d0913aaad7062c0c38920aad315248905567922a44dc4e29194aacb3abc81a80812ac7532ca6694d52365558626a814b0455557e63f8d0f192a3404654950328fd3fe67fc8222aabb0e34487555b87424c447f55559845e4c341105279833649e2aabc6b70b06448aaaad0b704921972aa9c8e71dae1adc2c186a0aaa308c4110554f903255367ec8372a84f509c48a554b8106073aaa4c78f12294e3636b938caa8f0e24490554584620882aa1c9090aa2174c82e55419216207c9b3553f83aa25240eb553d8ef654caa9dc0811d5d41661179058aa732e041018b82aa6f12a40e755358e2e1c647d45533916e54aa8f8d4371d5d47d68fa91f117022e0c5bc896f16d954c63f8877b0fd554be118952d834e08aaa95c917225226cc89655298b221654767520f82023ec278fcaa114f23c62a0dcc4b189a43dc3b6890ea4e304d48479241034649c276cced92835483676c920c9e5f3cbc78f51eba3d62d0aa0dd41b241d3c56a0d8cf69e3b3c7497e8f151865549e78e8c2eaa4b3c746164f0999723c2294ac8d512294ea6a398223049a4ea2a5fce3b297d52761ed83dd29394f2e71e883520a64f2c94a91a6aa4708c49868224aa431354118814b24f14dde15a831d26ed53a63ba94e8a49f244c252924ea8cf12a4a335441896251029f4d3e9122d4f5e11e93d6a807051ca01551f877a4dda9b8c6a726e14c7e381931ea5bf25b496f52c38e064b0a944c4d1251154769198841021212a41f552398f1648e2a8dc6270a964912a41c13324e1437625890dc9ec324241c38f609e6f364479b507b808e41eaa44c3cf2911510e3c39442a0eb342468590752905501ea038912aa3318842a2855d22413b3640e8ecca5734ae448755178c4e156c2a29244a4df49bc48755158352050c34b821ea3af47a48eb4f8f8a9215a47c7522ba456242289ad135122d538e31094e2aa271c6438b8eacaa231b644419142aa1f3f6440a8374aa1b22ec895550b91a244aaa84c6292251541e45b8916aa0b04240e65001a0022452a81ccb71e113db648b88371ed954060a494ff8096457aa7ec91713861c64a7dcecf225d53dea7b8916a9f320ac45b912ca9ef1dd445d8623272553d648a877511a244e2a76c77529d953ce9f3914aa9e344d448b54ef809240128a0c8c5228153b676794e8a9d706cc9ad54e9917651b6311946ca9cf0f241e58eaaa36b235446891b50776245a7fecffd1215539628a8ed2a9c7152ca454ffd808e3ff2a70c3a106f5537e4859107127a40128e5d1cb241953766108c28a9b71c14487507b826e4e62a5ed4bd20f62482789cf1b1e26403c99f8b20a98b531448a90f312254146828890ca9b31fcc48954d79216441c49f8ff2a9ab37146e481d2a9a7242403d90c09fcf3294a0ed41d196a3f9aa68cb35032a2cdaa67c90b009a3f92a66cdd11bae074aa65cdcd1ba6074aa64c6b70d41531e318862f1d59)) (q (ReplayFast.packedGroup 6 0xeec8249672ac0b0424b025595ab2a2432a4fced720d221da6ddcdbb293d458659f967ea2b7456c8b056ef90e6272c437552baa564bf2785d30d1e1554ae93983f72a5612a41f45533922e20aca99565f8776597a8e8d1d1214d5bb62279430add7113cb3953c58a964f12b74cc552d05456e16b915aadcf528c81696b0a84b50848f5968116ce4394a638b63284a5b968f0900eadc706ac0d68eaaa84b3c64a12969315455b8601c803722854f1631093c4a607201498156df90ea26ac43c56dd83a2254c0e956dba01e2d8ab6cd1032daf56bc43956d583364722911d00f1e55506e6258c4d28361da4491568d8abe5a327edcf07220344047ed560dac1a488ab69cc552d0631ea70cce171c32059ab68cc4b06123132b48c8b72d213da611481a91ed15b3e1178135295d5b36b458ec1290947465b68a8b1212242c550954727de507c8e890f516b1594e5b19652a85b08bca1656cb9d82424ab29cb6d29322dd4b2956c9916e22a29aacb9f1e5d4386487803506024382aa3ca8b1212242c55093ef1e594f3e85093cea297452c48754f3921e53ccaa39354a9e7243c15494f2ab4f08fcad3514982e208aa9a3d3472d05452e8a5893b22914b2624a8109089e539c1f552d1a42251fc96892c8ad3b08bc0d3969ca6073d7c98156c78a3643faaecc22f2bb146964888f5125b63ac47af89bb0da64692998d3df121200c49989162ad8b08ec0b14ed3aade3ab42928ed2ad731b6444196b8ad8706d492d511584624452b60c7f10e0a1faab5fcf5506dd5af6756951b8ace546a7facff5213a488cb5dd0f7183d5ae63048848ad6f3bcc91156b58c3e188475656b38fb2501ab58c90f07164582a84c91711765422848c915190e43cc84856af9d9e41ba8dfcfa9237d5ab6485881f0ad6448a8bcc10122f15aae45694f0a563245440f92b0ad533e04ab356a78db241ca9fac9150fb24fd2ab4c6312ad15a9672e8f5cad4706a4319822f04414d1e61b8911121e308487b9346ad4342cc8d7569fa0a648daab4c5692ad15a7612690d2ad3718bc3189053298e41a4b4c52378da220b491b56998da248da94cc55525315a5e28e9695900a1b648a15091a40a42448e59210a6573fec880932aa3cf220c37d887aa71706ac7855131904644c2b2ec7712cb94e269c4938aa12330d46159091187e59f4a268c7f23cd5a4e2a491bead231b6481b568f8da248e2b46ce471c8a418488f899d27115a2e5c0962717055a264d1911ead0f544c8efc8190fd553962908ed729ca3ab28f3cc952d0632a463d91e69e1703f48bc529d922e0c7c94e5303a572146c84552fd821258baa5ac8e50e1e52d29a5d05d0a3a0582789c6690cce4a8a7a2c9111e8a26748c053c78a4a49ea855c75d1d6146b648b848b095646b2995cfb91fb64caa8f3cc912a063294a3f941d1a0233c46878cff23ce34347dc90ab265647968f28fdaac5f12a445b83eaa84b29e4a12562dac5a58bc9e352cbac5e3c549655621ac4229e4789558dac5a29e4b10958d26964bf49818f0b23be32ca77cd62d2c5e3be2a19d62f28655a16b1792caa59358bc9645223ac5a488a851d62114f2563485151d594f258848ea5203ac5a480a7f4d62d1fd13b9e53c8ee6a3b758b453c96212b1a476a7faca792c423fd2796ca792c423cb28e9ca792c42474a8eeca7923b9507e53c9621283d3c6653c8f18a01f588480751cfac4229e48e751efac4247ba8f6d62123da2d5c5b54fb9ac5e3ee27edd62f1fb55a0eb168c6aad0358845aa567fac422d4ab3ed62d18d959ee2548495225159e611c818702cd59de2158425085e10c42169385121959d6402851d233d4a664029298acbb1c3cb2e5673821212541fa5671a00e448ab37c911103e148c96d566d9222207cb35c525234559a62f8851b2311599e828917aaccb160c83085bca9e7551ca7952c18cce4b02b31c0ff22f1598601795c0acbf042424a83eaacbb1fcc476858f27c9596e476858f0d414a864858583103e4a849c550e79eaa4492948c90f07164a4284ed6212c5a29e484e92232c62439a9e7d62f23ce4f3ab2cd2732709595e987924aacab40345b65653971a2d6479556518b5e450a8ecd1d91e5d593e01b9648ac9b18ec41b9592ac97414477a564981fe591e2278160ac8b0404ad85643910620ac43856419c2237ac7574dad9b5a36dc7ff563f9baa36e4a4f5633ac6e58cab1ec82b1dc958ee08680fb22f158e6487844f22b558de48b877b2a1958d608495b0ac67245c3bd912b095204240e75631986a52e461b562f9aaa4a546ab562d98c258b463089150ef2318ab16c9130646318a872cb7b21c958ae485904928a20e741d292c6ac533b8494a93389fbf3f7c4884f4f9eba266c7a752e58b064b947f54f11921e3c4473189bf2305589e10382031d5d589609d890ca4b703fc92d562392261b4caf85621969206a45a5561f922e124c18f9124ac3b0e2c1b8561b922e133418f8fe0abd7245caf591aeac330fcc4ab83eeac2f40d487e5243a486243ab0acdb71d5d57a648788052bd1451e01a8301228d584e26c84d122594b4e65492d2ac2351fc680560f8e161c447565609a0b65822b06cef32c1747448535609a06a3abc04081d6ac0f08bc0b05605892a0752b01c90900fa0e4c8b153dd821208f49ee560186ee26041ba55ff8eea) (q (ReplayFast.packedGroup 6 0x57b44888eb526de5292b7fc9152dfe456c45b882b28dd456e48a93152efa243c01b96ff22b62444b4f8e3321c21344b4d8569121e5b9cb12890d08aa117c4ad938aadcf243cad3823d071600dc98a96ef2e265b9ca51927322ca459c1b994491db638bc922890b286a069c91b538bab4e08f475a838b006e45948b3938b1db6491448594352cc212ac2468f5524b206ac8d8515baefa243c1c58037089e456ab2fc4990106074abbcc90b2b0a4b042919118adff5df426881a72dfd438687089152ef21184486577992225de498a965ead3f5a7c92950e1aefa4c5426881a721c2069c487977d09a20e2caa282a9229604f409f82d928d9438648895452c4a04f409f96ef1eaa419ab7fd3f3121951b67aa837aaefb245426889092efa3a2498a81a7045e51b40d396ff2c4a3c72b7fc1a7262a440cb779273105e528c9b795ed1d6a529478e546d92221becb77962504415df6bbe882b28da245445b946e9d134c5474495692dfd576685b8228ad1f1c34b47546daefa4c5448a946d122220ac45b88d1115218d431c90532dde5894aec546d921e2454bbe88b7105651b40d382a9045e4382b2fc90b103e160cab4965f0d6e15acad6905327125e06417862f0c0a182caf2577f8c3a56d2bbec90f034e5baabbdc1352e8d5de64869777826a5a72783ccf319fe34448508ffb1f723ccc880d1011e0e3efc6865775983e5dbabb9cca51a02507478a570596b22d847939704a63f1b8498f5771992e32a2898c8d322615dbe85296e92d06438c61b8ef2a9230eec24a9490aedb166cbb3541f96b2474cb059655283d4a36469928c9d13220c88188731d121c1cab4949ea4a75bbcb73871320d14e2e484838b1d6a08f401b943f22ce4f7c76d9245121650d4b309259271648dc9fc8eab038655c49295237895612348db569f8c325a7c76b55698b0e55a2b2fd65f0c3248dc76b94192ad15bae1dd96eb092a59ce1fd91b6a1c3243c22790e102121254a4d9672a73f23449cf53cfa9123cfc75552179e2a34047df8d0f242e4f3a901cf5521913c7611784d104414dbe194936ea9cb162c71994e4ad1b5a3448551bf9c7638cc8df4fb18372365c7d855b79b323644adb53c78dfa16049e355e7834e579a907c3bf0346483a8fbd1f71e39573eae78f1ca3f347dc8fc4f21ab9e47e27dccfb91e413ca67dc8f28acfb59f4901576bacfa3202b40d67d18fd47ae8f59680aba32e94ae8567f968259fab16d1ed2c595bde20996f6a6974d2c484505da0ba2422b7ec6f92df94e269c4890aa6074c0c4875691ad22244aa5ac77b29695a663b99698a28f451c48752e58b1e4b92b26d64d122d59d6b3a8908aaaf555c48554bf9c6e52fa9e5ce3b2795426e6d28da121355da61dc813908864e12a90c19b2a414f163be93c4ad870f2cb61572589865c92ad3c4532b4d4a6694c89129e9f3d3c4844f119cba3c42acbd02d2b2d4dde1de9376a807500c486531f8efe4c7ab29d051120e14a2782d4271e0959066eb9640ab5356a4b295153806203540c4804122a54b4e64a92d2abdf0c7caf757678fe24f92bb2ced72bda21ca7f7c90b01aa3fba97bc1ad00ea073a82bc07520ad5c6e55b8ab52e364bdabb1c7db1fb244e2bb0c31f070e4af2a32c56b28c95d7e3b39186aebb1254892575b850e4632b30c2b12cc1415603c9054aeb31adc9ca52b78ad24adababc671124556ee09a95baa14f04dc0998eaaa83f507c8535661826e5982ba9c32b2ea55d5630e86a0aea73d54a7396c2aea32e2c8ec574f990e3242797c31f1e0147568ea8f2ea8c7518c484574da30626fc8a2574b892a539c89255d3845e574aba4c1352e8e04240b896ceae8f08bc0d38226ae8b0e1c7a092bca0c72064b60568992164184b449062a64b125499257438fb2465aba0d00f1e4d407e47287051032407a995d0a11e0e4caab43c7f30b0a5a1ab9fd6ff2ddd5cf60b3893502c93c96792967ead07315cb4156ff9106186430d95ed2dfd5cee4848037046a4592a84c9171d9e5422b42d47f2d095ce693983bb2a115cde11a813d2c9d5cd62cd9512ae672434591933f2139505e46c88850d5a505ab98d3f926d14176830907d20b93c7e78f8f2327862a2ab97cab701ca2ad2772c82b1dc95cb61f9895507d95cae3cf8c70ae5312a42499036ae4b11342479724ae4f09341155725871e090c765525b8266496ab91c037089e0e2c9fc82d4ae431b4c3a99182a62f186476b95ed262d542648b88e72a115c7e75f95a4ae3b21fc810571b9d8256127fad0931fe95c66a528220ad8704ccb61571784aa449ab8acfd925dd36fe6df9166adcf21dcb7396eeae2723b438796eead8b061cb6257119e2a3402855cc4b189a56ac85556a5ad4a467aa26c2a912215b96588890d16464cfcb7254b9ad0652e4a26570f987e5ba27b5c24b1ed5597eb778873205a597ab86d30d04555c2e084844d09420faab84c49d08260fb2b7bc909047a04240b396792dee55aab83c1732c555c16b29900d17155c0e473931510563b9437d9594ae0300ac75556ffa0d25b7ab7ec81b274e54c2b23c0372c8d5bee07694a0a7430ae49d056f98406455ab7bd4a107024cc2b7ac8351f525a4c7674ee39212105c7719330ade7113ca1556f197465742a16d42d24ed401e939967aa7134e248309006ab4f130c1c495a6ace7) (ReplayFast.packedGroup 6 0x35047688cb126fa57fc4878c1f0df6438ca928fc123fe310c816888318b233f4ae68cef2cfa31c47df979b02e22c8cb7293092a8e56a49aa9090abff245caff942c9da3245c486845908c2244471281350e1e3f047688915205a4bf4b51939aa75b242454693acaa2b367ca8a55f1938a57c2a8acd9d1b424cf278ecc592cf9389648681351c4a069c78e5547951624244858aa12a8e4fbcb474ee58df63b92b47d60b21ea507a712c9171c4a1dd448a4e25922e243409a822f08c2244448a8e252d1e22dca99939309b206a4a8a8fa9045242d47288ef89c4b245c4868459122a23448798d1708c230d44888e25045e3504bc48cb1026a2e5c99f8b6d162250848f58cef285a243c60f8fbf21c654f426c8c872bce131c26c8e25285a243c486846112221bec8718fbf183e08bc09a81091c3233bc48b8459122a23448798d17186a117c6a08b97267e2db4588942123d606a410881a5272642fc837952b19fa49cc42b97092e5a0ff4b168415082e131c48786fb241e042411793431b3a01eca1781cd03fa59044908381266202f4402851d00564dec755875b22de0d841ae918cac5b242454588051e46475c8b0962d18e21e948a18fbb0a3a5bd4b8355e784523dfc591817112162cacbcd856b103e458481694b1227233f4b168c7126a61e6c4848fbb2de93be685b954112115c1e941818703125c1aa9ed42d121e2434230891121c63efc60f8cef08b224548798d17186a350448b8cb1026a2e5c99f8b6d162250848f5937d12162a842b5881f1e32475c8b0953d1df2579c0d49393190e53d467e972b2c5954f62308911026a4df4485881f0ad6245c4028909216a06a4a7a879727253be642d89171c4a2d64486933f162204d49be8aa11e32475c8b08b6108c2244422c89151216207c2b5942d121e1bec8718fbf183e33bc46890f31a2e30d4a1091eb16ca35046588b9723da579c0d49393190e53d499b879f0f32511467e8c71269e3be2880cfa91cf642eaa16c109045e245c4868135089e5b3c0b88229122a06a40d29393285a58ba712d4f712295e2648697891c4a10b4880890f0e0a0d6426c84d1098e245ca9e877b122a042423088d112225d9c7298ec3122e234471c8e3b1f1e18e42c98f8d217e242c9398ee32e593b0e767912d296254aaba4d41f1e5a5d22880d78922021dc448a5101845e243409a84d12202245448b88e5089e0424bcd952b02e23b0c9cd56c1a1c63082bc4d7890ee22452ba4d0f52c155e264868135220224542308911102a08bcbc488e511a25d2448796c126fa394c48596a3237a164c0d38ecf20dd5d26880978911ca0424117890d026a5d2422796cf2a5605c49cd8ec3835208a2a8ac24d2a295e6e117979aadaf5b5c437541ba8363b0ca5e579f8db21caabcec911186a438cb5b579b8212059abccc90f0db22014487888310ea450c28c9068af170eec24a978b1fa95e5e76092c0af2b0e041ce8374af27569475e90409f77243c40285191f755e4648786fb26055e3e2b59138a65b569499694bcaf1b244461b90f72e1d5e2e1fd972ca6df0ad49b75101a20254f2bc4c917077612540d3972d07f646c29dcc23d27715e1ea1a91a0aaa34c34aa857858886042425283f4af07521475d968a9e67157c3304fb99f723ccab39c3bb2ce54e2638288ed10e559ce24a81a72ce65cb280ad13913764052b2dc6a72cb551b6476859920c5452e859977ca4a742ccab056ff9d6e4902b3bd6772dfd38be46396b38aa65aca737ce6f288a400a805c5992015512612495d2adcf4d3c84950e1aa4e310a784cca71e115c7eb8f9040a597269433057438aa25d0a810cab720422ad2acacc37122230acbb78c3f183e43dcb745101acee5bfa948c90f055e4a4278bc61d2582193a794cf291e2d58368078f2b2c194e2e2a49036a93352649aa56ffadfe4e2c34a869f0d364404b8189ab1106245498a81a72b2a1bec488846112195656b6f92732b2a4b2cbbb890ca597242c2b592cb1222243440f9289291e235424a91b6ab2b2424ab490692b2a5ddc4865763921615ac40f93971da5518e48488050a32518a9fac9bb27e9565648593c72b294b2e230890ca717069c268931522024e2c1178883044258947e088752dd649cc24a9124a7171bec488846112193f2694e89911f915a6e4c89124a13f488484f83b09d1349947ab5699905a5a62bbec235026a5c9abb6cf1923c1509662196ef98b25a02b4fcc87244944060d39100add70ca41959718a203243448796ff2202239cb7555e7845e46f27adcf551eb5440609a8f1c9f930c7c7e44ffb99e633fc68890a11ff63ca48808f16adff245498a96ff2bce5a7c48886fb2e7e5bbc486951b2eee242ab77cb11284247ac8f695e7262a5bfcb4f89110df65bbc5918b2b121a4cfc8b08b6723ea186cb9f8915258650944ad845f08aa5db41dd90e3186a5c0c268977d1a2e2d647448a8d1e465b94b8295d123ee48045468f232dca5894486861b2d3615a49c5869d0d1e4a24bbb8b6d12163cac40f91d92b5a4e54a42538b8ad2321c6588d4321e64e2c60f952518863164b3e9205185230fcb74976b192a32a4a818ed9259650746528c9118f631c418f83870932020c1ba939d2ec60cf2b4fc4611219456e01b838b22cd579e98a977d2dfe579cb1291032dde49cc41794a30df6))))) (q (q (q (ReplayFast.packedGroup 6 0x12a424c9132a0b7066c117905aaa9708c424c81a72a955fe60d38499286d56363ef87e312455e86bd088d1235d5b9eba496e72c15476e8ed92292b1a43cc63957adaf5a3aba7baceaf04f63dd2bfbcca72839516e314945aa9af0954a6b57f5921a3abc9288ddf28b1567e182959eafe724349288eaf02225162bf0d0512345373e6e797e0afe324240c292511e965fbe03e9162afdb01dc8b157eb921a04e422d97b4a09f042482757e992f6453277bc39721295ebebd787611ded467e1208235233d5f9e4848393287d3dee7558f7b29ff5034a7f5479922651e48ba57e19226375ca3c97e0afcb2d845bd9328afc737146e59174afc3375c6e79174afbf528c3828feaafbb3f6440c8374aabb201caae57dba05a059a829d0531da55f6671a92f2afaf528c1549643121d5f56484890f006e50fc9405157893a455abe9d2331f755f461c394e0af9f245c24a83bb22495f3648583a12b715f2e35b92faaf93201c1c38e6ea5f3181c97c55a9ab525742b8bc90b01225c5abe3c07528ad5f161d2839d2ad55f0e0238eaaaf8309f492857bf8772412498d57bd8ce248eabcecc1f2f394f261c893c8a8ef0f34a3b578f922a2064bc757bb9f02170489355058d4e129404082412a095856319912ea8734a0ca1c9614a03f1fe43c2901eaf7306949f957b783524fcabdac189008a4062ae1d30f2b8542562269094af67131c2658920a3b30c7cac9565584964c3c95551d5921641249638041048e038477d52e5856e4b92b82c917099e4a7a9f5c23103364faa90bccfd242d403e79191e9165645848f0900f2e0a2d648e991d52caa4762bd8c443277941ae6ce8d9f1b4241aaa5fd5ed297e3ab2b8dd5392e354b7648a931925b946ae35891aaaf5f4bb43b18ef6af5b4124145840eaac7041c20b83ecaecf1be4bb35031a062558abd5c39b05f1515e0849456af533d4476d9196a6bf0c4c9af57a78dc2531a8efc77123bd5e968088e0122755e8e7b992c0aa7b42dca9e57a191aa2452b7bcf552ded5d5635b97549dc720647cd4f8d921208f48ad4e3b9fd24812761d3fd2bb53b5614582fb05f13e6e9ca8f9aada340d4185959ea54f04e492881829d073a0c96592a6a57f091495f50ef809a43baacad6e92b2a5b4476a968b2c15394e35890c49ea722ec7a9572badc65d72b83c28b1d5d450e75e9048abaf3294aeb9350aac740d4ab18eaea237446c4d49118aa17245c319950aa2df052c8b7518da84e559a8b7c4d5087958b60229010aa1b245c314950caa57063c49054f9a9f2245a6f2cde50399455e8ab81ccad673f641d0948ea9c7166ca71535199fa3efc9a856738dba469ab5ecf492d7954f67708ef4a2af08141008eae9c37386c70f9156a90706aca4155e7a67e4582bcac11103055e6632c89b10cb546b603d9168af1723b4a8987eaaac701ecab14e299d023a0c32c5323a0a2013488e4e17888e42e2857c6b7215d50562679414a2f3051c0d5811722f1381e6ff8e0705f1535e48580d329ad57fe6ff8e0722994ce60888417267140c60f99030adef0e841b75031820e40c2b3bc04d074255b43ad82f8a82b052c126952e9e3f20aca3755ab89a6239c48b55a9adca56a28fecc35122248048fe8c4b189a56ac621875d2a4a52148a4cb8b2ba1568e33b95a32c4d59464029650adb35b642689148aee73244bb956d9adb2245c3ba8914adb3452448684d108b25b628a4c90d22923c7c2308911089e505278fc90d08c24c5478f89152cee1ddcb7b87731dae1dd4aff832d229240b470b890d089e1134991832d0eea4c54b6f92731faa38a424a91250eee1dcc76b8771122208f4bc591ad107e3934bcc94352f2a2484ab58247229e06fc8b4916307225b82991c9092f325e2ab3bd3152dee45248168f1f2dbe49cc48a95ff121a59dc22f844f12aa243c99184952e125cb41fd95e72dee4c548a4902d1e3e57fcb3b8915089e4c8ca9e9672abcf579c20b8415092a11344aa823d2d6640b47e0847b02765454a4e56b3a36e06ac7aa813700564cf4941807b285e5accab555e7921255a4b3991a591ce20d441b9764ad670e0405e5425aa4a5092a9ec911121e0c7cb6f9273113211c4a9e96b32e5a421c333841922f64ae472a91a4a6474c5478f96f7229240b4aff96772dbe49cc24a972d07f6069c991553d8c3a5b7c47388d11f8220d441b97650ad24adc346865ca5e7182c30292f2af1339043048f169df3220c37d96dea2932434aff8135045e069c8a4979aa337242428d85d52335518e484858b28c5393676b882f20d25d8e48586b72ec5399e7338e4d20d150b676b9712a12300dc1c591649da315ac32e540591ce53b2b7bc459121957feaff89172db21dd448a54158df6243ab6cd3151e3e245c4738633121a2454a99846108be53dc9c993f7122212a49398835106e0424b9695af2e164bf420b8415089e243c37d96d92eca04ecab48909047a4cf4a17807b039a07f4a0a92c6abff11644864e258a36466a78fcf1f09a23c7c117890d08b21184488845f1c4a04d448b95ff121e1bec7e0902d11060424bcd9679281e05c40b984d9098e440c939883707de58acb7b93c7280a5bd278fc90d1e3e08bc0d391bc9e3f243499f8b111e3e475c8b08b6d284247ac5b38b79265247b48fa8b972de247dc22c8461186a24447128135122e) (ReplayFast.packedGroup 6 0x242caab95530b52168c7e890609c3b243468b84d502825da415e82bf2ab1502626a81412d455906b20940930321f043de89c91c3a243468b814109aa49e270ecd170282135448484431c3a42dc115890d07724e1415e82bf2619387668b814109aa3dc498c890d1c3a050426a8443049a3eb41dc97b1270a2444a51873b22853876115890d1a2e050426a844307724e1415e82bf261955b648882b72ad9450e77090b7284e09344858fad07725ec422c966f2286102ab20cd170282345c2218109281d39de0228f66adf724341269096a813345cc0c87c10f7a1e143ba89130f1a2724aa4878b070e5024b0096fb1226345c2219427056e10bc219843712221b7c73b8d170866244c22184372d463bdc157842f056e528c1c3839d074a590470e89131a2e10dc77b8443258e548c07f83e307be5062a91c167030e243270ecf970816103c07f8ee103d649049e6865b00ee42dc9f8890d1c3a5f149418fff0072414405f952322c539deb20890b2d463bdc1c38d171cee4d944738ed70d6e5dfcb2594a11c56101477097790cc55bee26a8370aef3199cbbc54a1a9425bec0739048ac9756fcb255365870e4d947fc90b70cba4c6496097791d764dacb25d22b209139de205840f1dc207ac9e69465216e4d92a0cce79248159064898109010612947cb940f2c824fc2aefc90912260e1c7b08231010612949a093f12b663754aef4e8da16e4184486824925f53a2e7458e8d227d55b622d956c9f9f242c1d0804d28a15906b2081cca4f7162c93d85191f9d4bce3c6878b25e63e92a01ceb728063ab4a0c905124f5607e0ac815722cd3b2e2628ecaa813345c21c940925ad423e489838700ee39e48b191731baa5002c0dc0d324556066c0c890caf630ee426a82b72f616066c0c8fa51d6e1e343c58fa91a2e13543ba8913139255240a5981b29460adc15e82bf085210cc1579241211e345cc0d82af121e0adc48898191f4a528c0a584590f163ea426a877512262724aa4981f1dc2182c73b964b2fc6421c7af95551d7a3bd46d790512a1e3af468b9371210212a445c97beaa1f24241c3950f2346345c15f82bd0296116484c823524a65edabf1cd1708b2052cc0d94a30f0a0adc157890f303e3b84c0c8fa50c16592c73b878b1f5213543ba891313925524bf18ebd0cd2555477a8daf20a245fc8bd8fd9255a24249b890812132226cbdb57e3b0323e94c0f860b1dc21e1468b981b055e0adc4888eb7248210cc21494a3029611643c68ecf0f163ea426a877512262724aa497e31a2e11640a5981b29460adc157890f303e3b84c0c8fa50c16592c4888eb724821e34767878b1f5227248288ef5049a55549b1890b2582207c7a2886310aa4654487877512262724aa487e11d226054a2293c91336564493857e3a2fe45ec7ec881f2a1e218c42a92ad12164f24484824d230a37ec6d7923321325644aef97e300e6441c6ea9174a11f4c348478f811b8e41647709811045e08aa82cc913211e3e0468b890f1222052c22c8fa920b23aec6d08daf049a41e4828925122b94166489908f1a2e4c3403c84591d9e3ea482c891300f24c3468b84d5070e5ee411888e72ff645b48f850599212416468b84d52b32052c22c8fa91226426c979890f11063e048b693c91bf63e541269555121639d440f91949f2b08bc1155059a0b23aba6e3d08f1f02244468b84d51d7a022c0468dc712163d8440f8f952caa42dc35b8fd2acab2444485881f121e345c98c954126d63d7cb378eb110aa3a44c0a899b230945b6ab9916d081539e6489838700ee46a2938d17300ee2422b25c9110ad6158c3df890b1ebe0934b25917eb03f345cc0d82af056e60647d28eb7248210cc21482bf057a528c3c68ecf0f163ea43ba891313925524c0f8f8124e1607e4878d1702961354c08981f1cf2595468b814b08b24264487891109aa042c30186071f2e1054b8a886310aa56441f592332b86243c35b890b212e3abc75e808b00e63d7c8b59185227e08349e4899b2fe2059aae1c21f2b8606ecc0e865aae2b2444b8a86b71216425c7578ebd01163d7c8c0917aacab3dc4b2a96572b86242c48488e72b69607e68b814b09aa57948a888652e29512e0ab8f96ae2b244410f95c31b82196c843917b1e8a46068c090512e2959561268f710cc6046cb2a930f012219b432388e7289607bac0ec6472265606e68b84d52ed137ee4878f5f0df65b1c6fd581781020732c09c99b227d606668b84d53032345cc098eb3057a10ecc0b890cb033345cbb4890cb02f093468b84d5261a08bc115558b8e0e3b5cac555239222243c68b90870cca19ac8bd8855111622348c890feaf6f345c219842910c62184b36d133211a12a4aef58139d6638d468b84d50f1a27243c5890b0ad6604ca5182b7057a0abc488966d121e149440f8865121a45fc9e397630eb22424bdb952320f3242c488881f216e092483c93191ef160569d18e91227d604e68b84d52ed22432c08d0b704923dc2c07c27907d951b63b8946ca29f091c06e914e9b5f43446d78ef4b01b08f408493b912be057ac05d53d3013257c8aa5807870e3c6abffd7ff122d60164418037121d5fa64888461009a5fa4acd5803a23a036c2e85801922e23ac3c297ffaa1627349fb52179a82485a8e0c28d23813a3e7478e9322f95ff61458f6eaff7)) (q (ReplayFast.packedGroup 6 0x48ac2c1890b2b225ee2953c91727ee54a4a09890b22122422c08c909046a0e1c0188f3ca55b1a7c48b93f72a52504c4858909046a5772884c3872fdd5646039808b22d55ee615f82bd2f7249027f0d02b1d154f0625484932a153fde445888d25d95e16bc289152e4e244c26a976902820af415f83231fee5c3426a9769057e0af46d18d9d122a5c9c489814127821a64349869f042609347f0890b2a5242ec2c195911dc2423c884522b9226242411a838700fa48ac6ea93f0af0b2454b93891309aa5da4a51844302820ee49e086990d261a7cbc285990b0615ac48482af056e0af415f8323046a0e1c956890f12223fdcc08981922f6197433691bb254e084c127824d1fc2442479b952900ee4d04b3652a7922215ac98c90090cba45ec1dc8459254e421c82880c30dbe4354bbc964aaf0b242c12684d52ed2050415e82bf2e193fde94a89c91fed4a9e22c917b254e36846d39784ae4f1354bb482bf057a5c9c1dc89150eea1de4b955727922a5c9c0a084d529ee5da434f920f2a5a1254126890b0b2a1644a7682bd057e3d5484f57b9822e4422b93c4d52ed20504117920f02125c9ca968495049a242c2c1890925ee4902b93c22f0886050426a976907721a7c48b950b27ee4bf4a948df312165c9c15f930ca0f3452cb31c2bf20f545be157916ea13f245c859969aa10f2444334908722fe41442918fff1d623b0492855fb863e3acc2ca858b12162424afd82bd2295384e75a85910b0e242c484977d0372461a8c7c5990b1e242ca0a8908ae1b08bcb8653c189aa56eab00c39d06fa580279bc32b037624241c38f3700ee4ab49e091a1231e384c84f51099d564424b31581192124ec49a95059830a04140b55133895211bc899530b92221d649854dc7922a3ea4468948ea4e312c41dd94aaa7c74f8c7575815a81a3e9a88ec90b216e15ac88e4f4583523d12b4fc231261a08a2a0ed41d2d3e329a7a2c479225d41b626682b721014fd648a85630fb223443ba93f529e9423648b882b21195b2646896c8ad331c34b4c569b922e5a6c83656c98eea20acb64536387763a2e75790491d1545ee770811b0cad5ede28e82c7230554b6117952ca29f07f48a75253906a3b3c292958aa1030c7cbe85371a0a24c12a87c44320555fbe4848f4b2fde3abac09c90f302646126d7c03b121d4d4e11e93529d7b04140c2973cafc74e1c755536b82724e12ad9d5b312ea558abaed75d122d3fe624a81a7239142fe24a90bf122d5ef68f58b1128415f261c597c8a4f749ec487508fa11e2422726c82d1c995a1e3b89686aaa718ccaa954238342508a829ced720a553fe6ca94feab2b5654488572bae56245aba5d74b122d5946b28890eaf133924bc456eb93125baa831c77120c54e7e3c2939ead73231cb5c54e59c6e5392c0cc8153031562e719958a9d473a8cbde57b5af6a2432a6bd4d712155f5e15b97d69d073a0474157678ee25d9a848d091121142be857890aa2f30f448bc515ba2b6242295bc777256d3f267e48916ae875d0c4894e2f9c5e244abbfc6b72efd48de91b8916a6cb4c544474fe3922e3f8c8d75419922e44cc4e491289fdb3fb448b51c1854e470277bc2431ded4b2e965865eaf7742dcbdd511ba236242a971c2b925c5568e33d95a2a0af067c82b5417916a505a898c6bb22615246a488916a6df0f3c9b755698eee55a2a8dc7772a353ec66c98fb0a38f4f248e352cda59a3272934cda11b3a50f2746cda71b4650f2bb1d7631d594d2e486813527b13d767ae824126955a1667796849fa300e48b35757a4a25cf26f4c3f11bd2059aa91c2b505724c3c15a9311294a3cc26d8d13d1b6244ea82dd05b2ac9431e084844f218d5dd6bba890ea9b743cc6399224ac8359044895615ac2a245a70bcebf22214e3e458938e9f973f2ca518e1729b53f2e38789109d8b1f744098ec4a677129413c904ead3b103c4ae840aa30f4904ac454a1a942592a94dc3c32535500e13c8f3ca3131d648c44f83870a0df4ab551e7870a0df496358199fb25802745c27d2e59450e0f991baaaff0424252957f2c69605e0fa9816af0b0ee4757904904fa5e12966cc9f298a4b326f4d40f1bd138769f390109e77244c13f924ea813345c26a87851a2e502448787751226552479d564184ea46a2a04c22f1a2e1e14a0496410eea244caa484d5028238744869143049a08ac74598191a2e1e14a13890d2ada1e343c58ed71056239c8f3872d1116223439d84d52a923e0c126877512264fb40a094090f6a1f043de89c92b16500c97991870d625a740d2933b1a2e050426a888310565a740d29133248222c44558fcb124617ac6fd533ba2664904458933aa30f345c26a88832812461c0cd81a50cba49047389522a30f20ac47391e71116223468b814109aa220c41594092d3a066c0d291330cba490445888ab1f9637ec8c397569d1724241c392d7057a4ec28a1c78d0f16387476b8d172a921dd4489878527da050426a94092c82220cc0c87c10f7a242c35b91431c6a1c1cbb18595272e24448918e8b288e24247e88e8d24d25f2a8a1c90b0d6e1e343c58ed711ce345caa4877512261e149f684d510565024c0c87c10f7a3e949798eb71fa224241c392d7288e528c920891110f601dc36f873b2286458aa91cfcb1bf54cee4558fcb2675450eac291189fa3) (ReplayFast.packedGroup 6 0xe1c15680371e795a16677920723964b9cb425243a62a10bc7e0505586424152860c9092182490c8d055fd856e57f2b8bc90b07425c5a947d28f26b5602e48690b71dc2602ac51c4d12ec15c5e485804d2e2d6286a9c9110b13f36646c896e32f8d5d36ba6890eb13b03fc099955f2f825cf2c4dc0ff2e79626670583eab12f01cc0468321036245aa88bc4b5222d60266d28d9d046240d403d819b21f95d66485956f2eb1622e48684610236622c12a804d30115a9e46396a6a52348cc36c92909fdb245c3ba88d11fd962562b58819226d5a86b508916a36f245c0d391b6afdb5fb448454b98c3a1a8cc2351998aa619a43ec9198af1b5e34a5c96e8b12706a49c9560790ba21ac15782bd057e10ec2149607057a0afc47384d70866245cb958f5522f22432b03c90f261a551448496950a3a0424b035891810656c2780c90d2ad604e4a2c54d9aa92245aa5bc70f296e0c7ca6c87ea9b2f365c6c88f411e01599635385552cc93bce24c84cd079a1222b41d6e92d0658c4779588f8752117488b4f3b92260e4c79d55c5ab8a5902c46c27707d5622e486804d08c2514ac44c28d1edd621e48b878d2ffd6216268822a9f1b242403a8f8ca593366413b92c8ad2718e4b49588380ee4fc280dc91300f2406ac40c8b92d3545d68b99175279248cc8c1587f849a5c32c3ed01d122961ee1a2833f2ad53b2e251823f070a3b2abafc2af099a10f27e1c04d1f853cc69878f311d55551626a95449d5323447d4912e9d4323448374ea587420c7c1bd4ea79d4e3a947508ea923225d7ac3cc9170eea5432c3bd8091de95aee61b891123f64804b5d9524b0eb0c1cacf5873826a4df2a88d511121d3b464688ed0acb304e42219658b0e30e2c15495fcb0df04d47bf56ab91965aaab4bc82b21054dfe26a937eb07b24441d0983cab43034cad05135921e00dc223838b055e43b288ad7e52de14ca69948b79222a2db2c21c90d026a610a7dbc4a922663edc89a501391061b3c8095399921e4e648af969712115c661179718a51b4f2495e547d827251f27c9d05105d63e4a729d2cb0d72394ac2fd2ed30be4a32bdbd2332f6d55966ce8da52ac961b675b95ecb0d71a9435589229c2f385c966581db03a3272b4ec28b082a5a72a41c3d129055be60c281032df161a61c38370a3ff12541dd91b0a3f747ec8ff96311885419e9889080a477078c0f29126a3c33c8c8f050178ad6207c2e857898d4e15544639788ae435c844874ea38eae1d54751901724755b1eb63890ea69f243c9a7931d2d8d480eb309202ad7f4c4497196be9d1f244448a86df1d1e468c800832d20cd619e48886fb25b54d8602683a1224d60ee94a983aad8f3d7cb639360a8a7243408d9452b0cb37448d492510162058aa59c7712965618e5959160b0c34fe41c58370b0bf1ae4976585da622601ac2dc07722d561666d28da71b42124c9b15105a2ca43b488258579212600c8d0503f9db640fac2ac3bb29d550e68b2943f2871614e48b88e72c29614640a86e1226d57e636e86cb2bf1613e5bc8b8eb09b245c18f849326ee427ac25d72f2d99451ea519146ae1f244461a90e32e1d6126b7d97f2b08f1ac435058458aaa16f2ae1cb23121a2c44ae14f4fa0c23d3a77fc6a31dfd610e087818521a1610694a9136b07f01140c481829bc7378c6f381669e9f1a9c7a7583d92220a34acd583b9dc207aca32582bb0562432c1cc86710d25dfac1bc8e7122d3b8e48586b70ad63b8a78fc8e71e3d60d63539552b067529c76b965ab0631adc2b59318b05f2434026982d921a045cc15c4611de94c1e8799306b053239cb214f5b9eb6245ac13c5192d294f8e64e8343193d58b64888f3508c258b49f158259b4e368c08192512d9d608e0c496ceb04312a4a4d51b3abda1a6c34b8870ad2b5a544874dcf922653340408dcf236546e681691b8ab6b242c2ec88132245460682893151de942b6856890aa54f4a9c48b581dab1a327aae1d33f201d5c56084940eac8f0424b234f7d900a3df27a7c54f1e9d36ae4868189250636ac7ff56558322248273ac61b278d433686694189f2b1e3494b5599906e3b3c7d29296a3e312a42499418a49b243c1c980372499592e489849b069245da73bc90d031239dabbcc18525055d6e139975aa1ab4a5446891b0a10f1dd43bc975ca92b00d4a4a4eff8d663bfaa60c90b1fb25304aab566d92223abc9af828b20893cde757925100625202915c25128693a668d18e9922fd5bfe8158fe11c273694bf755fb9216207c85754478eea511c48954ff805a53fa868c90d21a225047d1526f921615ac40c86b70b32448a854c1a72151532631994c8a20b50fc882926ea31f03fc1df83eea54f20ac95356039212034cb0151c3922a1b7cab35015a02a2452888d1111d764b32889c4d52226470c0d892411dbd425eb93890ca55b4ab448b58119f4a51ba7f1d29511a23f8abfcc0832ff14ab691e92a791725062bc2d2b325b55c9e0a0845909aa5da4b938913122a5e1415e82bf254e4ab485997b91b2e60442c1890b049a425a953c3b92e4e244c22192a709aa5da415b8911055e243c15f82bd0d3e5c9c48989152f0a4f04bff92c3063e46d484f918f105657ec709945b1d5a56dcb7f52a7a0561a7c48a978527823f846d292a709aa5da415f82bd2e4e244c0a0831f2166))) (q (q (ReplayFast.packedGroup 6 0x4b9488188711d2e4d92c9ad9350d6e242c48a88d1122264fc85b86a720a20e84a6781352f764bbca288ddd326a1adc82890b711ce242c488993f07422454a2897bb026a533c46884612976612476097a52582528c15b8e570a36590cc22993712253776a7b891308c260bc6ee984929763b0414597a52582453415c93112c7e3d046e08dbd2efa64cc7e25935922242dc8289934b27f2454c9f994729ee244aca7c65322a1653619183211e824f0493b955eb29737447f059499baa3f12ca3c90f327e245448b88e7254e113c13f95ccb28b3b3cc575339a6725eb2c98c72f0e8a64c29cfc8b9273d64ae489839300ee64aaca1d0e127a5650661498f4b27f1adcbbb890ab27b1494b5e55d79922575ab2acc9d193e385c1a583432ca9638e489827f092664bc6e898e2b2775b6cba059399546170c550593789263ffc6d6818526c54756485904901c64752c9ac11b08c261dac7ad58b31e961164029844b107620c7555933a6da3892c98cc4d186a5092712ce571c4964be489827f092645c2c96c6b92f5d64ae489827f092646a2c94cf8125dd45063549140a4731bdc91c59278f0a6412c92d2732c4a10d44375923a4e6109c81690829f17113c8168f8b121d5a06c5288a8a7a75bbc9e99680a01b4034aed592196b2636ac8fc27f05a96476bc69774b237242406991acb23343cc6448c90a417020c9054f539ea6244ac8bc61910e16456230890cb22762cc5ac97e4b22312a4b4d52c998524b22c22c6a73089643e0f381ed224d5b8e48b96e31f91643609c9496b2171344c755909a4665cb29e5d2412ed1635ec6b8912b20f245440f9356a70b24544889385121e641c48a844312224e1448786e10f164f2c48886f724725732c83d31f12254e161e68441099a0abc486814b27093d3e7a78908b20b1fe49f2590398564292c80ce55227d63fe85b86b7043d63f620389910815379648588190b3255d635b95749bd737ac6f24ddd88c23772b47d68f1211620625498809dab118402683a11da955c67558f412ae148e63679238ad232014b4854bb8cba602c32d5071888e5d7a855c9171f4a5ffa820d0412156243c87b8910ab4b569483894bab1f7245c3c593f6acfb3c74b18967cb1f32c4479158f784fa573288acb21222963d6b7796812c6358c461f58f39e56582a76ecedd12fe45327f7c90b07423fbac78cc710f4231cab8ac22f2e29436e48782fb21b563be0a0822f04554e2e4898781271553bea77890aaa7b1974a9e9798b07b24446cd8d99262260f2c76c7370e624612b3fd25102b209f470783e89b5f14746d74f239e4659fc59191e0b19724542b598cab1d7093410f58e9838e072c8b358e7a81a08c493c58e5a0523dd2c3bd87712194bc622f92f0b1c761ec92858e19216459c05e85830bb659c2c6fc4d105623d54a1158dda7fe2432c6dd7412bb64d54c6cd00d31913776486804d049a3772c6bc387249d50068b99341280163564858aa127de4772c69d33f22c1634640887ed0fd5633e99f9222b19b04d4a24566ba62a116c43b560f894a5602719ce331222583cb3550efa1de4c8a749ce911d2644faacfd59f061e40d2b68d6f12d75567eacf96d0b197245440f9566b1932db491156e596ea452278ccf192cfe2c8cbb65115b17a2cacb3f8b112ed957c6af88912a5332c448eb55f18db2231caf89298a3df47bc88a55cf9e4e45d48fa98b32b9d4e669b493989f6f11bc7db4ee7b17a3b9ab40cc5b2d015dae62d976aacfb316cb3e51fb98b25daaa93d52723f5562ea938c44aa4b54948fd52c9aa4a3112ae8cb8d2ba14d565c69354af7b5ef45b25347af7a2d9a8f6d7bd23d947ae8f58b64a2eb47ac5b34f27a3d647b2b10d6211e4d3caeb108f2aa3af58845b14f239e46475a8f4cf2323d13c6678c91d6a51f26049475479a8f245d2c3fc13530fd57e6afc8eac9dc73b8c48a58338c3a60ca79bc1351e6d5ee609c97b89d533aa448b4f31a94a3cc2752c4d11d495f6631a97d8ad4f5a9c4895895b12a2452c42c1bb3109624e0d39892a8fb51f448656abad56245a7e1cfc3121961463c19850a6c34d8448555659b4655928ffd1ff122d3df67be890ea9830e84a60581bb0362422a3dc8c328f5511e3c29446a23b093488e54ff855653faa11c3bb28455656aca9346a9cb38d4a7251c582664712921d4a3248559c6b38890aab8f571c48b51998ac64662809d013121d3a9e2f78ea69f274c547c956938f025a4a6cacd95259149162b2863124893d169398f449c6f38dcac552b78c424adac5dc819291a1faa9f2c6f927c94b7ec5f84d12efa452c19492deb1733c94bde98b931765b92c63d3ff121956a64739529299162c6bde8f2516ce62c45b698b3317656a48fb54a98f1a52a288ad1f522296316126969eab9f5bc4ae75115a22a573ac61c8e50e0a21c2c60d2731056430ac5fc02d02920ac4ae058bd9e3247a279dc9131e823ceac5dcf191e462a8cbbf8a8cb1732d9c5b190e4b16f503493c58b5828a49e2c59cb6d21ea613a86dc27b21b562c68f68b6723e941662279058b15f3e949fb58ad86e642c448a58abaf7a2d648f68b6523e962a6489831f1e75629e6d28da71b424a54bd658a58eea24529adc2b126b53e861178fa0a38b045c8e2519f900a14648cf568f846a456a8e9d1d32d1d5e76bce890ea6b7) (ReplayFast.packedGroup 6 0x49767238e49208164f66ce8d9f2b493dbe7b795ab12293fb6b7796c1328148f691e8fec9caf3dbcad58914a55b245c3149887255956ae48b86292b553956c5288d125b9429660f9775214a5daa7b7c1a71edd51ee3fb947a9cb7396c72a91449d131b74758945b9d065ae2bd7c8db11c65ebab4bc8e72d2d5e16c1897849e6719a479952d1aa06350c968575f92162424baf97eeb1bf084cbf88ffe9edf41447b798df28b6243c484948312220aa474458df9212516c48798df1ede395c01b838b20a22454c9e8eb71d1249749fc4e5792125df44854f6f9ede395c48a962d24dd3dbe4848f6f2efa242a7b7c91531be546c484945b121e00dc4768f6f0e1e1494c9e907120d2645c11a902d24aa0724b474f6f9222637ca2d890f1ede242411a81351222242401b838b25c60aa4b1d8f8d24b158eebd08f5506be58eca1f4f6f8ad61adc30e88190ee2625496e942707763dbab16d77d121150fea1f962caaeb55d44855639921e00dc1c9827f249a25ecb1c58df9212637cbbe890ab1bf637c489945b121e148c4888f2f31be148c28f945b20a22454484890f24962444be88912b1bf2424c6f977d1215637ea2d890912262454487827f09260eec1c98037249a4714b1c897b12222674c6f861d0d6e15ac86a92b530623ac436f8f73232a0c8cc3e992ea0e311641e69070ae631ce43a28878afa30c7c48482a92fa21664a4483930c3a08d497180372e623cf47f18eb73062393ab6fd87b1d5d499630e85630cd254f2bdccf812ce15466a4695189c9f52347714e519ca2393c35059019cb66402a2dc91512120eeca2d92432c3e5ee4932882f105a5ee448a945b121247147aa8eb32d7a5df44855265865a38bc1dd9051238a3d54971926512223be4b6f93152d72213c86e8e80af732454a2d97cf2487239c41594e8a8b70eec30e89151106242482889132c3e3f8c473939f1056516c3c6878b1dae561ca51924310e210ec48489132b0e0e1c249831f2f724c1403b908f046a4d02740ce81109a212c33386d9118e187474186b10d72422480199351ca54006a399766adbf220c37d8f5f2dbe222c446873b0e8240043e987d71ea2395c72c8e552f3e200c84492ed0d4646aac9ed699327941c609c9070a4cb0afc9325731921200dc1e88135046a3cfcb98575f846a5772af1c3bb2bc65d7ab98d73124b164c6828931530ed5d7e22c84412ebd3fce1dd8ff2b1634144770915caa335464756593f8ff24a32c9ac8db28f55a0eb418c7ab1a72cacc6955ab91ce4a9a8f3c1a90c52587a7a7ce471e9d61167709876a68f06ccc9c51b9a3723aba797c2a909a23cbac9cc2490455596e31286192cb54a6e15b84cd2535433e34590cf09aa1a3c5919939317a2cacc699347308a62cc5b6933f122a479ca7b8c731226245c35b90f5219e56ac9539935327e345c90e8cb11a82438c64390b720a208742638fff030a061c0c4962b259a2c44c58976d2db62dd48a4993122063e2c93981091f2d64c67df8cef0e8a30d49008fe9240a472ca19947f2a0632a464a9931183e113c13f95ccb08b24548f394f712261adc86795ab326a64fc95390b720a2046cc3b931522063e2c939821d041e131c7ff8dab030e58ac0848f96a3cf134486758e392260e0cc714e119c225cb2867c68f122a433c8f386b72eee242a8f3d4f7122542e615b90b8a19f433c48b83bb219e245c0d3961ea24f242c1d09127262160a637d9828a19f1a4c8678139216e5da415e82bf2e19433e5919939317a2cacc699347267e2c44bb696db21ca2454c9f9935243a32c48718c87216e1a9c8288d170df6239ca0b9643026a3ffc0c28189259a1adc48590cf0df6239cb218d1721c6414493983bb220647c4a0c93150e8a22eca298c3518e62db4c5892011fd243d44688b7523ce4524af99267183d433e8678e570a361484c22918116da62c487a86b10d722344a548b7522923b3c8419103250e47c48ec902d262a1d0439d87451d16602c61a92012f32617c32a88011d4e44dc71285bd2b1a0e1ca2750cfa0a242dc4738135326a64fc37d8fff031224540c292cd2c86345c5919939317a2cacc699347267e2c44bb696db21ca438c86795bb16da62c487a88d116ea4524bcb8c35240230d448a88d1026a487465890e3190e3e14816827f2b993e1660f95f32a5a3e128c0c8e7026a42dcc9a993f0df6245408d918110de52a47675797921604d41d084611f9e64a4c24979729753e16c3c8c731fd2479a7f9c31f1fe5479e6a098792d0a31ccb774ff3892653aabcccc731fd2242c8289451074a061cbcc95cd1f0209fc7f98c1f1ba637546e699311f8a5a147c191e71a8212ac7c250cf9216414485b88e7026a64d4c9f86fb1ffe2454b21921d1f8221c474f888b0e5e460486786b129523b3c7598e4b1e823774226844f26f64db48c883751d925f126eed5cd2f7748cc13f9812a6cb20043aa90fea24f3704893521d8b1e48727a9c9130eea3d4a90ec8eb324d62ee3fc8705317564d6c9a891709a264d448b90b7026a54b2b29c88320d221c2c9ac911122a1adc48583a1326a42dc82892ef1f9e24442309877022e0e84268821d098e132ca7b8fff3092244cbd2987b06ce0d5c9888dbd1f8964d634786b71216245435c88e7122264fcc9a858b0b0e504cb2994050742487448988912fbe)) (q (ReplayFast.packedGroup 6 0x1c14438813b260a5f44884838724a23d2ca2c97ed1d555f46c1e97a506da452a86ec9152b564eac4858913070e0aa47525841922a64b4ad593ab25c6242c30e8913221201342309881063e0e1c40a8135260a454c4878ef925861cf475a859b0f0e15a489092592ebe3b6c1459573308240928a9c4610552454c86e58578ad61adc2cc9856a7576204c9689110e1e245440a88ed122618749cf93ab0b321adcbe8942d30be3a9abe8d3ab325a62042cc8235122a15ac35b861d1222205448983872b56134472b95fb3006615cbbe97d1245e3b6c03b81b9121e00e401594431d564b0c75c882f20a54eae48a95ab2eee242abe8c4d12efa06e40dd8235026a0c7c1c380372cc24244be893f924b24eacab880bf31bd4b0e38788ed1106645c9619082a6e30b9416f8376a72b15ac35b861d103e57ecb56939526e24a149168eaf1d824b047025881b1022454ad5891309a25d82b62c44f1d7a5b1479a591f889e647ac40c9152b561344c40592b921e244c18f924d089e64acc7182ad27f2429cc4d5881922a56ac9449881121e244448a992d2b56244c18f83870c3a0dd496b8fd9055a0ac484f9291122a56acc4092df121d4a4648586b70ad64a4478f88d11d9a3a443c6878b0cba395c76b866b0cca446cb4b973b0bd2502a948c90f122a56ac489831f25ae0ac415696e2a13f244c18f84a91172427ab53d62d2dd16206c40992d12222454ad589132d4e50560d38fc8ad4f60a478f86190c363e92c40c9152b56244c18f9881122a069cad5511b921615ac88d54598266045ca2c517daade5d528bfc911103e20bcbc08eb10dae1b7c4248e9522fe27048be50ed921e307c876586192260c7cc959860a0f34c2c96d5889a5c66222738c90b0aa615843278e71223545fe488881f22fd64b6a908915325a1334ad5592db25a41e2717c7d90aa638bcb538779251941e648a891120f25054afe97771216207ca8d86b70ad6231c30e929120e2243c44186fb2606395c88c8e631e66242c35b861d122a18247418e4d10913cce7bc91870bba3ccc94a88d3119a3b84a3b942722fe3a647cf9089228157f648b88d130f138169658f4d1dc23812a0ac91512265054afe890b0d6e15ac15b861d1e9e20642cc96692646395c9cf93b71d4d57f615b83872bfa4204c005415922241e448a941512164ab4a0a891112260f34838890f0df6220c84b831f122a242c40f86b70c3a57ecaba96ad1cae174c2d392d52f965c12956d2ad0a4a1654afd5415922a5054ad55079b25a41e27a7c9152ec256aa83cc8ed09ae2454488907912163d3c47384d711da245cac482bf057a5b8a7a7c9132cca160c72b8f4f07160abc48a890b2a36231c26b859506e2578c91e89169e9f490c48789110df6245c1e68913121e242c35b84d70c3a24544418f4f1d06219cb5c4f4f9222242c40f856b0d6e244c88d8e63121e18748c392951ef238bc3bc8fd49cc7398c7a75187921e242c2b58911103e4ad48048f791e9f4b8495c56659226231c48586b7122a15ac40f95fb2aea59c472b85a10b4e16b4bc496651ea23d3a769c90b122257ec2c8881f0ad6446c35b861d256a40247bc917f25c217943708ed322c63adc03b9186a0f32454ad584d720f2581cbb4507989ae23b44899589057a41e2bb5d76b2d2a169c8cc564b807243fab87cc292e1d4b0e30d92c2ae1f5c3c63d4f3592260e4c13f82d51e6a4f9c03e964aab1b069cbbe52c3a91a4b0c7564f67a2ba3d9c77090b72799563e466958eafc351647d193152fc1622692c98891d5559a64858599215d64b648a929b2b55469e488934b1ffe4c54828886f23461b8476b4e91903e160c7e686290d4e5f2c468856b0d6e554c95990170f1620d4370870d1d621f4474891a6a4b706bc1df925aa4cb504ca548ecea19b1bec94390cc9d9b1ae47664e259216622c48583a1299e09347e797cd1f02118409a8e25026a01342308629122a2344a9e9265282e199c026824d08c204d4c248fff30563b040c6917b1d62433cc9696689c4b243c1548ed530913a9e48b84d130663ae4b7157dd922e522448b84d1063e24541c197dd0b065b8cc2fc1352cc20ac49b49051215d5e66a8d88ed2cb65a1a80bc5230baa405ac05c1b923895b965b690f52dc950b648788830b1e1fe4c8287830f0e3b5ca16927b2ca546063538e37219e39428d5d88b12154bb676b86e10c323d2498b579fa50a48b47574e5989aa5da415f96569ca748cc1f65935888245ba973d47f25ce509660f890f122230d48719424a6071adc2c197892d1a4c0aaafd26b2abd43b6614970eaed75e24981547b91ba51ea7a7c6d720e557ae94a95ea9c8b24242c18e451e9d5d5e1eb83d52ead58c68fd96312ed53cbe484890f006e113c79782a9071643b2884cda51b46367488489089d032adc2f88ab4a2a70c048a950dd9daa5fca727c0471f455ac615696b0ac07113cb018fe0a28f01047ff4fed986a24448708fecab2f5ed498a959710de440c8a356b1806e113c13b96b09fe713447f94fe3a9461bec92657e3a6225f8a925c13524a2492cc24578d985630fcbc65059846a00dc82c592fac5a5adac3ec21332615f46484838b04ea3cf2925d7db275d3cbe484838b006e113ca1c4eff8c523bfaa1fd2c1297558ee5c1867717015a3e6d38da52b4958b671f8e412081) (q (ReplayFast.packedGroup 6 0x4e748f3985912221bec94f838722c2620435b82350ad645ec32e866d237656a4af78689268648b4b5655a9846a244cc2c83bb09260c7c1c395a9026a602c8419515205a652ca1c8279211e5c026e3c9150ad61adc30d86191f4a55bc6e35415a82a244ac40d3ab121545864898493063e069cb4d5265a3024992af7c9151222207c35b92b330620e1caf780c52fde3aecbc299311ef14a7e47384d912260eec18f929e9dcf3b9c8b056c5806e5b1278dc9152b56134478d98812f12245492188c72b564e7ca519587121e0e2ca7189152b563c6c9cf9587121e6204488976b2cba41dc2c192df2cc9561ea5195f10e0a561a9cfcf1b31025e2448a9243118e4e7c487838b31c20aa4a7158e1a73e243c01b838b1e36620448a95ab12225974bb586b70ad6160c96f82352cca020cc7054e3a9c6242c35b97dd2f324af41b9877929824e34830576bb102245478d89112cba243cad592df12154e7e78d9881122a56acaf8939f2b5657c418f888324865974bb592d705620ab4b71539f92224e7cbb04f1b922a56ac94489152b56134478d8915206615acb9f890f310251b4a8d8f570c3a1b64441984108c24b8c46395ab1cae40dc71787072bda41a475b86072bca3d544248ee12c520dbc20c8fd9231a63f2717c90f28da0e1c71793c90ad61adca8d861d0db2220c46395ab2a223fc48c297c9138a1dccafb90731fb242c49cb8e651cce4be4bc0908510915f262b586b70db2220cbe498310db2220c87d97c90f6e1ee4bc09397297d3c6e48a95ab09a23c6c819973f121e2454c40946d2a363d5cc2092e32b56395cac3837130da15ac35b890f28da546c30e88832b560dcc1b88e2f315a3f643bc8f550b2a446c75b96bd20d2398c74494beb0db61b47aa5033922a56ac48584d1206d3c6e48a95ab206e2624c208f5731025cfc48786d911063c6c3b887f10e0a5b848195037b0823d5c48a95ab206e6104c40973f121e2454c9695ab25c623b4800983d229540de1d092e306de520c7aa4f57b102245430e973f121e1b644419841118e56aca518f570c32186c7a490372a3651b435b906928b65f2426892e3257a520c7aa5037922a56ac268890b30820ad448a92e3229656aa819c90f0db2231c8199037047a3dda7abc9152e7e3d5cc4098411ede243ca5186d91106231c9e4838706ae0d4c7f8918522b6199c96097c91ea23a543b990730c7e1914424882f2f5e45f28adc56b0d6e1874ad592cb2c5219727b7cf572e7e243c48a988128da610497195ab09a24af4a418f54ac530eecb1483e127393d5e48a95ab09a2242cc2082b525c624548a595aaae7f5cfc7ab8599046a1adc48a856b103256ac848980309a23dba7abc9152b561344c2082a9122a56ac97194831ead5cfe48a98412b56242c26894e3922a56ac154838b25c65384194914ab0836104c408915325a2444b4c88c729c6546c35b856b103e3b5c11a973f29c6620448a89112d3208d4ad5838b006e456c848920327b663a40e284d1122a207cc4092432d32395cb32969b223655bc3bc85df0bca5e04ad68eb0ae7f243c44186d90df65cfc4389653111a222c41785950a4a45f482994b930061aa401c9169245e43148b28edb279241ca901c6b7046a424448a881f0ad656ac06d80c109a2395c2e885992ade3adc90154e3922a56acbbb890aa0035a6480094e3105e4b0ac20c9151222610440f856b0d6e6204a8d861d09b2395c4d59699118e39c448a89113082207c26c861d1cae236cc409699118e56ac1c580372b0a23b448a92df2b555616857911b0d0e55bc3039781047a4f7c7bb95850bd23a3c3274e71921e220c37d8e7109b224549d595aa9ce342bc88d97630d0e398c3038e7122fd3a3e7fb8e8eb2533fa4903584189b22454ad5890b2757069cbbe5881922662049d59841273f163cc9688ed070e245430e939f32521adcbbf97dd2cb6186cc5d890eb2532454a53861d08c223b4ad5890b07420134c4599292bf2242c1548ea4abf3243c8c09069121e1fe43828883294e18742c788ed322e523475695f92f16404c936851b0f8650fac20d8410d6e62049d58599122a15ac8778135046a454c40c846112260e1c982966930821adcc4093ab0b3224542b590ef026a08d4489982d2b5559a6b34926f1ede0db41b297a52f3d454e8a99273310261042cc93ab08c2244c1c389152b561adc2b58235026a43bc98297fd0b3204d435b89150ad643bc11a982d2b555ff69379285245a4e54bfe8eaeb05b09342689885305a419a8a9c61d310261049d58913070e454cc9688ed0b322454afd8235026a5cc47b7902d11060db4bea5153b10264b44769841122a20649d58913070e56ac8a98235121e220c961973128863b6cc2b5841a7564b8c48a95ab12166104c1e84d122956106c409841105e20b4a3993ab12162454ad592732356272c30e804d08c223b4489831f070e454c4878135260a5d7c145947b0c363b5ca468eb50ad244849f28edb22da55cca388117204a11ac833547b921604d4c9689152b5623b430e9153121e51ec387804d25c60e1ca5c9713046a09344458731111a4d84c16982b1f023b84ac789230fda63b487f923300724dbc79e5153a2124b8c01b9153026608d49e7584192166104c1e9881325a2454ad593ab25c6244c02683a108c223b486e890f1106) (ReplayFast.packedGroup 6 0x18647d288e70c52244c45d855528c24bb483f87bb280d64c6a408f1b12260e1c48a935926524a2c48b8629049204d411a8e59326249cca948911121e245440f86b70ad6617c82491a7023646ec885909903c24e747c951a7894a3a2ac98c91711ce244448991f1046a3f8c1c3881f326224444898fe3122e239c8f881350492207c46893f72b261e348d38185211e49d493b59319222245c09a82490236239c9fb98fb0f1a3b5c8d3908310de061481699311d165bfc916911ab0bf442491696709cb3496c1dc84d51cb236649b55481a6524d649459481122a245c7e68911103e1a9c2c188e72992554cc2f86190c3620d4c7d9753302213442549854a9034a2c9949359122609fc2278037070e046c48b88e70c52245492d8135046a5204a1c97e71e723af479f935b082a5c8c6dd8e0121ae49cca9495991d6655c286bc9170c522454a0c90d728ce0ef48ec9487252a05cc20350d7922e18a4a0c844f21ad40ae11a9342abcf244c227966104fe586473cc91324e649dc8f883211cf1463e4899109209209fc2279661231e3d04af3966112264424824844f04fe463c7a083872c0640ac24f849b2fde55c403b97ed22da035c06c92f0aae34fe4ab8523bb2460fa29acc90b26524a2c48a94f71226496c09a823526b2242c7a0907b008e0d9c1ad923b2ef94d669ac966322254d669459329122a53dc489925b12164d64a6b932912163c6c94589170c52239c48a88d129ee244cb8b935912223f8c11a813524b60e1c993951524ca46048f898af0c32645c881902d262a514c0238eab24ee09e4ca553279216244c9ac8387264e244c1c3924ea9af243c9fc924ca64f08d409a827d04f25fc49938f30ae2f242c7f7971729ae0e84026990f267249cc1df959330b94ca648a928b2652245c46886290ad61adc32e98bf29ee244c48b88d111ce18a419191d92eaa542ca94861b0c825322c5fc66d28ca3b84a7b8913070e239cc5f92bd042a087410d983f92264ddc2308387122e4b8c8dd983f238a3aac03b985b27e2372c757827d22da3d8c9399418aeab53dc489891711a2239c314832323b2542ca9486492b31579e939927723e239e2c5fd329122a4a2ca7b8913122e244474898bf122a4a2c48b89112652207c46886290ad61adc32e88e70df65e14af3886110ca506432097272ea9579e48a928b122e4ca44888e91151a47a446886290d6e2c8c59595e722ea62cc87a8b6d1e4e47cc2b5865d0cda5f2c95a904129ee31cc6a08cb11e362c4499f91bb23c244446439432b17f243cb9b823526b64932994c915251653dc994890f121662fcc51593587721164c9a53299216245494594f712260e1c48b88d10c524ca423083a1009a4ddcadc8f81046a52ec712866d02124ec49ea5329990e43d45b68aa3317a3c9c8f9890b122a4a2ca7b8c731226350448b8cb11e362444871932909aa08741078215267e2c44a8a8f192cce45d4c59943316465db2994cc8715462c449948b232ed94ca648a928b29ee244c485824d026a08d478d95152cce2a8cc5e8b111e3245d4994933f122e244476690e30df630d487a8b6d1e4e47cc1c38c7311a2239c3148d4119625b6cb7291f724023fa47d883b908b2543c22196632e4e45bca12968528124fdca8593c12702216445a88af1d165bfca5c8f9f00fa5eecca691a8a867345c61a8fbf19de5b6cb7291f724023fa490291cb28664ffc973566792221bec64e8c9f298a4b3470b8347030a1d64bf98fff262a599a7d8cd411a2e5a149ff9424b147483c79d58e79a82345cb42942504fe113cae6528b89a24a2c194832b31ce628a945d42331471344c5192e32516628c9718fb108ea47147aa4fb19f62245430e92953062628cbb093ff121e4a7c9468f5323854a2e945980b1ea94a2ebb093ff121e3ec494f8915251a4a2c1dd8fd4a5171874be58f53aa36239ca0294e91ea6165428f85170e0e4a2a8e1c1a72f9d628e9ff890f122a3ec494f891131464ffc48789110df624547d8881f0ad61adc30e929f252a3d34c18956723865e1433592c1111a222c39d958d230d628ec5186fb103e15ac35b861d2a36501472a861b0b2a14949545187921e244437d881f0ad6461c77e9118b147069c8ff50178d6e160c80b4fb189a2563448552658c3a499448a533988c24ce29b5c44324824daac30c1a72f9d4a7e94f890f09a261840808fb0aeaf09f4bab529fa53e628c4895039a07246ea708ce1128d5479e485891301a601f4a6f8dcb27e14a7e268929ea34b244c03e9015069a4fc2c33c911103e1bec9858e8b1fc23afc81694b130ce545c8d2539da84e1022bc2d30b2f094a7e9448913070e0c7c94f83751fb20eec2498915273a479c48886fb2756160c35b856b1d2260c480b92b322f65a6cbc2987d1ef14eae9d5890aa53f3c6c1dd891323ce616448886fb09260c7c1c38915273a4a7cbb4928f303241c421d950f313a242c35b983125663b4c43294149da7242c35b92b3306215ac1c38911063e606422186fb1da608d4291966f28723ac442a873b00723a4c8ca529fa5124a7aa0ad30b30cd6276221838722123d2cc4e97ed24814a7e78d83bb1226124c48a831f273a479cc2c89110df64a7c30c861b282a3e94c4086b7103e15ac8bd865d0cda46ecaf78dc70dc244da94fcf1b0776244c2498915063e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6344145838725c6652479e8eaf24a239e408283d52e7a04ecc928eff1d2e630ac26c91528064a2c78d83bb122e0ee447692730c520efc4898911070e613480f8135250a433498a94b11d7a3cdc13e8083277639e2866c9132516500c78d83b912220e1c1df83bb122e1c3c2cc891511da18a4c26901f24e64334942878522fa09243598235026a046cae39295131a2064203934b1dea509c0c6925126f23d9413e85e71cf236a49174e979d2e3e62c26c913121e493413f82b11cf1433638789170f0a571c46798d121993c6e4898f1b2c72500c945891511da6134314901f070e4ddc97191b502363cf493881350492496c798930f250a3d0403b916b307e077499c594992263d04ca45271a5c64ddc230831f24e212c4b61925f2f5a4ba4c4451b5a51623b448994031e362454c268785070e18a4230859922fa234435b856b236a0c7c8bd98952f1e509c7e29300b09b244c78d891725c61344c264f1b92263c6cc1984432a1e39646ce8da11e6d3966c198e5928064a2c70988eb122a1e142cc94b722f960ce94589152806244c4888e1330664874748890f249a5ac4158836d2cad60cec198d9d1b3e36848155833922a500c94585991c2623ac3c2983322fa046c488870f1032244c1c386291e3604d411a824924b64a148249867095247c4a20840d204a4c54a1391a31c6a4144acc8ecf1ffe3b6c865981f02ba3e5ac33cfe1089e619c4875285922601f4ca493bb1e81619e48a986725096526ca48912a50b046c7459049237642640ed840cb0cf4c54c33517d8c52234435b856b27ee542c32e8835106e1924320917d0c365662c19d1b512263fcca5b51b5846a04d4a8a54b792260c7c78d84931c2618a494589150f0a2444a0188d10d6e15ac32e91a50cda46ec7454e139222384c489928b122a500c40c89170b3223b4a5b84930d6e15ac8da98329c27384c9428913046a5772942c9152516244c1c39284a36b46d4c285285a4de08d49424e139222384c4898f1b2a1e116448983871e36245cc2c97ef2729384e4888e13272a117c98a8913122e124cb92831f32563fcc488928b0e1e500c48a88190c3a1adc8da9784b29301f4ca49162a72b244c9459403070e245c2cc8915026a3fcc11a93949c27245c4888f1b1226124c709895b262a4a2c3879403070e23b4c2c891510325fbcb0196ff30365fc475f890f205a3e2c98586190c364b6ca4695172eca1b8412697e09c27244c1c38f1b3036384cbf95403a5162454a0192730776245c473878527ed500ea01890b234e0e8448580d5299d469ea0191a71c4a244c1c39403234e18a494589150f0a23ac48589131e36384c99c929524d6606c86f4e139b46384a86fc04d08c23a2c6d3824d2f29606eb7f895502a60554c0d90df209201dcc0790a6a807469c78d89131222500c221950f278236746d08f36a8074a2c48a89111226469c1c3862911d6242c78d94031b4200c4adf921d026a243c926827f089e4924af3836907be6192a01d28b122a469c485891111d6244c1c386291e36500c885895b231e245478d928b122624441c3910b262a12944878235026a3c6c489928b11d62454387910920920e1cb7f8e8b2e5a40b44aa8f8b29623afc0c2923302d2186430d869d106a00e4a8c913ea7834a2c48588eb122a1e1478d8913070e500c221891527825bfaadfc0d5046a56faa01d28b122a18a4475890b12263c6c90e890f249a0d8c1b495e723ce4122885c8eb0f0a4424885878511d604cc09b93c122124124b7f972d02a60554a01510ba7825fce7458da72fe55e5692897951d5d469e485824d046a04d448b81a721a55466a8c8f5e9e5349cc1dd93f6b213642489f5513990e47cac98d2072ee24834c98521fa422487a719d2191c6554ae99f9862acab343cb08950325d6595475d952aae6b5cd4a4595129dcf4cfc7734fc5922601f41a68fc4a5a3481497591cb25a1565e7858d0f2b2e3ca2994d2152651617e6878fb92b2f4284acb52d3a5a6479283fd1e51e515b0661a891124025b04a9252ed9ee63ac2a95cc9d193e4b341a583432a5551863709356ae1f243c60f970ea3e7482464891cb23e664c69089503243f4864b088e339f72343c7195481a396540c9acd2112c224ca690c8d0f1e5238ce85091e4a4272c8cbb64f159e2a484aacfcf151a0551fea3f92129b9f51fc6814f67992e32aa904cc95241147ce64a8caa9e4f3c9c8f951eda3da47ca8facf2723e948666a09218a3cb35048f24f0b9a864862acbcd4323c95faebf59596acff0574b3f57e1a1a25f827dbc4d91f6d364e6c98f0aa03340647b354cbb15e245aa6ad4d52996373a82cc13520b14d969b2890e9f17110c7c5520ba416244ab48d691122561d6c3a959e9c6b38d47194ed585523b52becce3d2fb1473e8eb91ceac43475cb104ecb888a3b2ac28d851122953fe6c894fea9cb1c4ca725943b2863fb28ebcf2323ad5b1615496c49e7b4b8c0188f3d046a545279ec387026608d479e528ba516245c47389152bfa4ca4124891526b2046c945891711ce18a4489838726ee5204971925b1e624c3c7a0921f03be60faa40d40d043a0c8495e5359a6b24a2c48b891511ce57f29acd359026a08d4a8a5359922224549ac93292516245ca40890f32623f34929858311ce1a9ca64955328c23fccc7d54618c36) (ReplayFast.packedGroup 6 0x4712ae7c913070e11849b898071c2240e4485933d0ad646928ecd3d52516245c48a88d112260e1cba28fe30c464764ae782e906ed4f5694589170c465d1448a92a711a23f8c489937725c6118411a813505be0b84ae792732a2a40e4084920f261a4c447a093d530b6372485f9410ab9f4a2c48b86232e8a24549538cef11a2321c7f194032f62345c7df92e3323e243c37d8c1f196231cc4898cfd046a04d499f8b9723b22c44a8a942116463c9478d91752b9e4b34c5996f12a4a3fa490291cb242248647dc91e52142343cb08950325d66504a4c96db318a478481694b131ae2a3439897bab23f244c1c389170c4600dc1548915254e2344227827f323e39e416d90eb295a557aba2c9131fc64a2c48b9403026a136447290b525c6068cba24fe3a5163f8ca7b8914a28f06248a358a3a84245d478c98a315413f8e4888fe3280604d448a928b122e23943c28913318e49349698837106a49cc4688623254e537426384cb06d6483c04198d727e209e4c51890b203e5e3c9d395df1ec249d41a597b9089249fa7f1c9111226631c92690e316225084a018b9727fe3f8c9598d171f7e32c467e928b122e188c48a92a711a233bc8259273077a564cc3484c709962c8c79291752caa5db4c518aa0a0974a2c48b862312263f8c48a92a719de23446438c731222631c92690e3186a43d45b68b1128423c9ca018b9727fe307c79092011fd24acc68b8135046a54547df8387196233f4792917531665bc4a1292092396484490c8109217e3ee48f290a11a1e5844a8192eb193a327ca6292cd20960d1c1a1834b1bd246ec1bb92d7089211340fd8e2712413f8ec63924d12223f8c1c394032516245c3118235026a13649e193091dee4b5c7f593bf122a242c85b824f2a920c847ec8edf11a215ac9ab92fb256a40247cd939324ee3adcb2797a30dc241e483e84a911724b8442994a13211628e09a824d20f65a7a8a3c24d228d5376a0194dd26114ace26a9768b18b3c945918b11122608d409a933f2db65db408498d7154250a413c98c4b18f4a2cc6394f71229631e48a8b11318e4a2c48b92b3314649cc7928623254e33bc906836712264ea413e98d6a41b628c959928b122e188c489827f056239e448a58a3922a628c6399403172e2c44a10928b121e3c948ba98b32de25094a5192b3318e4834677836d19620d9c48890e3186a307c87a8b6d1e4e3c849008fe9026a08d4a8a8fbf122610dc68b8cfd190e48248e592112432042425298d71f72384491991e52142343cb08950325d6531470b904924a21d64997957d227d4ea6a018b97284245d459198c706da32c41b384cb098e0d5c488890f21c63efc48984371a2e33f495994a3046a4a2cb2a976d154261bc084920f31ae069492582791d5600acad0520da516245c31192a71229444648b88d11f4a571ac51c2b13145631e94598c729ee2452c63d40326122444c6394dd1229631e6399403172e4f0c55098bd16223c648ba98b32de2573c98490b712164acca51928b1962631c48794252d8231cc7f48913122e188c48a8c8711a215ac97d92b50cba41e433691bb22224bac90654dda8064f0c485928b122e188c11a813511a215ac969939b29ba555441a88370c924ea4acc520da40a245c31192a719de483446898e72a0621849ac94092b8d4d6667e8cef1f7e4d62959ccfd28064a2c48b84d911ca4c2485b93c3154262f44858cb111b2237ca518c351222188c99f8b97122a321ca7b88d10ad64acc97d8c732aaa41043328b111e3245d4ae798b324025bc47f4981d280613649a6581d921e509483c920910c6222c68b8b23303a5db497596db2a06526476c90ed1f7e31ecbb950799222207c83c5117873e132c88b50e1a1c25e62969c91711a24b4abdcd69f261a3aac85b824d2f72410a9a6d34d27e54b4e96989169d1b1634a59562d986a321cb168914b05f0934c175269a5d649a474692cca0973274a62832f20954b4e47287852b8d5dcebb99328ac5b30a47f68c3f241247cc8e58c7b24225ba490c993d2c5a3ee470b92d2a9a74e9c831585fa3ca3ee2b2acc3518e6244c60f8c87122a2db487a91ed1e4248047f498b32de2509490491f3239631ec90890ed243252647dc96db2caa4792a68cb35166e5344a1e819321a53c2ea3f8cf11e16567cc2f4ffba42a3fea9efd3df29a65152944cd17214159568508b3529a25952acbc6b50d76248a909caa1284245d4c5996f13282526490996dab28733f4643994325d6540c76c8c7b1922565abd1d7a32aa9546e470888d2261537640f85970a4a4472aebd5d7265547ee8fd94dd2c615e6678e967d29bb438ca6e55979fce5c447df9596a1a70cfc1a28920b25f64bc9125597a422565a945d0a92807500c945891521a651b448796b1006e113cbcc838b2a3623b43b88235251241647b695092d0e3acc882836d2cad5e66a01928b122a434ca36890f071620642cc87710c3a1adc2b581352f3208d422780372c923cbc84897d528722444c01836d06d24fe4760827b20a2148c6df96d92e724b04bd094baa1a72454a0194f71216093409a8235034e434ac72c44f31c93c6e23093049c23244c13e8e10a807244c94589152806166478d927307720eec4c683bf077a245c47687850c5244a4ae3917d116a4a5408d984d08c258e42038705203e)) (q (ReplayFast.packedGroup 6 0x32446e78f672c16540ca9c8faa9ee323442b5904908c25c64b51957b1fb252ec8bd8f711f5a5be4c588eaf02ba63da7d5d2cd1f55383613c904cae0f24341268911009a244c25283a12e0e0204084822f285e07346e480d0ae0f24344888913009a0e841269706a6bf244c4888eaf05165e9476e94a305724c449af8e0d1e8201e4a3c54fd921a242c1268913121a244448583a1009a4e6cb83d20f094a244423094db2b6e5e5498897a4a2ab3a2c9288111049a4552bf4c91112160134bf494512e0d4da609a82a900964da2a9ad53529f9466e8cd92a504825ba28dfc78d237d5676ace832b30295c7e0d3822f27f55ba676d9324ad4f16148314f958b06186c76b8fb51f295126a2496a72dd150f69be83a12fbe4eca914cc1f121e30dc4888b592452327464f94c5068e1f94a1e971f3142476ab5bcaa1186e2444aa396b69efb243c3818f7cab2b30dc9aa93452b293f8e8f48b5923d65f94c278fe31dcd403e911900eaba32d645518f1916c22db45ba8a8b23d247acbf2890b12124524ae88e811e55424e5ac8aa31e322d845ba890b1516424caed93551d825a2cb978f2aa13b08bcc3750939e322d84545890916ea576c9aa963b2125371626c937ca00b50bc8028dc91b8a0732807caa312162a2c48497511d02403ab04d6090952542ab04c44f04360874a1853b5a3d647d2a91d0512f493d7648488050aa2174c7ae5565845e04240cd84a526ee536cadb95652a7e548c79881f130ea4ed4b049049051609f41f491590892434a7fac7752d263c1abfbc4d1122d536e25293772b6e52929a8c1a71f91406e1c1901aa65733f46778c7d19223d9ca8196111a1e4cac9a88cf11fce536cbfb530787423faaa24d63124125204a24930725d549761cd8372ad1f160c31996b306dd5ade5ac8a8b12125adcb47925d1d7e54e47fa55a584664f9a7ebcfd7122d64f61dd81a7092a042411798e4ad1f2d64b5b968f327a5694b45909ca7a75bbc9e9968f327a5a2caed53d1b12612a4c465719894a3facadb937705724c34b8c4e3f951624244858aa11c7d3eae9038fe723963eaa84ed4c32139635654598d5121162360d2930d24ee6232933c4a524cd5836b8f960ca1ef3c74b3e90f727a15abeb4996aeadcf2d6454591e124465b9c48458e5a9366392c6cd14931b257427cac5491f29485e9138f672a06245487992071fce485a7d5ccf11f55485e8e59216a85750ac98694309d033a04c2552cf9fda32c467790ed122a31ec87992072ee2472ca8195d799de3efca3f8cfd2c22343c64395d6adcf5b9c72192ce9e0f3b3c7544e3fa7de4272acfccf32b3e33f471f8f069ff733ccacf8ffab25f3f9cb888fbf2651385eb978e811c2d3eaeacf8e339e2a38ca6cbc3831b2e0dc418e97189c7f33f490a4ffb99fa3fea723ce471c7e24544688fa50ac639ac4dd8faaa127424c7954dcfa41232448e58f672a0651fc90c8fb923ca42846878dcf19e23f9cbfb992f1c2d3bbe1178eeea8470c7ca11501b92260c8480d56e9a41231cca24948118f64bacb74993d1c2d5a7eadb9718ae8b32c4a404fe3ae5e5a2ac50d63b31414b3e5ac960b3096474ac30c4d130c15126643920919223d9ca4055c9922e1e14ae4528b922e2344945521f99fa41d490f528b8eea44aaa01d403251604d4a24528ba5164b3ca7b8914a59f244c967807d1fc65d1448a92e326ee4e6c2b5928b122e23443119403046a04d4b4f96390cda55529cdc90b049a3f3ab1cc109217e4c340ec52cfa516245c3118fe3122a2344ba292a7259e58e4939939b046a04d4935828b267949ae94589170c462344967891324d601142528e8aa4d7244c9bb92e3070e118411a81352516245c76e926b031200c4185830f1b7202f403b8eab022e03fc2058183292e104c22692bea4d7244c8248eaf1d16102c706926b022e5524c4152cf88c204d46cf8da7237619b4967804d121615acaaa9098a59f04d4bca92cf297558e67f189132516245c3119745122a4a9cb1c8fbf19de2344643939b186e31cc2308cfd21ea2db4a018135267e2e5c96994192b8e564c65888af116a50241c39447098e132c8f88da3298a01f49f8943b0692372c1a08c1f2ad65f342b58b23203247b40268f21154262f4c31917531665bc4a9295f31fd248148e5921124323ee48f290a11a1e5844a8192eb2dde5e4ca0d92fb1d3e44c28f8d28b25a6245c7f1974511a2571ca2384c725c6244c1c386232b264a9c8f88461046a04d4a8a97571cf23a2c70893391fc2061408281111c3611249ea82dd1e354f561bb839b05c64afcbca4e7992265454bab90391d155d5e48997571cf14e6e48a939b27aa647a9cdd28b122e2344ba286231226647c3c2926b25a649cc40a939b254e3f8c3878235026a537426384cb06d60d9470895152d8a4694b1c84611d7e0614082841720724a0cbed902f284e0b9c01c913f23263e228d2ceaf234a15ac8f353d586da5372c8fcfe328065ec468b8fbf12264ddc945974525c6647c60f8387196231cc2308cfd122e188c87a8b6d046a04d499f8b97122a321c9538cef27aa2c44a8a942131463c9cc598f212de254947f491d924e63c94ae7954926e2601c81c92cd240a472c90892191f7247948508d0f2c22540c90992eaab9f244c09a82352516245c46892e30c4649acae78f410346) (ReplayFast.packedGroup 6 0x242cbbb890f263e1dd4473956927ee3c1ca8588592fa64bf299dc90d12264cec48b961b099a49f4bb4533b922a244c486933b0642483c9bf533b92122434485937d0212244c99d94fd121e04e422196790772129498d8ecb243a10447769601124213241d2970ca6ff49049595269990e4824b16948124d2403a9bec90b121a4df448a94fd121e4dfc37d8d17236e2a2c8f48b59276a307c5cb8f211546242c7df890d19de2424879931f267e61ccc66977709b22db47c78fe319fa32c4b789525190e2c448498c292b1659f490291cb242248647dc91e52142343cb08950325d6429459196e69f1f1dd440a8f8f1d1a3c1a9bfc90d26fe242a8dbc90d12164df448a91b71a2e5fa426c8cfd18e62a2c8f48b59276a307c5cb8f21121a242c5518fbf121e53f4677890909a2321c99f8135213a3dac0d48b6d246e3f8c65896f12a4a3fa45889093185265048f98c7b2eea2c8cb73523791a21e14c93912f0b1a162476751b7921a4dfc48557e9921a61cc4854ff9826a3e829c1c90f100a1becbc88f5f2fb64e0c0c686d30e363fe4758568d8b065a327fcc5d523115a7e15f9558ad971354add568d8d6e5a328c4c5232311439ec1890789c1711241f583f11c16108c757537d922e125426881a726fa05240a283bb21cd403e54591e116b23c8c5b08b75201d453e0c38239229d5c3609c824d2e1a0afc7f54fe39546242c54591e916b247ac48497e5309e3f8c773963b2d9553f648694fd2d3e3fe4bf48917077612544888461241e069c15491b730c2134491b9295095e0cac1948f551ef624542b5940d009640447ec9567284e3b7417f82c12b4a0b0c162822b048a53ca808d13b20220ffc16082c307e55fa6b4f8ff9122e12541dd95b3121a242c126891120d60e84bf44ff9922a2434b4f8109089e24449b496f91ff20e6c1cf813502125bb4b67849d094255aa7fcd4fd0eea2434b4f8109089e08bc09a9495327a24449b496f91ff20aa42309609049e0914b7696cf093a12840b78e1cac1308a4b04822aadf34c34c4691c109525524b7c4ff9845e4feaad2c22d2b4957fe8248eaf2bfe5cb2b4fc911121a483cb4f8ff9122e61841958f55262205249c34ff9922a24344888ff92d3e01142308189026a54f4b8c82151ced5c66484890d122208bc48781352d3e062408497db29fa4a0c6d78f7d00522c4423080451ff254f426884d9203e32c45cb98cd2e322db4ab28ff4aa7b04d4abd88d10ad65a8c8bd915c9ff32434488969f12160e84a678db71b660424a80569f922a5a7c48b83bb092a2434907890929fa243c402891108c252448db986109a24a541958f5526223acc02581492b7a042411797771f42575448585831efa15ac7fc94c72a795a7e4868135122a2434b4f890f2f2a24242c194fd0eea243448888e7100a18cc79488d10ad61adc85f8f03045e04240cd96d52936078499c4f038cba3c0c7fc883531f53c0e48496932aa61a9435b856b11a218cc2c1877511ce2014be590bb0cba3fe49fb8ff52d5620dc71b85191e06147caa1860f2b46486c3414ff9834e3fe48cd95a2af2b08bc084891111ce483c230890b2f9a4e6c02683a1049a5e54bd29311224e3d1c6de8633217e073ab4fc91529fa5a7c484890d319a2db448897b11a2e4cfc9f79117151647a45ac93b5183e2e5c790890f1f7e30dc67791eb0eea43ccb5388d119622c447918b612fca2dd4b7896bb2be65884268935f154257d479598db2b2a30a487b963119fa64c463e8b232d6d559661b8c1f151647a45ac91eb1e465f94b7895f316c2243499f89092bea636c6148b7527de2a8479595952c6224449da8f212d7643dcbd88d17241e53f46778eb316465adc63e9565242d4d7e117824d2e323da475996f4ac432444bd88d17121a4df4b10556598e212949bb95b71d555c66c1e930d21395a7e486920f12160934488890b07420134a288461213a5e5489397a4a22f243426c88e51b8a445c68b8b11122a588648698cd267e242c6588b97122253f43ba88d10ad6588463884a526ee5a7cb8c9565312558866778911151647a45ac93b5183e3c848f5890d1542242448593ef1dce5f94b7896bb186e57cc5b095f531b643dc614962116da488caca963129fa43cc90391cb18f65dc4a8195d6aacb3f643cf9138a22f5ec448856f9b1262452b1ad20f2fc56186c308916a9fb243448894fd12264ddc252920f29b656dcbf15501845e04d40b454fd9226499ca7e574589b22394ba254fd922653f448b83bb034e5fdcb0f54fda9fa244c252890d1222118490793772a020204084822f2b6e58d4c0b81cd1d5606a4103804b122a15ac46894baaa03244c48893772a022434907890f29fa129423089092092536cadb93111d5656f402589152df20924add9117098e5592b7cc91108c218cc2b588d10d6e5f2ca9e917b2df23abc9af8ec120c25302a80c9132a0224544899707010224449bb890d241e53f425284610212633411795b72c6a073475581a90ad62344103804b2975540648b81a72fee3f22b83c90d241e244c488937718e62a2c8f48b59276a307c5cb8f2123d62424a7e93ef2e0e2a8477397e52de25aec7f48c372be62d8448784a51f7e33bcbd898cd29b656dc68b8b6d26223aac5ba804b2a024f4c48a8c87203e32c47b884d909a22c44795959518f6))) (q (q (ReplayFast.packedGroup 6 0x239c472971f172e61cc658822f026a2a847738b612fca47bcb788915190e23447df92672d3e2c8c4898c711a2e635487998cb324233f4a938fe9240a52049758fed26d21cfcb7c95d92a81623648a933b311a5fdc84d87751e52243499d988d2fee113c084863311a242fc1f582c7045e495a84dd26712255fde473988ca3bb18f43c6912eb11b242c99d890d049a0424933844f045e04d44899495327a59841148dc5311a06a4254928b12294ceea7e890d12124cec8ee97f7213624544878e752922245c1dd81a72f4d426e8ee891712260c7cc3057a78ad6405c40f86b7122e1254268908721aa44dcbd392dcafef245c0d397f7045e46f27cac8e71cea160c98f8f951f6a420c92985492b314c5e26895baa3bb4774486890f29fa4cec4849317213608bc09a89152d26494c473877527ee13449a35317921e53f48ee933b213624242c1890d0c665a4c08481351cea494c11793171f8240b47ae93832f96245298bc9090b06243c1178633026a04242218f5d27065f2c48a4fc191ce243c37d9917210621e47e08ead262e1b343969812a1372454484890d29fa243c99d91dd1226426c72391430236239c73a86fb021212942c18633045e04d4c0b957f1db656649d7902d2f825f6a9d7d917275e532cc2c936324a236d494157c1af825732723c91512124cec8ee890d121e53f4473822f0c661adc489909b1cea1bec0848ecd1da2391c93983bb1e524a1cc7d94cb28321e34aa986191d3a1a9435599231f3e4644bdb95cc9c8f4cec8ee86b70c663b442b5890929fa405cbe5881f121a243c09a88e7045e244c84d8e750df604242528e471c7238f441b99172aa640b4997940f082a589ca8294689c8f23447d28e4725d9426e8ee890d2676244c1dc81390886426cb6581091226129435b8633045e37a404081cd040e3b4448a51dda9fa4cec48691dd31b64c742688915121e1bec48498cd026a08bc0848805103e1dd498f88d11fea160429293c70a32550c88e938304523da40d4989310ae5aac97d88b325724d943ab9596a63b245454591e916b24ed460f8b971e42243448794fd26762424c668b6d23d6636c1178135263a613cb78952527de61cc5508ee716c22dd4aed8c292b1659f4b4f8d17296a32c499f8cef21e62c8cc6a92232c165dbc852920723962c4471f8c7d2ee2540caeb58db922a4cec484890f29fa636c26a8d1709a2243448984a52b6e04d499f8c7323ba2a2c8f48b59276a307c5cb8f21241e3efc67791eb26d632c45888f2316c25f94b7895251fd2321c67e937d26ee5f8c8f28c9d193e53149f192cd069651a48dd81fb08925eca8f2d2052396484490c8fb923ca428468796112a064bacca09921164647829bed1e916b24ed460f8f2123d63c8cbf296f12a4a3fa45b094252a2631ec876992116464782c6dc91518e62a2c8f48b59276a307c5cb8f2123d62434484933b27de243ca7e987315423b9cbf296f12a4a3fa45b0969f1a2e244c99f91dd19de4dac6588b2331aa636c614994116224df48e992072ede472c63d97712a06575ab87d70f2a2543fe87f95491fa6641c85b8e0d8e7e55029b5c585324d477648a8a8b23d22d649da8c1f172e3c848f5890d12124cec9f7890f29fa1364c398aa11dce5f94b789525267e2d84c668b2323ba636c614958b2cfa23449b590f30eea207cb4f8d17296a32c45b68135045e04247df8cef1622551cbb790a5240e472c643933719fa4e0c908963b1c7e4caa98ec1092c764c749c1569f826a4acc15e969ea6d731cc54591e916b24ed460f8b971e4247ac486890926764fbc9b58aa11dce5f94b7895251fd22d8448984a509b2483c4878cef267e6334adb8b6d11ca32c459198d531b630a4ca093cb1a2e2c44ba4976f18f64df490397712396540caeb537d826a327464f94c527c60d2ca34844d08924afc7e950ff921e3f4cc9f90b721fe1cccaa0536b89b261cc486533b921a242c99d9777122d4cee99d89149f83243c40288e70f021dfc76b90831f823b3a6d9cdb3250551a609a822f24c65c54a3495cca6774cec48794fd26d64c7c3ba8909100a4df447386fb0c6655a476688d11e523b5c70684d120de5aac7839393282622cc7e0902d10fe5474af487551f3e61acc234e0d921e53f49b5931f26fa2424ab488e716461dd4468921d1c1a31c4a72890d2eee242aa72cf071622242499d94fd26fa539448788050df61464b9094851c6e307c54591e916b24ed48f5890d2a565f948fc8b61267e345cadd8b6d16ea4524a928fe9201e4b3cbe687430e7e5aa27e0c90f0df649ec7e057b7af6e4952706d4fd26d64df448495690c66239c485890d11a242fc487931f0eea042490795b72eee41bc78393931d661e947558fbb04f256ba9b5d36b12264df448794fd121a242c70684d126d538362528109241e093411795b7026a086ca4d8e0d11ce1bec939898d1e5263ec925878d04fa3b5c91d4e0d894a0424a4d8dab1d16383408881851c9e3aaa9b5cc1f151647a45ac93b523d62c4479197e523f24cec9be88e7121e53f49b58cfd122612946398909243a32c468b890b1f7e2434677920f2b7656dc5b695d12ab65494a128fe9164649a29b5c90d2eee242a99dc90d267645e648b917907721334bb4936b057a0afc195972aa67724549be890d121253f499d84430772) (ReplayFast.packedGroup 6 0x5016a489742ad4f5d0c268890d026a3e9aba1c909121e4d3c85c97432d4e518c48a956928095a9e85c97431212243c9a78915121a53a426898a5106e20d42aa81353216242c83e96f5233e0882ba1d7431212243c9a7890d122a5a9cbbb890aae875ec4268890f269e42e4ba18915256e242468b8ff3100a155448697750d4e5a94b94977712155ca630e88050aaa1adc2b58dad0d9a1dcc1dd97292c3e46c47898f4caeeb307c5b68a8b23d242e487a8f2716223c8c8ba991323f2243499f8b2323c25b6cb72952521e633bc5cb8135293263ac61495472b1659f4bba90a519620eec7df961f190e31c49758c7b2a063c2ac30d861045e5baaba1c9092e86160c85c890b0c3a243434997cd27363e044868135049a013423083bb309260acc53917aae87243411791bc9fe7242448790b9122a57c418f849309a25a6a9a7d7b1269d36b676b977ea69f24349a7813509a23e82955c4d1049a4aaa9a7c915121a42e49a78909121e36b44898ff3121e42e49a797432c4a244c18f939112160e849cd824d30b2533a6d6cdad110620ac779966b11725dfcc08890b239a013412698449b5b244c09a8dad12160e84026824d28a26164a674dadaefe2422c2cc04d09261184c2c83bb1b5a45529c8c61b0c323e9431489090d4e160cbe58fcd1c8a554caf68ecf09a264fc9c88eb10d9259caba1c61b0c323e9441588b928dd4d3e48984d11f913c2e6488f0aa173134485c50f1921e2e045c190f1269e19f48c84ef38c361c1c438541da44e5072b48d74f1ecd508e64392089e17481c7f391cb1e1542e685c84b112123654a1191ff121e5a4476d822f2649508ea1190b99b2a42e44848ef32e8624547798909121e244c6ca90b91d965bdcbe7832d06520cac441890d29063d5485393110096390c9cc574392222454489890f11061b647dd86fb100a55a4b4c8ead2f025b1cba19073065a1dd4c884e43921e244c40286d92e86242c35b85832ad2220caf69781045e390c9518edb26495bde4848d9521723bcc7658915121a5f3c19494831226243c44196f72d2a5f3c6d7832b1eaa4c4485395c0adef244cab4804d0742243c40286d929461c14af696f72bee5e0409b95c12e8636bc7c4974c9d97244c47386332d922452779c90f1b2a220c85c89091f9220ac4738ef31d96244437d96971df24a1cc8b861b111a5a3cbbb890cad1f2454b81c90b0d6e160cc08938f2d593b2e48a8fc91212365485c8ef3121a18cc765890b0d6e04d42c19483121e5c0c4738499110623442b58ed122f6411cb4794a326225f5c75a80791dae5b7436799012b455a3e4848d9521723f247798ecb12161adc48788d10ad6407c473882b063e220cb478d9521723f24779890d1d96243cb81911f0c66243c4858909203e1adc85d81350b060c7c25784ab2fbd447e1dd9492ad1f590cc8b861b1f4a5a3ac80d9010baa447abefd7df257a42c47c198b09d975ddc48653a3a7464182779d0b91f9218cc18f890f1b2a220c4848ef3252a245476589110df64b94bbb890ca5cb242cb4685830ad6207c80b86b730624b5489185a51bf53b2e1e68915063e3bcc25584af1d963f2424c8457056e243409c92e52ada48741b890bd1f063f0aab6c90d056e0e84ab68fdf0806538470a947ca5cb243409c92e5252a18cc4859465203e60ec35b98311da208bc85e9047030e07fcc58953f2dba5a24081808121d141ce48987d920e53f0e1238fc2a66719dc999547da8fa2432823d04712195a4648998a52d2151f622d804d28fa096478050b99f4204d44865047831201148ae4e439c86396cb4450bd856e42f482390b8a28b242448593ef15422a2c5b08ee712194e8e48786d527464512839c55120e53656486933b204e245c6ca844f0212125411781352855409e486933b204e623447389150eea0424227822f026a608cb79993d27a25bb4254950ab11b243499d9027311a49cc1dd83bd122a1dd4084844f045e04d4b79942b2ab2234425484d92259623654591e916b24ed4c468c21172e3c84a7e8909218e409c486933b326a52d46588d171f7e33bc8f58b11304a042422798cd24ce08bc09a8f232186608cb7996cf16da31c4b3c8b612fca5a2cc9e8eaf16ea5bc4a6295db2a4a65047f4920723962454643881f0eea4f449758cfd26ae50c411497452a0658b4a13849d0942093c0b8816f243e0aa49f397aaab3b1254268959d30a9409e99d92671225431e863933b204e499c48988e7077649cc319906f11a22452863c915204e4cec8638913121a239c4858775089e0424b30822f026a4f44bbb949531ca12a4a8558e582126392813c90b26762434126844f045e04d46e290272cc208a498681a90346069413b971f24ee245497e928aae3f5984084844f026a08bca4a8913094a3d041c183e91ba24122813c22f204d3a860d481a71d41406e80d8eaab11b4ceca7e890d12126234b8f8109089e48144028ff51cea24543ba931f1f6a08bc9338f95055e4aca7cacf9524ae1c7416395cb095259ec9c592529feb242448694fd26766234b8f9205089e04241178135292a2454a30881f0eea64f47fa8eb30b0214949e895d9a23a08a2b7cc4d52d3d48169338912a8c3245440f878b28c1406e489827f20355c7ea7e8909311a4fbc99d890d19de2a2c8f48b5923d61364084933f089e)) (q (ReplayFast.packedGroup 6 0x54fcb6e81032a7548a66439225a44a48a27d2d8b3045e3654b5389091f4a243409a98cd045242dc126891520fa1354110507d9216245c487891124725504292882b1106088426c8ea92202420a7d2cfa520fa4274486507db16608bc83e891329b608a485b81092b6201e49bb8d951f7e31cc5cb8c1f151647a45ac93b51e4247ac8a290e52de254947f48909121e220cb5389171056345c48a8cfd19622434591933f08c263348e2963531aa5d045b68eab27f64f64643992100965cc4aca9941260a31eca1192cd2d223244a818fe7265141f6c598d952d4e245448689170eea08bc9fd95329c67540c994ced92e235c4499484d91c653e9626a8eeeae635cc4aa051018f1644047d258b3ad4e245cc598915121e242483e89112b922394c9355c9ad4e245448498b3294e1634969507dad4e62cc48a907d2b92574a969c9171d9e4b4aae4c90d049a245c46886230f0a04d447295c92c6e44ac4e6891309520e84c7582291f9e388c26591d4a0fb245c484901f121d574eb538917122a62cc484890f203e242ac59c90d3166092409a95d2b1672e5c54591e9121a2c8ca95917531665bc483e96a7122a53dc6399425183e47d47908c35121e244487192011fd2245c9b98fbf19fa20ac67789cf19622c4499f935923c21354b6d8d1729325c3a83ed07d121a242c9cd97cd1f02013448a96a7122e4dcc230882b24e62344a7b8913121a04d48a3901930dd41f648a96a7122e4dcc41a8837121e24247e6907d1d9e556426384cb2e9224341248461026a5ed49a58229030e610c8cf5749ad4e245c9b9890d122a53dc48993770ad623444848fcd1d9e3acc230882b24e604d48e28eab1e825d2402696fb30de564480c5749ad4e245c486937312122454a7b933f172e307c54591e9164654ac8ba91f51e4262ccb78952518e63fa45b6955909aa345c48793ef1f7e33f44158cef139e32c45509299293230a4ca0951318f65dbc5889748a03340640ad90492895556648696a7122a53dc48b937312264ddc4848fcd1d9e3acc09a9558a33f244c2aa919ea89357cc6398c29328251229b9c90d26e65a9c48b84d9122a188ca0c9583121a5a9c48b88d10c4615ac09a822f0c9a55541145583a13a242a8eac90d299e242c026824d026a11847ff91d53092055c0ad9582a7b3243499f8b231516488c58891e0a6b332c46778b97183e2a2c8f4952b22ea47d479098b32de254947f494252846472cb538909026a63ac4858aa127de4a64a4c90ed18f65a44a8193592df2345a9b9c90d045e46f2c21c90d0492610c08d937726e64f64798818b312e3abc824828b04fa61ec8ac8407060a4d72a24cc3f28915a9eb5398612be2239c96855f1ad4e243448a986109a60eec4738c871a2e57c485c96a7122a45e47248e4112121a9cc3084d3121e239c46d88e3238a587c4898555100a518ca48861d0cce55a4bae832b06523d5485393110096570448486a726ea3e72ae0c90b074257046d79675233a1a4424a92cb236239f43058f4d1e2e3ab47c088c11efa5c74a775179ad4e6184473890d22f24b04b53986111ce5242960d6a730c2239c26992c10776587a960d8612d4e239c68b84d325826184b5386950d3e242448790b909a6239c4898805221e1a9c2aa96a51e8612a4722890b07423ac41968915254617b4a67890c9d636184b5386950d3e242448790b909a6239c4898805221e1a9c2aa96a51e8612a4b4d52c1922a321caf84e459212243c489880521725a9c35385552d4a618447384d31c8a245495187792d353d0e48988050aaa18747a192c11d6239cc734918b0cba0cb4af54f43922620142aa8f432c46271448a56a7ad4e04d448656a7b0c2134c7d05095870a08dc84a52abadf63abac30c90d262e42e4c3092ab2d4e243448a86292f965ddc48556a7921e42e4c3092ab121a2454b5390172eee242a80bc8d112221bec48494170c52391435b901721ce3ac47688ec51fed4aae955959d12194aae955890d09a25a7a955d6a7121e243426898612172242495589152ef6242c09a98eaa5572434268891525564474485813531d54aae48692ab29d2243cb53891121c630d45cb8c1f151647a44868b232a5645d48fa8f21240242e4c5996f12be63c74639942528462424c3089152c7a33bc80f8cb12396345c5b684d11f7e321c09a8b113216501499f954729325e748768c7d244e4894a0e96911e123c5499552aba556242abbdc8d10cce188c26889111f9a15ac32d95550c165dec9e3814d2e8d5deea308eaca23b5a9c488890d09a2242440f85810a4a4474bbd563d91a2243c37d86231172220c41596432c7a22a494393b3111a3e94c858e7b121642ec97f856b2b1d53a6b538911121e1becc3090b9121a13444848555100a2454a74931f106e5bd428c972120ba242c09a98eaadeb42e4c3094e9314a242426896f5121604d4c75558fab1e1ad48c896c6b0c31344c305917905e645ac30d86125a345e44865861ad4e345c643891530c257c685c89090776587c489890f121a2a2c8f48b232a5645d48fa8cfd18e243ccaf88cef122259746588fbf21c630d460f940521ca47e49008fe925a25094b7284b11f215016486933f151647a4591952b2db65ddcc6a5147826a451ab53d6a7217250149a79743121e242448a94630aaa622c48591bf29d9) (q (ReplayFast.packedGroup 6 0x5b266ca96a72d924c1c0d39800a60f2424b538d952d92069c9838911121a245c4879239034a086c0d188e7310e3b5c9e59828a60f066c0d2821b0346069c0d493072622245c48597cb0ad6245c468890f11ce20ac44197ff310e63ecac98fdd2aa664fc7ec94c10b464e8aa68c91729a244ba983c3a10346069498881a7122e4c1c7ee8ffb12255b26b5381a7122e23446ca81a92d921e1448b88e5105644bab64d6c9121a1364c3992251222243c6ca96c92d4e069c48b88df11b2307c5cb8a8b23d22d648f5890d164654acbf296f1186a57cc9da8f212a4a438c78e8cb103362db45b08b7531aa633c9aa90ed23f6508caa3890d2df2345aaa3d33f2a8e242c488890f0df6220c48b96a703522424455884530261d5c75187552b2e3b42aa3d8930eea31cc63d96911f7e2c44aa3979d283a33f47195225ad4e069c48b8d95244a2a2c8f48b59276a307c5cb8f2123d62434591952b2fca5bc4a9296a703362db45b08b750346069498881a7122e5b2426c930731aa633c9aa8c292b1659f487f95952c62508cbd88d1719625adc3ba8c7318f63efc84a8feb190e0e7c67e8f0ea44b244c3ba8ffb916e624ab5bca8b23d22d649da8c1f172e3c848f5890d164654acbf296f12a4a5a9c0cd8b6d16c22dd448481a3034a4c440d389172d921364983890b27de635455098cf26aa30a4ac5967d21fe5654b1894232f624cfc68b8cb11b2a624c45b8c7318f65a44a818ed916225adca0e8ffb190e489287fc90f0df62434b5396c909b2242409a8d951106068c0d29311034e245c487937721fe56f498650ffa6224c1c87f890aad9332c454591e916b24ed460f8b971e4247ac4868b232a565f94b7895252d4e066c5b68b6116ea069c48b88d11b2a06a448789091056220cb64912f18e650247f4976f1222509437d9423287a3b949498cfd111a43c458895db267e4784876922318f6582cb48979d283a43e2a1ed6f912195dbeb5381a7122e23440d48d9510565b244899593121e220c658890d034a068c48493112f625dbca1e83a1042e131c265837726da0df4486824d151647a45ac93b5183e2e5c79091eb164654acbf296f12a4a5a9c0d4819b034e245c6ca96c918e63fa4468882b225e50244898b6d16c22dd4588933f23c2488cc909941284641d448b882b2832243c4418ee5108a63b283ad59518f624340268b591ffe061c6438cfd20ea3c3abb7ca8b23d22d649da8c1f172e3c848f5890d164654acbf296f12a4a5a9c0d4819b034e245c6ca96c918e63fa45b68b6116ea242448593ef31aa2a84c6793553282508c61497b111a220ac89794091962243c588933f2a8e5dbc63d96912a063b649148c1f172e2a2c8f48b5923d62434591952b2fca5bc4b53819b16da2d845ba890912164fbcc6a8aa1319e4d54ca0890f18524cfc58895472ede31ecb4893b51e4254947f494231b2a220c0d3891710561bec772929319fa22348789732a4535adca0e81a7122e066c46881a9105644bca0496c918e6244c6588b2316da2e5c914959eae6743e4b99941cad4f243c48496a731665a34a6594a92bfa2452a54d4a9122957f648b921d25de2442a54d6a7122e62cca65862912121a9c473890f121a52a448496a731665a34a65977f1546242c48b88e72bfa31ccc3c89111d9a234487a8a8b23d22434591952b22ea47d4ad58629121e3efc67e86fb28c633bc65894171a2e307ca0c98fb250e47744578b1120423b5c99f91c5239e420c88198b9229240b498a91f92a4a50947f4951318f643b4ba88f2d026a2db482a95cd28a609e4be15879921e5a9cc59968d29964bbc4845463922e18a44738909122622ec2aa946330f21dd4a0c94071d9e504c3dd92aea5df243448b86290d4e239cbbf890b07420134a548917121a5dfc48588d10c52239ca0c91dd31f63b5c12692ef22063e0498a98771dc207a432d93cd0c8e433c71b8651329e62baa54d413106e20d4a548ead1dae38dc86786a0aeff245c473977f1f9a186430d9944a9973654b4698b32d4e245c487888329962444b4b861911ce20ac77990ab122943e67df8e32a9972454b538917316618cc486890f2d1a365441588e711063bcc48498fb310e5ffca6590f92832527c76b92f3262a60a4beb9689009a0934c3b8ee1108e4542b44c63311ce2344bfd890d12161adc11781352d125faca328ed11dc2411cb13953eafd75fac82d568992161adc2c18ec120c25a24a609522ad1b1354b4698ef12195a36b5398b32d1a4cec484890b122e24547e688e7307263ec6d650f9921e245c48988050eea43e436c88b72716491ab46c4d52d19491e441924729f218ec3dc95ed304e52fab46c90d31665c9cb46544995163c8c8f096db16ea321c904891512125124a40975125d6385c79658ef849a63bab46d68d2f055f6648b877511ce5432b46c90d049a08bcab0578392125a9cc5989152f06244448595fb0a4a242c2b586b72d1a207c48b890f2472239c44198872156554c76b97d91f6637eabc1c90d056e5da2a68c9cd22553c3e61b8911183e243c64896912a063b64b888fe7283a327464f94c51e1e1f843f294d12f06583287cc913116e43e29c7c8ab271e565cb5658b3b166050411784d5044162cec59890f2d4e245c6ca8fa50e0a239448696432c4a08bc4848229049a242c80f8914aa7f) (ReplayFast.packedGroup 6 0x242c40f85830d6e57ecab485251d5a5e0495083bb210e56b28fbd1f72d8152ceb7891ef2d81554e8a381a72aa63f24a59555389a2451aa59d147121a52cc47684d1026a3e82a59d17b121624242c2891110361c3c48994b3122951be48488bb314a36cc47395690d4e51bc41a844f0212554cc609848a2f7451cbbb890cab57629441588b711ce51ba8a3c917228e239c8a395ab1b2a245448b917b12261dd4bff517bab5636546d99147122a45ecaa4891105520e8448b94ad2ffd5526aa495ab1b2a245c8a390ab0c662454b4b882b10865062855d5ab1b2a451c48a86190c3642aa8bdd5ab2a9236548a38915121245ec488890b0b06245c4158633310e1adc2b598fb1d9a5ab4a0c95b51dae175c455940b2d2d45ee484890b2b56451c2c189171b2a20ac6d98383122a243423082a9122e234431997ff30021adc2b59593295a45ec95e8fd9042a4c8cc3b55499b6656ac6ca9147122a245caa497feab5724548a3891711ce56ac9458912ab5736cc48a91472b56499a8a3d14709b2475cc39890ca3af245c8a384d9122a475c3ba8d971b2a243411788b7312646f26cbc91529ee475e5cb8a8b23d22a84484890b27de63e48ba8b1123ae4394b788d9718e65a9cae18fed1b6630d4486933f1646507cbc68c7b2d2247d48fb96c11fd2508c48b914709b2245467e88e51962540c76c9714ad4f2e5c54591e91542242448593ef31f245d458891d721ca5bc46cb8c73121a5a9c7f68db3186a4744bc68c7b2d2247d48fb96c11fd2508c8a3891711ca32c4a818ed909b2245467e9715b26a345c227813519626094b8a92cd2e9e64ba92ec2a906fe49726cbc915122e365c84694f7204d42366cb8915122e22dc468877529e206a48a3890d045e4fea6cbd147122e36cc48988e5055213646cb890d26d2245c472891307060aa426c81a31e820dc2706c90b1c1a641a8a3d147211a245c6ca89150eea54ca945c9171176188c9455147922a53dc846d08d1b66499c489508d922a245c468908d1b6608bc48b882b12260e0c4869147026a61bcb30987303524c3426384cb2b2644cc13a9171235237440e198252dbe52ba846d08d121a24446d9936912264ddc907901aaa9355249f6508d922e42346ca882b122a242c40f8909121a08bc09a88d11d52242448a908d1b2a36cc48989171056243477798cd2a3632c46398b97151647a448598f922ea2d64bf296f123de2d8459198d53242549c7f491d1185663d4a11946111a2345c09a822f304a2c446438cfd2a924d9c85b822903525fec87c98cd16da2a2c550890912164fbcc7c8b5916c22e5cc6a992118564cfc4898db307065e34c8e8c3521464da45c0930d037e590287ccc7b2d22324487c8fe71b564b329b3c909122a242c48b882b103e4d9c2928fa92202506442190829d533aa4a6885250b0206a4aec551b922e2344415890b103e1e1438785852a361fac9f492930fde1ff49c74ea9922e51847544eef89aa245c77781a911a25344ac993ed8f0a4fb2846c9131b66245448b88d1211a499ab53cb972d4d43864888c3521c15a9ec6694989b6736cc0cd96a69b6736cc0d396a69b6736ccb53821b121e547c48890e3186a307cb6490f5151647a45b68f27121a2c8ca959175322647e49008b1123c24cfcb6d96e52be63c7448489151b66245c90e8cb111a25f6463994252ed2345cad5977f19de242c5518cfd1f7e5122bb4cdb3121a5b2448a89092ed25dfc15f82bd30fe242a6d9d6a7034e5a9c0cd890f2a3e24448718c35172e307cb6490f5151647a45b68f271e42480448a8db31212136426a94f718e63fa4a538cb12d4e06a49538cef1a2e2434591952b22ea644cb7894252a2631ec8769499151647a4a95933f2db62c448f04db3922e5b246d988bb2d4e24543ba98929b6736ccc39890ca94f245c3c294a711ca4b4c2c699049b675a9c0cd8c73121e547c48890e3186a2e5c60f8a8b23d22a84484890b27de36cc48b96c9122a2434773917523ea3c849008fe925324394b7894252846407c6588d17293243b463d96912a063b647df91d12f3a507467e97109b675be448651d1921a4cfc5918b11172e63348e8551fad4e069ca8f8db32d9161264868461026a242c9cd98489b6753dc48a551fad4e066ca8f4db79b6e36caa8fd51f2d4e25b448b891511a21364b6481a9254e131c26592ef0742243402682170422244c8a38461305e60ac7ff93771dc2061cadc891711a25b24b5381a90ad642eca5d85bf122e06a4986864d0c963accacc9418ab7356e49cd91272c563704c248eab1c0e61ec14591591d66457c7db967ea5df5a9c0cd92ef2d4e547c486890f00962424759890b2d9225b448b84d904225ec40d4891511a23f342b58ecf2222506488196c92d4e06a42b5891711a239ec326865aa207440c98a987729763b848a852efad4e244c9bb930caa2733f47df9512aa3f547c0d396a6aa3f2424487951f2f625b249778914aa3f5a9c0d3890d30e6245c48a88d1121a5b2409a890f12125a9c485856b2a3e244c7e981a92aaa64fc326832329e1547e48a890d12265b24485856b122e234409a96a70352068c0d293111fa6555432694f12a925a9c0d281a32d9206a448789092a3e3aac7e995bd2aaa192c3218f9ca77b110c1dc93bca2a3191c8a856c9ad922452c90d33f3241))))) (q (q (q (ReplayFast.packedGroup 6 0x8c49928edb021242a490584d1262e4ffc09a92152af615ac1dd95d5210e435489b92450dc23b5cbb18eeb25ba398e7318e6125c24622a26c81f289a553abc7c9150ad65e3caa69138a2e7578448850a9b26a42a4486520bb26a500c0d3823112260c7c24c838701065fe49059173299a3824757965f2a962452b2fc0310179552ec9a940312260c7c905954b07ae64d4a01823112265fe40d38499063e0e1c0419173299a482c7048eaf01da03bc75d965f1c425ddc26894932ec2244cc9a9403034e134494e831f2eee242c1c382312ff212640419173299a482c7048eaf2682407cc54890eaec35d841ba8e2b24420ebc7868ee9069e407433b84b104114ee6c9a9403034e08c49dc972712260c7c24c83872cbe020cbfc8f612416374ca00572789a25c9c48882b72779558631992faae4f2434c9a95212eee242c1e68915103e15ac85497272ac2069c2688495210e435496e98cb0d3218c431795772bf55c9e48a9777326a2434854890b2e4e55d440f929b12215586c9a81a7046242dcab0890ca77364d4a018231034e05049dc80af26494a363f8928ca693243c9fa93489c5b20148605777aeee2432b9bc90f280608c4b9b96472f8e04fcb588eaaa52b4a5446891fea0473e042b19023220d37b66f68e1f1c5a2482c07c917228e5852806c2312019376648b8633228e1dec47594d09bbf2434a0182310106451cb228107094a62440e68de11bd6377c0d481a5040637640d284a5121a49ccc07930d281a11848ae4dd99bb2500c1189891035224348a3804b02923e8c1269555121615ac48a4dd9a61a09e4c0783e91bb240b46ed90d1042e053476f98c311ca564c4874ddb8352451c1269555121615ac48a4de7a80608c40418107094a62440e681a90336379ac1dd83b0815377e6ef8ddb0399564e04194372ff24c34ac9906f2b89554ea0199349b6711b423b94369bcf080c7684de19bc2379a8a3c8d112293a2e4688914a8bb4c34a2e8eaa9b4336946d38da1094a3a2a7dcd5f32ddd478e63896ee9fb764d42528135046249449a192832ac600ac9045289a84a38ea90ac0310312540283fd9352b9a4826a019208b0bf500c48998d724134d4c13c930c9bcf379c0e6571bac765c6ab22c1a32c89486679192bb28062d62a3fc07b01a646829dcc44327714cd61c391a0b19331c4a55589f892a627ab41d6252a2a2432905c913070e482ac47c257311d38ee71d9682a5d754a4acc56ef9c765bbc975500da05a50a2a01d40312193fb67f692109f5f1fc47d74f67a84a48427d7c78528e64f92908ce3b242139ae7358fae9fcf472c7f354ab9c766504975d1cb25d6540c67e8fbf2c215106a2094aaaf5b5f6cabe92b8a95752acbd65919986a4d12bb8d77132323d9a95fd2bf044564eec9d900d31924d528aec04b22b95a0e9759682a423472c9084fe7a5d63244a818fe726695a0e8e595032c21640ec819682a24b0f641f39124ac235844a3f92192412617a908d2eb2422540c90c9611241241fa99ad611266a343490a92891fb6478c7dc5935921a64d48a383bb1b66451caa9890d09a2634c18f8383257a451cc69831f09a21264a75925d1b66554c48a88d122f6242c2b59489070624242c28785055213449b4822f026a520c7559885216e0decb5196b2b1a7634c4869935b26a36cac69c90d2aa649748a398d3122a3654268891328de04d47d058d3922649748a3890d122a56ac26881351f4149768a3925d31a64d4292ec90d31a6451c92e8db322f6242c4848915228e24348ef90c90ad6634c6c985832b4d497609a8fa0a19323b409a98d31f42451a8efd1df122a243409a917b121615acc6991471f42634c6c9917b1216451c6d989090b06569e486936929063d540d3969b091a569c09a84610d6e432492e952d1fb20e7c12292bf264655ac9f3844b1d8e45749308401235d477e48489130fe645ec4858585121a634c6c991471b6624542b588190ee2477c09a93690e321c5cc058db31b2624248bd936931a6451c48981350ee2520c0d38f552d3612a49c6926f1f41602e6ca83bb30164f14b5a8dad1eaa3e9c8e096a121664a54c7f526f8ee2242c40c87f30b0a49bcab4978b2f024182c69c4d1228d364eaa9890d326a36ca6cdcd9b027a364a88ad115317a634a944cd112511482668792889fb7345c7ed52199a2e48628f1cd1723c53c7678e92089fa33f444844e538952211472956afad5e245a6e2c8e71b895946b288db2a12b131c84a56b1ad62243aaa9c9091222554c48a917b2b5a24348a3890b1f9a5184c1a8ff8ab5b554c4868911122a56b44848d95105645ec48591471b6618cc47385830d6e57ec76695ab026a1494489822f063e126426881a732726094a6a90772f964a4c95097031d8246e4c8b58ffb1fe523aad6d1471ff313447fc5553aaa624548a3890922f6242cad684d115162a849f798f925323f1c5cb8fd72931554e8a395532b5a24248bd890b122a3f1c54591e915424fbcc7c9175253243945cb96f123ea47dc87084d1034e3f2448990f318e23fb49038cb11a2e30d46d9994323a25e327e3c90b09a2069c7e489130ad6244440f85830d6e18741dd84951f8e4354843948eab5b451cad697cf09a2451abe7c1a71f9156b68a381a7121245ec48889151226365426895ad2f9e08bcb7555adad32) (ReplayFast.packedGroup 6 0x4bae97589169f5f3ebc48b4e0d922e383448a4dc59b8a245a750cea1122d3b467688916b20f641c48b5599ab32245a78fcf1f122d3d167a28916a7eb4fd448b54c9a992245a98fd31f122d4bf697e8916adfb5bf448b562fac5e245aa98d531122d5a8ea948916a9eb53d448b53fba7f6245a97dd2fb122d4d5e9ab8916a17742ec48b4fa99f52245abd4c835122d4c4e45989169fcf1dec48b4f1d906e245a94bd93528060694be34fb584e64132a08c4a528214b3667e92cc9d9f3b6c41a95291d9e3ed494b8914a67b1adc2b2865ca14f4094b968df11bfe429c99e52cd922a321c9668f1d1fcd46b6a1791acaa034944a805437806260329efc38b27bd377e48787050fe264d475f84171bbe558ca1b932f24664c4cbd45681916e239c41596809dc718cc8a389150f0a245448585991dc54906a019934a8bf517c4855809a80660248244ee3921660c477155459f6a245aa2fc0d528bd53eea7d8916aa43482c48b95210f0a2452a90d521326a0504aa281a3034a49049058917228e1354b5188e5225e59644865521921a548448a5135922a5486a90920b122d5486a90859d0b3623ac3c29553326a44d494d8ecf27ed44d689a84cd270a627ca398eb7279544d647587851d9e4fdaa90d9352a42242c89a8633228e23acaa9823d321a56acc9a95530f0a23ac89a95211216600481f83cd047a0c7c24c906d122248749f2933528e23d2c6d981111bd651d2ad5d5ab122564360848443077242fcc869899263640144758785047a48749f29767246a244cbf780831bd5401648883a1009a4014bdf5521aa4218cc35b8ed1226a451c4758785326a554c11e810908860ee485f990d1bca600481f84cd25364c940e68fcb122211ecb13947120153796aa9823d08860424c8683b93132589c0e6807b2f7d44d6a908633228e44d44858de510321adc7355135921e64d41c58037226a08f409c95a124a24f5aa90d52132696266221810931324c6a8f1c9171056603a996c77512296246c48932d23c561ce79292baa51347f48a49288a22b4454c398aa0aeef4cfc48653b9922a15ac7a894f4a153239448b512da8063cec89684a928ad608679d98212259366687e8d99039955466e9942f21fa366625481a922555cde2549892ade70424117890f2de65cdcb58930c9e57451c48b502382da05c42054f3b922e06a48a3906eac8b08c448996451e754b667a8890b25b240547ec9022ac971e1448b4e8b9d16592ab8dc6331d1644aa7bfc2311efd592e7d4912aac8b020cb2253c9a8fe646c9e4964aa6ab4d54aed971b1e5536466c88d992aa139ae48a87850ad639aa905d20b122a42a49dc977712165134487946d2e4a64d411884d10ad65a6caae8805257a3ad403a832b1fa24a348e383711222528cb4c9510a57b4af490590a9122a5c94ad598a52eee64d4a01890d034e08c426892791eaa483c4864f559eaa5e0448589150d6e3acc9718911103e5a6494a97589eab3d54ba552bd922a069c26892952eee242c48a856b21521adcc529725289a243c441920b1cc62444bbb920b289a243c854890b122a1344c9a969b2aba51b44868231257a0ca4a06952f241e3d5498893a4a4f32434c9a81a70462134493c98b5316e05241e78f5a9cc7243c48a890b103e1bec73192b0ad3742a490589152e4a56ac0d384d12d364f8423991fea7c34f84b92883d326a500c0d384d1122a12a486a8231121a5a6c1958329316e0c7cbbb890b0ad642a435b98a52416513448786d92772220ca3693251db6491481e87d923663d44a22911b0df6483c7ec96bf122146ce441978123664c629f0d9352d36482cb9298a5289a243c36c93e120061344c9a9403046224341958329316e5ddc48589150ad642a435b920b2e4a513448786d91106069c24a929528ba073c71493191d66042c31890691091400e9059725289a243c36c98a52d360c7c801832b21525ddc48586b711062454a36890d326a13447378f510df61c0c7888e5b223624448568fd92ade3adcb5f569ba152482c48a97252b56069c26884952d35629690598a5065a069c26884952d35446e7888e5b2235544648586b7121e220ca8892b9251a4b1448890531c9a5e04c8b8ef925aa1a7c397903aa89b245485499352eee242c268944d0ad64bdc8928f8d1e91449697b91252eee242c48a856b09a264d4a26838b121a5c9485493b9046253fc48894c70b061a7c34e859120d2420c8168883300a3e3409a957927f1531e97b90a9122a5c9490594ff12225a64a6391252b565ddc485856b0d6e1344c9a944d121a069caba90af20a2457c7aa97a1122a5ddc485856b09a264d4a2690a91f1a4962bd0cf5b2f424b729fcd3f92501457e158802d0292457aa7fd1252152482c48a97252b561344c9a890d2806069c11894ff1eaa5d2a97bd1252152482c48a97252b561344c9a9403034e08c47598f552e954496907890cae971254ba5912525ed3e3603a838b0462242c01b8f8d017a176caab4f49922a482cc9a84d1065a1dc47a4961d1d6e4fe2bacc90b122a15acbac94c725b951361c5944cae4b64d4a018495122a42a490581a704625ddc48584d12e6e5f1c08497252c0a51b4a4d93171222243409a921525c654bca738e0b241e4c4486c95e11bd94c5e48697771216245440f99352806069c24a97370df6)) (q (ReplayFast.packedGroup 6 0x6082bfcd7f91bce245a79dc1a71e755fe611896152ff1429e85399349b9b3734aa856afacb25aba792d1ad12114d0e1189342aa6b5964a9a5645ac2a5912a3fd47f12115a0611880bca3c760dc8f1588f896a623ab6ad6152da950a61189428a39358548e45403a80664d2945d403326942d618e8913122a0ca485a84d925162d64588942123d61354b408f252fc95a0618e8913122a0ca485a84d925162d64588942123d647d4b4089112cb25c6ca7c99352d62438c61a8cef06d632c48798c71190e37d46fe890d27fe307c8fc92011f7264d4084823d09b259647c390bf2ac65cb420a821b29364d0a7dccb972de23ee2b68cf87217d5a06b40890ca3df5f948f796d0ad030ca485a84d9063a244cb2c971b29f264d448a835506ba5a046fa8df71bf237f4c498f8730a642fcab1959b08c24ffcb58823d02125cb437d96772b5e105495c80392b4204d49555893ad020ca485a84d9063a244cb2c971b122a0d546fa8df71bf237f4c1e846129f264d411893ff213a5ac408481350352624c37d96772c5e4854bd690bf209a0574ad050b5ad0264d448693c31bfa42d46fc890d1e3e64d4b40824d009a0e841949659063a244c48a8df51bee5c6c7c3983727ea42fcab1959b08c24ac417c98311c1e5cb2c18cf4b299e56ecc1853f5ad02243485a804d074237e46fb8f1f063a244cb8d832908c20be4acd93f51bea37f4b2c9837122a3e1c85f956330a664d475d8ed50ebe3d2c757823130e2390448786fb021256bcbc893c8b0e361c4b2e93de9dab5a0448690b5009a0e8478f9935063a244c1948df51bee37e46fe971b08c2105476a82f92c32243c3ad902d221a1bec8c281091ca64d5285ac90d2d023c7cc9a83292cb20c744898df52e36244485a8eb92f7a2e04b1d93fd2a72093411892b127f63aec0de81c120995ef6489993519de24548798c71190e554c5ac983710c642a459197bd19fa2e5c9f58cb1222a3efc5b697e5257652ccb7895db1fd93ae64868eb92d024f0cc9a52b1922a4ac496c4eb9a16a4c5418e8913065224449fa8c35121a3c7cc9a8cef2d022454879965918e2321c6fa8df71bfa3ae4b8d8f872a16603c85f96b1047a52f4827972d10be2704b26885121c640e4bde98ab1f5e10546588f4b24f64cc475d875927924122998cc1f2aa62d64546933131f25574bf2908b23f258ec90096ef2be6452495d95bb16d949eeab4880524f63ab285acdf51e3e42d4254904f25fa42d425489111e3e64d4b4083292cb20c7448989151bea37f475c971b30a660dcab196d7121a4ffcc9a56d7921e1bec11e81092e5a5b5cad784152d063b5c7a58eaf0ad255a403d991b202a43043cc96e0a5fb2434c9a93c32d0142d64869935122a5c6c85a971b065259647c394f0a16b624c9f95355acb24f0c7c394f09e3f64d418e89130652541c48a971b121a596478f94f103524fcab40c329063a244c48a971b2d0264d49aa90b52a0e624c9f9890ca16b4d54b409935063a244c48a83291bea37f4b8d90b5089e4bf4c4993f3121942d66fa96812e362454c9a9355216a5c2c19490a919de0c744898cb11f7e33f455098bd2c2a2d648f591f52eee2e5c8798c71190e307c7908b111e325f94b78952524226504c9d8b232ed95c2e9aa99352d022454485856b0652596418e89131bea37e46fe8eb92e365ac408494f92e1624349f993092b7606a4c498ea1216e093c12292fb217e4bf478e972d2b5e113ca6992c71cc645ca85ad0b52e6e413a9aac90d0652136418e89132cb25c6cb4084d529f233bc1b58cb1326a08c455098bd2c2a2d648f58b97122a43cc6388c871bea4d540d4819b042e42fc5b68b111e325f948f792bb2de24ffca8a8109183e4134a928ec329554d5619484d9063a244cb2c971b2d021354a7c836b1962131c2659935122a43cc6388df51bfa5c22a5ec44f25f95c267df8cef19fa08c455098bd2c2a2d648f58b971216321c58893ff021204d4c668f19183e5c241148b6d2fca47bc85b824525765bc4a5e95252dde52ac71d95f326aa509461b8e0d15195a06c9a890b06525c6cb4096a3acb25a8ab40c3291f0e2454485856b2cb20c74489971b30a653c478e9681320e57ec80a95770f3a4912b40d681122211844865681863a244c1948f872cb25a046fa891529ee5c6c6fe94f10952558c48586b7306e08c498998531e3a5aac2b58df71bf23ae4c1d841526ae3f64411881f1026411489d8db120a24124856807b01d63a1ca6498090c361974975810924613a1eb8d85ab1d0e4f7c8b490c11246243c01c887f0eda5d3495c87a3248a57b29abd65930a63c747c394f1306e242c35b89150ad64d5c857957529ea3dcc99b91230fa61e7497a92452b3255dc7288f050b563a1c3738fbd0bed60eec1d840eae370cb4a6c50b5828242d2b51d6a330a562aeaa998aaaf7b554c5ac97bcac2b500cc9a5147a80664d2a94c9172c4a554c11e890b2416239c30d95291216554c084861b11ce08f4905819b228e5854b8d8ecf2a6d54a68a396150c661adc89594fb24e654a442b84a9267a3bc492285650212591ca8a92311cda39fc76d967120923d7c6cc8e53227e3974ad15681ad02245a771cee3122d4d269a48916a7734ee448b532da65a245a94dd71b122d5586ab089169d173a2c48b5535aa6a245ab2cd147122d) (q (ReplayFast.packedGroup 6 0x131c09a823d04524274b7c98d7265a4c4c6f39708ad5764d49ff890f21c65964c6b932d026a307c11e8cef252e5aac9399277225e3acc97193a51f5230d41b6931f2be6379c6588c892ddd5aae94b8109326a485482493ff121e1becc6b920f265e5cb4989803900563aac7da93431d7e4d22989c135326a08f40849501250637fc8114f23aaa66334b2c993527fe243c37d8da118e2438c5b696f931ae04249968c1f16b22c44a1091eb23ea2e5c79092151f7e06a479d8f4522565ea478e84a92dfa32c4791955331ae64d49ff890f02124cb4c669659035244ac98984a92d563d1437d8da118e25be411e807b285e07347168207301a554cc9a823d0212635c99698cd2cb206a489584a900f6073410381fd242a36948ab942f27fa53149ff890f1e765ea478e96fd19624c4cb558135172e33bc5ac902d08921134b4083812f664afab40cc1f162250848f591f51e422db4c2796f12a4a243c37d9681234200e49b292b930e61d5caed959729563b44644580db01a0fac01c923323061d5c3aa95971da22452791d32f2092394c7918fbb2d5d3c8e5468f2324325f94b789525323206fc9dd8109326a48549ff890f265e1becc6b81351f6a4d0c9288ebf2afa4d229ddd30d27764b24aae95db1cbe5b32964d93527fe307c6389941259208f467792e300565de461a93452da64b32c8cd9352aa64ffc60f8b59162250848f591f5172e3c84a928109242a5be47df8cef170246ecaed9343259265047da92cd261a5b4c97199189b43554c08498d7265a64d411e808326a612941c381a91e8a44ac6d08fdb0f421e94a17968100565b84816907ea65f64d4816932f286e4122c6bd20b31ad51cebd48f1d28e5635ec9a98d72c8a617ac6bd935047a244c041964500560e1cc6b93f1017a09f46ea813f2c2a36dc7575615ac2a12940849935047a020c6f08168ac8b244cb229095326a5364b0a823d01064d4c7958109094a06a46e184d9306e55fc0e681a3070e0c747a08915294a4ec47e990b7121a3714971890b12223b4497d99070df6550433d873b20f13cae9a981a91e565342a39d4732d395de609b9778a12b64d4489961526a6020c6e181a3070e0c7484a8f41294a00acb40922b09b260dc7e98913122a00acbfc90b7046258540848083094a07346f79353033606a46e9827d082a57348bb8449067e380c8698ded04a238c448584071dc242ea6e9cdd3046236dc757522bb26a244cb0a8083070e4d4c0d18f4100565a0418e8dc3294a5364b2c8231094a3d149158de1250548aeb0a99350462042404184a5039a374c6db9410aff342dc11896150212020c25281cd1bc20804bfc816b121611249155645ac8a64d411e9647121d591609f99352c8a243aba8d7512eee488ab4ed93504625a749d0993531ba042492093a1326a592c48888ed1fde500cb07891320c62452920d24103524a2c9ee8eaf22862432920d64b122264d49d09241122640d4230890ca483042425292412b0140d6b4e93a1206a592c48888ed1fce451c0cd96d5200e64d48189617095201eca2058dd921e6374c9a569db26a08c48a388ed2c962444b4e9915122a0a2c9d0993521b60424a9897fea1b7244448782a9089e436ab4ed3a12c962444c8a969caa631c14488953120c63f64485905f0572419282fc3bd122249dc82f807520ae5f1c87e836b06d21284c47987522794e867c388ed326a59649d08fe7046253c4254906f24e63764b258ee3291654341c58037089e41acad08f74aa1b3b8cc9a948b274237647c396591fce53c425488ed021241bc939950d07e210547a589152de63c74bd494d32c9624441d094cf12195436a458915274223b4b2c8f8720de3c74bd499351fce543411894f109525bcca6981091dc6592c48883a124e654d49198e530da65b6420a8f4b220e3aec021945f1df63e0410994bb26664722883d049293a01ec10981cd1b92441aa9ad02d291624549d088ed2cb23e1c8378f1d2f5264d47f3950d04623764a7884a92de6534ca9a95310fe20424771964b12220e8498992732d565484b7091852d063b5c486956908c20134aff823d235946163f896e1230a042448893891d364c547ac86b10d424a5cb288e851e4a197432f8f811dc2517c6cd93112cd9522e9d088ed326a3e1cb2c8fe72a1a08c46ec94f109525bcc3f881092a6a2454a45906f24e65484b2589111d7e105cad98e53265e377c72f96e11ea2465c76d8de1043205a26efcddf122d54d648a88ed2cb23e1c8378f1d1fce53c43f495352e6a15a43ce94f4a91723b4b2c8f8727423f9ca7887a7122a522ca7d8eb311da59649d099350106592c48893771f0e08c49869632a74364d4b258911122658549bb9353261a4e8477157ffac1e244ab25c9151f0e23b4b2597ff0e1e23b4c9a8231102a592c3f592352cba5d9c48796b12c8e00dc8b394a4afff244cbff870f11da367cc9a88152c961fac91a9267121e1fe404181090462554c79484a526824684a1794109b3f23b4387993504622054b2587eb246a367c6d18da7020e478cc6e890d121e46ecb1287f92ece54a46f182012fea3864489844d08be020cbc351e3820e105c75f88ed0e1e64d4118964b102a478cb2c950b1e5242fc72995b32052243c8168f8b247e1cb48c98f5ea2cf01d48b34de7a1e62452c10d32d2c2a) (ReplayFast.packedGroup 5 0xcf2c1bd20b306d3c86c9a93ff047a483c09a98d71e4213649908d911be206a40d3932d2152596497d94f09e43482cc9a955327fe307c5ac8b11284247ac8fa8b971e42635c0849215026a08f49968da112162a8c9e18f7f1e325f94b2c96f12a4a5be4263912b1b4a01ec8a794df22ae0e74be297b308925e6a895c4cb098e635c084932d0352596489584a91e7649ccc9a890b242a4ffc60f890f047a33bc8248f451ca6244461a90e30df657cc705930d00565de483d941106da379c6388cb1190e5bba97dc1351216069cabd819b035224542b592fb1fb24ee4a7a92c525c21e5c3cc974c9fb33f6440f891125c64c4498690b506dd37c626c93f29c170424c9a921520925cb470593ff121e4cbcc6b823d1f6a37c49a192512a0240940888e1b23765b84a1a81bf1c59537eaa9807b1b9a36646e494de9b4364d46d0891125c66334b2c8b6d2df2635c084921527fe307c487823d162244b4c1094c52f523c74a698914a98b32c44888c37326a554c5ac942123d647d45cb8f2119de3694a6293fd00f6455cc2796f12d7657cc6d1930d26ee60f46388aa11e324aecaed8c872955368eaa994c51b4632c448893f3098e132c6439890a25b635cb2c99351b422444971912d08c204249969215026a08f48248f45213a4fcc1148cb106da0d94c4a9427081605d489d509daaa664d4c6689111e8a4d4c6388b9716b22db4588909d15423c6495d8c3727fe307ca1091eb2fca5bc4af993d323de33f4b7c98d71f7e33bc6f38c871c7544b6996993524e649dc03a912c9e8b64d497184612cb2635c996920f034a3d149869311216a0a34bad903926853686aa998cd2cb22db4b7c993531ae042499693ff183e2d64588942123d647d45cb8f21026a243c11e8fbf19de1bec6d08c711e4642741148aa1216e3c64bf292bb2de25494b5594c529864ff4c10949b2bb65ea478e84a932823a2c67e96fd3252149465891cb2956584464495032a825dc454698f332055aaec9a955327fe307c5ac8b11284247ac8fa8b971e423c8c84e8aa11e325f94b789525026a08f411493f32cb2243c37d8da118e25be4c6b8109265a5aac254912b2c263bac93997a92dfa32c489780391d7e554cc6b8109265a5964c9a93f32df204d411e8229172e2d64588942123d642745508f192fca5bc49ff8c1f23ea3c84a9296ab0952584c939921520925c241f28dff2046059ab84d55331ae379cc9a932d2cb24fccb7c8135047a08a45cb8b59162250848f5909d15423c64bf296f127fe307c8fa8f212a4a5aac254961324e6132c26397089d7f4d0c9288ebf2fb64d22897c109326a485482493f30996)))) (q (q (ReplayFast.packedGroup 4 0x8040fd844916da24847c390b5309e0e0485f91f928ae41340578df3151a0ddc90c839b251149de93b932e9e3332c478c8f21306e554cc6b810924164cb494d84a9252e603c78e92732cb264d490a8135241e4ffc487823d20923c84add920b31ae4cb4b519935026a55ecc1b929b09524a5cc078f87241e4ffc48a95610ad63f649dc94f50f2e1e643ce8f112b32147c2e850498456526ca2b9049265e3b6c729972d248a4c4caf6802b015a5b8475587971be65e3a78cd9352aa64ffc60f8b59162250848f591f515463c64bf291f91e4256ec5b692bb12165df4907983731ae0424905932d253612a494b93cb301e49cc90a890f19de245464390f32736554cc6b891521e6321cc9a93ff183e2d64588942123d647d45518f192fca47e479095bb16da4aec485977d241e60dc905932d253612a494b93cb19fa243c11e8fbf19de4cfcaae880531e24eb4a3f98d91e8a54947b3539ba736412472999352aa64ffc60f8b59162250848f591f51e325f948fc92bb1e42482cc1b98d702124cb4c079273253612a490a890f19de41247a2932f2e5a24448fe86fb2dc2397c59195012d9a5db413e91492ea263229cdd20b253612a4b2c9553047a04249cd93fd00f637344888c3523fa45246cc90e32be6375c6e496ef1ffa31c41c38f412412) (ReplayFast.packedGroup 3 0x4b8c01594291222527498f95452a023694c0794570952542aa2bd553326a08f408481d528ae3b6c759920b31ae64d49ff890f25c6244498f9545021250a42248135047a00ac941977924e64bac853890b1c3e50d402397c51fc95406aa98109326a08f4b2c9501217e526a907c9151e423c6410d95530212482cc1b9935241e08f4755968b24162454c6b8109265a3c84c1b9935242a36947da84a92a155a2eb2c968b2da2526ab45d553021264d490a968b1e423c6410d920b2cb2245467e98d721e6321c9a98c710996131c26a8cb1306e04d49ff8c1f047a3efc6778b59162250848f591f52686540493191432376)) (q (ReplayFast.packedGroup 2 0x53c27c3d20b1f0d541e9059506b06f3c84c1b955331ae64d49ff890f047a0424905932d1e3244d4b4e870528e61a6434e88711e7659ec8069297293649da78cd8d724164cb47909837122a3c6494b84a92a153c6648a955331ae64d47908f190436132c263810924164cb4c1b921527fe243c11e920f1d66) (q (ReplayFast.packedGroup 1 0x482cc9a94f12a0e60dac9ad9351f0e06a49f98f8731ae482c26c95331e4224329f9d3f31219482ec6b920b265959669059658aa67482ca9954f1a416) (ReplayFast.packedGroup 0 0x48698d72cb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000080500000000000000000a0084000000820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000080500000000000000000a0084000000820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000080500000000000000000a0084000000820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 86, 91, 101, 103, 172, 174, 183, 230, 235] 0x840000000000080500000000000000000a0084000000820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
