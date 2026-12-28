import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x176ee65ca)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1021842f85d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d22e454889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b42682d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13e2444788b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2e45a895) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2b9)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744a81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e635c698c3)) (.fork (leaf 0x20220438841) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc48831) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc39833) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(start h 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1558fa)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xd219c31827) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021c436869) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844e899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b859)) (.fork (leaf 0x16224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2dc53837) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15623c45883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x5)) (.fork (leaf 0x1e62d459893) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc53827) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1538f6)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1c61ac33863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e43b839) (leaf 0x12689c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844f899) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a433829) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3646a855)) (.fork (leaf 0x15224444809) (leaf 0x129822))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc29833) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1822e45a899) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15787e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xee19c23827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ba2744d895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1de2bc5582f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e61d439863) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da394668ad)) (.fork (leaf 0x1c629451883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13625449883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be3646b897)) (.fork (leaf 0x19a2b44888d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5a034)) (.fork (leaf 0x1e62ec59893) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1d42a835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf61cc35863)) (.fork (leaf 0x1762cc5589b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1528f4)) (leaf 0x17a2d45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x104177) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4e891) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2f45a895) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x63e)) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21a433849) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba35469855)) (.fork (leaf 0x14624c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c456891) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61ec39833) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d452825) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746689d)) (.fork (leaf 0x16a25449815) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x620bc1682b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(finish h)⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x15687c)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce19c31827) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x104a07) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0xf61d439863) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1be3746d85b)) (.fork (leaf 0x1a224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x13a2540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x1606b9296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c72869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2444688b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4e01c)) (.fork (leaf 0x1762dc59833) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be33c6384f)) (.fork (leaf 0xea1cc2a835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x104147) (leaf 0x1e634c59873)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec598ab) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1548f8)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1c22844f891) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x10d18f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1922a444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc778df)) (.fork (leaf 0x1762d459893) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63d479873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45a899) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18ff1862e)) (leaf 0x2023045f8b9)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61dc39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c62cc51883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a62cc49883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b232463889)) (.fork (leaf 0xe21b43582d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x73066)) (.fork (leaf 0x16a2cc52895) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc39867) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622a452889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822f45d89d) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1776e75cc)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842f821) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc3384f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15e27c4888f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722d452835) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2bd)) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433829) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e635c69853)) (.fork (leaf 0x14622c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758db)) (.fork (leaf 0x1622b454831) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec39863) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1857032aa)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1a433827) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61dc3a873) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744c821) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235464859)) (.fork (leaf 0x14224446889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61bc35863) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4d897) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15626c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7)) (.fork (leaf 0x1762dc59893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1d439855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec5589b) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e6f52a6)) (leaf 0x10f1bd)) (.fork (leaf 0xe619c31823) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e42c839) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d638c5586b)) (.fork (leaf 0x14227c4c821) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x15222414809)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x102169) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235462895)) (.fork (leaf 0x15226444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6388f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x102145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16a2744a815) (leaf 0x131832))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 58 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x18bf102ae)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13a26c4681d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61d439833) (leaf 0xca58d240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16629c51883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625449883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ac2582b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239464869)) (.fork (leaf 0x1be27c4781f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2744680d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5d03a)) (.fork (leaf 0x1722d459895) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422644b889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023e440879)) (.fork (leaf 0x1822f45d8b5) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 62 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17aeee2a4)) (leaf 0x17a2d45683d)) (.fork (leaf 0xd619c31843) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43b875) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434867) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x18628c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ea1b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61cc31853) (leaf 0x122894))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de33c5786f)) (.fork (leaf 0x10f1a5) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744c895) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45b839) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1887092ac)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee1bc33827) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d2394718a5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43a85d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2744888d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5602c)) (.fork (leaf 0x1e62dc59893) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ea1d439835) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1101a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x20238440861)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x181efc2a8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1a433863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d639c71863)) (.fork (leaf 0x17627c4d893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233464851)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1822844f821) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2e45b837) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61b435863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3544a855)) (.fork (leaf 0x13623445883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc60881)) (.fork (leaf 0x1762d459833) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x123896))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e2644b893) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45a839) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2b5)) (leaf 0x2023045e8b9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2844e895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043c871) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc56831) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3446684d)) (.fork (leaf 0x1e61dc39863) (leaf 0x121812))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2644a893) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x14227c1081f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac2682d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee37c6b897)) (.fork (leaf 0x10f18d) (leaf 0x12c828))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2d459835) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1cc33837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023846e8a1)) (.fork (leaf 0x1722644a889) (leaf 0x133836))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 2 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1776e72a2)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f859) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1dc33837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3582f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63bc758e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19e2444788b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1722d452895) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2bb)) (leaf 0x1a631461883)) (.fork (leaf 0xe21a433849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2844e88d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c69893)) (.fork (leaf 0x12622c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1e22c457831) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19a3144684d)) (.fork (leaf 0xf61cc31833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744a893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b899) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x184f022aa)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1bc34867) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc3585b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1d62ec5588b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1c22844e899) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xde13c1780f)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3184b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19623c45883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x85)) (.fork (leaf 0x1762dc598a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be33c6588f)) (.fork (leaf 0xf21d439835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2ec598ab) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17def42a6)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe619c31843) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43a859) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc558a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c22844f899) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e27c4780f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744681d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19224444809) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16e2d459893) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de344678c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822e45a839) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 58 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1578fe)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635469893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3946686d)) (.fork (leaf 0x15629c51883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16625449883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23a472869)) (.fork (leaf 0x17e27c4781f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5b036)) (.fork (leaf 0x1722d4598a5) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21dc39867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x13225c4a889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023c440871)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a6ed2a4)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d88b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e2344678cd)) (.fork (leaf 0x10c177) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac3384f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1822844f89d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15e27c4788b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a433829) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea35469855)) (.fork (leaf 0x18624c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe618c29833) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de39c6786f)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa25449815) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc4c839) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1568fc)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee1bc33847) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d2394718c5)) (.fork (leaf 0x1422744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ae35469893)) (.fork (leaf 0x1021f43d875) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2c4578ab) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61d439833) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227448821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1a228448889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xea1541a815)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be27c4d897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1e62dc598a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ea1d439855) (leaf 0x124818))) (.fork (.fork (leaf 0x10c147) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10d1a7) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1816fb2a8)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d639c718a3)) (.fork (leaf 0x1762744d81b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d632c5586b)) (.fork (leaf 0x14227c48821) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x11018f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ca33462845)) (.fork (leaf 0xf61b435863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b23544a855)) (.fork (leaf 0x11e23445883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x123816))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e2644b893) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x20230440841)) (.fork (leaf 0x1722d44c839) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2b3)) (leaf 0x2023045f8a1)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744a88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2022043f871) (leaf 0x128820))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a899) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43582d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1101e9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x10e18d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x79072)) (.fork (leaf 0x16a2cc52835) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722a452889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023846e8d1)) (.fork (leaf 0x1422644a889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x152874)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842c821) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c668c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc3382f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14227c4e899) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19e27c4888f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2d452895) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bf)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21c434867) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744681d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x18622c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c456891) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61ec39853) (leaf 0xced96242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2b452825) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc54839) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x185703604)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae354698c3)) (.fork (leaf 0x102a03) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1822844e891) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x16224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xba1540e815)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d88f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19626c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x87)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1d439835) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x101147) (leaf 0x1e638c59873)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 60 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x154878)) (leaf 0x1141bd)) (.fork (leaf 0x1c61cc33863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844f891) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b43584b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235462855)) (.fork (leaf 0x19226444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762d4598a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd259d338))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1aa2744a815) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1722d41c835)) (.fork (leaf 0x1722d454839) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18c7112ae)) (leaf 0x1141bf)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3785f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c629c51883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746d89d)) (.fork (leaf 0x16625c49883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2b44680d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x6a054)) (.fork (leaf 0x17a2d4598a5) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21dc33837) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644b889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x153876)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xd619c31823) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e43b859) (leaf 0x12681c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b45582b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc35867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14227c4e821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x18620c21803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2544681d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba3646a895)) (.fork (leaf 0x13224444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x110a1f)) (.fork (leaf 0x10e1b1) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61cc31833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x114a27)) (.fork (leaf 0x1131a5) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2744c895) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x188f0a2ac)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea394718c5)) (.fork (leaf 0x17a2744d895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b6354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2ac4782f) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3346584d)) (.fork (leaf 0xea1cc31833) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16629451883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a472869)) (.fork (leaf 0x13e25c4781f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19a2744888d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5702e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1131a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15587a)) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1a433863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c234466891)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x108a0f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844f821) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x14224447889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xda1341680d)) (.fork (leaf 0x17e2dc53897) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa3144a855)) (.fork (leaf 0x13623c45883) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023f460881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de3446784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2644b893) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2b7)) (leaf 0x2023045e8a1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2844e895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c69853)) (.fork (leaf 0x20220438861) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622bc54831) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61dc39853) (leaf 0x121892))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2644a893) (leaf 0x130830))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7a0d416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac658ab)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x11318d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x202384688a1)) (.fork (leaf 0x1b22644a889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10815f) (leaf 0x1da3345688d)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x83a197c8a7157a23e2196c65d16d10c8e205832189fa134a17dc98f05f50bfe1ed83c105fb0dd41bb820883cb07944b382fb9326083a17cc66116d10bde27e82f5813a095a179c12702520832178cb131606136a177c85714ca28f2176c9271256082a0f2cb7712c607944b342e989d61e32172c36d06d2082216ccb6907ca0b5e04280e884db0c3413642d596d20f9404980e885a70dcc1b8820885a340e4824426584ca39da167c2651ce90b261328e72857f099473842bd84ca39ba113c2271b110aee1138d868573089c6c242b7844e360a15ac2271b0105fe0bf8d7a856705fc6bc42b182fe35da157c17f1ae90a860bf8d72845b08b46ae4299845a356a14bc22d1ab10a561168d56852708b46aa429180163532146c24519e90a2e1228cf2851309146784287848a33ba142c22f19a508d611a8cc2850708d46604237846e32d2124c237196508ae65282490456325a140c249192509fe5b3859684fb2d8c2bc427b96ca0b920b2cb6102c901665b2805884df21c4529426d87a60f02135c6970d322e1a134c85514ca28fa038c0710411099e10985c7126616ea08ec11d16d5099673580011cd909860e68b6e848f021403d423994462894105423399963334118c5d516e108b66a882151aa505fe6b78d7102f705ec371817f16f105ee5b7817a8453357c5e08d60844f35f410c8d7e844b186c5ba41099a7a34ec6878bbb1a2103e669280f91a4d002e0058d371a4a349c111800b0486091469b810919ca33d4683800b048a08bc69b81091a72347468f8d0f1a22340c679826119c5088e67c8bb919f504266938d2519b62ebc66e400b84ca04241228cf7048633a411c8cd9046a33241138225045208b411882230016411c8228c588017002c6334223844631d2118c23118fd08b61168c8c845308a464e4225844a32b2113c233197504261228243045e08d411b8d0b1a1a33e467d8cf519ca339c66d8cdd19aa330c65a82470456089c64a8c97192232140848c82848f329464f8ca1020e091a132c245048608bc6908d231a1e344412a8d0719ea339c130ccd319962ea466642559a22343c67c8bb519f509261248c810422320a124c2271909091e3348b6a848b33ac10b8cec848708bc11c8cd6845f090c122822f0456089c6538ca91942325464b8c91190a03ec6414245846e32da121c235198908e611c8237046632e211cc235198d08de6578003196108d665e8213197d08ce112822f195508961148225193508a61168229191508b6118822d18f908c61188233208a410c62b423380163192118c22318e508be112822b193108961148225191108a6116822918f508b6116822f2086410462a422f8016318a116c22318e108ae1128227190d0896114822518f108a6114822b208240fc629422b80163182114c22318dd089e1128c77044e08a481e903b189d08a60058c5c844f088c6354225844a089c81f903d18a1089e0058c5e844b31b4111cb6518d1002e5b08c5a801300245fc800a844300245fb800a843f00245fa800a843b00245f9800a843700245f6800a800f00245ed800a800b00145cb8006843300145ca8006842f00145c98006800700145c88006800300045c78002842b00045c68002842700045c58002842300045c48002841f2d9c5b18b82841b2d945b08b8084172d8c5b38b7e84132d845b28b7c8407002c5af800884032d5c00541ff96a6002a0fecb35001507ee569800a83f32b4400541f593fe002a0f9c9fd001507b6441800683d7220400341e790fe001a0f2c87d000d070e43d80068383211400141bf907e002a0dec83b001506a641c800a83431c04003419f8dfa001a0cac6fb000d064e37b800683231bd4003418f8de2001a0c6c6b90005062e35a800283131acc00141878d5e000a0c2c605000d060e301800683031804003417d8bfe001a0b4c5fd000d058e2fd800682c317e4003415d8bee001a0adc5f5000d05562f9800682a716e400141518b6e000a0a7c5b5000505362d58006828b16a400341438b4a001a09ec5a3000d04ee2d080068273167c00341358b3a001a098c565000504562b180028223158400141098aba000a07dc55b000503de00385590009039600385570009038600385550009037e00385530009035600385510009034e003854f00090346001854d0001033e001854b000102de0018549000102d60018547000102ce0018543000102c62988008815f14b400440ad8a560022055c513001102a62038008814f101400440a588020022051c2ff0009028617e8004812f0be4002409585ee0012048c2f30009023e1788004811b0bbc002408985da0012043c2bf0001020e15d800081030ad4000407f8326001203cc18f000901de0c3800480eb060c002407382aa0002038c153000101be0a8800080db02dc0024069816a0012033c0b300090196058800480c702bc00240618156001202fc0a900090176053800480a70294002404980ee0002021c073000100ee0388000807301bc000403380da0002015c061000900a602f8004804f00ac0004025804e0002011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x46c5b544d589aa2dea2cfc67f16d5167610985ba8aef1a0c5b545618cf22daa224c68116d5110e33d8b6a852f19f45b54289801214e211bc44308922e1201fc03f0aee2db2060c297018235146a38d3d1a76042414480c11a8a042469d8d3d1a8e1a3c6938d2b1a2a08dc67c822519f50a265b4812f1a4a34ac68a8237044733e40638cfa818315841448d271a4a088c1448d250b3a158406082371a2e33f4143850b04660a0c12485330502323c5ce8c908b3b0a24692856116d2344468a80c1046d088e6878d15044608da060ccf9018233ea2cbcf2b085a3cb22cacb75184e1fca0dbc1b716d90c6e18a831b0411164e06580c9041116065b487fd0ba60cb22bdc3df13720f0a2bccb6f034605cc130456d96de05b40ed81d68ad336fc39e8dc08acf27bc4458900823f047c5b5456596d202fc09680ea8a6714cc6514289851234ba28bc5172019158e28b900a8ac30a2469842338466333a285c50b19bd157e0f1874316dd15765bb8859139e258a2adcb710ba215665b887bb0f21155e5bb83df10b225aa2aacfe715823fa21a7cedb069e3b722a9ce130f7e38522a8cf2b132a3cb22a7c9eb16d515363a081f7041e152e002820c8a9339441428e4e8a8f38847118e131c2a381c5ec8dfe8a8b3b6c4878edc8a870efc5d983c88a832da40748bb101cd123e565848f16f114fe0bc843c8a7b0bf426f405780ae164c5b545078666141c10741d583aa2dba29dc2851042208c5b78b6b0932015413045378b8e17242e18b7716d20f5c0744535925224b4190c32116f510e61e683ed07910aae24a819b08ed0a46384871104150a2e5a6857a850b2dd414282ab10522dba142c82d16d509ee2f6867884ab050c0a688c4848b0e6c4ca8b7684871c84391820a845f10e45bc422d8e3a1c541054229911a2a94467422796e21e5460d879082ff2de421e8435012221cc13d40f996e22bfc07ac6bf0f190336499892f0415002e1148535044e05fc11a8d6d045a0a2c142800b045e090c1228d4d1a76353c67c825501ea33ec67c8d3d1a76332c66680cd0c562da207accd319ce03e467d8cf91a7a34ec66d8cdd01ea19945b540f999ea338c6798d091a3a03e46994285850a340c14881091a310a2e14881090516347469a800b1a9d14d62898d94845336a46d385351b2e08a46cc4535846a35a415982bb0533144c6c94235853214d41448d35046a0a2c68f45359a960a246978d251a4e352469e8bbd1a750a2611a8d1b1a32095411bc22b19fd08d611582851a0908ae14485350a6e08d411b8533045514de1198cd08a6b142c67045338a662dac64f8593194114ce64f8057194114c672e80071cbd14b674b80051d3114ae75288911d4d14a62948b6b1eca0fe47b345299eca27e47b3451b9fbe2acc7ee4517a01212e48034515a0520884815428da0620024819428b850a3424146850b04863392142c28b0a2a08cc14245158a16338a119cccb16e23334119809316d1144e6c5872516e9144674488731d15143e362878c8a1b2dbc0ef80470695142e66d809f19b9142669d8d3d0d561a9410741d19daa3ba47758edb1dba3b3c5f28ec6839b2de446f88d714b901d65b781cd00ea0742283c853119d13fe4e589c5170d13de25c8ad709b913c63dd87b9066513be3c98b7089db24dc2e285ba89d7228445383c089d328fc61c8a4089cf0d9c3e8836c89c725845bb44db8f162dc21b3c7d50fb20cca1b0c36706c2083226cce131c2a1f745b844d798522a72266c4d916f5132e5b586230983209c33c44bf96f62c7450b8aea897b283c508820a89771c3c5ba44b996222dc2259cb6b0cfa056c253c689041d128e57e8a0515e912863fe87fb10022da45b6803d01d5127e4388988890b197c5b44481807a2db223ac89f114a082a0ffc0bf16d5015e2ca805716dd06fe0f981bf03fe2e1a239c41b08320822238c47908f62e12236c9f916d511865bb8967187225a20adcb6b0cfa056c33c445f92c62dda22ec6a70d522e1a22dca6714c62984532820f0d421a8c5c344559f7629a47de443f887e2f1421c44539c2609e470a444d8b8a1962219cb1d16f20d42218c893041510b64d1899d041d10ae5e181d288530df4575402f805e0ea45ba44279436286410544079b8a376a202cc030d0504860908b6a880725ac5bb440190e22b241ad43ff9312303c4c343fd96de075c5e2834a87eb295c61e8a5a87c7246c1f143eb9fe208747f943e38d1a2802091c12316d50f76107885312d50f661e18be7077d027e04f85ef16d50f3e77f8f1287773dcc10d8f748767404c1d943b98816134a1dbcbe909b50ed65ba861916921fca10fc21f20390ece10f901a875b298c5308b86875729645bc43a98e1a2db21d3c6090b750e964ea89bf07810e8e5b7849506950e7e4638c411189087e80b821f20310e0e1c18b6a87231dc43b7820a86fb250c1be43838cf2304433d437f93ce261a1bec9410415075e0eb8b6e86f706040ca820e86db24244858b8686d32db4610872886cb2c5458d8b8686c721a447c435f930e311c4c0435d9c2609c470a435b91f6310447c41e583ca2dda1acc70d16d90d5e26b8b7a86ab212c4634353841e0ccc43189008127024c2ec8b7686a32dbc0bc848d04c10d360bc8434869707445b743498f9e0cca19dc8fd187a2402199c90d120e) (ReplayFast.packedGroup 6 0x1b0c10741e79482079c51d46c7936a26f41d646c18d8617ea35eca071412082a35cc84d0bf116ee50385ba8d6f2994533820e8d6b176c23644118822102c57f85a08d672dbc35783508d6308c45b4442b850a17521a5cb6f08560d2a2ddc84f0b751abe14f82a517091ab616382c08d5700c4062819900591aa640087fd16d2030c16c46a789a61a96103820504111a8e40e87f50ba91a8614e85d48d33081434bc1730b6d1a0e20a8413041106d60da8bc9036d1a060ed81df041910fe21f8b788cff2dec57e8a0d0b4119f630e859c87d30fa44e78b768cf70c7418f82088cf3284c50a820a8ceb284c338c8690bf119b65bb89b908bd19ae3828b7481e32da40788ba701d519a65b48141011603b2333cf951f610afe7c38f5b057d18ce7988f448c5b3c1c790462b9e0e3c6a314cee11ded186e1418eca8c173adc76545319d6e3b42295c5310a55182670c8e2e8c0f386471a46059bda380a301cded1c110b4e1698dda85270a4c6db459b9b3a36da2bfc2931b6115266ce8db08a5b14b43168f328a5b14443158f1c8a2314443148f088a230af430d8ef8857b0abc2a48ee2855f0a0c2968ecc8507144414182af057a3a02288c5111d710a0e29982830c16391a299c5270c1238c2293c51b0c0e386a28dc5130c0a3812289c5130c0637ba289c2d30a663772169c2b50a26371a15ac293056a36ca123c21300260b4c123429385420a4c6cf43e39392086c1f143a79286170c10987610bd20e9a28bcacf0afd145656786ee855b2d3c2cd405b855a016a0b3c52702cd08ae1158632849308ac69582490a36350a150c22b0542145469643eb87d6145a317c62f0a2d19967dc8fcc8cc33edc7e6465f9f723f2a32ecfb71f95196e7c78fa28cb33e3c7d046579ea20b3a32acf291e7d194e7938f3e8c9f3ca479e464d9e4e3cf2325ceff1e29192676b8eec8c8b3b6477646439db23bba320c2b91d85099671d82648c7b38f4132463b9c22389231cce111c4d18de6f18df88017002c6e9463580163742319cd2b054108ae319822b1a0118ce67e8d16851b408414642bba03e0a32159d02120490a6680f9024818303046dd4281818236e2005c0c1001636f211ac2811b410306319829905760acc06082351ad518ce1408da48c630a046d1428da0460a3210fd015043d145e80185168ac73ffc2b143eb9fb60faa317cfd907d5142e7eb850a8a533f5428542cf9ec60b3a164cf6105910eee7af83bb0a523db21ddc3bb1ef518b678c862b9e0a18a677a861b9dbe1526764852d8a223ad215cce8705710ade74282b685633a0c158452b9cfe0aba288c2bd0a5614b473e85111d1914b62968e9a8a5714ac75442659c9a099214ace4b05290a1e72482868a63391414142bd8c160af42988e430a92394a298c5311cc1182e71686099c2e181e70086059bd6180e6ec85339b86144e6d782b58526366a150cd4104910a4e28d8513056a0a846b18d3f0525144e2898d8c8a3734a428accfd1a2508ce648823285a3323c119428d85a20a3428a902e851b0a3481b42d185a2146c28a902c8a370a3481a43eb87d63fbc28d8fe487d70fac7fc450b8a163fb428d8fe28a170fac7fb42cf859e14a47b842cf87763dfa164c2c90a523dba164c3bb1ef90afe15f85291ed50afe1dd8f7885730ae415f85111d290afe2968ea2857314ac75842b7856e0ae42888e92857314b475042b78a563aba158c2b1056e144474842b78a5a3a7a158c52b1d590abe15782b10a223a3a158c52d1d390abe2958eaa84cb099415785491cb50abe2988e68852b0b3c14a85491cb10a562988e66850f0b2414385491cad0a1e2988e6485070afc14185491ca90a0e2988e6285030a0415c80c11ace0ac2140c5131b21092612482b7055e0a546b242498a26363a119c2870a1608cc1418249050214ca2e0c6c916e110462088a0b16f1127e27e8501093e2de20abc215034605cc0ab45bb8002227443588468aaf0f5c2ab446d842617042dd43f996f21e6c3cc8a528443088459b8b54817702ec1fc846c817726a41e2407b842602ec04e807a89db084c27644a3858e2ddc42e8afd12c911762518b7a88b72984531845d08b518064f389f513e607fc1e3444d96d2184c226454d84260e9a29cc28510690c8e1918b7a89231cfc0f88d3d1a761a54347854d02822da2133c6250eb2099a004c49100120fc429085388bff2dc43ca8c090f2502e610b80b889a7134c5bd44dd89ba2dea21ac43516f117f63c88b708bf71e3c5b84007800e21021c3c38716ed17e60008846843b087456a45f794aa2de22faca5d16f117ce00288868be3294c5bc45ef94b62de2297c2210a5d03b60768b688bc319645b445d98cae2da22ebc65b16d117563f98b748b97085c30345c992ca2dda2dec17b16ce1ba2160c001058116e64b38b768b6f08540ab438987122dda1c5c38b16ed0e3e1c78b768813086c204438d871a2dda2dac21300f5039e0738b6881e303c45b440e981d22da2075c0eb16d103be0778b68805b084401641d383a62dba180c005060116ce21b8b78887b10f45bc443b88762de20e7c1cf16dd06e60dc8b6c80d7000c03541b5836a2db20ddc1bb16d916c63948b6c8b5f08845aa45ad95e62dea2d5c00916b516a65758b7a8b4f1e345b845a595ea2dea2d1caf116f516865768b7a8237))) (q (ReplayFast.packedGroup 6 0x17040dd48fb8ff620040dc48f5858e0822479c11d00ba046a136c52304d9187e58e837d15ed07ae2a28ee4828b233c0a281eb041d07de30f86f883e336fc6e081f103ee0832253c687094d23be095812d170923a608482a110263492471cb6f02de076c0e948d98432083a46bc6790d71234e4e489d3170d1f8e42d883d0bf11e565bb87e30b911cf65ba861916921652168c2d11f6a199442e873c846b15546d68b6f16da36643d882351b6a372239fc2d10e79195e3ca8656857f1cfc3ca82be87771e541dd46318aaa18c2295c79b0a550a0e2aa879b04660a0c76842b18f360ac2293c5550466149c71a42b78f360ada320c79b0c810a062aa8280917b155411a42938466155414940c18aaa0302288c2330f3615542888f1a855f15543cd8233055d186e11985550f36186a28dc5550466146a15ec2330aaa1e6c15e8ef68aff08cc2aa857e8a6715541198532916708cc2aa85271c5d0b4e2aa823305a50ad62aa823305690a862aa8233054104262aa82330211144e2aa82330a26382231bc00b0c6d18be168862e87d70b441f5450b85a2142a294c2d10a51196e39f865a8cb31cfc32c42c98f2a0b22167c7951ea60b3a455c73f1f1522a639f8f8c914f184c30b820a8913274c2d742a78a0612241fb82a70a420a22447c1770b6d221e5bc888582f2097a441c5471bce37c2440ca9f15462e1a43fcb6b01be161425947d78fb61f5c107487d96e21d4443dc7bb044d21e60778b9901d921de43587a68b73172461a85b890eb073c5e581d68127024c5b8486786120c3c104486196f61d9c59085a88c2334f43478d3a844733e467d82230c222da242fca050d6e290242ecfc71f9211547d38fae90a33eec40a8fbc909308cc2aa82b5080e0b4c2b48dac908f279c4d9484582f20752421c34f1d9e3acc75d4841843e20fe2b183b3105902ee4fa80bb0792030c33d483d9112223c105483b8a4a2dec5a38b74907329a42288b78906b2a9454e4829909e28ea31ac9f513ce0f62005c5550c6a20d46d587c11052002a41ac28100151f063d88d968e7f3e0420b8f828aab357c2e08d6085a315545bc8fe90e7e1f62119c2330f822da42ba82d08f2b3d5c7aa8795106727545b4482da04e0a32414c2350181207e2458476902f15a46cc481594ee29d4107449b8936123454e48139a7a04bc69d4811809a27bc5b5455996e216fc2ac480b87ae0f2a402c6c30b1f213451d42e38b1e0b8a027c04f0fed200e5a28a0d15ed0b8e16087cb05c62b1447c47f7806200b23f9cb6907c2052c07647f18b3e04e42b041ed841e1b2442a81ed119d08c611885d307191c0e5b486890ade1c0c3f7cc050bad1f9e345868d170d1c0e3818b688fc7301c20147e18faa3014360422d96d6083c2c384b2808b08b45b7402f805e011401647df96e2035407086c30d92068427747dd891a11da2a6c5e70a991f665628b6e8d832dc43dc86c08fab2dc43dc86c309dd0da65b68ab10d8a0da23e7c7cd16de05e4480890300ae126c13047cd958a164447c41c39192070c46341958b4e06542fe47cb85c20b023e4c03500591f1e05183a104191a4e3498691170d1f16199820f10aa233a04cc4fd09bd01f604c807c84933ebc7e141ef9b7e07bc6e0422b8ad236b42a441098456042412441fb83f62e1a114caa504511f0e04586808453232c5fe82288f830b4401f82328f6b36fc3a28dc08f673eec53b8fbc805703b401580e88f6336fc0f18dc08e4f243439347af9f323eba3d6c29905751eae6f48df08f53100c0be845e8f4f212c2fc47a589362dba3d1c3190626082205cc09b01711e8647e8c3b11fd1e7e2c388fc8f3739e442d8e7a8f332c742828b788f2b3d541f48f568f2726240b0897e8f23384c3eb8e148f1f161c5b5477f8f6e1dfa3c6c6c314ce28e23c5c85904511e1669e8d3b0282051c106419f833e13ba3c0c49705111dfe3de8b868efb3c8c79c407d80fa16d23bdc3f316d51dbe02886aa8edb050c09a84428ed70ccc107876990c6240a3a7c3d707811d3635f820a8e933ecc7e3474787e6150a3a1c871157a240a122c24504191cfe7f3849b1fd11cf63178529043e158c14c83b305751cee434884d141e17e2398c7bb041d1cb61e28be107811cae3a585b08e4f1c9c61d8589158a23fa394c8c9186a232a393c589158a23f2392c5c70b3910062c884008e3b058424f47158666083c42a82288e2317444b6470f96d627cc5b585ed0b221582385c5c30b391c2651d819f14851c1e552870590b205164638145119d0f765bb81e505f617441ee47038ade1a242424701954a280c37946ff96d61a1c2f1859e8dfb2ddc42c8b0f08bd1bee2b98ab1118d1be62f4859c8def1a241bd46f58b8e17ea0b4c5a702d213ba379c6b70d911bc6125824d04c115765bb8b0f0ab91bbe45b88b114851bb606180c504110b3642e82cd16ed123e247849511f11bae033806301dd1ba655c8a9f1539097612d8bc304b91b9e06180c50d051b9610382050cf51b8e3618a7714711b8656185aa8db72da401b814701d507f60fe8b868293052c0a48b848db3212442f85f887eb0fd45bc46d38e161c1c1054417944e2dec20b8a1d16f11b460ba85b68d9f065c2db466d96ee171c587866c8d9b2c3c42c8a3c8cdb2ddc42c866c8d97083c199886512051b265218a4110aa) (q (ReplayFast.packedGroup 6 0x2dd2571c80d1da52b7e5bb89cd0ba6138a48fc939123d2b6e1eb80bf07892b6644a889b04152b5e5528a4295ab1d5c3ac820a85430a8408486111a4d17be1d58c3f0bdd2a865b4812915412b4e5ba87fd0b292b461438e1d1c650d8676d83611db901e603c820c852b27747cc4065870e01941c7428791520a1a132c8a90c7238341328e210c8238dc3248295079e20343268ed313f23ba432e8efd13da1cfa295c8a90a552b3e45482948c7b22a431e4acd91520992157c8a9055d186e454861a857b22a415e4acb85960e323b0c0930b3a1d845b84ac187ca2dda55fca17157a2a7255bc0cb009a00b255ac50104dd1f0e1c7838b05961f0a554c4e109ca2882297c4e50a5d2a865b4803701e100ee01d804904ad11060bc8440953f2dec5a48955927616a23d5ce210a8e154c3d5494f82fa25544a781449527258c41c820c951b1f5c5b84a89965617ac4fe474b9b7e1d2c6e04a7d8f222dc248ccedb12323b7253dce1f1bce18124a9cf911f3120be41c89528e1f1c3c4178b6a8bef2de42f88c490bed29e657e891694d70a142b0495392c6254a245c48b0881297e2f485608f2b2ddc4c7879494bb1e9455e834c88db177c236475f8ebe1d841054a5b8c4a090a52ccb7909320d32454ce41053a38fa060c8a90182295c6da40c18182373252bcdbf1b8236b45e78daa8f4b1e9455e8b7894ab2dc457f85a694a7148c528c36b0e9d29263628859146b28e46248a3a93831a5434d820e92bf18345b5475d8112023c1c640a38146025c1c64095937227044af8095070d0b5e5b482090dda0b5a16ec2dd058101a604580e700d20e321dcc75b0eba2dec27e836b0a460ee2517c87305c223e21a6cb7909fa0d32515ca3d186e2902513cb6f03360982512c75d16e1288e30e8621041528860f081dd17090e46506839115ed282e2e2859c93fb25fc6228980845f27d44f383c88027004c0078b790d0613f40bb822e93db3c3c7e38f231f663ce45008972935f36642cd8b6d1b92372c3d88dab0a9125661828958934b154479a479590ae1e524acc3d307911bee42686fa8c773f0c28546398c7618e47098e151c1637fc5ec48ab8bae058c2f0465b961e2dc2111cb6b1a4a088c08446599136242c55c858d0f41195e32b865a859f0b3c32d42b1859e1962143c28705610a061408dcc915303046e7465b9152196a1ddc8a91f3d0ae61dd8f311e950ade15b879b05723b12407c2b71d81203615b8ebe87770eec45542c99e9e0b223d2cacd0f490a764068b71101e0a745b4480d96da20345b848d981aa256246bc01513f9221e06789ae90ff02dc4d247e381a2288c3f140b9804202e243bc0cf11ad21d64e68a0a8f9b033c3e6475592521d52137c26f16f103ae3fe80ea8f332c8458e8799110d02f606a887e809f02f402747e1911221da39dc7e116e11b4644a873a8d17183440e868b052d1a8e3518b748ceb250433a453f8eb2171c33e440d96f213f429f4247801a091a18ac3150819177602689ec8607104c18141f7927a07da1b0c91506c2246446c440f881e1b422dcc5b916ed10de43a8b6e81431d4c2df85dd0b3902365bc808d014210da50fc7590bb616fc33e45bb925e16ea2cdc6310b3528765b5809b023d27ee3a989fa8b4b2c742d24a1b90b22a9446345a39642168a509c75b0b41282e2e98859161e25b2206c40d0f9528067a682c893ff014401649fd8d061f2a4acc6b70d8628f23e6c0b5124e21b44d7404596de1f3443480448eab2c0c3aa895893472dc44d185a693f7171c29d422587e60f2a063c0c7044a2da2090cb6b023e2e8409049f98cae19624f6c0bd03321fda4f4c2b505a6101c3d88daa90bb21742a88b7693c33cd44eec8ab1e920eea4edca6f1f791d8e3b287630415217679583a11e5904ce010801f1a7a34ec3c2813316d218445b5482d9f223e647da86650c5e087c41683b30ac6217429449c790462daa4d8cedb121e3b724d7c4bd109e17e241fcedb17ca3b72319c633057d199e7cd8fb50cca3e443178667043e3f24294883e91330a142ea4431913210c23b4c9e70ed10cbe438832e935b1d4c2f5870a84df2af413746158c2a170c3a9853a90f321e45b449a78d8a2a9c51d49a585da1c924d1cc2d09b5267e7038e1c91d32da468888e888a723cc340435d88a60d745c240b985e602e24ccc435012210f24cac939127a082a29dc93d0bd616721b8c1770a750c0e1b882c706061f2a42fcaff10bd262e095812d046e0bca198c2c70661261670987d71c2925ee79c8fc712f33d347d982c912e722a47ce496f892a09824b5c7ff155e16ba4b4cb79091a10d24b3c09302bd25965bc848d0879258e2278a6916f12586313862504151b460d186d092bf27044dc838a92bb170451c495b8ece25665908af687132ddc1c78ba707111ac63fe85d30bc1024e04986b092932db423e894892a72054001820c929b1d6c5818af6929728f460c8a42929300f40db49479606169a4a2c047041924fe43685f8926b2bfc57b486f90da21ba498c25f175a096a491cb6f03a62e840ea42cd859a213c1c3492191261ae2437c86f0869163e10586790b1d247e44985f8923b0a8c130491b8c462daa48bca05163a2bda489ca050c3d20062ca85d5050a075a0afcb7102be244a075cb690ff620045b6803701d5244e57f85a69223) (ReplayFast.packedGroup 6 0xefa28ac57f0d6905460a88b750e322dba1fcc84f141e19c20c5c84f0ce105465bd815116e20dac1bc815282a31164232846908d6119c3ee804102a22dd20a9c5d30df905465bc88710b0a28945bd83bf09a627d4280818b02a227f206cc7c9005a15d406bc9cd10b2231a020c15316ea010457e855480832dd4020871916dd01060208b7b01ae2dac06582fd16ea054c232846b16e2174c58787fd0b4e170434c40d782a6035c57e855516e9035e020815308b211ac5bd836b06f22dc4587879501ae1ff45ba40d796e22c3c2e980c7044e169c37b85c10d8a035c17c404182a6031c232845908d211ac2338b710ba62c3c1fc8a0d0a2a054c1fc8b71018e010406c8b6e8a2b2dac05f8b7501b21ff45b78a55044e1f745408b79030e14e2217c277041903665ba8b4715a50106233846b08b2119423487dd16f22dd454d8b710ba6054c58787fd0b4e17040ca8a03018e2a040c384a705f2036402043f98b7a2dc4587815308ca1164234846b08ce2dbc3ee8b79140610bc5bc8b710ba6031c3d28b7510ae1ff44328b6107f2089a217c15316de10bc22c846508d211ac23387dd16f2280c5bd8b71161e174c06387a5040a2dd43fe8b61044e06542d385c10d8a035c17c88e916d6164c16088730a2a17d453285388b7b1c645ba4539969a1f3228ac6bf03521ff45bc82010a7220dc28a85bd0bde299422d89d106f523a622c846508d211ac23387dd16f22dc434486870e01035e06c80d6885f11942338b7b09a61164232846908d6119c3ee8b790f4a280c28088710bea29945b88b0f0ba6031c5ba87fd0b0a089c2d388e908b21194234846b08ce1f742178b7891d32dac05f87cc90af2dc42e980c708d2119c5ba87fd13462d84113882316d602fc5db837b169a2baa3e6cb5713aa0dea36bc92914f11ad6203881706dd18ee4fb85aa8b0b24945a8422d939a0ccc3c541b781be08b206bc0d7036d0ece7638ebd03a23b3c5b381eb1e1e0eca2a6cfc71f5e18ec420448f8b8a1532217ca9b092a10bc50187a50f9a1404438826f13e62d642b185f50312123c176820b027a1ad435b445f90b2117a0c3c8571625054e0a98b0f16e1054e5ba818702a6249c12140bd894e02f42c28577981a15da0c3c1870ba62dc20c5cb7914061404137818b08ea1f3412143f596f21adc2fa83f510ca1b5c10743b39e462dfc79c8f0b0765011623a8044830f2dd44e68aa510b2061c22f8b710eb20ee456c8b790f9a090a454cb2b04dd1eb6394856f0a0d1e6e10b820e808b27cc02246678c3618a230fcb7916ba082a2b1c8ff1806240a0fdc915041d07d60fa81fa87673c7c5008f3512e627747d98f991f8e3ebc1f58fc3043e142c3d681c38ac60eca020c9cd08b211ac540870d036e01042ba81c30e52198c4868b268abf157c10e4555968e119422c846908d6119c54a87190e461c845b7861f167d01060db8949008114b657288e885a32ccc1dd895305a10dbe5918ae513d10afe599866684670dbc5728b2311520afc3cd82330aaa14b47a2426586de2ccc132482d966620b25c0cb3305a121265918ae510911cfe599873e8c530dbc314428396462b9445482828a4f2b9459185268c970dbc32543cf86de0f3a149cae5052514461b78ae5164622a428842af95ca2c8c157461b95ca2c8c30d451b95ca2c8c28d457f95ca15fa299cae5164614ca459cae5164622ca169cae516460b4a15acae5056904265728108880f2c8c203451396462b942894637964618da005cb230016378c6fd421f9666087a1d9cb3307652dfe1b78efa96fb2c8c6f04b739646377a5b3c36f1df92d9604d825896c7119422c846908d6119c506871904862dbc3ee87e116f1117658e845c8dfb273437e4b5191422d42497c933125e090a202c4050b3d2d8654c85d496bf27cc2c3876a96bb109c36e85f096b70ccc3d04b5993e6163447c44e780ae1e821a4c4e706920db2393cb7b09ba2f5426a41e596f61194233848d09fa2dbc26e8727097206540f24b5787822edc1e44b5596f21b5453385ee956f28942ca47318f721cc201ac035156d136e2e084da96a7164c1df4b5193762d2c30c8846969f2dac30689f30dfe08b25a6c7fd137618641bd42bd96460dbc57282af0c5220fc15e484196660fac4204b3f8fba2de20c6ca93042e20520c3c187031a28ea51ec5c1147a312c4ae4b39952616ca59bcb2315ca15fc20387c105a5181e303828694272dec57f8a12966b01fc106416b82d605642db483f907e3b1a599cb3316f2403c59690109667403c282901086df3bc41b78ef1125a3bca1b7cb7706de3bca2a3ce0d0a8d2cc65b88907121a0ccc597c5cd0f072c9c17c477b96f62d1c50b85ac85f30cb45fe82f884ab031c306877b07b1067e0d0819e829b09540a68c4311990dee3c185810bc2050c1bd471f8e3e06745b74b278b4e0dec2fe4b239baa28946eb48839bfe382c44142959f5e3cd414a4b1f87b62bd258dc9731f65228e44e88a304152c4e5328a4296231824295404180821782586ce1304e63852584cb6901160f9443c4b03878e2f8c1e24b0187e602fc1e14af587e602fc1e34af395ca2dac693881305692bc610589950bf12bbe1bc83be95db26fc575c9d507912b9e5728b6b1a4a184415a42a195ca0a844744ae599f2031c67d4a7b9be6381c53d4a25944a)))) (q (q (ReplayFast.packedGroup 6 0x1e125b1c36b07ae1cb25b0c0bf138e28da16dc0930b690b0616d82c096bb0bcc08e4b598ada0bca01ac30f006903d607a8b7096a308141038866969b17ac3924b3f8332065c10448b3916614aa58fc30507b62c7c5f58b00806b066401a4b3384ae017c12f4ab79c3a181a54bc36b152d27b655b8a7a8a4f3c5c78f404596de2dac413804481bf1974774873f16ce27b205ecb6b01be02f2143c527050d1ac63588b6896472a9442c8a3a919b233462188c496271adc2fa469993ce1d0a2bbc9eb0d3112ce5b584a70aee12ca57ec90d0b1224121d9ce131c2a13641d945f38cba17ca575cad90a2a082a574c2fb10e9101e203860293d33ecc7de866513d12b964598de692b30dac4ac4235846a2dca4d7c9af16e517ee7738b7e83432dc43618a39034217ea4a7caa50e421c8c56c894e95a7183441188e884f30bcc56942718856089c12c827904e22e12569c09310f12ade5058e1c815b02b40558b84857b2dbc6d687b105792a5e1e983c6951328044ee82cf05a11f2643387c8826f34f409b8d3a94f3283441a48a99a7a34ec454878494bf17045204a55903a28da522c8730ac5079658781e48f4f1c841218ad90f4d28de61585d4946730ac4744a0b8aa637fa217c005138109ce7098e1504e610ba432cb7914ca21942fa49f78546046a2a5ce131c2a261413b82730a9500e601c80e8837307740dc49ef87763eca13fc05704fd27a67e3873e83f73b6c76e891903f527465b78dad0f62146a4ddcd9916da2dbc6d687b10a5907ae0f58b7e93473b3c092497b882e20d24a9cb470f4a28344468834929f12f442b494d93c20b424a4ce37159d24be7dd8a931f7923a63a887fd0ba923266e48b72824b3b945bf40e381c60492454c21913811d8e13586b6891f22f40608b7d1bee220c2a387631be6123c296c549080d123e084852d091e349a24fc9cd093d215e6158a9c90a730ac338445d911a11723b2cee90c9a2d9c4fc8f0f0cba3c8c3b242659c520992425c4071be520de40e8b6a90371a040eb47d3880e18123e6cebd1d9d1eb67728b7f1e15117e57e845e8f17216456b47718d6e0eaa3b2c97b0e7d1d2638c8b748dfb3c7c4f046dd9c660a1a338ca03106914ce299852a8be71d2439f449f86661eb2235c56f119111765018abd185620d21eec2fb0ed6083c1998c3b10a617ca1b3cfbb031a3ef2178cb4b0c4627bc34c404196f20bc40208b751696279c34c8625048506e614781b885e328643f0404196f2280c33884950f4a119c235846908ca01045b4845d16f221c41b38b6d0dba24345ba8b71111a0bc43f08871111a2d6429f872104150bc65b580bf0bba294c1ee89f505e203842be42f1921a0ccc17d82f10ba2262424f82050b720bf427b43dd96d6177405f85430af60bf4102869707ba170453386cc8dbb2234481856313ea2dac05f857b07860f6c3c546b58bba0bf21b3c70d16e90d261b383488afb2c3c38042ad855a15f234cc9b9112e26ca33fc2fd077d19c65b7871916e90f7658783dc8aaf0f6c5528b0f0aba155c2e38ad9129d0bc617d82f08c13082c29fc5e90a7d16f642c8aa5161e28ea022cb6b16de01142c889f314bd0bc63b5849f0ba20bc42dc4575942e2d1c58e894c8aab1b0c52245398c1618a228ac84b127d143e4c985b888bb2de45bd8b75168e1172275cb71161e143a22cce1304ee38521fcc70d16e90fd604f89fc808301045b6870d16e90ece3e98b8686f7216427140af8eca02ba1a0c09f0e490b8e3868b7482a31b144d140d99c522c42052cdab0a2a2dba020cb75014a01045a380d9125219fa06cc041125201043b88b62814b02940208afd0aa902960208ae900821dc45b1404196ea01040528b7b02a2036438c8b6e8453174c07acb0f01e90366232845908d211ac23387dd16ea2de4306861314062dac06c82fd042a08a206cc04d154a223406c422988ea185c11488a682a302940a8846508ce2dd439384b90c2e184c60984bd16e2174c2d386bf114e11d4114c2ed031502960528b74844722a45bc41e58e0e1c02052cb7b014a0dac1bc815316e1074623a83f8815f17ac50540a5814a2dc42e98151161e1ff42d386bf08ca089c114804106822dec23484670e4e081c1028ab716c20dec54b8b431676206c1df83c113ea27541c080af08ca11a40f282ed04220b8c10440af96f21d0c1b3836d0e850296020834108ca1164234846b08ce1e945b787dd07ea379c31b8b710ba6054458787fd0b4e1b146cc88bd01822df46fa8639046a2dcc6f885470c7a37fc7038e2916c238dc56782b71c52119c232872708b211a42358b6f0fba2de422a8fa50f62124c2418dad00820d047638ffd1f221e942a8858510e23d041df83c113ea02941c080af1e020d7470e8e33050e203c7698643079e0744111810909d6349a0e8c549080e1814304852b1d7a07445b38f0f0c9e27e432e8f1707650fd65bc8b2b07e90dee020846908ce24bc1bd838102a513ae339835a87eb2de4501858504de21c41df86dd13ea2a244fe84750bca1d0c47c813d07e90dee1e584eb078227d44dd8b4b136508a6232846709aa134c25c804102a22dec23487a506462de450188710b0a14041df83c10bea27d44ea8a6514ce27f45b885d30ffa089c2d3837b02ba28cc51b888d07b6141c4868228868311a423383410b0a) (q (ReplayFast.packedGroup 6 0x103c17e4ba1941a256a5cfc6ed05fd1b066f38df10d822dc25cec525168e2dea5cdcb6b024e28725ccce1d0d3d2e5e5598a0310ad2e5608482a11a4e204468843ab8bea307c1d5460b901a182a15dc0d50d860aea5c9caa5111a215a5c8cb690ade1a242eb46b196d2185c3584b8f8c1a28ca0e2c1c502392e362b785d695e72da46888af295bf311456f4b8b9dd2192a53cc88d14f12e26588855316e12df642c88c696e721644684b679d8e151429c4b6587b62d5a572c0bf0e9d0f461e883ef07891f0e4e6856b073d0d0617283408aef0c4c3e1428d8af6051210fc21f0519143e5a586230aed0656512875b09a503fe0ca8b70808303fc287848d0081282e2e786b68f531b0c51c46078bce1582200c9f30801100e5878402850f181c50582868a1f2b945ba44038ba2143a0a2c7a9028a100a387c0c7017e1c3a132ceb304c902f606a80bc955b2ab45308a42844b02fc1124b59901e3b4a575c691041d01ee103807a832b174c3fe81948a5f0a6c2974ae58e322dba388c9930e211e5e35e892104151cc62c982248b9f173c4c9896c8dbf082c35e86bf14751b0630189ec8a831f54360829d0126150215dc7510e621e5a14cc2990575186e5bc86df0c3529ee48885a68e7b2dd43ad87fd0e7903fe07f8c2b16e9119e7918f1f13f23ce479a8a0108cd263e69e89c11a751ac65b489cd0ad61ac248ccbef09a908a65b887570ffa08a23dec6ab05fd1ede507818a8f0704bc250438189ca0e02392c1090a91182e76985c59dd22ad2247cf170c550d761b5834187a62d5a10ec2fd064103fe2a887a515ca3f3c0588d99117a03040058b6d0f062dd44a98ffd0f7a3b1c2a2888d0da225ec41a894f0e461c6407f8b6f1b5a3d043d88487092e2f146da88c9091e37dc31c8b710a7e171c5b58d270aba042478b89bb043a37fc1518a7b1c521a7c36e82b7101e19247698ee90c9619346f386050b8a081435a83411d663aec7678125159e3c8c79c8a01059e0b444ee8f351e3e3c2c7868f010c520dac56d860b0e4e0fbc58884e506b91716446897b129e14fc5b5871916de0a8c27e85c70eb22c3c55284d31262095c1b5809f0b721c944c789930fca089c0ca87b7151a0ccc01a85c48d6b02fc35a83c08f7b2b9424c8b750e322dba0a4cd3d029234ea3c1c7a516d227345ba8b71161e1ff42e988750f7a263c368894f114e1d64226856f0f051ef65b8875701e917ee09285fb1232182c4c28b108f6f2c3c19082fd032e1a5c2e085a70eb20742233c9dd05a102c623380b08dfb3acc13846e18c660afa30dcb79165621c42fb438196d20e041c284e111de21e22e2c7a1026a1ca22c0cb290c7509c62988545024902c60588eb316ea15443d28ae51f9e14946cc88bd0182002c5b689530b8a3ff45b48d111c520a842cd8723129e1c640678b6f1b5a26ec24c87b11d8e2324247888d0a8a37dc6f98949106a18e415b880d0c923b4c774864b01fe3d045b8853f16d6349c409851313da1b7475d8ecf024a2b3c3278de7043a37fc459860b0c523c347928f391402195c79c8a010a4a3e444b9882d13ba3cd478b8f1e81ff18945bf40b196da2b945ba8e2917d614642a887a51f9e02c42928d99117a030400589531ffa16041ed85c51a220a842cd8b710e461c7c4a787190426033c29f87590b8e2dbc6d689bb16d6349c5798bc509321ec42438813006a02fc34a8ec7091e1a0c6fb8df3111a15144a486390a2620d415b8de713da192436e880f1da63ba4325821d1bfe13f415188b306823af47678125159e193c07f8de70c4a3d041e38f1707de3c8c1ae8f911e72186c4fc8a010c5225cc78686fd105903fe3928b7f013e0f1c12b83ef040a09c410484a105ba03fc5ac45598692158a1eec03504120bde10382f684ef09dc5b2421d911a171c3ac8b0f10b22a942f586c10e4a1fac3f282270b4e15643db87bd09e228b43d083dd026a04ec468821d09fe27c432dcb290dc1171642c8aa50f4a27345b887fd0ba62c3c43a894f0e32184c3ac870b16de06544b8897509320bec1ad856f027a2234468458190b21e945b489cd0e46253c06786130b8a196c4b6898f16e21ff4358858115aa15bc593434189fa07442e387590e3e2d4457582570fca0d02575cb51061e2c3c0e882130eb2219c3418aeb0b4d074639081d104850bde15182f6815f184c0574295852a3f0a598cfbb105e3ef2569cb2110051f2e1dd882c8f870dd43e5463d96ee0f943e1406996d201a45bb42b78c7a0ada566cacd056d190631e864085672b34320421f843e0aca14cc21f0531192e5b3864a959f2d9c7884ab596ce3c3a140c28116f903060608b7c8d3f38e456746959b962dca0fec69f0d2a1a6c34e81fd0d911e0e3c18b68946f2cc45b44391968e0e42474c8e916e9117e22f8b76946728cc5ba418b924e062a12ac61904a9236627e8ab491af038446c4887816a221a43fc0b310fd004600888d68fc7033c3f140b9803e02e243bc0b510ed20465698b748bdf28dc5ba415382a62dda17cc2f916d105362f78b788287050c0a64023804627d4012881107b11a2e3458b6a80b3015c02c41658b820592575c5c1111d297e52f888e80d700dc09481df008e01aa572cb7908ba2dd2295cae50a5515761eb855c884f109c5754b8386d62b6a5bfc9b9108d10be69e8d3b085e) (ReplayFast.packedGroup 6 0x233a424cb7b06fa12fa2edc5bf0bb6167218dc205040e0c6a2cac19b0fb9029615080a486df21241b78b6c897716542ea8b6f050a015413084bb033a2db2282c505165a2de25ebcb7701a6038417d89290b912f3607280e11026263c5b54161830605842214185830a1ada140c2811b7e030445e8d991b2e2f346e049d796d22ddc1eb89d684fb2da401f827c977f0f6c5ed45578aae2dda025c04b16dd0a1e1438b70977b0c145de41a383462dba2a0c73b0a81144e1f989f510e20d6a169c2d30a252ec61698c12972f090c5ba443388662dba15dc0f705752b4e49d8ad296c3031c5b04b7f96f60dac29184d280db034403641ff93ce07fa5aec0b304852d365d88b6e95c32f5c5b741ef83de2de256ecc0516dd07c650381f0924f281c28845798af22dba447c92516fd09ee13d8b6a860f0c1c5ae452f88fa2e5a1f3c3e70a5d20c64958b4c8807100c5bb476f8e322dd228ac9270a2915d649485748b5b1054102888e876f2dec1db84d28b432dec2d68c470b410dce1b98c308887110c5b5431986321dba2c0c8310b0115de2098576815f24ac057453f925614fa122c2451e5508ae60b822a8b4b16945bd42e98e462dc41218ad50b860ba221ac523061a0d72214c0b501a22dec58e8428803b007400c807e810f0a1441182568107020c043843492372c445b340cd819a0bc2015c29d0ffa00aa3afc2a3123610aa0cfcb710d861d7c038c679033e28aa013c087004e01c2509ca0d142506d60da8b6c8d77289425c8add09a9140635d8a2a89ef140427b49e398962dda4cbcb7115aa30742d348bb8a0213f45df8af68ef328942808ae109a514b610c8596814b0294296407983aa00a403c43e3932e278c1f147778cf6294a2a6cf910a990a463bc877705f101b61488b6c80c70f541e68a2080a7018c029825880c301b4030825883ff27d44f981ff160522ae45d8333116e22aa626c85b070d0916796885d0489148629083f1079115367cc854c8b172dac253820f0bc61122260cb6b0b161884260454d96f23e9422a854c98970b1c1c34c4996e22bfc39d4c45897213ba479cb6b07e601544794b5b958a2d6a621c0a30eba10ea620cb7707ae02141c34c3f866622342358714987b1c0c1074c27858a0b725fecbfd1195143e492850e971f2e3c5ba4bbb984e2de25dac3f31769012e1a581d500962eea131c06d00c2098a61dc8730b6500a60ea802904c130e639981cf9792073a196c7fd0bae0cb42b785cd0d6d30de0638619078d30d61eb8af4986705ec13046858ac204bc342422b845626ba430c0930719168e5bd8b491276168c62688609863021403d4c2d96f21a0c613c2df14b13096792865513f21974317821f038614a4610cfc71f6625cc5008c1f8a4e3cea275c4eb16e1307625c8aff0e4d306655284d6982f23242b489ae8e371c6c5ba452d9b562dbc5b68d970ad214b24cdcb6901da1d74179493f933626845c34511909a24fa119c5110c6608cc2a88f02982b0b0c16e4c138a261b72608c0930b4d0d8e4f38362926b1d6c49a4947928e2dc2607cb6f0d0208340b78922981b05e4151826298171a040ea4c0996d2076c34082f3180f022c43c4c0583b605b40ea4c01810a21e25ffc99904192fee14286a097f32bfc5fbc93b122d2fd65ba87f5103217525f9cb6f033612545eb4bf182d2067c1074bc5978a2dea5f6cb6f092a01542bc4be996d2022c1f0813f827e039a115c63116de36b46da822a8f5737c44418e0d0f55186e5bc8ac90c3505465b8880902a127b64f388a110e223e21dfc0c7077d0f164fa89eb078906e60dc8b848a270a843188db5119237cc28989ed16e106e60dc8b6c97cf3f1c5f2c52910812f861eb822497bf1d642ce4bdd96de07544cc86808f532dc40cf87a88b9f27342e74bdb939e0f5c0a242878a360a1a4fbcdff116507265b5809d13ed07160e481c497b30fdc1f78a2092f72dac69388130afd25a67598b6690830fac42081c3173a0a62435c417164520ce205897a8cdb2ddc499866c87bf0f7c41941f190d61ae20f7c40b12d107a6386819d16d901fe6df8dc103e22db42b48b6f03de07a203bc07f00ee09625e9c88d157a2f4a54fcb7b163a2a7a5ebc1df00960d2a5e9c87113e623e25e8c31704a9227644e8960979f27d41f986fe97972b64443820a978f20640034bc589fa0d5a5bfc88b16fd2f0e4ea8b56884f0bb4213451d8a3a13ec0ca4bc190e60d32399c2850e652efe5028b78977b0f6c17e8224868f0aa4144434585be0d1c1a24bbb82da08325dcc19b176f1a040ec4a498dda0f02275c5c709d5153e02a854e8af30a8c2bc469d9a7a1a7469d4767961e2ac4524444388923054221443388660a8a2d1cb7b0ece168a4b2cb7902f225920d1c1a3041201441a841e983d2083217ac2a305e92ed62c983c697671bb41e345038a060a9400446d78eb61b5a5d8c2a306a127ee31289fa975f0bec04985c88c130bb430441a3834a068a399c17b0e6609825d6c2a3174d08ae11587c11191276e4ed8fba8f2f189c31287968e8f0c5c3a34b9f88362e7a3b1ca6114c61d8a5d5c05700aa15825d4cb0f0dbd2e9e27e817904ad110627e8440910b13f44424ba59be2267c36e4b5d88fa0aaa115c59b119208ac34a427b904609ea03acb6b00ea2d725a9c3f316a5068e0d18208881f))) (q (q (ReplayFast.packedGroup 6 0x31b655e8b790f4a2b145b782a3175a05e40878c19839e09825f3c40b15d52bd64488c1893cb25cc5f3454d9f4a19742a649bb8e322dd22b4cb6f1b5615a464049af8f562522224c68d13ca11221d5c3ab16f125be1ef872c927f2de420580908deb066c4b746c18d4a0c82052c0a50c0905b60b68b6e8cff2dc43ac86f48a5b14b4122409196de2de4206834d012200a233bc93f1e5519161eb8a488c87190c322883f1da5187e3d18c12801b00346928109135e1b044dd871916e908fe3d58de681c722345bc88710a2a187a006c00d1a4e04244d786c10e9226ea027c3f3017e19fa006c00d1a220a844d786c113761c645ba400d801a2dd4411860d144a2dc43fe85ee801b2dd4642800d16ea18345b887fd144a209c2f7400d96da08d44dd800d144a08145b88b6f0542343c0ce8e290dba379c6f8823f05462dd46458055009e1a9400080e318da090a071c2fd017e0fcc0718af4801b00345bc8b7116ea18343fe8abd0ced32163608719046915261508548801b003438f8b6c801b2dc464282a11a2204246938a2516ea18343fe800d0bde0a144138b6f00aa2bea006cc85054234446448b750ffa0424693860d001a19da57dc17915f51fde00083dc822f0f6c05f82ff0786045c3fb467796ea28942f7888d104e19dc33982350f3e23f45d289071309322e10282070f45322664282a11a2204246938a2519122dd43068a70991332141508d110ffa2dd2643c7fd0ba62c3c15d4c85935e2dd4360871913751f1628c851f170919fe3d183190cfd0f8630c88e8801b0f8427e87a5001a2db43e2871916e91f165b7823502f20a8c5d28459157a2f721f0cb75158a08d436089bb0212349c1508d110c1a208c5198b70872b2ddc045839507c20e32229c18d147d01ce199846b0f8900365b6841700e6114c0068c8516de08d40cc86c116ea26ec08482a11a4a343c02685dd0cf611745c98b790f4a24765b78179123928f65a58a3c94cb21545328a3e990b1c645ba4ba59bfe379c7148ba49907213451f445396ea114c20c86a488a71a94209845d16f1071e0e38452990336d4464460796d6288c303820a933f2a945628856913b219c1ed8a48849f38a44a4423f849e08fc6ff8e13133d1b063608e290db9189e3128627113a2bc2608c0850b6904865b5819102412e465b4868501d920a6503882881d703ac608887894e32dd441185ee94db0e542044a4394da29c45c34a3d912e30624a5cec70a8a268a403c0b316e21ff456a85c30d86169a3b1c473060d1d2e18b880680ff1d2c03f41b781a606da331c5d30cc506de06a81b68d23129c63f43ab8d6e0eaa338c8d317210a5e5528a410d8a2dc2101c8970ce1060e10186910ec5021e5b582970892027c043416d82da076c3cd40798a0a25fa02fcb6b0bc6167c0c18980805305e40148885174e017c03c45a980ae0e0a12bc179174e095c28285a88b4b16945bd41b5947a252c5218ab3036931fe3fe8c7495f72bec5b74c7d827a240a5d0cb47174131ee3fe887c98372dbc0ba8afb893209823ccc14701cd0b165b78505163a1e64162825695d72dec27e83b68e8b2dc43ad84ee858b017c5ee421d843a2dea160c2c50581078e0f1874516d902f65bc80bd0e721cd435b814c95471ce439a814c8c3f2cac057861e900f2244429449d89f60a2624e8288830f2dac0c38a430e120eb440e87f115d6167a2d7cb491546201c4e18afb0b5d2a7e02b87a50e72098251fca43183628fa208c473082e2dec54f8b491276104231dcb2510562aec31d4c798d0e1a243f38b070e0116862d08b7a927f24fc7964c77961a10ba1aac9cd06a931d62e682f898e71b4c5b64c718b861782637c9430df105060a0808b01cd31b62e181f698d715ac50d44eb96e21fec2754c699e2e154478f8f391e6a262e50089dd11df0b3c3e541919316111422588ee831f063c0c846a78a0a2c743538b7a98cf1c345ba4191832213ba240cb69053a1fec24080e882e305c421e441188222de22fdcecf024a17ec76e4c659bce2dc470386031bfe2e565ca89ba9433116450c4be79f66197c5f34c23984616c22a6cfb30a9907e647c81f9120125565bd843d0a0a2552549ca9315ad318e5b589f304f52e8e5b6857306d128664c28003161a08323dac5d10b95145650c85148f372dbc0ea8ba303ad09665b585ed13d6208c311859e80bb0174033825880ff1ed43cd807e87570eac5bc4af1841621a45784c61944a1d6c19045a1941a1682432cb79157a21920b7c5970006091203cc07902de083262fc50516420eda574c2ed15d131765b8822706922c2c55784888b432bfc2d04c5b87ae2ff262ccab915861dfa62bc31f0bb91efe3df8093044d315624184931709314e1f783cd160521f65b885cd10f9314620d82fc94973e945258fa68f3f24343cf4b7d93722df2614c71f0f4a30a45704c4f86d6148c60e4c2f8d8a2a9c0f3425b813e17b412d4c218e1a0c1c5b649159e161cfe792865513f21974610873e84bb017412e45a5963a169461785a88bf704942fd89151db5311e4ee889f891e3cda3dbc89f0f6d24665bd8919099930c63698b6c960b2c145318a2a982f1d6c3fe842a98270dac5f04c0780ae16444714c05854601540ec4bfd96d20bcc603820c8047015c01188f897b7170c17c484596de12344224b2d97fa) (ReplayFast.packedGroup 6 0x17e44ab8387071a12c405584e507360e5c340801b0936125c2438ab30371006e5bc8b6f02f22db40bf81d503a60b9c17586af02ce016c23f801b00b109464338b7516ee084c3db8242848323ec53d408d81e636641868b750e3236b4433821304860c3c17e89df16f213f45a889fd1a4a1c945b584d3082e3e442668ffd1bce22f406082350f562db45b78e29129237c463281790e3e2dc45668fa706121bb403e8fcf060a22441ed89f30f6e2ddc7818c11010a13945528857093609045bb8b7916de05e402b8a9f06960a94340808d01461d74180424197461a04120825103a9090604f844316d62dbc71487b11d8e37fc3e986dd0c862d641e78029050a09042b083831c26188c0e08b111e82051c75e8c77125e3c2c4d886290e7d2e8e051875d0b652d765b7826106960a94578c3930d0127f61b98c9a81e71c345ba40e996d603a4079860d0d1e10124efc30d14062af45c98b74938f12e457f84cc830b14144e38185130117fe5b887b715aa082c35f85fe82bb05744e3c50509fa17d24bbca670d6e0bec2e885c892ab27740b78f34926f2dac69286110afd22ee46487c1021120c64ef89b5136518163e987c10c0917265bb8b0f0b910c061658393060120b63528bac9037027c2f585e9105a2daa2a7c54f175512ee25d89c70ba9202636088828d7327cc4fe45dd90122e8a276c5490fa5128e55886c50ae204ec6114267907a1ae20b2cb7902f210344aa40b396de00d415189371062084c5bc86830166081464280910f4a28345c940b396de24dc418821310ce2de43ad8aff168e22ec50680b3019e0e442e38165126e184c2768585013e25dc5d684c906ba16e20b2cb6909460594133804116de00d41ed80bf02f20a8c43382090d6a300416184c904ae2ccc086881a82cb2de41098b6f006a1a0c0bc82a30bba2d440b244a396da2dbc5bc80351286027c4bb8bad16a21a942ee84a3008117765b48b7904262dbc15181790bba1a0c5ee83db017e0126093805310f100e6024803882130424464869514ae1c9256fcca11b6a1a542b48d990e492b3e0a98b76959b30ac566415390b22c3c56f8152935f328431886379a4e31f468842c58c6e26ba0ddc6030d8218e44418ca481d703ac5b840bd8e6e02f20b2cb210589006e00d81bb02c905560aa8b76852732841494ab59dd62ad2407ceeb159d192e775864a8c533ba456742af855e18a2321c80f0c8526a64078ed4901b2034321469f9c3e1a7a36ece1f0db90a061408df491470a046fb400b8502002a060c0c11be91b060608df68c070304005436f86de180a302c36f0c09166e1b78df285430a842cd4631854218c2084c1090b350cb61968b688aaf0f5c2ab45d997c62f5a05dc9a9017500a60148b6e838300540e041cb8bb22da20e3c6c116f505c60e581c680ef2de403b81708047014401142d391462bc2143c2d3050d0dee1bd8b76889311245b54af5862e2bd2280ca090a011bd637a8b6e8fdf1fbc5b74225860a0892403c0cf100d0f861f08b7489031ff42404a1398fe2da24b5cb0b12d520c65098b7a88db24ac23645e58e1a2dd2202c40516d5172e2f285ca890b12145b4463b968618ea28ac8950a2902d605a8b5c80db02dc03641f1911207c23a9c753106103de06a80f699371edc5bb4b3793d626544d94acd8e1a1dbc05c422b9c520a8431880c116d6349c64c88130456326c5668949193e2cdc1b7866b1b31249e4498939124d211e4458846972b1a041a54b379b5a2dbc5b58d2710262cda509cb47142502e66d68281046a326c7148acd1292328c5ca8c9e80c3018405c49ad928626b24d7c639135d32964a48acc935f26bc5664ca39bee220a650c1090c61327e6fb8df30a8d327620585949937002c6fb863899332dac69388130525325e5ba8c7d90462e3a611cc2316d905ce0cb817303ad1c4e3898b6e928f2dc42e9894693ef146c4fb45338a6625a263bcec71d9e07aa076cb6907d203b261cc317160107265b583f303912f5e372809893072dbc142817b18710fee1828a9685530f6c18683c282632d1c09841559252083c17d8bd702aa260a098ca05163a04c4390837d126a2dc2144c2a907f60a224fbcb8913ed30061e384c7078507265b5805503912f9e31689a482bb057435b4a5d8e462dd20c1c18307591f6652e87d8839f2dbc24c8179191e0a8c02a81ce86f72c3c1bd4829961e20a2503cbe716f522ce2f689eb12fd227e58888b314fa31da3f0cf030c5a227a0e0cb690dda30020c5ca07031607043f047bb96e22c3c2e08859154a28d23a0cc7d11f1172e2e887bb1326172a2ecc56f0286176203fcfbb1f7a29d44b18dbf1b82007403f836716da1d043d88b6e992b0bb42e74c9396862cec1a44c9196de28840cd892289d7283c5b884bd15aa13aa112c3db04492b0604985c71582278a647cb6f00aa126448e4c8d96f20b8452c47c795aa2dd2168cfa71e46195479d89f914020b444b989dd0be63cd43d9859681770f7c4e680bb16d110b621680030f8d322e57f891897032134105482d8dca2eb2280ca670a010e667c88f99105a2e745c0439387320e4c51048fd861a148c23b48af915e22e447e47ef80aa0e8a242c7ef09091b3635f86cc991302d40598c30990b2dbc5bc848d012102b62828b1d076d02a61c3838d015202b207bc0f71519)) (q (ReplayFast.packedGroup 6 0x3c5c14287fd00ae3c0c08e8ffd02460ff40ed81df048a04bc4118b6b08ba2a947d38f9101be38a46d68ca11b6a22ec45187b11b321c9442585471292208c5b5882510323ff4781836b13aa2d5c173804315d5037e1d184b909c21394632805910fa1f545ec864300e62b6c1e7835d060a251c3268ec710a227e45ac80de87472dac7fe836b050a246426e84f309f2018c5ab80431f76109421180f280873d0400680430c863b1c1e78b590ec90b9e7dd8fbd13b629cc46940438626010a097cffd06d638a439b8dad14f632846da88bb11461ec43868d990e4a212c2a38949111a3f3c0ce87ed0a8a0a1402b8dff149e05e43938e071d8e016454f864916b23e441e785c5129e117441a864d1e46033c7d389f91e720ba45008a2d12e627a2091c45d16f104761ac819d0e6e0a1402b82e708ba2de2071cb79157a21c4142805710462cac0718b6b01f61ac405f85ab025e047409189f507e90d262468b7b068e07840ee840b06d632745ab847b079a1e4455484dc85b7027416d8226830317345098181044d00261b586f507460c5c0bb817b03ba10e446c800908e105de18b82aa80872dac142849901e605dc0218b5286831ff41a489ed09de1734361833280872dac1f987a30192010a196ca6114c60dac20c841b0c8a0cb44ea88d316ae20da00bc41708ca260c1374015802e005443383408237049440740438086046a233c6191692119a5d4c859175106f60de845a9703299c51f49a1947e12e462649898dda2d8a331c9a11311175e5018aa50ffa175c331832d01f628fc3908b80975f26fc44b8b368d5b0c243564bab9e2e06e4785854502492e365b5809b00ba048a4d1cedd1345004e04980a30eba004a34fcdff1c0e269434f4b8595fe2b4a1a3c4f907ee0d1a5b2c70d16d9278e1ee809313c52ce61e983050e61210e5ac8842962717143148f01024a0d7476783051d8d2c0675d839a95bf163430442ff80360bfa55dc9f507e61d043a187a5123a2de255acc4f1482079c5f8483f909620fa4fec6d316d91e4e70389fc830b2de43c98b1282bb05740c246a796f221c42fb86a687570eec1d54a89827604d42d84a7b9a4e19cc69249fd8fa627f252bcaff122529563db860888b72984531845b11a625aa057c721015e0bb40e84a4f82f2126407942e782f20d4417349a39d8e268a173c3f912a60b9a4fecf0300b23aec1cd85fb122927b63fe8227192631721cdc9a9073516ae4e685aa93cb049448a49a59bce1f4a48acf031229255e4ca87f892ab04e409a85aa928f04e45c649218d561a921d1c19b074524460ce83fc91fb170c11348fb9ffa04c2477cb6b0136049c09148e5937e2a9461f488996de11740ce83fd16f11f164448600866311f41e9833088cf24ec3fc440988121f121c1c4671b562dbc6928b691a1e18442bf8382919f38543b98b708ee3102c3b8486d92aa3e62421c5c510862ad241fce0700b120f6791864f1e7227e450089e48f2313e42798b848c5718ac15c473f8c5a1cfc79d82c90562279215ccf3b1e6a0ae416488ee8dc338a45b78b6d0f6208d44258c6500b114c6759853104e22ad448a468f957a27b212ec06704b9198e3fe8bda8c671a3c0a38b688b571ff4331446187e602fc5c18b0115de0f7c23043bb98f62dc215fc20b132a21b4490423395762c942d540ed81261944076401d8a721f844ee83bb1e0618ac119801d048a1b82119cf030a721f8431589dd07760afc31982330f2205ba40bc0c707810bce5b8875b128d03be5b48b7705e608340778003175d003e00786a502ad1a463488b688ff326fc42340d1819e034441e860082ab2c740aa47cb826a232a3c1c30d07b61c6a39fcbe70fc110ee5bc85b317de10ea38dc52314911bde386831916d91a5625c8c8a868b2da42fe85a70dee0be2172c49900aa0fcc1a242dd84120b9416e4601909a19d20d3c1a70e362dba22fc9cd08bd12461868b648707212c6e08dbf16d6349424883828bf33eec5398fbc8ad311f447e455b97160e5c32544b18c1a1fe452a447f854215a46cc44679b562b7a1e1cfa718490e6e2e28ab5072f20fc76743878c5a3cec4d28a888707212c40b859a864f1e945628b6f054605e402380f28603293c59c42eb91ca237c46742e781e62db2150c2a111921a5452b854884a327d43008beb078508e638c8b7482cf219c5ba816704261c8c25e416790ce2dd4109816716ee1edc1214167861a2dd40b3823916a2219c18782fd06121bb44ef8b7902f213f403e821307b60214128886704261edc12142518e1a2db401e8327064a253c55283870f4a12e44cc82430e3e1a044268911147506e67c88f230caa27e47d381b88473006c433830f05fa12a411c886704262dd43db824284730c9462041b99e3e307c6128a011f763ef43d987cb107225520bfcf0116ee3c2c792865518d1059e5ba871916dd03ce60c8b6e80b3379c02c8b70815722f406081090f5637c47038b991d8e2dbc6d687b10e4a38a43e98ad11622190c5ac8ebd079e3b3c63b864d156a3c2c233408d96e21d442ad87830b95016e203805995a21b742a98dff0fa5006e5ba8c2b01e62db401e8b7513be2de427e886716a20c24376830f05fa01f4109830511220f6c38c87230e42090c38f8b6f011a08e41288c1106e6021404f8b6b13e621a41be835f0fc6) (ReplayFast.packedGroup 6 0x2a941ac8b930f6238a43d28ac511e2237447b8dad01e63b1c1518b6b1a4a06dc2c68ca115aa36d4402884d1192269c51d8b2d101237c40dd8d99119e0f4c4a48e070c921c9456883cf0fa62d6458885c51d7a31dc2008b4b137e2cda200cf4107aa245427c885082a72bac0a943d996662eda1eac01b14910f363868b6c874b1c340ce8b6c87471ff400485ee84671cec039421d843a08cc39087b7114d09561828254843b001c1d2875102f213f43ac8757144a08cc2ba85d30ffa0e8c58787b715aa2b7c108858316d624c417a868315d614d410e8795032e2a3426d85ac874b00243fe85ee84672ddc003823307721172119c007074a04c43068b6b0c32031c00484f7111a2af4429840b086a2f4450386e504650e9600487fd0bdd02f65a68b4e800f001c05e8b790c26185c552851517510a46239867b0d5509b650486cc817b001c5bc851500121ff42f7875904850286050820a80c7101c02c400796f2018c05e800682472dec25f8943085102f65ce8b7b0eb612fc4a189410485018e0038b790a461172003c0070c261d6400487fd0bdd001e5bc800716f61d6c57f8b1d0ef5001e5bb836b16f221c42a2845d099a3d04781800900ae0d645528a03157a22343d8819b017a28943ad8ffd1f2229940038ec7019614245a784351d66018c20c841b08ca11bc2c986450c6a2d5c1d283d91a1e1d041e683d508da0fdc2cb82231b320d2c15084011a4e38a415a40bd96f211741ac87b1111a280c5528b7706d615142668f411e063e4453280bd1d8e12747fe84d5018e18341368d271c523acc0918419083611bc32283a51a1e11ac27b85090b2e0a4c45d82b508da3662091c60d16d6031c5bc8abd14062a941ac836b08ba002402b829104660c7418f84690d4e05ec39a8a270545018e151836b00ae065428e84f511b205ec39a8437144e018c2348b5681972de455e8a03154a21c406a80e1084a1b0c14881230ee1001e5bc8aa514061174532836b00120c5c06580070b1a106420d8ad516a621345c08b4e856b3e945bc84551e2e328430186c10c720acc32483cf0c9a27e432e82b50b36151c4a48ae30b8a3c8c79c8a0112e63ecc7e388410a163f0c7d78f9913ba3cd478f8f0b024a3b3c75d84271762186c6d644f794062a943908a671906229a119c88d154a0dac1d2863500e61d0c2e6845d0ffa313c2fe89ed192608ca26ac0090ffa17ba24ec0d104850a465bc842509ee116a05ecb7908ba00243fe8bd10bdd001e5bc80cb0c760d640cd8a0306d60c5c21c849517a21d6c512800900ae1aec26a851d000e2aa43a3854306962f3c05e40cb86b20dac18b84390eb628945bc8b6b07e60a8c4388b5707b212741ea80c90196088c23984370ef22af42fb400794062a94532845b094e1ff434885d705220be437989d3139228ac3ba813b000d14465a385a089f30394348443780ae05ec39a843688532dec5a38a170852090a266cb79140613341214471940611c2279c7a5092a240a0f8c93903e1133644989390a2111c608882be88d704f4235446d8df61b4a22dc0d501c21bca213cdff107d10965bc8871157a17d40c9826e8847166c3e0884a87eb1eec0ab43a396da2a9c362882913f9001e00383ac865b28942f742239552288427a84cc831f26945884169831e05a4107420191ba23dc4d141bd8eb62d245fc412f823a154c5cc41238a0a29344e38a40823b212c34f40ff96f6102c291821c80131fa400440e396d602fc477404396d6164c0e482088013010c0048b9d0b41010e004852301c61ff45b2819d00860a140bc879d153e253c47e40e38e6e00245b287b100862e747148fcf0a8a29ec6d68ca11b6a22ec14287fd00ae37fc40481bb149e05e44a48ec701e619243d2845d14f22224386894f154a1fac088872103b6077c6cc85c312ae09143928f411096381c02c8b591716038c4e6895505da216458788750f520bea071cf170c9a3e444fc8ffd1f4e3c0c2e28de7044e3c8c3e98f3914022eac4b98ecf1f663af43328b1117ca384c22c8fc70fb62cc2021c45d16f1002639b828500ae0d640ce804306a200243f6811116f2037e39088488013010c1ac819d0e6e0a1402b83510fd600240718b7706d6002402183590e6e208c5b58b791656209440c887102221fac3f680570e422a54547822312ae17d44c18a6314c2116c23488d315ca175a00bc22901fe2ba2004cb79008604443f587ed06b21cdc02b8721152a2a3c4ab8009002e11bc2328201130605340de832d159d00263908b7902221fac00489cd12aa109c236857c801338a453d8ca10e6e36b46da88bb101225240dd83590f621c346cc87251bfe212c70380590c861fac08887ed0e42255c7a0804315022a54142819d00ae15b45bc85451e2e1ff45bb8f0306d60f3c7c88a6514ae115460e8ffd0e4e13840048de70fbe3b1c3e9816f16b219342e289f91e463ce450089730a9a277479a8f1f1e1604947678ebb1d7a3acc58884350f1e2612021c359033a1fb4142888d01be010c08e8833153e05e208ec45d16f1037e3f685a08087010c0a98b7680871fac08887210ffa0dac02185d3139a255417687b710ea0bec361899680870dac71487371b5a29ec6508db51176228c1ac87b10e1a3664392884b0a8e25243f581110fda1c844ab8f41017222347e7819d0a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x105c50684d306ea0ddc0e980ab0a6a28445078a0302022cfc26d8b6b175a026c0888ad51422136c5b582a30202105c42c8b0f09fa2a9402b84bd09d6171c0fe81a105f6162448e83fd00821a0404b8089087d02ae1e6801b09fa2ddc0e9817916d202ac27e8b7703a60f5c1b5817900ae126418c82010816104c20a86e70d062624109808500fa28f43908471033a0842055c2790816104c20a86e717261ce44758401050a0a8c5b58d250b0e16343908b6901561d6c5a3837d055902ae7148d110c621ec46d68db5119206ec27e8b7703a63f3c7c8836b0d2a3c0c6ff8aa51ffa379c78b829715aa2134402891f134e28ec2cb8f411b32233c05542979bce3ff476385451a2218c46da88c9037619241e78809129211747e78f911bfe2da414b8d990a92109c3e98b59113e171475e8c771e163c7c1688f41169626541564279911a13f40e9836b0d2a05e45528057032a0edc5a386010e32126c07982a316d6161c2c6872104cb082c489837d143e10f410dc8150d9108465d18b9484031c841b5809909c2139427e83b7168e065418c849903a61a541eb8179154a015c108836b0132138427284fd076e2d1c0ca83190932074c34a8aa5112e24ec5fb880302ca2eec646834d10e621dc4b082010426090a108c72d018e030c088891306fa10f45dd8c8d126a08060bc8b3f0412297c1ec8a6f088e1abc215821b0fea1ffc1b241d3882e28341db4027968e28343aa401b8036283c01381d304021ee43618243161e19fa100c37506ee0dac1bc8101167e100c5088b6909b62dac4468859082e2a942ab8201097a0dac1bc840306660dd41bb8b3f16d62c3c3a885c70ea607f417d81350e5200d417e81750b6e17043f285a684030de41b58b69017e08442c182fd05f6083c0b585c9000a09e20fec5c7125616e20e9c01b09aa105c19041479696044e4b0888e82031c345b6402789aa2ddc00d841715d5006e5528b6900ae006c587885916461c244d385c116da009c1b583790806051c0e9402796d2135400d8b0f0f162a9442c8b230d7e269c5b684db16d6223448c8d110c62366415086c10f622bcc42585470c0618e47148949056e204c05f8d270aa23c5c7fe8f9100ae15140898f4107a207f42058fcf10ae1e9439c88f714960d1c6d68ec7176219245ac8b8b0c9a27e41008b69017e0f5c1c28b8314a22aa443c80fd0202091c01383fc84033c042e28f231e7228044b985f31f76108420082a283fb135419041d3954a2234199885715722b0c47588f107fe26344c882fb027204ec09a8b73139613fc3bf87f5178d051e236840e82332c3c42c870913722494382871103d9044e5a58627111d006e5b484d5154a2ddc1b5891909ca13841e681fd1696074c0fe8b4b16d213545bb836b079a246427084e507ae015c28e801b017e22345ab8b83133e2f6408c811307fa091c0138aea803734945b484d516ee1d441b58695079a07f428e8fcf16963d0459d8b430f62344431886031bce030431c83d71e063c5c7fe8f910aa615142c8845d1726161c6d68fa711ee2ae46da8ec715d6232420984150f5637c452482971b3215242038b99056e19241e782010a3634f469d81330d3a006c0a3892f0cee0992100c8f71d8e2adc5ac85c505a23c7c78582010a623af20e9cb6b111a2e0c5ec856916962ddc02b871903a515a642b81790a9b0a8c20045319c522c4228ec36b064507f61e68aa500ae223438c849b033a15343a88b6909aa2ddc1b583cd154a0674088888d0e42126c38c891900ae208c5758413082a1b9c15681fd132a0d1c1e88b83155204641fe41fd954a2da426a8b7706d614745c988eb11e2161c575841508263c0c2a288f71d8e34443188de70182223438c870d046a1eac30186390aa60f343d88df11b3236b42a4840717320adc32483cf11ba2b0c22e8fa7033a0444390849b0dd23f3c48c84e109ca3ff47c880571a4a14c42f6882306d61a543a88aa50c4609644ca86a1108e25fc36889bd18be07f412186e701da1be2298cf410c8a006c1a587cf054a1b8475981e103be38a45ac8ebb02920d9c4fb85308a9b2dac48e451d89aa2ddc1b5832283a72da405f83d706d62c0c0cd848d07fa074c080817503821dda27bc31717c1136e3db8ade852f1fec3628c2f17e20a5a156c6d10486288c10986f90d420ab226acb471642283449a89431282090a266ca430d91079e51581e717e112fe0cd856888db0c7c35542d996d200f441187510dce10540f486a105b210a21d1cbfb15410ab610480310a6d076638288c704fe0ab413e415382a6001c00487fd00ae05e41ac846d065a092c30686190c2e184c2008b6b097a2b3c44683a3172612340d386e506920762236c359154a001c0bc84fd08da183430b861316d612f41518401159e223442b840b07462dfa236c153001228ca235c09d181a1efc2da44298f921a0a0a9c21d000e015c27e817902a6031c30686170c262dac1518b8d06b212f42008b93091a2ee420589988803015c3d2873901e50e8e300824282a7001c00487fd065a0e8c3ab875915b210044e68153082e102c5878aa5172621ac46e877316e603ec2ff41538eb6054a200c54507461d643ab8ad90eb63ff43fe8009065a001c0bc84fd1bfe08747d3805716ee3c0c1b583b9076e24647c88fcf082e104c20a8de70972) (q (ReplayFast.packedGroup 6 0x13f426e824b07fa1e04554414f80362da45a581350c46015c5bc811516ee0b64450858d0e4200e41b586e9166e09644ca814f144a2ca458c81bf14e1053e459887316a21ab449041419bfe081c5a887d31c521aac44f86a50d063af40008c8d058e1ab460a839b04163b1c63b8f1710e63c8c78589950bd207dc1bf86550bb6024c5608851071a3e4425a83a1133a3ff41b089851152199c39f4105980e2ffa078c14116d100e61b5862316d20f9401e8b4b144a19bc33980bf0d42265407882d5007219f40828103097a0f2c433806f08022a9442b413596d204545bb83e516f2006c02b8b6b02ce105c0a78b6916d602fc08a8b7706d604d45a5872f02ce28445078961082e22841f2803d16f2006c512805702220674542824313ce265429d89b3012614dc45c887905360a3c3508903025a0a1443983fd03c2061c604414f840e08140bc82a30e5e06740eb803507ba02fc5a8814f1811061e3c880a3087d059e5a588a116f21cbc5b58057033a2a9424d891c829f0b1c16e4115835e006c5b4814f022a1c8426d4115840a081c02b8b6b05462de40bc811503b6077c01a80e305fa059c1ee8683030d06be2878189912e2a945be80fb10b226e4386872f03b1061e60a820c829f27ec0a7418587b60bf41ea415d87b6277c35a41559b3219ac6d6414f924a074209eca95141a3f3c7fe83868277212c2cd857f1b3219ac6d641399a2215245b487d3113d04d61b58224822b1c6448840fd882610541ea40cb891a102c25f405f91ce23dc54e401b80362de402f845c815b108c70340ab8ea22d8202fc01b16f22da402b805f015604e409e813b1a7a370408a85890b0e032c688863116d2326469388bb16d63b1c5bc8e29015a279c0ae40ad88da03f4780855116f21d9c6cc80ad168e1b5a056cffd1f222de44388b69017e3d040cd80d501a607ec68882b5111a2aec1548eb28157006c02f8b79026a006c5b4805f030a02ac714815500ae2da40c2846d00362de402f80ab01fa2dac1b58b6907ae07fc0c5887110b22c3c2c6853f15be1af436f82150d7e14041368aaf05de0bec35b85e3015a10642398645038222444e086b90f6a2c945238558815b02b44c041358ece2db208ac135027a2164587814f0dee045420c841b18a21bb43c1896f119904566108aa5146a022446285150d7e04520a7c8591372053a0aac7b11d8e2de47c887671b3205540c5887110b22c3c2c6853f15be1af436f86bf0a0209b45568aaf160a0bec35b85d10bc6138c45688b70ac62b1c349818709fd05565b58d2703122da44098d1105423c045bc88710aa215147a08859161e0384072840302aa24b47fe84911d660ad20c4c57d16f1061e3e887b481fb2da45c180bf06e603f41fa8776815721645878b790dee0c5c0c383170dee015c5b1836b07ae10e406185210155061e0c38859161e105c20c841b18a2235c56b871b05f61adc4e785d106f5061e5528189062e21645878aa5146a1e3450187010a2a18ec2e086bf05f6174420185e31446055c23084e3125a272c4e280bb030d06263c6870116d60bec2e88460830b017c4dc8859161e006c49287110afa2de20bec549109505764458742829f04f409a8aa5112e234208ac11507d2182461c8b6a82031fec55886c503cd032e2518b6c80bf2ddc00d8b69019606bc0808b6916ee0dac06581af03e2124c3d283d700362de443880ad0bee053c00d81af16ee2da41b580cb03e2161c2c68b7707ae0dac0ff8b7910e21e9405685f700be28140c2818906f9017e5bc8b77015a313c2c3849507ae0dac1db81ff16f221c43d2888d140618ec23487010e8617d40ae8b5714a2178c53180c71302017c0be881d06da1ffc3f48226829f2dac05f82a316ae0f4421b845703ba2aa41f381fd18a904065b687fb15621b145448c890d8a2ac43fd836b03e21e941eb8b7910e207fc0808b7910e20f5c1b581ff0d8a2ac43fd814e82032dac5ab889109e6241c6278b79020228d44268ad483fb13d426f41f18832106c2318644835f06bc3868b6c829f313c056836b146a213456a8997156a1af42f4814f12fd06be02b8b6908da032c5bb836b00362de443881af00ae032c00d85910b0e2da45bb83d706d607c420c841b08de29220f8c19b0696077c0ed82450f6234443188dad1b6a23245b48b7707ae0dac0ff8b7910e238a47a085451e0602b425f8eb3140610941378865131e05ec399820f01e60a8c692805f018e23ec3968ec71f220ad43868d98835f2dac05f8adb06e603f43bb8abd015a15e439a85f682d32d1c24e80b714ad03f65b480bf07ae106c23981c101fa091a080cb79015a313c0b485f68143265405040cb80361c345b6805716d211b4390811116ee06bc1b584f716d6161c5bc8aa5140629944ca82bf019604020d7c72116f22af4501888b06d6279c43881bd03e2265415f874114b62b5410980cb08221b2c1db871d0b7e1672080ca1f041d02ae2398317092a08e4080819b055602ac1a541018e1a2db2055c47b035e2aa4510815709ea14f204bc479033612341a586b30d0206c40d98be8811304f43e5401b811202ac42c8b0f003605e45528b691646269c38485c10d7e2db4080840b012d04060bc84fd0a6a155c36787b709b6051c5b582f505461ad4200867b1725025e26d8b930a9a2daa044c01b09fa) (ReplayFast.packedGroup 6 0xf6c05f803501c60f2c43886a513ea0fdc3a08575124a11740cd80cb10b211cc23b84830e4e01041c082c311ae25dc0778aa30ad904ae0c4824312660bc208bc70d0e32076208ac6c1047e093a085ce291a2218c46da88c916d22e942138b0d14fa10bc2bf41039f763ef44ed885114e61a4a073c20516a21ef2059c37705fa219c35540398fa604cc2bf401d80722de43d8801b1a2218c4301805702221cbc3868721185606746d682351b3200342a486c1109618e42a3824f056e190c00e858709b62ddc781836b079e02cc7598ebb1602039c00d870d0e5e08d468886310d821ec46cc8dad0a92212c2a3824f001a1c8400e84db1e0602cc7598b011d7615143018639056e190c1e780390b0e06740888f411f4e2de402b80d91ffa09341258afb03ae0d447c88ec703be3f3c767836713c9039e6ff8bd502f238a46f387d301ce2de40bc8bd5111a2a9451284cf15fe2834300849b04c9039e7fe80e71e16040c7e7840b091a1b943938999193a1394270809682073d0478b81b881cf3acc37e85fb16223b1c2a5849915c102ce00d870d001a3444318872f046a1b043d88d991b5a152442585470c0618e412782b70c861c8400e84db1e060f3c5b4803916ee0dac0ce8c2b1e822de402b80cb1f9e379c71480b300721c8400e84db16f2006c3978b6916ee0f5c1b5819d0222015c06c824d17aa081c102824b0de22d4407e84dd113a075c24b8c15058e2aa41ca8680816737fc103820516a2227408b87bd00020c0c69280c704863c5c09c8ebd18ee0e6c78580b31ffa06e2059ca25096a2b04637401d80361c340068d110c621cbc11a86c10f6236646d685491096151c3018639049e0adc321819d18561c8408880391e822de45b4805716d6349c40980bf1e2e151400e8057003600e4088872f0e1a15144468aa51e2e2da45b588131a4e00346888631046a1b043d88d991b5a152442585470c0618e412782b70c861c847a08a25161e15443db82ed10b2090c2e380e70aa23c5c5b488130e1a00346888631046a1b043d88d991b5a152442585470c0618e412782b70c8606747a08b7901962c7c7e78ec71c52379c5ac89f717163af463b864d16263c8c059835d16a1039e759808903b23aec13f89a90ab61664326828b04fa232c48388db11c223544c28ec71d9e04944078f2301ce25444c385df03420cca073c7b704862234552870d1b3206746158b791e02100c785833301ce171c58787530fca0aea073cdff123a38a46f3849b057a04f200ecb771e062d8c1e78ec716b217147918655003a2da405f8b7714a22d4200eceb31d763b3c0928f0b183e2804167801d1e822de406c8ffd169a3f3c0dc401d9bfe24741518b4d1c52379c4a9856d1f9e14ac7fe801c81b32bfc1be8ba0816730ac3868b771e021edc785824318d23ff401380b2807304ac2c6858716d204545bb83d70f6203646ff801b1bce34445a586230e1a366451289bb1b5a15243e98f030c62180c15086c10c7200e475988090c82093c40683cf001a2c043518e2917aa3aec44b8aa516f2015c390819d166e26544de89b50da2090c0fb85e90bb6024c4288f171e461954073817916d2077c01b83fd10020a14151829d0f321012073c52d0a963ce458886fd1e163c7c79a82c9059e039c2058965152a313c10d40e79f4e3f3c0738aff141a200c374836481cf3ff42f98f9112e5036609585910b1a161c01c8545022a3c0c68886310c06006c5a586230e1a366415086c10c723acc2a9823f0c82093c40683cf001a2c045b48ebb112e2a945bb8fa716f21c840738d2502061e9424c8487092e123424d895310663b1c7e78a0f1ffa3b3c0928f0b1e4a1954050836b10a213f426e8f9109ca13846f3873f029225a44e880d8820704ac2c8801b03d2015c37840e7825616445b4811516ee0f5c00d8b4b03d2225c5bc80570de212345bc87a5106628945b4862310461a844a780e7144a042c0818879012607da073c3fd017e039a096cb6907ae042c0818879012626540fb86d1048504ae01c8eb3022a3c0c00d8d110c62180c5b48d27193222ec3608639025637fc404824f0c8220341e78e2916d60a8c5bc817916d2204c6938eb316961ec468880570e5e1c340ce8dad039e2d342b681d701e63664006852b1f9e254c0ef8ebb16021bf45b38ffd1e1618b479282450caa123c15c407596d62da403a83a317f9039e5b48b7707ae0dac29d809301ce14da095c039112e2a94088872f0e1a1c84095862514b612f4426808904fe1664145827d118e232c4d588d504cd04ae0ce87210e5e04445b5811516ee2d2c5bc801b144a2da402b899507ae0dac05f88470da2082c109853b012604d45b48879025a04ac5bb8b79144a0a6c350828507fa07846048791012a028c3ae84af087d04d629b80310d06039c1fe824a81cf2da443c812d02562ddc5bc81e103b606cc604899b07ce061a01ccb79003600e423e840b0b2a0c2c18886a480733f3c08a8f03003604d4311870d001a2da45668591046a344431886c10f6236646d685491096151c1278643079e16342c388a116ee0f947d38b79144a015c390836b1bce00e4692814100362de408a8b77114204d42c685910e42067401c836b1696188c5b483e5007a289402b882305b21a840a78a0d097a179c20281f7012614dc07383b10296))) (q (ReplayFast.packedGroup 6 0x2bbc14640bb85920af462b82a3017e0c5c05d801b04f219ec17e809d00f60cbc06bc9f513e607fc06e811e81770c5c18e86e51122094415e82c910b2315c0cd8b0f017e2de4246817909fa2a9429a834d081a2664439815702a2035c201806901760a8c035882f1202049c4fa89f3143902ee371895d028a0ccc2d6890105fa02ea128c2c9017e0f6c18682d1057e2de40c9888d157a21c412888f885931c345b6425193ce094215ecb77057a2de40c9804f043b0f5c1b584f7043a07fc4388abd11f10af602782c903362ddc0bc848d057a0a8c1b584f705ba0f5c1b581ff09fa102c05f8719123a015c17386e5065e3212173ca53037a119c00c8bdc85bb0dac0b4840b03360a8c05f8aeb0e4e1b94270880b17b21c6442242d18196013a164c70d16d90af65bb804f02a30af41eb836b03fe05445bc819310e22af41ad4151857a0f5c1b582c9043a07fc05f848d08160d1c0bc8c4f02a22db40b482d1057a0f5c1b581ff05920874246840b189e05445b6816903361d4415180bf15a62bac39386e509c2202c5ec871910890b461e883c10bb2138438c8c9082a31d443fd86c515620544277806909e20cec5e0890085930af421a82c901961c345b642c996f2064c34742c393261744201837b125a25ba15fc6f71842106c5de42bd862e0f5c61c8c130b450876448888b16ad06d637b8317184210645cf41879e063c2c0da8f1f01a60b4206bc18701ae191c2e541b59e4619544fc8f031f4e3c2c48a8c1f1e3e2cc4500885d129905460a886510369006e10e801a82fb102c501849505c20c54220885b02f906be0d784450f090aee02b80f2855b1c8c15642b99e4a195460f8a010cae3ff47c889730732379c4ee87d312361f8215ac9bf00e50ab64ca86d104150aae5b685710e550a5e02a82a316f20a5c154c17905ed0a5e6168b79052205e427e8499032e08141ec429196f21a0c6468208851f0dcc47a4157854613f40bc819b091a20b4352809b013a0f640ab894485172ddc4cc82cb0726129425b838885132ddc7808f0b18d109fe57d802900a21a9213dc9a1148109e610283f484df2dac311827a84db2d2c3fc8721132909ae02381d684cf18643fc8939127a090a126c61310fd00ce27e81790d4a2e9c04880290d0600cc5d1424b9b5a0af42958e131c2a039c29c87db03f508fe7638fcf1dba1d0c29c8fa70e7d08ce24c819d15c108960288a4e84231c8c5458b36840714fc3db8242840318343918bae83e32da442882e70e0507ae567836b111a30741a081db8f42240443987d8839313ec144417196f212645b583f3177632340bc81c9039e05c459f8c0483b3274c4b541bf8e420bb43d341b5877608ca0d7c7850896052207dc8a901f506860cd86af144221120c9c00700d1040e2fc826b0205063e7598ec70a8a182a0c4cebb1295061e643849e82fb29a451f4177916222dc51f406b921e2434035818c812f2cf404b416988f60f9a0b3c8111bfd05663a888230d41055e104847302b2055a0aecb690c1a038427c402190b629a40da401f8c520e5c40740198042007c00c8b69017e316a0a7c643022e0f3c41e414b882a05aa0a0c1171e4618aa09ec8bd05421b042a3876f1b5a05f209aca2314e104ae76385450ccd045e7638b590111044647f85f50be2064c455410b9d7a3b3c0f541018a8a199a07dc9f712d103de3d28b9281df2ddc1a58b5d0c79039e70a80f71c25038e06980d503f502de00d804e811315142e240698036013e5bd875b0a21010675e818e803b0e4c31e401b80361c345b6401b80362da402b801d0082081c10280b703360c6c24a804f008202dc24a801b0636066c1028207003a280c5b4805706320bf414886a50ec6228460e817715661cbc1a581b3036204645bb83d705821a0410b80690de6216c044404f809e0c6417e829116d61a942a18c1d02ee0fb41f88ab308f6038c00088590a7e163436f40e396ee0f5c16080cd04720d2a066cb7714422aa4340808b073a0e2a05bc45d003902ce5348ad6812f26f44b54041803a280c22a87b100362894688863116d2015c7638207040a38a46f380c100823d0405b85870b1a300c2c88dad1b6a23243d582c51292025c05b858d0082006c1028207003a2af45b48057007a039c4ef80b30dda033414880e30e422952071cb770662038c35640cd88ba007204bceb3154a1174446854515c6203433d846d05222e2c35282fd183a025c3908a54812f2ddc78187770b8a031c05f8d25019a3aec76781251e163c9460f865514020b3c0b487431ffa1c9c48384e509c23e44080845b131e25cc6cc865f13ee25a43f089dd1f323ed47e388410a163f0c7d78fa5193a309c04b40e3911a243c52240cd944a003408587fb14e102de020801b040a081c00e8b6916d6057405f845d0eee19ec5bb86b507be2a9442c839f01f6223408b404180360814103801d157a280c5128b6900ae2d2c450804116ee080c0888721016e188c351836b0522307431d8699166e1b1c37740b78082006c00e8b7716961c840888abd04062a944508205040e280c5b4805716d619ec1b58291017e21c460e8635132a0afc3a087970de6177c2df8bde808300742dd812b003a16ec020858d019a02dc1214041803a2af4450852f16d200f4587870d003608141038a0300ae2dac15189df0166) (q (ReplayFast.packedGroup 6 0x1a6c3198b310a5a053a0abcb7902f2013c28f851916ee0dac1eb803f017e0a8c1b98035064e248c56e8683051603343408bfd081a04861f7809b18fa0482086c7a517b903f6027836b07ae03f401f80bf05460dcc5c183d116ae00d41fb886706122d4410a814501321c645548173021a20b439180d88233366411a81090542208408c8d2681773c0c40683cf1d8e3aec76780ba81af1c346cc88bd0c063b1c7a08005009e2ddc1b583d71e062de401f87b11f9e2a942a2888d17261e945628dad046a1b0431c80d7023e13f40bc8e29004a2dac69289f30e4a212c2a38949056e19241e781571a4a1c94002804f007e38a45bc817909fa3d045bb836b1e061ec47e780ff01563ff43a78f911bce020c0318117028a3acc75d894b1e2e061a0abcdff084e045c0ab86e7032a26640ed8de7120e24343e98a1916223af463b815b168e1804390872304c9056e7fe8f911e2e061a0abcdff16d627cc002804f007e38a45bc817909fa047c4468b7706d60f5c3d88fcf0e9e020c0ab8601033a1c84391824314460df41d385e90ec2158443c8ba3050a05420abcec71e06045c5bc8f4116ee3e9c7fe81451f22379c7598ebb0f26252c7dd8fbd1e16113c53a8a190571054602e8c0a828b0dac1eb830f01fa071a012cb7902f213f4151837317062d5c0798083004a04343528683105a03fc19041278e4a18dc2a44119971e344207fcba10e421c8c1be40d78e1a366445e800517262b1411a86c11b5a1e942a28ec71e82013c5bb836b07ae3c0c5bc803f0f623f3c57f8695001a05e460e82071c521b9c20980fd0d06379c162874f167e3acc01287ab0c92247475d80f30de2093c1e78d2512960e6c11d8dff0e4a3c2c70982b8815702fc06380ab18c61ff405b40bb9e06045c0c385450249029e5b585ed088501ae1b58b4716962d8c025cb79018a1b9c64681c6807f1c345b6401b9d660622002c0050a46013a007c24b0e7d0016027800f000a105c00d8859161e2a9451d86bf00d61bdc5b5853f0832106c20582fd0dda2de401f850f036900fe01f8431023100fe5b1896f05862b640f2401b8036013a016c79f0ed5006e0358b6b001e102c5bc819317a5001602780bb092a0c5c0538b7707ae003c20b806b16d6006c20c841b06d6262437683c5079605140de83ed07e200b40cd831902d211cc352822300fa091c04f844309961584142879b0096094c00289c7154a116c25389c1038100b60358b6b16ee02ec18b800f0832106c3768989014e125420b8b6d0ff61b144938ab104d203fc0d28051005a00fc1b485b118620d2c0f1893d143e035a07fcb6d08e6084c36940d78556083a05dc0a70176006c02740bb80d6029c5e98b6a814f003c5bc840b009d003e0358b6b001e14fc05385150485029e007806b16d614fc5bc848d014e1bdc027834d191a21cc3528535017628343d340bb809e1a9429a853f01fe08543918bca814f02ec5bc848d154a0b44007806b01ae013c446834d10e610344948859161e1b8c05380690b9e127a06bc06b16d605445bd400f801e035c3ad8aff168e245c4a189410485035e007887100d62ddc5bd836b001e2a945018c4f08b6006c06b87570eb21de456c8b6b13e62af448283330bc6055a06bc06b16ee2dec1b580d7001e02ec5528319024e280c5328c4f08b6006c5b5863b140622345b589f3157a2414485890d12120ccc2f1844302c62c9c3ff81830d262c5c0e6415782c226020a2c623102d049e5bd817d038d035e0358b7b001e006c5e98b6a801f003c02740a796d627cc04e83330bc605841af4037968220ac2ea400f96f212341a6887302f213f44cc840d16ee0dac05d8169189e066c55283b907ae01ac5b5800f16f212341a6887316ee13f42068c4f0176066c55283b902f201ac5b58891062e1b9418f831d15d627cc300812701ae0a743fa87ff0ffa01a404e81f9121a24241b28145006e188404380a716f22ddc3728a0d15d5029e515821b14e607d4415815a801f1f7423c81510632323428181c70d4a283404c84e102ae1ff4053800f0b82062c4fa89eb0791062e5bb836b07ae28ac51d8a771072216c426824316ee250c2f4861d0ec2261c216838c814f2de4281836b02d20f5c0a986ed03821c641e580a70341055e0cd8b47091a1c8438c872301b209fc0d0875f087105465bc811f091a0d344398a8f02a1054e18c829082a327cc1ad414596d627cc5bc848d069a21cc40d894312fd00de1eb858f0cf2085451582d7006e0632093cb6b13e60c7418f86e516ee0dac5bc848d07ae170435f85ad144619ec3768213048e082c04f858d0982158463180dd850a00ca06bcb6b01ba01a42c68587074e035a06ec4ef0c022dac4f9809d121a241c27881e70fae285412d8885144629aa06bc67903cd02ee3868b6c813b27cc480406b80d6013a03dc7c3192a127a035c0bf05460af4164806b18ae3144205819308e6027403d8b79082e035c05d82bf111a1d1c5528118817721c455e835a80d701ac164801b043a02ec62b82bd031609e455e82fd0a26150c336824280d702ec12882bd059221645878b79091a05e427e8aa5069a10344cc88730dc6047c5528179091a216415180bf111a037403581cf07e601545628afd0af62ee410b871480d70d6c4808a8700d62b5a08fc15300d103764fa89e70c6a) (ReplayFast.packedGroup 6 0x19c759818f010a288c4f988110e1a05646888a851b3231942a4879f00b23aec4a58f0b011e3ff4792865516ee307c4c58aa10a5a3cd478b8f1e811f34947c880fa810b0074615888d0ea2284450780850ffa229c5198a850486209400487a10b863172042c005003a283461587191b5a379c140803f0f6226bc6da88c91be2019c7598b6b1026349c7818e290f5625240c785451d8e0b1432483cf1ffa3d047e78d1112f6018c75d894b1e163c9460f865513161f844b489f70e1a3662033cf030a8a3b1c00e8417000a28345bb8de7009e00fc7148c2b0e3236b414087b1135e36d446482c50c920f3c3d589491be21d447fe8a11141e3d041eb8fcf00ce288c41185ed13e6204409a870d02b207a468884a11b3231942a4868500b2015c05b85190a3e020c6928f1702b5019e00e8b79009e00fc61587190ea228445078b6b010a229c27e81790546223401a8acf07a60dac55287fd0bde1e740ce87210e46089c4ab80930b8612f4121849b0002248c5d186a503ba0784340809b04c63034118838b00ce09d4192832909ca2d5c5ec8408810b001400e8a0d16d600fc4098d271e0615147638de71c5230ac38c8dad05021ec44d78db511920b1432483cf0f5625246f88ffd1e823f3c688897b00c6045c3868d9913ee3af463b8f0b1e2e06e2041c03d16f205e427e8b7706d60f5c1518565154206442b681d717fa10fc554808f0c7901ae1b5874f002a0512017cb790826323200ec02f00d62de424c803f063200140278b7706d60f5c00e84fd154a223441a84d7033a30a404180c30dce054c6168a59040a05ac014820d067a0cd419b833f054a09742a1834b0a3229b4066408396f205e424c8b7706d60f5c5b185190a3e020c5bc817909fa126418c8b7706d60f5c1898339066e1a941a58a590d06021403e8ba30d01020e1e383ed06860cf457d834b08760a7c11b80cc803b020c017806b000a1c345b589f316f212640278b7706d60f5c01f8751104617b40538005009e2ddc01780d70a3e1464041806b16f2126401f876f154a0072053c72318fa2a94446883500be1c8446f8c63014e067430387e50002213417588cb03e61db413e851713b2275c58584fd02f230a451f81e7031a17042d985ad067a0cdc5d9401d96ee0dac1eb805f18c6067406383fb07da0d0c1a580cd1552007206bc04f06d60f5c055872c810700bc0358b79007e013c5bb836b186a2bd40e7406b809e2ddc41d806a81033c0c08b81b91e161514092402f96f205e4002804f09fa035c28f85190a4a2ddc1b583d7007e2a944468b9309ae126c390819d0e4603640408b6b13e600bc3ad8aff098a132430080910486288c14285e90fe20992017c03f0f620364002804f01ae38a4292870d111a2a9426b82351b3236b45bb83d706d6146428f8b9316f2126c0ce80811a4a1c9421388bd0d82220c4a48dff1e06151476380b90c920f3c7a08fcf1ffa020c002804f01ae38a4292870d1b3222f44468aa509ae08d436080d9110625246ff8f030a8a3b1c05c8649079e36b401f819d17262b0c3748b79093605e427e851f0a323d043d88fcf02422dac6928725084e045c7c8815703b2379c3e9802f0dce26640b08b111d7a31dc7858f17037100be002804f01ae14943868d99111a2a9426b8dad007e146428f8b9316f2126c0ce80d9024234943928dff0f623f3c7a08ec71c52151478180b90c920f3c45e82350d82220c4a484271bce1f4c5b581171f22055c0ec86e901de2dac3068005009e14940ec89f3007e2234552819d17262b0c3748b79093605e427e830f0d5600bc02b868b02d2130c04386890d0e1a343f38353160e1332077c5190a3e2de40bc8525111a2a9424d87b11c5208d46cc8dad02423494392842716d627cc7818545017219241e78b7706d60f5c0b98413098612a43418033010a01f42da828502c603ba0b9cb6b158622345bc8aa5093605e427e8f411e06266478b81b91e16042c0b08b1081073acc0c78ebb12963c2c7928c1f0caa262c3f089691f220f0c7dd8fbd089e29d450c8b110fa6379a040cb7902f213f45bb82a306e62474491804d00661a0c0418c270fb22f740668081072905a64468aa5081a076c48688b508a5058e04f85a882c30ecc1f18a1882af3c0c3d88de702ae04e47098e1508b23af463b87db1e162cc41e141579a223c0c5bc81391d7a31dc7858f25183e0f0c32a898b1f763ef43f0844f035e04aa090cb7902f213f45bb836b07ae0a8c1b98035064e248c0198add0d06020c60a82c7041a0e5406640d99e0615147638005009e035c292870d111a2a9426b80b90c920f3c6d68723007e06743908b790936366428f85191e821ec47e780d9024e3ff40908005009e035c71485250e1a366445e888d154a135c11a86c1007e1ec46d681271096151c4a487210e4603647fe8f030a8a3b1c05c8649079e06745bc849b17263d047e7815716d6349463e8d111bce1b8478b815a824304845b58d2518fa34447c880fb9e0638a46cc88bd046a1b0442585471292063c7598dad16f2379c3708ebb12963c2c7928c1f078619544c58fbb1f7a1f8453a844f01f504865bc8179009e13f45bb836b07ae00fc05f82a306e62474491804d0d0610344cc8bdd18120484066415b9f223c0c08b8ec71f4e06e4785810b13ee34f469d8133179a)))) (q (q (ReplayFast.packedGroup 6 0x279c1eb8081011601743918a85077a2cdc08f88ae8103013c00e800f008e283c20b862301020ef408f806681030014027803f003a2d2c0078b77008e283c20b803d0c460f5c03380810b1a0a140534081941e105c3118719009e2ddc1b5806700ae047c2c688890a32147c25e8681072607dc165886080ef00fc04183bd0155011e00e80470eb20102023cb79009e0204373807702f213f400e8b4b16ee0f5c01f804701160172023c04f16f2020420a86e7008e00fc01e801d001e2d2c5bb80850ebe0e94354842900ae023a042c005009e2de40408077007e003c0bc84fd003a2ddc1b583d7010a066405d87a5172502ee38c81d50d022e8c04981f7008102165bc841316961c644508b7706d60f5c38f8033154a126a02ecb0909021d7c02e4081803a02043ac80408103011c01f801d001e188c002804f01020ef408f808f01090206002804f007e011c00e800f16f22ddc1eb8179007a188c5a5808100820a140fb85e90d42024c074408f8c46279c14285610bd20102042cb7902f2020203bc005003a2d2c023803f007a003c3118b7902f2013c27e89e716ee0f5c0ac81e904de096402b811f01e20b641de80f70db60412023c03f007a0074007862316f205e4002804f09fa2d2c38c88a113ce2ddc1eb80bf05460dcc01a80190d0602145078083011e011c01e858d0ce6029a023c0470f4a125c12188f903ee21cc04982d5087e21e414d8190808f03cc4cc8047021e01dc5fe40a7897a1a8416a81f6810700f43118b4b0ea21c8c0ac84bd05aa14ea007c01d1696099c007404b8c321c8c136400f9a4e328401f87b1003a00145a587191b5a36d446486c116ee013c5b58373054602fc7148b7902f213f44508ec707ae3c0c7d38d11003225ec115884b0a8e25240418eb3031e2a9440683cf001e3c0c002801d009e00fc688822b1c52349c65087b10e3236b46da88c90d8225ec42585471292020c759880d079e063c5bb8b6b003202fc4098b7909fa0dac1eb8fa71f9e1d445c282e31ffa36645d88ebb12963c2c7928655014e012c6f389f712d23e4439f40a7954a2de40bc8b4b0e3222845c9804109360c9c312853b033a024c5d18c0e801f37fc2138ebb12963c2c79286550136283c0478de71f22003a04dcb79093606740798bdd009a1a0a041c005009e00fc00e871916ee2dac00c8035010a283c5088961000a013c01f8b7707ae007438c8b6b017e006401a8085141e0dcc5bc8683054605e41b5806700ae047c44480f30a32147c1d78bc9038a30241c9808301b62b2a047c7590485003e5068ffd1a22204c71487191f9e0b8c0258d99001d02165bb80850f4a2e4a042c37316f21a0c151817909fa1c7c5ee40819726010420080cf00cf22844f38b4b03b622e44d9893d0485012e7de892f145228b409480ea80831c84156401d809e2ddc1b58b79007e007420b8a0d141e010406180c500ce13f401781530d4a2cfc2d683570b82012c3fe82e88097010401f80670472007420b8a0d16ee2de40278bbb0466031401786a501862cfc0a9816b041a0dac02584990a3e13f41ab85ad14b20f5c040833f0695020604581ab155206b409f4067808202fc5b580c7003a2ddc5bc89f300ce020420b804f06d620ec59d8b43023e31840f540818ffa283c446808480cf019c6ff8041017e3494650801d000a28346f380c11d8e2dac7148ffd1e823c0c7d3803f0f623f3c688808100ce010405f8d251942180c00e8417000a28345bb8b791bce030431c8b6b13e638a40628ffd1e82013c1b5803f0f623f3c41d8a831522047c39381c711f23e4427284e1145e218c1a686ad090e125c75981490f3e0acc149898511922e9408a8f170175020611c8dad1b6a232416287ab1be225247c8870d1b321c9409c80631d7a045c3218b5918ee156c7858f25183e309432a898b1f763ef43d987e114ea258c4c78a190255019e78180411c52001401f87b1017e2dac63e8d11009e02ac29280c70ea229c43fd8d99027a252400e8a0d1bce04646f8870f1b5a049c0318ffd0172190c1e78f411f9e349478b815a8083007420b804f16ee0dac1eb804114b20cf419b83c68083019c6f3803f010230ac11c8dad050238a43d8809b007e2b3400e8005141a019c6f3808118563d0478b808f047236b41408e291bfe3ff45bb87b11f9e344400c86311b6a232444189490081026e6928ca11b6a23244418949003a28445078a23111a026c3fe808481373c0c01f87b1003a00145068de7047236b46508db5119237c4714870d1b321c940318acd1d8e151432483cf1ffa3d047e78d111e2e056a042c723097a2b542e185d5150a20ac0048084811f1ff45088a0f1446223439184bd15aa170c2ea8a850ce620ac042cc5d0f41010611c8dad1a2218c46da88c91be23e447148ec71e063e9c2a28649079e1c346cc8549008102060338c2b159a3c5c7c8801d000a28346f38d271942030401f8e291bfe3b1c7fe8f411e063e9c3d88fcf0a8a1c643248dad079e36d446488831be225243868d990e4a018c3e980811d9e3af45888e131c2a039c58684590109010603180811d9e01047098e1501ce2c34042c7db02de2cc40a740679d8e30ac002801d141a3ff45088a0f1e823c0c01f87b11f9e22342a287191b5a38a44d78de71b6a0a0446487ab1be20b144a48649079e) (q (ReplayFast.packedGroup 6 0x2fc615804f16f205e427e8ec707b600f400780471bce0064002804f007e38a431887b119322324360888312922dac01a8b7905521a0c01e82a3102608ac693817909fa002c3db8b0f1f9e2a9444685450e3219246d6809b12f6283450884271ffa051c5ac8f4117160674386872304862f746cc8ad505da171c05889f70656042c75e8241003e1a04165817e8033379c0278b7909fa05e45b580bf05460f6c01f803d001e011c1548c2b154a223400c8719141a026a00cc005009e2dac78b800b0aa215147638c2b1a2200fc11586491c5218c43d88c9911921b04007888312921c646d6897b084e2d645c5864d16f20aa405f88131a4e1edc7e7801d111a1c645528035054602fc5bc817909fa1edc00c806b01362844089401d9e021714791870d0e4236640a389f70039011e02986eb00c10076085801c808318c464c88c916d6204c693813b0aa638a4568806306de05544bd400f800a003c7638c2b1a2200fc1158b6b007a002c58783db0ea2009c2a080bf011a07ec3248e290c621ec464c88c90d82204c693813b0a8e25246f38ffd0aa23f3c01887191e8236b44bd806316b22e2c0208c2b111a1c6401f800b006a013c5bc84fd004e02fc552851f17d60a8c0bc837300321a0c04d8a110e1a06743918bdd05da121c0588381051e08145e240419e021714327870d1b3227dc0858f0b1e4a0a22007cb6b007e00f40058b0f07b61d442a080bf011a01a45b5803f006a0a8c05f8b7902f2013c27e800b111a00c41998b5b001e0bfc3d081db032e1e944fa8b9b17b900767fe8b791e820074144403193f6010200eca5106120512007c413082a0612005c04f007e00745a5800b06322de40078031052e2dac3908200806300fc63e871916d6073a007c031141e003c3ac8242801f00c45088a0f141a105c00e8b4b0e322284007862316f2002c24c803f0632013c5bb836b009600c45088a0f082e00745a58719001e188c5bc800b09322ddc1eb803f009e208c2f6815903d2153c4718047007e12645a587190c4607a441185ed0a9e056418c804f06d602fc00c8aa1181e1c8c121812d0426306c10487a30581011e6318259016e0ef436d8669008d012e27e802f046629645dd86a5038e0cfc1de8a4f050a0e9435087230486238c59b81f7041a0974076404797760832018c01d00621d640204031803a00145a58719001e188c4f58b790016126401f8319009e2ddc1b583d70062011c0178aa50082017c2f4819d01ba1582023c0051696188c6318aa500bd00c600e80051696003c31189eb007e002c18c8b7707ae013c14b8159154a010402f81f70126012a007c01d001e28445078961007e002c5b580bf009e105c18c82970ea201541f98b7909322d2c5bb836b07ae1c6401888e300ea0b7c3918243132a084c2f5859d108e024c62180a3012a05d421f84a50c3d00c638f803e805710540b8400f800a013c01f800b06322dac14b875116ee01541f980bf16f2126400e8b4b06d60f5c4f38719001e1c7c01f400f91c62e4c02088ed0426189449e85eb0b3a1a0c03a809305be028c03c843e8017001400e8b4b009e3c0c7d38b79007e1ec47e78ec713ce228438c8dad001613f40bc8e29001e188c0238eb304ce025c2a28d110c6236d446486c10c720acc32483cf0062105c5068a0f1ffa1c346f38d990f5615244a486e1031e3aec4a58f0b1e4a19540158a250eb21d4456a894f1bfe163432c8f910f4a2b0c63681db133234940438907143222a415781030e7d00ae0188a11141e105c00e88a11696099c0078623009e2de427e89e716ee0dac1eb803f00ba0a14151829f054a1d7c3508723150a090c4ca81f70bd2287c04985610b3e2d7c08f82190a320ef401586690fe6083411b875d087d01767818047000a013c01f8e29003a22845a582671a2218c43d887191b5a36d446486c10062105c5bc8a0d1bce1eac4a4818f0a8a3b1c759800b0c720acc32483cf001e1c346cc85490dc23aec4a58f0b1e4a19547fe817913ce01746ff87d300ce00c40028a0d1bce00745a587191b5a011c1338d11001e188c01f870d1b3215243d8805d1bfe1f4c3518f031c5218c46da88c90d821eac4a4818f0a8a3b1c759800b0c720acc32483cf0dc23aec4a58f0b1e4a19547fe80971f4e3f3c485890d120e261458889690c5a01dc49e8a1f10a23e4439f40779c52344431887b11b5a36d446486c1141a379c3d589491ffa3f3c4a78ac30cee3c5c0a0406783b6015c2c3840111121da40ef898506ce2c447c8823e80bb0014027803f1696188c3518a11141e025c55287191142279c5bb836b07ae1c8c0ac8a71014212f44ca8a8503ee20c42c0879f01261e243c3876b1486012c02b811f11120ef40ee88790a3e0784054885b1471012e2f688230c4609bc05f8b9080632a9400e88a11696099c007862316f205e402784fd0e322ddc1b583d7007e010424d82130eb207dc0ce80931746012c373868310f200c429b829d02b21d7c0a8404b800a00745a588a10dd22a94390800f0c462e4c10889b51586025c02780410eb21a8c5c38b07127a287c5bc849b0fb205944398a73009622c42aa83328097159c2c386c8808f0074025801d001e188c0278047082e283c02e8ad50b1a019a02ecb77003a013c01f800f008e01dc5088b791696188c0bc84fd1142) (ReplayFast.packedGroup 6 0x22346878b690ea20eec39d881111ca0ccc6938f41165a27e403d88551e16142400d857f00b501b638687211b321524213801b1e161c8c03e80771e820ac403d4029954a22345b487fd139a1edc35888590e0e08a464a8ad50f52141a012c02516e22dd43588b690ffa27340148b6d0ae611345b6857300da2aac067820a805300a45bc802516e22dd43588b690ffa0372014cb6916e22dd40128719039e2dac306853f0051037642c8b0f16d227342e98aa50a2a072c5018a3f175224ac505402990b22c3c5b489cd0ba62a9401480dd14761c2435f82fb15b225b450d856b05d900a65b4856f02861212012cb750e322da45b7802500522dc207bc4e103f900a60148b74804b00945bb80f716ea2dbc5b582a3034e1fbc291831706d62fb41ac80b501f61c8403e8b6881f7072421c8b531552106439340f796d22dd405a80f7004e012a07bcb6916e200945bb8b750a460dac1918bd1062e03dc5ba8b6916de001c05a87fd034e2de431d8359154a280c4ea89d313922bb45ab89f50d160eb40bb8a3f109a090c56a8a8f0b8610ac0a682f902f631e42af879a81ef2dc45ba815d16d200942918b7717a20dac1918b79154a280c53287030de6083c4e38505084903c62ee8b6c811f223455f4025804a2dd2023c68315d50096012871916dd00965b8802516d200a63868b6d0e3e1c8c390837d0e321d6c5528a0d15fe24d44ad89130a0a2de424c81cf02f22b845b5860d074e305c12180291666213416f8047147d0096047802506b1023e38c8b6e804b11745b48b791f223e9c3d88d0f0c62379c06680c11f9e3c0c5b88eb30e3e1c3438c87210e46323c6cc82351b5a2dac6928ae7004a1eac308804b080e19041438f41025e3aec580880d1352156c07489f9102237fc0478f0b04e238a4295408f80ee280458d866100d2087c0308529011e3c5c78f40ef8c5a03b64f089ef0cc201a410f80610a523e4404740eb8c5a311a03bc52700ed03a678b807481bf2f0c039403196ee24a401840dd939a283c508820b15b231aa012cb6916d618446928d0f1be2002c01240db96f23e9422a824881b3343c69280c70c09035e0ef826a80831c8c02040cf912a0d52066c0c100d5029668780a516d1031e687893716d102965b58d250c220292062c0030b15023e7e38455011d030e7638100817f01e433084551f4d02ee318847e816f228c441402d93e600b2055c09d16d502a65bd893b168a285c2d24085810a0a82053cfcf0a51028e285808081430d9c296829481373e443d7408180ce020204bcf9100f502463d28ac5012102565bc817909fa10344cc8b3480f73c5c7d38f1f00ee280458d866100f6023e7d38b791f8e3f247dd8fbd0f663ebc228886c811b209432d408b8c321c8c13640858f823202041c061043d01ee034807a8103018414c400b82121f04005407d8c32255a03dc2990a52018203cc9730cbd01de7928f3a80eb3c8c329406b8c0618e2034cffd0c5d019e7fe83ea80c33ff40e1403380662de202fc4e904f501761198b6e8097183c5d74049882e1dc2023c5050601010e25d8b74808330ac06f403f8eb2093201bc03716e900f65278b6e8063117c5bb402b860a0b92013c72116e900961c18b6a803f12c45ba401d9086045a00cc0090f41003e3d284e680170a4c4644005800a117400782030015003e446804f0016003c01f801d0a4a00643db85d30ffa090c3ac892b0c2609342f7887512e200244ba835b12022b0c62e401d8016007429f801f001e1edc4528024803b007c027800f16d602fc00e4025841608a200fc0b50016009c0058005001e16140278acf06d60f5c05a8859154a2c3c01f801f004a284425e880700f500964cf8b930f4a0092013cb6b0e42295200fc00b001e161407e8b78803b2244567889714a1003e0058b0f16f200fc002804f001e0c6424c8179005e1a9400c853f003a2fac013894f0e421c8c1768b7909fa1c8c1218c29150a06fc00f886f00fa1a0a00ec04f0016003c01f80190a7e00ac00e803f009e003c01380188057226c56c84bd0d7e16f200ec01d0016013c01f800f0032143c5b182c3063200bc3528859154a2de424c8b0f00620f7c383802b082e103429a86e3177d00c6005804f007e003c00c850f0a7e0c645bc872d125a0ddc3418a5910e6221c121402b8e1207b200cc02f06322de45b580190085009e005853f007e013c0178b79161e030c37386ed167e296410a85ad10e617043918243097a0bb4427888714fe28ea00ec00b009e00fc007803d060a0074390872314a9007e121884f0e4612f43d38a93187500760178b7916d600645b58593008606644ff4019817e00aa007c00b0f6e003c29f8242801f379c0058551001e15147638c2b1a220014027803f045619247598e290c621ec464c88c90d82223438c8dad12f6212c2a3894915c62e2c00c84271d76252c00f864f16d62de41548dff154a0a8c05f88131a4e05e427e87b71f9e1c343908723048636640a382ed0b8e092c7a0855d1e1a3c946348ffd141a012404d40199bce00140058c2b001e00c47a080271ffa15147638d11007e08ac3248eb31c5218c43d88c9911921b0438c8dad12f6212c2a3894915c62e2c5b588131a4e15447e780411d76252c00f864f0e1a36644e88b8912d23c347928c68801f344401f8b6b0546))) (q (q (ReplayFast.packedGroup 6 0x2dd45a38025099e13245b48b710ffa024c008888d144a30743e28a790e421c8c453820b08020df451b85c317be0e444be81da805f2da40128b7516e21ff40478b6f01262de40bc8bd500222234372835916de07bc4398b79091a102c291819b193a2acc567836b04c22f7402b8217066600bc0554093850a0a8c4af832c811f2dd40278b7080f722344858ab90f4101b65a5806c805f00bc06f406f9406102c60e8a2a80bf173443d405596de36b4047402f91160ad2008c011002e2dd2010cb6f16f20894148401796e21ac45b487fd0ba627340128a2510b2072c587801680232dd438c8b7506b22dbc5b48025144a2dd45b887fd00422e7402a801108ba2dbc5bc803d00a2013c01786a480ab0a8c4af842a80432dd438c8b7506b200445ba8021039e11745bc4021804a2dc45bb801116d22dd40108b6b0ffa289430685ef050a015422e8b7880ab0814103836b16de126401e805105221a943418a030aee0b8442d8441183a02ca010cb75009e2dc2008cb7506b22da45b88b750ffa02645bb8025144a148c5e885ef050a00440108b7516961c8c036402181262dbc010805500de1bd2010cb6916ea00945b8836b062e148c3fe8a2517a217bc1428b6f03361fbc03d80fa80232da45b88b750ffa00945128b770132148c5e885ef050a2a5418b836b1c523c0c7598d0f0c622dac6928611192e057400f8827105637fc5b78dad17e62f5410382050f62066c00580c7016e379c213811d02da3e440dd80b50c0a3aec580880d048a07c41e780e9013a3d044fc805f16de066c20581a302f2207c4228c1d005e0044170848b036606c4010405f9f4a197402f8aff183a11cc02886f5047a384c58886fd1e1601dc5008b1b1f8e028c06d8f9913c23c5c78f40938e322dd202fcb71154a2de4532802516d21ff4512845b068a01ac04985c313aa274c4e4805e813b2dd40138b4b009502665b8804f16e9025e4f78661012e0206034852901022e74041409781363f22047c7b109d901f603b80e914020b3c04b402596e200940278b7480b7016c04e407b96de0154151849518ce2db40e7819b01e62de4219817b142e21c455e85f080e73eec497841f166501c65b480d301ca2cba035c15d187900b60ae802c80bf2a945bc8a65000e02d403584b3103a0eb451f805f109a1d32035cb57157a1d2a012c02518562dd2026caa5187e2da2012c025009a2dc40788b68809b01345ba8b71004a01c40268b7116ea2da45b78063004a01aa038cb7901a21d6c57f8c731286245a035c7c518e5018e3ad861312860e9c4d6870b16d6027c5d64025804a1c645ba4031900e01c2012c04d004a2de40688b7116ea1d6c57f89171286090a012cb6f00c6066c0268b7116ea2da401280e101aa2dbc246875b0ffa2bfc3e28aa50d86217c6248807033e24fc30b8898804b018c2058b6f02f212340cd804d0a462da40128b7516e2119c018836b01ee0264272807316e201340358b7480e701cc2058b6f033622340bc8b690ffa18340ae89f300b600b460b840106763212039cb6b169a0a9c5d68c91020e314a035caff0f8a2e844a18b9680c72dbc5b88b75009a2da4012806316f22c7403540638eb61f1450680630e461c8412188a706fa1c2c60b809f04ad01ae4468b690ffa2de4003813110e2023c55e8a1702210066455801880c72bfc07f405b96d2241c19984a718e900c65bb85d3006101365ba8719004a3b1c2a2805b1c523acc687863116de36b404286c100d60acc32480731e060f3c5b48b750a46018c1d487b116e21c8c0368f41111a3f3c5f58f9108ba2a943d98b791f4e01ec36187fd0ea21ee44088b6b00fa2dbc20b84150826126c2c9871f123a013416d820880fb2f14622407b816e25240c780e913f21974034821f00c214a47e38b1b140201dc785801b084e15243868d9880e72dc45ba8029961e00a2031cb750e46018a036c02700f9018e0128ec70a8a016c7148eb31a1e18c45b78dad010a1b0403582b30c922dc45ba85230e42018c5b486b1161e216464a822c80c73c0c1e78b6906b21ec422e8fa716f22b3c7c88fcf17d601f47a080630a462234552872116de11745bc817916d20d645f585190a3e105c254849b0e3e01b40ae8b6b123a013434183bb055101b65b787fd066601cc59689d510b621341c7806515aa229c2158af103a9018e5e28de71be21eac4a4818f01d227e403680d301ca05741dd85970a1226146938dff0afe181478b806316221df400d896914023c2c077406d8a462a943fe84b909122234390835908ba0ccc0398b2d1392213456a88a704161c7c174842b0b8628c42fe8a9d18b2024202dc7491a1e18c45b78dad010a1b040358b6916e23e4402d8b75004a15147638eb3111a2a941ac87b100da3c0c03d8871157a1154501870d0e461c845328d9900fa15247a0884b0a8e190432483cf01422b3c50340a19f4a001c5e987a116d6349c48689851bce101c5cc818f01d227e432e83ab1bfe1f4c78b8ab700363c2c03b8f1f14022c6c7e380a301b602847cc81370a6603aa03dcb7116d22b3c02d8b79140d01b6587802880b700947e78b750a8a3b1c5b88eb31a1e18c45b48f91159e1c6422e835906d62dbc6d68b790f62021434a86c11bce01ac6f887ab0c8219240148f03079e38a44a4818f01d201b47148de7154a) (ReplayFast.packedGroup 6 0x3c0148b79001a1c345b68b710ffa1d6c57f8b4702f22834450893b13ce18642d7819d076a1ba440189b3136e0d940d482270e8a170c2e080190b5a1fda009c35d002a2d440cb814b0b6e2ccc01685c102be0834179801280632dc40078b75168e2c84506893512862504121402595f22c5457b400196ea1c645b78b6900522dc45bc800f09922dd403181790ffa1d6c006802f07a6131426384ad0072000457f8b75174225041214001855200045ba892903a1000600084c7095a08544f180f8800311d400c80010cea0f7459f82cd12ce1a5a00cc24316e90056433835c801f003c38c8b74801f2dd4007802f00522de40068b6f002a2d2c1ae830f004a00bc5bc800d001e2dd400a8b4b00520d74184830f06d6006434181c6804b0aa45a8804680332dc45b4802f001a003c5ba801516961d44014835d06120c3c1b587fd01921a945b7802916f200c200ac02916d200bc1b58b6f16ea2dc43fe800f16f200341e98039002a1d4400c8303004a1264182804302ea1cc200cc04916e22da4006802f07a600a41b5800f006600645ab8b50809301245b6401596f22dbc01482a9001a00bc5ba800f16d200d402386a50116005201ccb750e1a2db200ccb7500321d445b787fd004e186445089e707c218545fa8723048600244ca84bd05a621a41b181f91366216c4e189b718b22e1c1138b190cc608c2019c02916de2de40068035005e003c023802f00522de45b4836b16de2dc45ba87510ffa0324018c4fd08d5003e007871916e9003e007802b8e1a2dd2007cb6d0e3e2dbc007802916e22de40e78179054613f4154802f06d62dd4006852307a600d4341802b16f200a45b782a916da003401a86830e461c8438f8179054613f45b487fd005e1edc2e982ed0486229c3e3822717be09dc04f8bdd105a0b1c058402b911a00ac3d2809117ba00cc2558053189500ae5ba8b690ffa00344a786130eb2170c2f780090f4222fc45c85e0801f00340178b69005214945b88b7516de0f4c64b836b16da2de438f800f060612641f98305005630dc474828506e2143401c8bb4801f343c6d68b6d1b321524014852516e22da45ba87510a461b840268de70e3e1ff402f8fcf192e349c0078b7501162da2007cf41111a3c5c7638e291a1e18c45b78dad010a1b045b687b11b3215244258547129202e43218f03079e2de401880e916ea3e9c1518179005a013c122852d15ba15b4486800e809f1df450082cf01da3c7c785810b13ee04cc598865d01023f1c7c88b1a809b1c8c05740498e1a2dd201ccb6f09320f840ce83bd050a23cc6074031822e073a00ccb43003100be5b88acf16d100a60148b70805b035c5b74029809e2dd2012c00d04aa2da2011cfbb1f7a1ecc53a858a803737fc139820d00722c4200bcfbb1f7a1ecc0398a750189002e00580ba80233eec7de807f089e29d450c80c2801b005c5ba8011001a148c22e401796ea00340128a25005900365ba8719004a00446878631002e148c2648fa716de36b4042800c803327c4046401796ea013c5b8401196ea005c22e8010802f004400c801716d22dc45ba801b159221c407080d50daa012438b8acf0d86299c1b5806f183a2d5440386bc80372dbc5b4802516e22dd400b80190022081c3fe8a2501262dbc1d4819b157a223443880e101aa006c567846508e601240118c3280232dd438c801080371ff45678aa506d6307454a87de80233e9c01280191a1e18c400b8b7516e22da45b78dad010a0044012801716d22dc45ba8a25005d0046018800d96d200945b8801116ea022c7a08fcf0a8a3b1c7148eb31a1e18c46f380cd0566192400b811515c62e2c7c880290f663c0c0c780e913f219740408fc71636280403b8f0b00361c34006403196f2102c3fe8a25159e2a941b58c1d152a1f7a017c7fd0d862bfc3918030805b01b45bd401996ea013c5b84017805e2da45b88acf002e0d645ba4017802e2dd422e8b6f16d22dd400c8b7b06d6148c012802d16e2001c0268b6b002e1b9455e888d0022005c4388b6916e22dd43fe8025144a0d6c3d0851313ce0ccc1df8180809b00445e98016805b2da45ba8b6f0336005c5b88a03154a29940168057001202f2016c88d00aa2dac5b7819b091a05e4491801916f6148c5b8836b004a102c60e86e501420d2200ccb6f00322da4012805b09a213245ba86e508ce005c55e802d16d62d5c4ea8b71026228943fe8aff00e2013200cc01716ea04c45b48b710ffa0044012888d157a2d1c1968019157d00b60088b7516e22234016406d968e048a02dcb75009e2dc202ac011002e21c45b48b7116ea1ff4306805a802f005c38c8b74805f1c645ba401796ea0d645b48b71159e02645b787b1005e3f3c00885451d8e00940478e291d66343c3188de7019a0acc3248dad010a03043d5824f15c62e2c7d38b7516e22da47c880171e06063c074807d173a1c8c036870d1e82366400689f900363c2c03b8a011636025c05f80eb010225a47e38fbb1f7a29d44b18509143227dc5888d2702ce015203ec01116de343c3188dad010a00940478de701821eac1278b75002e3c0c0c78099005e3f3c5b485451d8e38a475980cd056619245718b8b0e1a003400d8f0b0e4601b47a0807c81432da45b88b750ffa0094512861900e2239204cc08f06d600bc5b78b7902f2)) (q (ReplayFast.packedGroup 6 0x438c8b6e80032dc4000800516e900065ba800316f61d6c02080008007000c5678b6880070024008800f001a10d40018009001a001c065870d16d9001e0078009001a0c341b5852307a608bc000887116d2001c00588f915360022008c0110e322dd2008c001015200445b78b75001e0024000800d16d21a3c0658006802301545b6400f96ea003c5b48acf000200440068009002610d45b5863b0a4625644fa8b6917a22dbc3fe8a0306b2032c003868b154a299400b800116d2299c5308014802f28fc461884d118231c4121401594c6234c035401396d22b3c38c80110012148c004801116de005c00683070836106401380130e462da400a804a8027004c5b5401780aa2db200aca990011004e1b58b3880232dd45bd875b00820002007c71916e9002e55e80008013000422e8b7480072da45b5860d0e260112000cb79000200a45ba800d00062dbc065870d16d9000e38c8b7480032dd438c804d1a1e2da40008b6b0c22349400586311c5206ec360888312922dbc6ff8dad018e014c01480151bce004c36e864316e22dd43fe860d065a00244158a25003e016c0078f4116f23e9c00b8ec716b200b4001800116d628945b487fd0ba61edc07a86b10c11000e7818003003a14940158d991f2200644fc85450f5a008403b80110091000e02d8b7516e2005400b8ec71a1e18c45b4800116d61844692800b0d8201344418e2912922dbc6ff8dad018e014c6f380130dba3c0c00e800f16f23e445ac89f30376190c3fe860d065a00247a08fa7003227e401787b1004a3eec7de87b300461144227816f0006038c00d8f17006900be5ba870d16d900b60008b6b13e63b1c5b487fd0c1a1f3458880e709b20574446807b0ce20d4a012c05f0cba2c440168e131c2a039c14c87db03f6011a00bc02900ae2da200acb6916e22b3c0008b6b16d22dd43068017050a27cc37f81b710a22dc43fe85ef0eb22dbc0268d0f0c22349400586311c5206ec3608883129237fc6d680c700a600943d880590c86003c02d8f4100523e9c7c880150a4a00ac6cc82430a561edc0178f0300622dd45b88b690ffa00045b5860d002e0a142f787590052016c00a82430f6e3c0c68786310c22349400586c1009a220c714894916de37fc6d680c700a600943d8805900563664295802f0a4a2de40078f9113e61bfc0db88510376190c7a08fa7001a0d3c02e80210a9600e46f340319d8e1f344d88020802b2de4007802900b60dac0268f9100022dac5b48b750c1a005c14289f30dfe06dc4288b7116de343c3088d25001618c471481bb0d82220c4a48dff1b5a031c02980250f6201643218f4102f213f47d3800d03a6271c6f38013136200cc017801516f21f34763849912b22a9419e804e802b046c02f8f030aa200544fc865d005a0a6403080311636280478b877c806714ac5888d99185e2612010c11b0f5a006403b8032802f2da45b88acf16d201345b7802916e22de45d3809f16ea005c01f87b70485005e5b7802500022da45b58b7116ea18345bc81790ffa3c0c00b8009080217bc3ac894e802f016c7a08b79001e00a400b804d1f22343c0008d2516d22dac3088b6f1bfe36b406380531c5200943d880590c62002c3608883129200ac6cc852b005e02240dd8643001a2dd4306817909fa097c599852500423b1c3e6801913f227cc7d380870d121a1c0118361008500865bc8b6f02f213f424c8305007a01740288343012a1a0c01d8a96802f2da45b88acf1a1e18c45b4800116d61844692800b0d8201344418e2912922dbc6ff8dad018e014c01287b100b200dc6cc852b13e600a45bc8ba7013e06ec321800f16e22dd4306805b1e8213f47d3800d06d60f4c1db8f91082a005c0108ec70f9a017c781803f0f6e08a4358820a80bf00bc044801913f21974016829900c200c458d8a0100ee15143d640378e1a2dd2012cb750e1a2db2007cb7516d22dc43fe800116d618345bc8b6f02f200a427e800d074e1d6c5a38c170bca003c2ea8a5d04862db4004837d033a009426884cf096a015c4f987b708ea21a45bb87e311f20f4c032810c804b28345ba8b4716e21d6c5b487fd00022dac306800f14ba0df40128b6f074e090c2ea8009006e007c0268c1715fe2de40bc802909fa2e9c04f89f308ea1b6422480870dd22e1c4408689164e18fc110401796de05e47dd8017083a0aea010cb7916de05e427e802100761cb202dcb6900022dac5ba87230139015e3fe8b6f040a081c386809300422db202ac70d16e9014e00580ac809f086c21d40199e2e0062023c7ad00c201dc023404d96d200045b58c9716e100d601785c50efa280416787cd0f5a3c7c4f089ef0cc200b401a8298806727e45008032809328040758048808719743d6802d00ee010a024c9ef0cc200b410f803580c2026c01a40439402010c10f404792f200c2019cb1b00f200cc018808280872c6c018806080730a1c4fb8ebd050500d67e480a680673f1c03340319f8e029a017cebd135100b67e780688033192c03a40158c96193a009c0d90149003e3908b74800300bc0148b7900022da4007800d086a2dc4205873d16de0fe424684bf16d90006000871916e900065bc803116de05e41518029055200340178b69001e0f4c1b584fd00022dd43868b6d006a1a0c5b8875b0ffa004c5ba8b690062) (ReplayFast.packedGroup 0 0x16ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8200080a000000008000000000000000010084000000490000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8200080a000000008000000000000000010084000000490000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8200080a000000008000000000000000010084000000490000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 58, 86, 91, 100, 171, 205, 207, 215, 229, 235] 0x8200080a000000008000000000000000010084000000490000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
