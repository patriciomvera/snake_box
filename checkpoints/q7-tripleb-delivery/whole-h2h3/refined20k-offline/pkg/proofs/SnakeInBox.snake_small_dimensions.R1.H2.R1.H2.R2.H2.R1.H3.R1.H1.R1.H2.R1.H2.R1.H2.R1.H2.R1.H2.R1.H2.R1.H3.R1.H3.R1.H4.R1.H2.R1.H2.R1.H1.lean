import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45b899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdd5b324a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1181e9)) (.fork (leaf 0x1722644a889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc0d7a2f2)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x6b056)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x12d82a)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d239462865)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14c691520))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe75c738c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x122814)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x1035ff260)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe2dbe24e)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xc7d8830e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x19222424809)) (.fork (leaf 0x1762dc598a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x12f8ae)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2644b893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb7d68236)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xee5d53a8)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x10aa13) (leaf 0x124818)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x152874))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x10960b264)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2444788b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d44c839) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1111f5)) (.fork (leaf 0x1c22844e891) (leaf 0x143856))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb836e)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xc4581300)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfb5ef25c)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c718a7)) (.fork (leaf 0x16a25449815) (leaf 0x138840))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11a804)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xeadce252)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e2844f88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x123816)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc53837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04406)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16224447889) (leaf 0x13683c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x128820)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x10f1ed)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcbd9031e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x420740c815)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1005f93f0)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbcd722e2)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xf25dd256)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12589a)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x154878))) (.fork (.fork (leaf 0x13623445883) (leaf 0x133836)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x116a2b)) (.fork (leaf 0x10f18d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45a839) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdedb624c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc2d7e23c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x610a212422843084)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xf8dea25a)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da39452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1161a7) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1298a2)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd1d9c244)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xda19416825)) (.fork (leaf 0x17e2e45b897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x131832)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x11518f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba354668c5)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x10e1a5) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe3dc024e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc9d8c240)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xff5f725e)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb9d6c236)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1021c434851) (leaf 0xf05d9256)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd8daa248)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x153876))) (.fork (.fork (leaf 0x15226444809) (leaf 0x10a60d264)) (leaf 0x3b83f0700dd1b43506605c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xe0dba372)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1762744d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xc658523e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x1762d459893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfc5f13e0)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb5d64234)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d22c454889) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xecdd2254)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd55a3246)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2dc53837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x10760740c)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 13 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xe65c5388)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a26c4681d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcdd94242)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1025fd260)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13225c4a889) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d88a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf61dc39863) (leaf 0xf45e1258)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdc5b124a)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15587a))) (.fork (.fork (leaf 0x15626c45883) (leaf 0x10ce12422)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12681c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1722844c889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11e80c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x79072)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0xf7de825a)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1111a7) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe7dc838e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd0d9a244)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x103e00260)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11018f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe35bf24e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x120810)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xfedf625e)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb8d6a236)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12b826)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e638c69873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10218428821) (leaf 0xd7da8248)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x15224444809) (leaf 0x109e0c264)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e821) (leaf 0x144681286))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe05b9370)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762744d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11f80e)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfbdf025c)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb4d62234)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x10ea1b)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12a824)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd45a1246)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2dc53897) (leaf 0x151872))) (.fork (.fork (leaf 0x2022043c841) (leaf 0x106e06262)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca38c52865)) (.fork (leaf 0x14224446889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1da3ac668cb)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe5dc4250)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1161ed)) (.fork (leaf 0x1ba2744d895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x121892)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x106a0b) (leaf 0x1308b0)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c64869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5702e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x12c8a8)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xdbdb024a)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x10c611266)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x11518d) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722d454839) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b736c)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c658ab)) (.fork (leaf 0x13e2744d893) (leaf 0x13c848))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc357f2fc)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc56831) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12e8ac)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb2d5e2ba)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x15229c52889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xe9dcc252)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4b88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd259d338)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b837) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x105603262)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x12223c46889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1be35c678c7)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1111f7)) (.fork (leaf 0x1161a5) (leaf 0x148689510))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xe45c124e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x10d19b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcad8e240)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722d459895) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xffdf825e)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbbd702de)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf61d439863) (leaf 0xf15db256)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd9dac248)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x10ae0e264)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1f62f45d89b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12789e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762744d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc758723e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459833) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfcdf23e2)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb6d66234)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10616f) (leaf 0xeddd4254)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e26c4781f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd5da4346)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1328b4)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3a472865)) (.fork (leaf 0x13625449883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1d239c728e3)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xe6dc638a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xced96242)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x102dfe260)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1101e9)) (.fork (leaf 0x1b22644b889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x6604c)) (.fork (leaf 0x1da2b45282d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xf55e3258)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdcdb224a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x10d613424)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc4c839) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdd5b3364)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b22644a889) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc157b2f4)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x73066)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xf75e725a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc738e3)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x10d1a7) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc8250)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x122894)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1035ff3fc)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 23 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe2dbe37a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc8589310)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc59893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xfe5f525e)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb8569236)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xeedd63aa)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x124898)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1528f4))) (.fork (.fork (leaf 0x13224444809) (leaf 0x10960b414)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 2 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a839) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227448821) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe05b924c)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xc4d82302)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11620c05803)) (.fork (leaf 0x16e2d459893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfb5ef3dc)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb4561234)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d22a453889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xeb5cf252)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x114a27)) (.fork (leaf 0x14227c4781f) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x123896)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2022043c871) (leaf 0x106605262)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 5 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a224447889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1a233c668cb)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1288a0)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1121ed)) (.fork (leaf 0x13a26c4a88d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121812)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x130830)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbd5732e4)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12c828)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda19431845) (leaf 0xdb5af24a)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a899) (leaf 0x1548f8))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1338b6)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8d9)) (.fork (leaf 0x11218d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e899) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdf5b724c)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc357f23c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b866))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xf95eb25a)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea39462865)) (.fork (leaf 0x16a2744a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb255d2b8)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1171a7) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xe95cb252)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c336)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x15a29416825)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x150870))) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x1318b2)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d639c71863)) (.fork (leaf 0x11718f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1111a5) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe3dc037e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xca58d240)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xff5f73ec)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xba56d236)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xf0dda256)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd95ab248)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19226444809) (leaf 0x10a60d418)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15629c51883) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12781e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc6d8623e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14c868))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfcdf225c)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744a815) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb6565234)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22e454889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xed5d3254)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be27c4d897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd5da4246)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x132834)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xe6dc6250)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xce595242)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1021e434859) (leaf 0x1025fd3f8)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10e1e9)) (.fork (leaf 0x1422644b889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbf57723a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45288d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xf4de2258)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x142854))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdc5b1360)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45b899) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x10d613266)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x134838))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45a899) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12689c)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11e88c)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xf85e925a)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da39462865)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1131a7) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x129822)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd159b244)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e003fe)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x11218f) (leaf 0x114621440))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f63cc5d8b3)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x144858))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xe35bf37c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x120890)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xfedf63ea)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb956b236)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x12b8a6)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd85a9248)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x19224444809) (leaf 0x109e0c416)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x10e1b9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e821) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe0dba24c)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62744d893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11f88e)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14620c11803)) (.fork (leaf 0x1762d4598a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfbdf03de)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb5563234)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x110a1f)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12a8a4)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e2844f81f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd4da2246)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x107607262)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(bitC h 27 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16224446889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5250)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1181ed)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcd593242)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x101dfc260)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c54869)) (.fork (leaf 0x115197) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11d80a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5a034)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xf3de0258)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xdbdb035e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a839) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19623c45883) (leaf 0x10ce12266)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x202384688a1)) (.fork (leaf 0x13e2444788b) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10e1f5)) (.fork (leaf 0x1822844e891) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdfdb824c)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d638c6586b)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc3d802fe)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xfadee25c)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb355f2bc)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xea5cd252)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de39c678af)) (.fork (leaf 0x1be2844f897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd2d9e33a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc53897) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x105e04262)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224447889) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x112a23)) (.fork (leaf 0x1171a5) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe45c1380)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x10e1ed)) (.fork (leaf 0x1422744d895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcb58f240)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xffdf83ee)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbc5712e0)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x87)) (.fork (leaf 0x1762bc5582b) (leaf 0x149862))) (.fork (.fork (leaf 0xf61d439833) (leaf 0xf1ddc256)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12581a)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x10ae0e41a)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe25bd24e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc758730c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1e62d459893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12f82e)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e2644b893) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11b806)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc568ab) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10a16f) (leaf 0xee5d5254)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xd65a5348)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda19426845)) (.fork (leaf 0x16e29c4b837) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x108e0a264)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 14 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d2394628a5)) (.fork (leaf 0x13625c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc728e3)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe75c7250)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcf597242)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x102dfe3fa)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1161e9)) (.fork (leaf 0x1422644a889) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc05792f0)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x6a054)) (.fork (leaf 0x1da2b44682d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xf5de4258)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f89d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdcdb2362)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc54839) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x10de14266)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc22e897e87ff2604353879887f31e84518879e82bf057c4ba43f78c0a0fba1fac719145e1c721f9c8fd120209ca1f8c82d105e081a1f7c7290e46082a1f6c4c312e10fae1d9892912f10f8e3d483e287d30b0c15483e784d209ac10243e5837e1e041f1c7ad04150f86263897087bf021c0cb43dd81da03bc10443db921623f41cc43d992362602130c73f0e86081a0dfc97f0efa06fc3c0425d84c20974102426584ce099410243d7848a092c10443d59c26388a171c2e318d50f4e1718c68879f0b8c63343cd85c631921e5c2e318c508ce1198b7e879308cc5be43bd84662dea1ddc23316f10ee61198b76849f093c5b843b7849e2dba1d5c24f16d90e3e1278b6a870b093c5b4426f84de2d4a1bfc26f16a10dde1378b4e86e709bc5a6436d84de2d2a1b4c00b16850d9e14f8aea86cb0a7c5744363853e2b9a1b0c29f15c90cf61388ac885230a4455c433b85222ada14bc29715550a8e14b8aa884a32a6c151825115190cd61518a88865f25ac349432b92d6149a193c96f08e90c664b78420861325ac20241e392da078a181c98312360bf6354885485f70aec15442f1841e113c3a4844285cb038c4b942e398be0004630415b82b625d208dc96d0232046a150c8311066081a013c21f004e089a14ccac115860a1e22d897684fb11c44c0426f968e08445a4424f96ca2d9c08cc1190a7a260a08cc975023225e429f898284772d544e58b5684672dcc10a8b74846312744bd40db96662cc458289c5160d035e58d80d71639002e0058b2d16362c74084800b05360a7c59680db15b62bac57e800b053e09c459680db165e2c4c58a8b05160e2be457482e315b1042657789c315e1036e58e8b1b15a226e4569400b85ca036c14f8aed05362b7c14c8acf05222afc08482330476093c13782310016388470f8a4e8017002c52e4231846229aa137c27d14e9093e1378a828477093c549423384662a8a084c2871561036e14f829b04e20a4414b8b0116062bbc5788aeb15b62b745688ad315962ae455580db04a208ec5458a8d150e29ec0848a7881b72a6c54a8a9701b60a82172c29f053609c458b8b19160a2c1c1688afd15d62b74171cac9158226d456142d1960e2c1457789bf15e10a8e1518a77041a29e2151c23b14f50a8626c8972853f2b841098ae2853709c414c8acc84e30a6c14f827104a208ec54e8a9f152e2a2c5468a8714f6041c53c429f852e2ab214dc29115750a6614c8297050e2aba14cc29115790a5e5528003154d0a46559820f15690a1e1198271154108ce12782331521093e137824f150109be13e826f14e509f613e82871c3e387452642878016296a13ec23114d109c61198251151d08ce127823314fd093e137824f14e109be13782711c3a386c525427180162962137c23114cd0946119823b14f908ce127823314dd093e12782511c36386452442518016295a127c23114c908ee1198a6d0476093c70b8e151489093e0058a52847708c45304233846608ec70c8e17148d08ee0058a548467298c118c96d14bd002e4b48a50801300244fe800a845b00244fd800a845700244fc800a843700244fb800a842f00244f9800a800f00244ed800a800b00144d08006842b00144cf8006842700144ce8006800700144cd8006800300044cc8002842300044cb8002841f00044ca8002841b00044c98002841725bc4b5898c841325b44b4898a840f25ac4b78988840b25a44b689868407002c4b280088403258400541ff92be002a0fec95d001507ee4ac800a83f324e400541f79266002a0fac931001507ce46c800a83e3235c00541ef91aa002a0f6c80f001507ae406800a83d3202c00541e78d76001a0efc6b9000d071635b800683871ad400341bf8d66001a0dec6b1000d06e63578006836719d400141a38cd2002a0cac6670015064e332800a831f156c003418d8ab2001a0c5c557000d061e2aa80068303154c003417f8aa2001a0bbc54f000d05d62a6800682e7146c00141718a32000a0acc489000d055e242800682ab11fc003415388fa001a0a8c47b000d053e21f8002828310ec00341358872001a095c435000d04a62198006824f10c40034125885e001a091c42d000d04861fc8002823f0fd4001411387e6000a084c3f10005041e1f78002820b001c1f680048203001c1f5800481fb001c1f4800481bb001c1f3800481b3001c1f2800481a7001c1f18004818b000c1f080008187000c1ef8000817f000c1ee80008177000c1ed80008173000c1ec8000816f000c1eb8000816b0f2400440b387720022058c3b70011026e1b3800881330d94004409786c6002204ac3610011024e0f98004812307c4002408f83de0012046c1ed0009022e0f5800480ef07a4002407383ce0012038c129000901be093800480db0494002406b82460012034c1210009019608f800480c7026c00240618132001202fc0970009017604a800480b7024c00240598122001202bc08f0009012e0468004808b022c002404380e60002020c06b000100f60348000805b0194002402980c60012013c05f0009009602d800480470164002402180ae001200fc02100010076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a2e116895a8cf71e7c4c046778f32260233ac8eb130919ce47789848ce300244b1466f91ce26122ddc5bb12ed1876478898489eb23b44c244f391d22612070c0e112e5037e06f897287270e4c4c244ef89ea25ca1fcc3f913010f46107844286ef13bc4b9436389e625ca14bc00907a10426088817502e20caa051c37701462cec59e8b331662036c08480a31676036c5988b33167a140c58e8b2116160a5c577823115e104264b880f516362c84585829715de02a457840a38c3a0d8c58e8b1b02120d8c58d866f0c3a028c14b8b0d15e60d842d6829906760a8c2ff8335150a269c543466f86c62c6c30e8971160e2c2c051829682132c145858109052d028e57780a315e119b669384f91a5119a64bd8a1b0c5d199e05680ab040919964b8863708b20fb232cc975022a059c0b2465792e606d402680de8b1b2ecc2c68bb481cb03944b94653805208222ffc5ff15310d8e1b18b2487530ea46f3463f8752379230ec363164d0a6614c8ac48b5b16b456a461b807200b4110461992ee115c307c9770be616fa305c8bb112e07c438d46079b8223146e1460599a6093466a4603980e17dc60446019a4e1ebc694408b843e022c11045e584ba0afc15745e1800a08222b8cc450376310a2b4cc15182e301c6048bfb13b22fca265ccd30e563352257c5e112f1107615389bd05610da64b880cb137603221b2c8d113050cf611389a50445015602a841d12e5058e0b1897485b723dc47a899085a71eac3d3899085a307641d3830c853f0ad416982b085370d5c098833e837725ec14d81bb0ca625d214dc65712e50a1616c82db12e609c623784ee84df0a143d7897e849f15d42bb8206847715c42b48206846725dc2e18a150b7d035e28e85ba81ab25e429a85f10bc902be3a48747040d002e11d86010466093c1488b6304de0d9419e800b04e20a6c14f8b4316622d1457782d101aa2bc45778b3316622b0456180af095e25c206acac915ba035c5788aef16662cc45688ad301aa132c4b940d795d62b645748aff1626035c594433d867a2be41b480db161d0d961b480db06ca2c4c595800b168918062bc8b8a84772e745cd860104762e32300c29116be0edc1e4837f8af22e22148c37f0c020d8c595829106ca2c52300cb4106c62c9458d8b1d167e2ccc4e38b3086c70a445888b0f05a20a5e1288af48523094419e8afa84a30d8c300860305220a5c2ff82508c070a6456346018b5a2b5a2ffc5ff12e62a5420e8a968bff2a5402a8a968bd731440038c528bbf32340028c8e88e711cc4b98d5705be3562239cd5708e6356221fcdb7069a36e21d4c43f1bc60ea46f0443f887e26122eece03045a38121b3ce0b001238321b2c33d15fe0d9c2d6829b15b50cf61b285dd05320cf22eec5ad15b10a66560897715860a6403f89708af32e042bc897a8b73260463f86ab1901065e0cb89788b6f25e429d86490bd116c64ba816b008e057a2d6cad101122b4a289cb311666144c286820a8b4f33346708ce319a6335466389eb197d16461058583842608222c0c3a911ba0e6a2bfc5f30be20fba228c44b089e11444b8897f074e0afc0e882728adf1cb42b7457d88a6171218dcd9b063636722b7c7330415156e161855a8ac7046404485df032d156e36a82a88aab1554303842c8ab31dec4bf45578b7225da2aac60b0c1e0fba2a9c25b04a608222a8c03904b608820cfc19f12f10e5e1cb89848a9f261448d882511cd153640e881f040d147e4b984f30a3e152e27e820a8a8b089c0138315061a0244036820880e701cc104453f8c6e18ec4b8803b019914f635487a28a5b1b4c36c8206883f02844b94055883e01544ba452785de0bb4102452588e625ca291c97f0f0228ac3c1451f92e613cc0a884ee8a371df44bf441993021e8c20c87988a1f143c28889908a3321a4432886310ce082c284850b1321145e6cd886b1b3914563de87bf041506a660381a91811141e28a85171321141622684be88031d7c200443f9bc2378c21f88ff12fd13e63dd87b5041513de4e6816089e318044c844ed90da21c44c844df8862239a26ec79d1301135e4148827040d13565dc8bce899f1fec3e444c7940213e2262c98112361d5c261c6a709771e8c504879c81cf039c4b944b98f0a25fa25bc6a9119e101a25ac7a314161e82259c6a7040d12b6190898e89572164517885c893b372c10d8dcc8833054c20c44939b36367443a88770415116e4c086a91236116a074c973036a03a2246c0e912e5122610586890f09038e4b989b701c5121e4758a2711e109f615589ed054d0226044827d12e5121667b8d0c8907358c10b8d6488f337b423c448193de0e6223fc5eb12f111f6173839288f725ec24d89510c5d08ae1158df688f308ac6fa4441888225fa23ac86510c62642239c805130111c642d898288bb1234221445b88621e6221bc925086d110613b89e104f110fe6f083ad1bc510f63db8990845737c41158df2887727c415744398b5616a410344378a761782218c759086110d64a289628867260c412830288631d5c103416582ca25d2217c157030e082a216c7250e4e2642213c6a30e290c4e18889e1062510864c087a114761e6a20cc1e70415068660381a11811101e38b8a330e290f961f2897e880b260c1f8830288031d741034089811225e4239898080ff) (ReplayFast.packedGroup 6 0x225a2fec1f5132105360a389c9029917e61f785fd0bf115ae2b58567040d12ae2558982904720ac4c148218442277c11247c592fe113c484897f0d1e1f123e9c20b07de1a7c38f47cb8f961f4c23a4819902e2064103481f92fe115c2df81590d59118e23185f3102311fc50b85e6836f205c0db480f90ce21a41054547850e25c227bc1bb0c5d0cbe4ba84f702bd06de3428448836306c40db898e83b725fc0ed88ad065e151c45a480d839a1aba405c02f014e04bc348480982f605e4102480780661fa2402c1d10d5d200632386310c5d1fbe0d7862e8fdb073c102810d05d605e40a2c1170d29050e0a189cf02891fae0b3816b04111fa60ec834b043d1f9e01c816b029100c6018813b0d211f7e24f83d08bf310b42fc83ee8f8f1a8c37d47c592fe1f3c28d47bf8abe25ea3decd011a391eee6808d168f5f336467747078676330a380ccaf1985177e6578cc88ae315c42ef4697981a308233ccc0d184d198e2d68bf68cb72f845fb461797c22ff22bcc579179d0db61b68baa8bff2e445d545eb86da2e922dccb9117490f2e1c7870119b50e3e19d85eb19890cee2dc833b071e0f2c63a45b98b7232c219dc5dd0676196c61c45dd8b9617fc61145cb8b8e177460745c78b5a172c5fc45ad8b5a171c5f145ad8af216b45e8459f80021a9438f86e50cf115e61dc857917750ee61b683b9174d0db61c2836d172500ae106804f0055164612d87310e76094c2c8445d8eb2112c107859f08d61172297c6630a5d10ae331842a88ef202423b440d901210322a3c8090d2d10a640484288a7b234c2a3452b925e24b2294c92f0a5510964ab8424893b255443d443f92aa185a1dac9550a510b864aa88ae83cb0b840f2411d876a0472128c2510e0d0a8e1288b21054614f459c438584a20e1424e8b22875310fc1d447038e060ea23d3cd991b511e8e6cb8da88f4336646d3479f9b2e369a3cecd791b111e6e6bc8d868f33351c1e747919a4a34e23c5cd231a711e266928d368f0b348c69b478399ee343a3c0cccf19c91dfe6688ce48efb3344673477b877a32ea171cc2d05c51db661782e28ed3301460c4767980630623afcc0518351cde5eb8bec8e3b2f645f7400b80162f1a385c00b17891c1e590838484a31c1c1288af68e0f2bcc58643679bf60d9a1e4cdf906cd0ede6fd8dfe86ff37e46ff40a381462eba19ac0a31759002e051800b17610a4619a8b9481471c1c1bf83c9076e028c1488b608e0f0cd45cc4705866a2e5a1b3cdfd06cd08ae6f7822a875337741d4463f9bb218fa21fcdb5087d1c0e6d9843e87a736c41e944839b5e0f4a1e7cd55079d0f366a983cc88e7354424184731ab9120e2418d688e0333042f5c5b919590ef663e83bc877731ec1dd43ab98ee0eaa2efcc73071d16e61e585eb0bbe31c42dc8c828bbf177c64845eb9936327a171cc4105c50dce61f837286c330ec1b04571986e0cea1e5c65b079617ac61a8571188d17ae2f58c548cb7307c2ffcc0b0bbb2fd42e5cbdf0b8f2f342d6cbb70af32e8c1dcc36d171d0e1659b82a286db14f42bc83b9070a2d6459a836c8af315e45c1453d963e12765798b0885332a1c14c43d5950a0a621b3c3d506ce1774704436786ce38421eac3d5093a1774703449d86ce383a21fc49d1b9210fc6df449d893a374a1e9c3d31b8e10fc6de43d3893a37421e7c3cf08e635821e7c4831ad90f361e684731abd0f362418d6a877b0ef41e685b919150f362ef8c98877b326c65343bb87760ef42dc8c88877b177c64b43bb993632921d5c3ab077616e464343bb8bbe32521d5cc9b19450e3e1c783ab0b7232121d5c5df19250e3e64d8ca085c70b8c1c78571189d0e3e2f58c5c86e70f4c1b9857118990dce2f58c5a86c30f3c1b0857118950d862f58c5886770f3419d857118910cee2f58c56866b0cd41de80a316ba0eaa19ac579170d0a8e15183bb071e0dcc5ad42a38af22e1214cc3610b5a0a6419d82a3066a17fa292cd4d058a352a0e3c801130101ce0008227004e01cc0e343b3876614f44c1410b842204e408b810a8893000436886a50cf1110e1078449088514664c185cb0b8e215216fc51905be149228cc7c105591146134845080eb083c04e808700e9143e43188650a1e146221ac7f510021ffc20f82ae8013002421a450592e2125428245c3841e11722e0c1bb0cb50bc6253859905e113064b884c1140a0f821ccc9770b86281c2e04395930a0e644f8839481c7038c07346ff873226121c8c39113090e6e1cd89848bd317a44bc45bf8b7e25da2dec5bd12ed1bf62e189768bcf179c4bc45e38bc625e2335c0070cd509ce139897e8df7000433c421b8436236a379c85713051b8e42f89828db721644c146bd800a1af2363c85513050f1e42e8982845b08b41e340cf819e25c225fc4bf12e112f625e89708d7713044b8462f8c5e25ea245c21309151ae63c1897e8d6f1e844c046b58f362602359c7a313011ac63bf897e864f02241934541823225bc2a046af8002071a356c78112fd085e10b88108d2b0844085427584ea25fa13bc27712fd09ee13d897e84f309e44bf455d842a1572349c20f00e9032606489708197032c4b840cd819a25c2068c0d112e11a46106802a82c305844ba415d82ba25d2033c00300cd06660cc89788337066c4bc41c1800e07020cec19d12f1))) (q (ReplayFast.packedGroup 6 0x1f444bf49ad92e603944d6848c92cb34bc239c9651a7e11ca502c0f70a0625ca2d0c5a30b42081a501cd27051634a2081c01d00362ccc598810301ee25c449a897293fb192c4b949fb8926260a4fcccd304b233524fbc54d0d0a1bea4f9ccd519a6095a4f5ccd313d633523aac755130127be4bd89ed8dba093a4f4c97b0c5e19a40dd864b12ea25cc02980e093cf12a425384d691131fd444449e58fa21f224f1c6c3069a225a4f0c2bb12fd277e07a850d12e10eb61d6897693bb164c236885c85fb230417e4497892e112c2c989c2819f033c4b849db84c221b24e8ca1f0aad27360478208939725e45f8860317f630423f2c971160e1f92441cd430c7e0f3424189631105271e3fa89809217242c4bf41a985421b7437d41a1835206844c74437886e25e24e2c74f0ea6081a4e1c75308da0f422b4cc170ad22fc45fd49bf839a08a2256cd9b1b3a0c6c25649bd980e256460449bb84462774110498787e2261a04ec09d013e08124ccc3231306082443a89988c37022c30d8208937334cc6d18d431b260f344dbc9631b0522ae31c88ab0d1526d622a820a936712a42538206936325fc0eb899e934f037c4dd80e0934b022433b49a18fea19da4cfc97f04f626cc13a44af8c9612ba2a3c63708b212fa03fc07f0a8d26762cd88fd11e5266e2cd89769333000c10549978d4e1bea4cac8fb11e5264e4ba81611356058a181c8cf0605263636486fa93171a8426e4989902a261e48d88f292fb20544b6463b8222052231ac6350c76051a025c2e50096037a4b7c3c305f525b648d843111e525ae65f8cdd19be132c65587008943128442949698196016c066454b89f6152a1f9c1d907e5074e0e9822691d303c4079898e90f7024c104447d930a0e9c23e47e581b60e144888b1a8fb7085410547998fb61f944c846c583ba1b1437d46b192fe12e4358460792f6126c4a8866887ab0f5447442918c0e2e844ba8b8d02de0a445d48bbc8e0b0f5443d45258a4a1e62239c52508e515c630387048677234c2b842998c0e234c14c833b19910eae46983aa8b97181c14c85cb184d0eee46983ba8ef7234c3bd43358c0e0cd24b3c60705210db614c860706d9028e30380a2871f181c4698299071d1c1e14c860711a61c1a331c6070532198a2e3c6070532171a1e5c2990c0e234c1e58cee8bd70a6430385ea8bbb181c14c85dc92530a6430385cb184115e630382990af10ee6303829907710e1630382990709036e303829901b516b630382990b5a2ff239bc00b0e6d1c76005871c8e070f5438143a987aa0ea21e9c3d507a5120e1ea84828f3b24a43ce479b92521e6a1e6c52507990f3e2928d49079d25964948d7492c724a46bb4961892a1264103495f8fca1a2a4aec56917b62f924adc899113a26424acc6110c1a082a4abc9770b1e17cc11940d19306082c407869f08e1033e06889a3019d235635288d48d5b1ac451486ac92ab1d2c3a6820691db23e4476408d811a08224a2c15d13a2059249fccd30b223352485c7d1121524ee20d88cf0e2901fe03f8976927326142d2891f0cdd24de23384dc926b2ccc2818b309267091c124898e92631fd43e4492f87aa365447387a70752120c48bc22b0c7e11e448b45e38bc6287c25746c58d7e1b14103492d878a26144a7897a8e17227c44b400b8c0e1c2c005816f173d002e19a800a925335bc4118d708c0f2d540888b5687ab181c4c1429987aa00fc14c4919859a25c248bce0106cd216e42d897e88d3128423483d09227247441288f292232ccc07a8b3090bf217c4bc490f809e00be0178690921b13bc0928376850f0a1c22c82788a0313fc28089909217116428d44b9940a12e2480c1c5037a1ac228fc9730416104c28f48c9847625d22e1c4690b852186354886083e7260c45c81f30dc51f8e464841b0e29061e2dd81870b7d0b3616687e312fd23fe019869091e3024c145820891df050409a84bc873b0e7c1ce48ed902a19d2004c9190011054e33b88a50d66054c10548eb88de19da474cd950f4e21ec473cda51b163642472c67d0df5096e12d821c8547341468d8d2e84a325dc2de8a130b7d036e12880db0545238e6598cc682df2ecc0b78bb4882b1ca420a44bb8976260246ecd7f1b21236e1bf83c891b32f745f248d79062235228acd270a2a34a2463c5e702fe12ba004c8c70011235634086fa8e331c64516871a91a731b40ee8c6e91a31acc0a98676918b301c3068c08917717bc45d48bd92f217c441f410396662cc407f8103041122ee2fa89909163347c69948af85b225ca454c20f04090146028880a914b260434e86b3038a1c7a447c097131d22361f7820b11131a7438f4887857e0aa2441cd831103364c6d1487f85b2107243ec6a911821c7a137c26f041121ee3818483045618fc1bf8479079121c62f9820a882b21c4516841511921c6a438c41511921c62436c44f07a11e1e22b878690d705d41cc485f8be6119c2f3485d88960f42244c97f07ca0f8c22b848890b70f8c10586890d7121664b984fb08ca13ba42bc343053521564bf868f1212146a429c46b07a10eb648583ad12fd118e39c87351321029e2318978814b0294053820486cb0d941ab8714909f22ec44c889690870bdc183839a8d0f1a1c2244841868a00ec10f483f8a6a17a2419c8c70ce120b645d882b9136) (q (ReplayFast.packedGroup 6 0x18dc4c18357130a05d41b2866715b6115256ec0330d2225ca56dc3e715b300cc348445593022a6c15482a7124e0b340e3845511de1c7a1b2c98112e61ffc1b28413111e0f8c27083f882eb260c0c78557031605d41e34ad7861a2b5608885ba8fc71ffc3f14ad38cce0a9a568c7d112a6126c498488f92e6123c3ff88590a3d063e0bf818f08e102ce188888f061a02cc188484185862102058c985073e0e6c0588314871f2afc5628aa5071e1ebc56483ca922f2b1c1d48916959f304c5ee865a959b19e41b04071812601c4104402980c200a44e64acb86960872564c9eb197d2b1e4c089831bd2249c6f54ac599d22b1467489810e8a33aa562c97f04c633aa38ecabf17aa1c722b4cc010ad127fe1f689ff07c109f6054848f115e09f22fbc5f7034e25e2561c1c70e3d10be2d98665097e04ac21745738ae604cc4ba4ac18b7610bc2df4145821a051255fcbc90b3a2f2a4aec97917e62ffc4ae4abd930a0e9c12f839288fb26141e1825f08f92a6e4c28a9b07212aee1618aa8937700e412589ba803f07644e8801f043d2ae64db8d928daf1b4436b8206956f1a5c19d4ab583b20e9c18a4ab3807e12fa558c1d9044d2abe60381a518112ab63f5810f02912aae16c80a105552aa616c80a1055d2a9e10389c50df527862968718864f12ec19384dc8eb71d6c3a8874113c20aba1c2caa5070a1f92552caef01522bc2537cbe717f629ba2cec59d12f52a8e03f83ec9543190c665455992fe1f7422c8558931b0e9c173847d13ae0e6a3a7c74f1319220e6998882953f0afc05082ac953b0f0c23e46cf8d961b3c1034a9b93ea0e5a518c5970b32081a1c2c38501b624d458e43c788e228c41e34025827204ec1f34023804a00a41114021804600841114963856e258a54cc97b0c6e19a254bc1110df92a56669855319a92a4e67085a719a633545388cb30e6226f4548c36118223092524ccd30fb6335230ec61d0cdd28d611b82228ebf177c3af423980aa08e438a460f8c1e28d21b9c10d0619017e139805f04f50d86469836085c7234c2fe8c0105c630543bd8c290f020dcc24286430f0a332c5098ce10f3e33d452487048677234c19d4a8f91a60dca3b6c8d30ed92a3646982e2871f234c1c7470791a61c1a1e5c8d307951876511861c951709341104a89904a2a1e4608896950b16fc2dd84bd024a10ba541cd8b13060ef46c983d50f4e35fc3828d7b0a2e368a348c0ad009a1a42540c98107d60bf253fc3a1074a294a53ec3a5045929ee4c288fd0e8219d253cc98512a21d4433748d9982a15a430188d88aff25dc2bf839894ef0fac3794a7592b225da539c981124a11b45274a7199a61cec66a4a6f98262f6c32d4a3d93061b1c51e86f294db366c6ce887714c523e647c898894d70444186485b81ba040442d49b5936a25fa4ecc98107c6276423383f880db01b418a437788d60dda22ac98112fe0f9422a89d8936b26d41f24a69835e16ea4fbc97f0f5227da4d6c0851359110e23084429227129c12745958b2a244a533c9850eb619ba532c3ad074e19ca469cc33035e30c2051c8d3014627545d440a381462f024eacbb3176a2e844ea8b9e94c7366c3568d9c94c323044c14a5f92ee166c47e8459022218dc2dd4a5d8786221e12f888694b721a44bf880f08aa0f9252cc48f12e52436237890c94af0d040e7821e91ab04dc46a436992e20b2c01d83688b3b16744bb4a55893e128c1034a5382da05a44c74a51889a0f422fac9910bea240c2df4a4f930219dc51c86b4949b071c3fa82b09433286444b4a4b857607640134a499a12368c68f8d93148f34cc51089b6948b2e342ff8bbd177e05bc5cf85b8946b061c1054a338d0202bc37d423b847625d250dc9810eae0ffa506c75b05f51ec66978d310c02344c3dd443d8f6210f2355c6ab1301230e4c1853b11861b1a3adc75b130127de34686b093b326041f1820b0d421aca4b1c2c1131d255615d82b08f3b25544cc479b9b3e0f4a3b4c2150a951d7e66e860512d517f63b4875f180e30245ff8bf313b22fc20aac6bb02aa12fa0fec1fd0bf91496292879c879f0f3c3ce43ab879e1e6a1b0c36107550cd619a8bc091a7028c5e1479d92c61e721dec9631b090eee1dd88d3077a32f24edc3bb1971190e1dd8cb6879b35141e641af92ee190c0d789709333030c4fb4945817e276a418c0c5106214b40ee86fa903f207c4bb490f8186286a17ec2fd1305235604f890e8d7f1afc46a48d78d96235a1b1c48f0c8e13fc1b14687902e1a1a400c80112f524062cc844f0fbd1d4e0268a0c89431d4c25047db8e62154c39d87da8d5b0c944cc44b98d5a25fa22fc94512e9111e2c9844708be0f42004c7fd001107160de897f038a12e448041b78e8e06da2ffc5710bfd03964b9808501c926ae2c989aa8bc7178c4bc46df8dbe1b741034a2f92361872515c8fd09e928a648f84f4944f166c2794a258a4e1aba25ac4b5130123b64c28741123623b2510cd430799287e4118825072520164028204943702ec39f86a713ed28564998226919325d43f186a311911a2e483868a93a30ba41758204938725dc4e885ba9357113c4e1423185b20aca054c0a9046225c2073c97301ca26ac0734a138a4a1e6a506c09f025e00ba504c51713050ee61dc857909aa05bc5cf4a0394062604300897e940f) (ReplayFast.packedGroup 6 0x1bca59bc1bf108225c22cac8fd0b292cd63e786cd0f912cbe4838903132112de4c18981066e0ccc25b8055005e0fa211ec23d0d5d2cb64ba856d12f50f6e1f183da9203081c235c46b120123264b989751192106c3ff837687b722341d9845707b612e2595c825129e246c4ce4b298e021eba340c681132d2c9e3988ae0964b10643714b238586087a426c68d10992c864c2898312f620944a78a2712ed269e4d38972944f261447e8a26963f14b41b24b19930a097c4c64b17980e17dc6044b15838e0eca328c6510ce11e76296879c96270604371469b8d362392309c089149d182618a8311075a2b522abc5570c2618244c84b1192f62a665188a98926f26043d6893690cf168c4334b0f8aca25ea586c8750d792bfe50b8afe961704ac1f642b785aa0adc1554b0988b2035e48480d6960712644b082610fbd2bd657a898296030b343e882a892571f4425f47c78a5a1f1a433c46d14a10a3e247849b051d207e16687d105551f1e342881d0f8d1f7e34287c68f371e7c4db879a8cbb116440f452b889a11ac3ef442f8bee08220fbc51d032618dc4c181ff03ee170432f865d0a7a14ac2a0892b078e219c28787e1085d23e63a088f89007200c33845558e7a155257fc0dd02022bda28fc0dd0a3d1e6e6c98d7f1b4636443cd89168b8711342e1479d8d0a1a9437d44398b5216ac29684390d4a1e720dcc1b915c12bf636f8afb8ff21f2257cc52d0282049412786a50e352bde4c1880f0dc612ac34f85350415232629688c895eb249417e4a5b94b61b8a579c8fd12ed02ce15b80b295e3130401f8ade91931ffc4644adf93fe2b7c1f648d78e821a9c46b439d875e0e72577c12509792bb6437887313210dd64c18375040d2b9e088814a95c31c6c500871e958f2b1c4c0490b8d0a242a568c731041506fe0df897a958f1aa455f4ac59662040c01182088e5f17cc2f888bb0e5e082a2e9c5d30b9e1b1a55fc9810ffe2a962378925149d2a0e31f84788dff26141cf83af0dfd25b61cf83a3131d06fe4c08977037e166c47e894f112215dc2ba896d13051f9655287e4925f2b1c54143b9957e2a941dc42e3958a2b1c17143d5958e0f52469cac7125d1c1656387048f5f2b143d74299957e2a9446982988b972a9455f85ca8f072b143c14485958a12121b6caa506d91c1e5528abf0e0d198e5528abf0cc5171e5528abf0b8d0f2e5528ac5157e0f2a2f5caa50bd517765528abf0bb924a65528abf125115e65528abf0af1036e55280da89ab2afc26a45ad957e2a942d64737957e1cda005cabf00162f5c5f7422b958e08aa23ccac708f12ace5628cf294d72afc5ea48af957e2f4a42acac519e9214e2018ab3044d100e3ee8403097d207e3ee88548aab1b5456844c788b218dc20a812b097d105631b866515c213021fbc4c709dd06fe0df89810e7e1d0c127439b8ffe104c446437589ae14e436343658ffe105c38a41c5846629aa0dfc36515ce26041b2898506620ca419b8a61112a07143ee81bf06620ca4199829b0ada25d20dfcad112ee18dc22c88af0736097c134885514d606fc1ba83ad1206241c186810d07ce029401780550e320fdc3fe84070d52260a1bac97704be21540c385bb103e2b7408883ef082a0c3438c897506ea01540a28554837f0ca4198897708b218dc3ee825f10aa0cdc53081bf091e214c12741bf92e606fc1d6830d021a0f9c2b687dd12ea1a442018505049d2b9e4bc898115ce25da574c21107cd06f647783e3041606f435c4ae78aea093c4b089dc950b260c492881313831aa4371455590160f9a1fbc55507ee10b20dfc187037e207c56e83ef07fa2a1438c439b930a0cc41998a61131a260c3548393075a061c40f839b07de2b0c20e439b830e06fc40f8add07de0ff44e04393930a0e6c4eb839293832a1438d48af8b32093a3f1c48f0a961322147c97305b20a9a0e2c8951302071414786a913050a3e4c28329066e29843f1817907ce00cc10f8223051e23fc11c87ff12e61a442b689748fc72614457833106520cdc53087e312e627042b6897495bb061c1f249c184d205141f38667009a23fa3f1c7ff0fc61c544ba8055028a0f9c01988ff051e087a457c33106520ccc14d856d12e911560df8ac0838b25dc31b8981112a260c354897708b22b441998985131a2104198832914c207141b289770b32093a0e2c1c5048208dc45782b11566088a0e2c45513ae0e6c1d68187038a25cc57582cd037e2b741f2445592ee11641c983ad030e16ec2df89811536249c22c86a908aa02a4574897313822b9a575c2a913820ac20e2c7ff15c6071438f4ab3859a2aca574c9810ffe22945714ae785620b3450ac1bf085d22be054848f093622bc153496392c62852438c5f110e12b9604280e095c7116431b848f0a960f843328ae1807e2b7e166821e95b7043434a402b806602b40154365800202ec36988910ada25d44c186a50d7e266437d88e510820ca4198897708b218dc19b833313060d5c530898115a22b7c4c2897708b218dc4c18adb0b3a05e40bd8a6b040a063c019869106c929ae2df8399075a29aa56fc9790b1e24943638adf075a1dac18684dd0222173c37e4adf8b7e183c2e784dd0ec62b76477871b02462a1256dc98112ee261455e814515b60eb43b583db07260ecc1f387ff15b92b6e4c0897708b2)))) (q (q (ReplayFast.packedGroup 6 0x26044bd89830d5225c45c9812b167a0d34484863708b2105442981f70b321e720fbc1750b7e055c568873b03ed143e6eb892e83ef049438c412b910a29844c0897b0db21b4c51880fb12e22e54484863708b2260c59586a9025625044a4834b082a143c371892716b205d42df85bb0a3a07dc235852c82571b644bd86d3146229844c089711726242431b845913061aa4345824f10da2e0c0958225069610540ba8ad10e76049438b87fd0a1e1e52097c12f025a0812291c9290675067e0cd819f02322a02095c90912e211644c182c50576151c332852302561e3c52d4b95930627743ce4b9392f625dc4b884590c6e0d2c5c04abb85862aec4f88aaa9723243c1274ad9825e2b62429c85312e12e3e4c18925078e1b8c29c86a712c12cde59b8d9a971721bc6ce468b8fc21a2a259c983124a277425986e295cb25cc5028ae496ff219c1ba47958f2a2dfa07dc56d12f502ce4b982e501be0a9c07d8087016a274405948f9983a1fea21cc94f087223e246dc8db1c0224b41b340b3858202ca5c3c26b170d2e260cb805703391946490865088770b1421d881e970f0f9c4e88144970b25ec2b68974970711844364ad195a2052a11dc97512f22494324853b0476178a429c85304452e064b8823710a628d258acc111599190612f864087d70bac4e8866702f62c5454d83eb07c5257e4af8a6e962b0a9c58a8a9a925f34844974b7f8f2e1b8a497cd3314420f3c49784731a5e2df66888d1a82970f8c407814b041523264ba89730c9e2322592c3eb16492dee12f82fa8cfb19f435c45cb8b960d822a3c54712e12de61d3826507252dde40786e296eb1b0c38c4b738a722db25b8c7f510f92c7e3548b1e96df047c103498b924a21c41f1898a87b71e7c1ed4b6d8d9e1a041034afd930a0e9c1c98afd06192c8668d8d3316412dae5ed892895fb043413249a384be255211dc46d0475230e3e8849115f91af648a895a8d1b260c49286a7104e230a0a5c6a10d1a1af20a4c14b134605225b4c291115d2d9e52288ae96cb337c5594b63891e192c5a14835909220d459e49c997b625dc3d7838f19a6335453887311379257e34f8c10927b0b0c11446ab92ea2e840b7838e8c830aec157450d927a228c320895e87972ccc07c8b3087470f2c3d78b331662040c6698cd50a1a1f6a187c31513920c3a1a4c64716b10b1e3558ae0845b0d241d182c7035a08b25b0c9d110152d7e01d834b058608a25aec49b16ad2d6e1d683a708a92d6650e862e96af28745a14b5594a2081a513c985129e289a5a9c0a716a322f410545f58bea25da5a7c50113fd1a7e3018bf28b07366c6ce8493064a0c8c2c141b993061a7c0dc86e2964f1a7c593442f980e30240d2c1a5085d05160968144918b06d406f40dd918a144a068c10501ba040406845e186460c5228bc33b0d2e069e6038c09137a069c0d285e08973364c46987a71afe35ec28b84b8969b28844db88d2835705a40d54b4b877a364a5a4c03f097d2c2e02a83188e6b334c39a8cd486230c444fa830a95e3334c66a8a7115a11d7e655875e93d72c2c25f463d90ee1ab227fc97108b213fc31e8af089ab2e344ba8ba102de13524b5cab313d625aa0dcc1df03712d1e10a8208968b30a45474b438b1e18dc3174b4180762c8a016c02d13992cfe5de88ae83a709140e94469889e11a22e1ccdd156516864b380a314d62fac4ae85690b422f9c2e184d58b7213522e1c0db0fca170c58e44698b2611a259eca1d112d0cc63618330966f0cdc6ce4b21944234bc590455d8a6a21a429085f10ab92cd626a8be6965b1fac0b2479d8aea1e741274b2188e624ba573c4d50cb52b3e0348198957f1c0452487ae94bb32d466349a999ba2acc682488197ce2fc44e58bfb159d1fee61283608e1713545f38bfa8bbb00e412582228b032c144b88973163624d433144b99b46120c48b4225844e26a411244b78bba0cea1edc8810e090ece4e88ad8866f0c8c19282088663204c4608a1d0e150ca61f1888d04160fbc51686890d7902c64a984a50ff62cd204fc983013e0704058897b12a626043fa8b35094e093a0d5c1ab028d027e0df8971108100c6026809f0061070641386be830716fc2de81af15cd02c65968357166e1b0c1aa835112f62c844c181bf12e20cc4194833314c226043548977157e260c4bd898112ee2cac59683570d522cdc361835506a22c840df897106620ca419b833314c20ecc4098145167a101c02a880b07ce10741c980b107462cfc4b980a1036a0b54474898f14a6123425b81ab030607021d9cb2d06ae2cdc5308333066e0cc40df89711642260c4c086a9168225ec4bb8b2b0d860d541a883b30d7e260435486c306ca11ac2ba8206876725cc05081b50ea629745a181c705aa101c02a83b3028a0f9c25b839307460fac1cf88e914a62a6c246818902c90ece394898107de0f8c1ed84570d660ecc0bc84b907ce16025a1c9730ea610740a283e696831b0c38f871b038e015420e880b028a0f9a55fc9790b1e2afc4928973126e02845a089730142071c15582c29683101c43e8a4f00aa0fbc0448535167222f451e831503760e8c1cf88e90919060e0c18164967f1aa41b2846b09ad2cf60e387ff083a25cc589c75307cd0fae4c186a915020fac589414582f2051259dc42508112ce64c1853510ee) (q (ReplayFast.packedGroup 6 0x61c43b817f1206241c3798a7712421e5c1ca817916b206ec0ca842d0e4221f402a823f048203ec35781e086330f8c1f7820b0d122c320f0c66701bd05fe0bf886a831f26044bd8983031e246c4a78af311e5063e0108a610d8625ec59e834d052226044c1833112e2070435487dd130a25dc2a386f50dda093c4b887dd12ee151c1fe8459130629442958b83011225cc0c782e905d60784333809103762d620c7c9830c1207140c783e3161a082a148c97b12e218dc4bb41f79306070435489710fba25e40fb83fb0a8e25da07dc97305b209a407d83e684b72bb46ce425592e21f742a383fb1461012602480f905c907964bc846f095d07864b8820f14a202240f041e3930621a429883c683c325cc16c82e905d6274407dc667009e037c0dd8b5881bb16ac12740d783c21aba010c34b004200ec59140918e3221f402a81c701bd00864c1802112ee25ec41380910b32093a048c98112f600844c18829104e25c406b8979049e00844c18825130a208c409897712f625c431b834b08b21824413882912c2214c0488097170a05145c08a6113021554354860d0d5a09a405a86af06b60d7c0f281e281af25dc4b089dd049d02ce5728208804300844bd8a2712ed0086010803b06962c8a010c97b004202a44c089830d5203ec5c28a6112e21554247849912e602cc4a08949078a18ac12d897907462cf406b831907d60a9a059c98112f6260c4bb8b2b1bae03ec582838509aa0a444578be717b6185c4b8845919562e344b380a30e3a29ac5f585fd0ad21db43bd8021091e2c742aa8d3b141e12540548ba1170a05bc3008a611b5609544bc8bf314de196c6158a8f0c8602cc4bd802112e21254369824e81672cf45c8834d0ae6189c1278d7b183a000434d8997184a0d8465985a7199a21543be87831a221e1450980b30d2e037449440b386761d7c5598d0b1a3e34cc51089b711a635fc2398d2f1a3634146838cfb04be1ddc2048973036a25c44d78241005628d4157843b01be00fc04384bd040a04340594409830e32fc289870113910fae5c38ad886330d344b981c705b221f438a81f100aa04a44568319085622da06bc97708b2283c06b8b02874712542ba852c84b725dc22c8a0f093212544c186a9124a2bd45c781a306ea14b44878997167a0d340f788ad116614a408489c307321dac20440d781ae25da12ac98312ee2cac6eb845917b6123c58e85551a76283c24c84950d5232ac3008b8d1b56249457a858f171e14d40d1860306ea14b4608890f0d362cf46158d7b0a260d340f78a8f0b8e307432186790d2e0d8419d8cb30ebe169c6668ab310aa1df468587830f12284c12a85d10b7e0e644838111065622b429788b684ab34ec5f8838f1a0e34846998a21136e234c6bf84731a5e344468d41a3930614e457a40218042068a0fcc1c710f9068e01d834b164504ae4c1892506ea0266236886c804700e412d402199562e344b380a30e3a29ac07d8291115e2fac2fe8b05070a13545f385690eda1dec0fc897b12ee163c5f98a6f18562a3c3218b93197e332c3be8bdb0cb6185c2cb859912e218dc22c8981130629840d1812b069635ec5d08b8502de10544298af90132332c4bb858f17e625e44c18b2b1bae16644b885551a7632ac6c586011b56093c60e869b132e309454989bd06c2215434b8cb30f060cec3af87011566342c3c48a13004225c44bb863708b22f6c58289830d5232ac6828d0719f60e8c3bb8b1d02ea2b8a010cd210a1e34cc1df8a21136e364c3d387030456236c23c863f0906368c6cd8d9d0b06124c19080270042008c12a84fb03620a3414982e483f325dc530897b03462cf40958b9313022e140fc894112920f144b8863708b2260c595834b0aaa1aa420a8853081a25e4212897315b22e1c57582c5098e2d6c1c982e907d510964b8845915c213fc59384fd08c6240c560440d8c6e11641a589830d52249457a89dd0a6a14e43718af903de0f8c45688b30a52042437e84098ba622ec3f887a483f325ec53081a30aee15cc4c1857512e218dc22c8b3d02560d2c5c989810d5203ec20a81f909ee10244b8897b0c6e1164095834b10a602644c0898316562e4c2aa86a9170a2984107846b10ce1ab44b985f7016a27c41b78ad9076605e41ad830f040a0d7c04886af03ca078a204c24f15f21a6c4cb8ac10ee2241c2a3803f061210242068425116a22b430581f100aa2b8418c41f98c6e11644c186a912f2249457a89dd096607dc29a8af903de1a6c1058ac10a12142c42f89070c9a17d20d1c97b0db21b4c0d18a3112ed068e4c0897b02562e140d1894f078a25dc53089830d5225c436986d903ee25e42aa86ad0aea14b20d1c97714c226044bd897102560d2c5c980fb170a116431b841510a622144c186a90da61b640fb863708b20d2c34585730aea093c107846b170625cc1d98609038a063c0d1853d03461aa4437887503f20c9410585910a2204943ca453d878e1b8c2a089210a7a197c31746ad869625c420a863708b2083c235897315b22e1c4e88aeb15fa0e4c16283ad098e1152306c20f0a56081456c89728bef25e41a589830d52083c235886d170625cc044878f0766067c30481c50bee1834356465f8cbe17023cac9910ffa1c5a095c12b12ed1e3e4c183c70dc6249c2b141f7930624945bf412b94c2) (ReplayFast.packedGroup 6 0x6b453e45f78f5a1e1a23fca0b08fd179e2c788710731179634289968b8b163c43885c48793260c48d89c086ff0dfc1e445e3930614ec25744258cce00ac21245d38c7616ea068c98315fe03422e8c97b0b3618dc30345ab93961fea1fdc9710fba0fec2a345a788ae119c24545a392ee165c31b8b088a7b202c1f44539903a0c72297c0f50a7d14ae06d85b88a2333841b2450b9a221eea27fc25f09f70aec57544c7810e1a4a25ec0a116260aa2259c5c316ca29c438089bd156d0cce1998020895f260c49286a9147911e66908d3288d3364c6908a4688c7248c419443b8aea1f1c127443794be0c32215c49510cd109616c841d87ce0a9a206c97f0b5e2852204c0b7049d100e3e8843a878f1b240628a32835302ec06181a887771db41dd43b7951a0eea1d1c76d0ef50e7e546877a845708ac1db437f84560dfa1b7c8550f050dae42a8d0a86cb21546844335866a29aa051c0a314d50d8e6158a8e86c32efc45741bd837a25fa1afcb7913090d665ae897a851f02a414743538e8209b454e433b968625ea195c6c316450ca65ab897a863f166c4bd431d8e7e1f7a13ec49b04f90c662018970848726344c2423d820a216a11dc0bb133108b6061883083ef030c06286c483cb2d8c4bd41c18e9211a20a2c2eb028905fe1df822c82572d644bd40fb8cba25fa079c9ff12e103c61e3898281bb0d8c4b9407182220caa033c06300e100d601a80ef02d6011c033402192f615dc010409596d60cea010c97701e632fc4c0897b13062cac6eb8b8d12ce028c38e8a6b012a00840bf84950fca29144578beb0bfa127c58e80fb12e6244458383b917ce15a43b6814f066235ec265812b01e234ec05480dd1b1618046d5856d12ea2e8460e816f036a16b4614895f151e30941dd83610f02276c6658ce110aa1e0c0e081e512f600844c1898101ba025407889f101f602a416182ae83cb02d467d8d090f12284c6888d1f1a6628844db8d930f4e1c146d18d9b1b3a0c8c19283dd01ca038c0238b36838332fc35486c3099618046d581c710fa29cc35b8d110e522fcc3d6878516d6124c509833b0f3e32d43818cc70456337446d8ab308f2342c68f888281e726044bd8983012a00840bf849f01f6083c198812b01e202a407980dc83370c7418f83dc81e725cc16c856d0ae625d40da8353135e0d6411e865905ca2d841df80f2825704ac4bb417f89ae05fa095c983130225e44928a6112f6008404a80f1015203ec2c7812b0d861aa40e08375029e03540fb8941129224b4312885f0bc6179c1f7819b10fa1c643f888bb11362cf442881e5065107de5f88b8d12ce028c38e89790c061d9c5358b1d01b629144578beb17fe30543b68981130625ec12a84d5110230ac54783bb0042132c5d080fb12e6244404a81c1047605bc24a8b070cc619e41b089db0efe0cc45958dd701e218046d581f71302260c4bd802101f6025407880dd12e62aea0fbccbf1996338442a878317b6307448886631af634ec34b833b196a331c66e8ab31a161e2450987070f5e341c6908d33144226dc4698d7f08e634bc6888d1a83cb049c10d419b84820aac161418389ae2db2095c979124a127c0f284d716e503c64f384a9094e15d45b6409592ee25ec50e8094816b097c54f409583ee26044bd802101f6298412183a303ee32fc01084cb130225ec4c18b2b130a30745c6896701461c745358a610d861aa40e0857506322c7406d8a45115e2fac2fe8a8d01f625cc050856d09aa2f9c2b48c29151e0eec3c0824312ea06d44f883bf016a0a446eb83311af6362c30085730aee093c518820f089e2e0c4a2812b01122fcc0488a6f0e521c8c1f78c25092608541b089db1996338442a878306be208c0a28365038e0b5438a875300aa081424686af01e20f7403b830f075a0e7c1b7836b12da294c0cd809512b2060a1d1c577171a259c051871d14d61b0c4c186a9038215d418c8b1d01b629144578beb0bfa2cac4b980a10746307454681b512220a4465f84cb0c02081c5188b83128a04ac0448bf312ba02446148729151e124c1dd878108120d846128a6f09aa0ee454c8b06881325cc0da80a11a7632fc6eb898513060cc46bd84cb1b1636ac4ed8ccb19c221543c18d110f0a284c3cf87051b46364c4db8a211a66347c6848cfb04be0e9c1af882307250e8e2b6897486cb02244b980a11a7636ac32b8d110f0a284c3cf87030456236c23c863f0906368c6c989b7144234cc68f8d0919f617921afc9830d8602240488b3d0ddd0c661b2890084872604010898314c225ec0e086a912f2163c09580b7049d07de121898112f6260c01081f701f50a463e7893083ef0704127856d03ee25d2079c0f101e623a414883dc83ef1664235841f03ed0a464b6831d061d07de05b81f684ab25e42d1846d0c9210da11fc53903c908f64d78b61028a202c5c38205047a10720fbc94508d60224236897303ee25e206ec985129e235c06e854e83ef0b6446241e184be0afc154418f814227f45ac417f8aea15dc5b640fb804225ec4c1898112e203ec24a849909ae15d45b640fb92f600844c181c101f609544bb40fb94c226044bd802103ee260c19886a912e21f74148818f104620944c2897708b2151c33283fd07f62d6c26b830f14a214ac5c1831912e602244bb8459130a260c35486c314c2))) (q (q (ReplayFast.packedGroup 6 0x58e4ba8163135e0592474c8270dba225a277c97308de1fe432584a509dd1e7615581c70f391c8e39189828ca725a432988208337066c4744a2d840e1a8c553481b903628b232ec65d130128ce336800304dd28be42f83ee945b23ec2434a2b857e241a514c07901021a4a1aac35106aa263a4abc97708a6255a513c2ef07cd28961a2803b011519ce1d683710ce5288e12f897e8793260c46083c8939302ec05b824e8cdf246c4e48a230cdd28562e184b30e62334a21ec467087a1e92507cd051279282e239850b8a1634c24ffc08901a914e6369853893fb097c45749c192fe25c424d87d10c6e11644e08664920f25c41ee89070411274e22580f2932b112c103498b87c200fa494c9850786090a493c10f02ce0522487c9850862153a3bdc983124e26021fac3ef07e901963bd806506150cd619a8bb30146259c5c689d3176922b61a688ac861300fc184408d811a25c22dac98b1301168605b85a0881b16d42064415882a25c22b5c56b12ed03e628180f891871cf446149038ada25ea2d6cadf12e115e62bc85ac8f8b04e43e248f78af224a2466c24f12f5197e32f897a8a430414290476d81861db21bbc37712e5179e2f38976831f02a40c744098176102220fc7f5083d1d7605b899488c302dc127420384061182341c90f12e51a064818974859f205c34142918e7a0a42138c27112e506b616781ac81331d0c04c4651919a19422f4c56d12f513ce39f868089031d04595435b94c20d6a1c8c98509020e42243c9850ce628ec2794267890e261203ac26700e911fe4bc847f0bd101ae0dd806a8a1b23dc286442b8e8610aa235c74308d50f1e05d83c683531d740d442df85920b7a137c26f1a4d273e15d8806939328bc4c2482b878613fa26fc0bb018a261448d84de83e332ac37741db83e2076a058c8b9105502be05780b0888b1fac0a443d1888a0f424e0c9eb08a923ae4c0892511d526b610a866c87b30f6435949ab878626961738856857b05cc5b742b5857a0ad4529441f838e1ffc20f82ae82ab1bb41f786e902a909be6948a0304dd1a7634e84070e2e1cc411343018b3623ec33942ff8602043c17f899f00be21ea13bc97305b2014c025408d92fe0afc03d8999019e09dc030808c933325fc15f807b04e526564608b1e8deb1bd44bd479585b21e52383c9750376046438389938b0e05764e7815c931b26044928467149d24e615f8aa8805b017c016827a8b4b26144a887510b4a28fc49c46758b3623ec33a495f944a081203ac07b00e925661a08ab0928b1d344bd494192f222ec2c786c8927b34843c88a130f3e1c0c1158a830906368c6c989b7144224ee5be8d3490ab21544c0492f89820f8435d807f059209ca3dcc7b30f722642341c683132d24a62d687fa896b26043fa84b49247269424649199a6211ca48bc59b1329243e0da876a90a701fc1394449867a214a200c4a9094e0fc410384010891241e03e80ce9207059c08a816292030d0c1b948db84e6087c03f8b488a8b017c2a248d991f61d444c447718ae225d45d08ba90ee1235e5f2895d180223622f1c983119e178a46ac97108b21f441f648c58fea1b543548714916f02a415345ad870a15c45d48b3f17ce16b44af8976916b368c459c48306fd22be15f8230910b08444b0456b8b8e15aa291cbf30a45096e12d8d9a910725cc04388c491030b7416a8a528f8b0814348474983ae1faa2fdc973163a24442f544618bf617e21bfc3a9122e2a0c3a6837e87a311841e844e592fe1d243e242c985922462035c08909ca037a032c06500d6264a43fc985129a1d442a7486f8d862304433486b930a246c53c4869838e1c52433c6a90ffe1c5242dc6d1136521560e382d910b10a46360829090a30b345754833878621fa0c1c261030520c639e8afa903b01a4032831080db01b418645878376161a408c3e70ebd1f9616183e704611f7e49088028f8f235410247af814a0aa22f2c8170bc91e7655289808f2f2604492893689eb26142cd88fd09e903e64b98ae501f116964c285a514510f7e0da83de8f2b199c1574787930a166c5154783894e26aa09dc261120104e609d81388ef701a403789928b0f04642c3815a8ee305bc59f429b868a0a6a138c64b04e11db61f889968ed725cc07689ac8ecf2e2c6cd475f85b22b4a09cc13904091d361e2894f130913d627a8a4309e51d2e4b980ed01c91cbe16184348e5b30441b1472981b60e1458e81e5160d1c8e3718a1708e108fe4bc8925047d171659d8b0a8a43036429085c48e3b227c3618b3c8e0f25ec04f89810e861cfc127470592e20ff427e86ba87f725c424c83fa81f303e410446f5891e0ca2364c81112f11b163a6874b049d1ade1fe86ba8ab328e42ac46ad99c20dba34fcab70c0625da04fc09f00411a2e4bb86630d151a5e2658caa8d17180c55b46898df2225a342c14d0c7629a233dc72d0e5d19e61618aea8cbf258419442b985720b54156451581a6145227dc25d09f50d9e03f89c2845708ac1b3465d8cf628b426e465b88b225c2303c60712ed195e1d688fd0725193e01883e88b971aa43ff893a8ad72b3434f85ca86ef193c2b3856b14aa0dda31fc03b127918ae3548980899f1294267462587de1f4c20983f4879b34bc1e64231814208c2306c9db199501d60bd80748c0f116431b8186835b) (ReplayFast.packedGroup 6 0x4842ba8431122e25da004c0090ada25d2004c565129e260400486c3148625fc2408976801315d454489c90862189c1b88573086e20941f989810aea2724218812d12e6209421b828107060e341be82fd12ee12044bf8009036a158c4d0828b08b500264c0848112fe253c02c8a89104a10dc46086270aea272421888f303f6188400486a9025a25cc4bc885f102e080c56180b48503209421b894f00b2230431389810aea272421888f30696249c354812d12e602a424f81b509460d2c41280ef01da0a04579897e894706a402a8047080e071c3a5828115e625fa24fc94f00b220944168a89086e230431389810aea272421888f303f61884004834b0d5204b40548979093e253c41284370c4e26042ba89c908622bcc479449f92fe127c0e3887d11a2080a24fc97913021aa44b9884107ba039c044845b0fe225044bb43f38d8a25fc52143d992fe076412f8544870f253c4128981086e15d44e48431122e25da1b8c84513110a2e0e380b485030c4c1e441a985ca071c4914059825a25cc55d8371130215d409084310aca15cc3108627050204b400684370152129c4f689b3070e260435381a903ba20944a788f3075a1ddc4bb805912e6014c5b04059861e0fcc4b98053104a26040498059104a071c1ec88d1051618f453086e280b3298459e834d12ae038c073885f0dc6016431e43f384be267a1c3c97f090225da1b8c825086e253c4c08575024210c448b8976868f253c412899b059f0eb45328a4112fd0a2634f8522850315b44ba412d825a2604161803b0fd225fc2408976825b128c24f8575040e13140008981086212944a78803104a003421b80a903061b3c2b682cf12fe159405886bf12ea097c15f81dd074e267c02f82810f660a244bb859b11e60b6c003837103c201441c184f1040a0d1c0964371930221bc3ff84d908b50036006897f130212044bb407b92e6014c441400d870e253c412807b001a00441328371041e260421b80a9110e1d4436f85a9059623cc1f98976870f26041c3848112ed0e1e1078981070e12a426d800d002209941d381dd1331136e35f824e870f0dc405481e086e326044bb848106e20e1c4bf899903b1052626d84d90e2904b6086812d06e61d240a446c5929e1b144ce897692af249c1ee4841874e1784391483f91821b1a40bc4a709520fc440b898313ce068a40bc7f50ea2167c4d947b18f7a1ec23d6c04701d110de48d89808477093c544823b045a0d3421b4143802e043c1888067159d0336066810f0285080e1f78203107d130e4c0873f09851db60ee868f10811afe06284310ed9142e67e87bd0a1506ce40b831d03661afa34ac695023212ba245c9570e29115e22b85f30f5a122a053c9790b1e192c053496b92d6170a3aac6d50eaa097c50387c88e03170c5b28ac90e0108c6161823090c715944bd421b90c6086a33ac91b0ce9099e1d683a704cd0a0e27c898084ff0a0c13f8a5287231dec48d839091972ccc598810313be292245ac10514e91e1e1a5897f03b20dcc15d89cf04ba15120aec9850e821e1a0adc15d02b51f7e465865512961f7a20cc9b7116909e60c0841880c71b54543405d80c6017413c4aa585862aaa2c6c975173e163447c492b91ae2d12183c971093624aa167c6cb059d0c16182830716452a3654689828ca706d432940b7817602dc12744ab917612ac231416382c625d254ec6a7154d26b64d6826e94d329a469349a193021aa44d0477f857e1eba3bec77d0efe2b246654a9997b6235a537c6c313061aa42798a6e931f10ac0c145b9870a16e2290c63708b2242429045f98b3a0f1431744f1877e0f044c7442788d614b421342038e4e1c9410184f10bf1107656c841c934f014c16c89a694af126c19d49e5847e27124e5c73d13c90f2e08183cb168e144a47ccba9167d194e4e588f88957193445d418d930623644c040cd819a022c329417782ee06342554a4192361d04479492b925625c2379c2c314ad109e3ff842702751b6e4c186db14821bca34cc97b0c9604aa259c5df096519fe34c867f154d28565ff8c1489672854259451f81a6147a549c4590991147e06c851e951f152c5234a8d901e1c8a382c7990e0929e646086d516791b460e085750dbd058e08a816702c5172e088814286ef25cc3fc89750b96106c368837694ef00e40b581468cdf19bc4c24a478c6e291a4abc1290e3d231e31b8956839325e4325846f118d035e0e480d694df2494535c42b06e906761a6803b043d065e5ed856a80af065c0ce80570fd527d60b3802c903700fc49748039242195445f88028087206c4c2401f92fe07644fa801f008601041394a698f7234a252fc4fd07fa24ba52dc10f0615291e22980f2948b112c25f4487875a0e9c2434a43859600ec3f445ad86820d5c19f406f931616b2034c06f00d2058a51fc44b094128ee1a081bf067d072e0e580d686270e9c19b85e10626043c10445e183ae178251cc56512f5032e4b881af0076032a50acac90b8521ae4358982935f331c394c5c3142a335230bcbdb12ee2fec30b8bf309ab1ca426a48ff962e26ba45acd930f4222d232dc9730ffe09c219ec33d0cb6112209bc13711fd28d63bd891b153526be30189bd12f2000c55782088b4f21c41f185a7041513ce41384f28f4b119c3d687a492d3260c49286a90de5)) (q (ReplayFast.packedGroup 6 0x20fe03080e6871f16e45738ab7197e2ca4465838e87b325fc1d382bb07b1003e00788090215146e547897083d307a426e44d98faa1362164c2c90576146a417ccb50bbd1ebe16187ae8fc71f8c4c047b1905628ec4bf450b8f62142a3d7c3c30f5d20864b987f9094a205e325890c90070f9c47689808c671ab43fd836e8693123c31983488b1b0d842c68b8c806f0b0c01b43658a220d943fdcac9198d091667d877519f9088e12281d5044518d62968a18870b208c0d14361870a2cfc1b089d50b7118660e3843513e20aaa2ffc56d12f5056e0ad89748a5f2f6c2ff897688af25dc2c786190a5e115a2ffca910bfe180c5f98ae68ba718d42e9468586961a1213fc27f0fd5172e0d785ca8a3b25dc29c8a31040e14741cc47e38fea048237dc1dd0aea15dc12786a50df609844c047c792fe07641d389988f7f1dec37147b3875e0ec4499477d8416203c4264037806e20823b8c8f104e91d7668f8791142624ec68d893d1442366c6ce83bd10ee11cc5198d2e8bd725cc58d89350bd512e60b78b3e877b0ef425c474b886219ba3a4cb4f12e11a3e0b78ae68cf716d44ae455f93021ffc52745598cf621c224fca7312f110de55a806d10f50fce5fd872c86e30b0c36a8aea868f0d1c4a9837081b7036c59f836113aa14aa1b8c437093e27541f9898506e22aec58d8559093e2e842af8b8c8ab3036c59f449f87e626141b88abb163610045d48559086e05bc59f4437983a10dc5ed849e8ab310dc60e83f3130a0dc455d8b1b0ab22f6c24f455988022ea41b0858d171a14aa21bc3f3130a0dc455d8b1b08022f6c05140fb81f625fa1b8c371086d03ee34789090ab203ea39bc4010ae2131658e828b160d10de60e84c5086e17c45ed849f8e6e127a21bc967171a10dc5d044c58b6616d42fe84c48e83003441581c7149e25fa251c5b30b6a17f44ae84a286db10041b6436599c60d921b5cce306d50dbe671836e8d9733841b546c593b61df235fc9db1999190e321877c8cff190c666436398260d8a2ffcc130ff50cd619a8be88be30cd45f5400b866a002a051c0a317d116d60518bea8b67028c00543b987722f9a1c2c3850bfd15c61c2857081b7036c2ff45798cfe081a0cbc579032d16862f885b48187030c2d0440d8b66103234fc6d709fd19a64e089768c9f1b5c516456b8af215aa140c82f0501054e41381528c5b269c4b9462994ae25ea0cec89f0339032e31b80ca86030c044c2461d948e25c22f2c9051155110e3a1844287ef0fdc4b945c781761afa233c61d1309115e23384568b53252440144f38d9613ca2b1c0b90eb9118605d84608ac31cfc2f240998b26026229bc0d911690dc62b0834706e232ac29b87710abe2d9a2b0cb1d01b61dc42af8b668a6f18a44c08983070a2c1c247863701b62c6c09584e910dd135610784d6876f1fe44e287c8868f13545838385068e1dc43df8b66868f135458383850ae2028c5f58c1d068e0edc5a28bdb11ad136e22987e289b31b0449844d589aa123c58e80db0ae2028c60e84d90ac21dc41a38beb09b60eda299c3c30c9d136e54c8b4489b317a41c544d5983a18dc26a84db163a036c2b880a309b2163c3348a390715136e60e81e509b2028c19a89671742157c5c644d9868e136226aca390ada2da21f9c97b0aca136c4bd894f07172e8419a8b69068e30741db8b45071613541f945238eb2277226dc56d12f5127e2fe849e89b30edc1c58b44898b0edc5ed892a89472d141db449f92560eda1c5cbeb12b90dc61c58b8d12ce028c1b88c1d073d0e2e1c58335174210de2af897a8803036c2b843f397d62f9c2b4438b983a0dc41cf438792f22fc43018a1486e3002c2fe8bdb17d10d1e0058beb0bf90c0e4b98b1d12220db2167c97b0517192c37a42898e82260211dc56712e908b62e3828883b732fc663896a80f725cc16c807a80b3154c5654009815210dc00489710936125424c80590aea076c1c58383130210c435483f105fa0f24460852d030204840e382a683b7189c21b800912e2125424c83f10c5a26042ba843111e60eb410380590d52126c05481db001225c424a8499130215d42188207093602a41e1822d12fe097c4b741db918215942968153070e08ec544834d03f6076c0e3897f0c81076e4c086a90e3e167c45281da845b1aa42b68975027a08b451d42818a6e0c0a101c0251475054e3698996829f048c5774149866e0f22089c975037604644c9405980b21d3400489710936123c24a849907e2260421b80a9049e1d5c089899d12ed044e4b982d912fe190202cc00912e212544c080590eae093a02cc627086e00244b8849509320fc431688f30936123c4b982d912ee23f44bf89a2801b0b0c15540098aea00244c0805900120f0c4c08153001a071c3ff8973016a25fc240897680b31d443ab874114aa25fc4b9882a801b15d44c086a9086e19dc0a7852d13021aa421b867700120b9c4608575078600344a78059068e080c42b814f02921c544b981130ea6081c000822d12020812101c56d12e9054e004857505ce2604006843712a2129425384a90fea26cc42d840112e60fc400081dd02a6166c4bb4153859e261c4258203068623040ee89810d520eb44258373107e1f1c0a94203920225d43a9820482a714cc090412d80fe2a5a090c48b02a5016640a8981086e) (ReplayFast.packedGroup 6 0x293c2eb85c900d625a41cc80a9031617144ec460799f6162c5d0800b0d1210045d484b90be217f465583a31a76180c4c086011af634445ed809f17ca1e045fd84850e5a1e145098c1d03090a3e4c089830d5204f449284810b162e843448401175212e42f8863708b21554325897315b20b041c38bf10856003c6d5860f197e1c44552828f149e2bac2ea82cd15ea181c25f460f9bae26042c58ba100161a242008ba9097217c42fe8cab074634ec32589730c0618046bd8d1117b6027c5f2878117f61cb455086ad0f0a284c27f8cab1a7626043008c1d0309181e08384d6858317642e68b8715ea208c32b85be834715d409d41859b1633ec6bd8d1113022a842888d1f1a66238451085c3136e331c1ed8cb31b363674548832310ea23fa09ec9831302155409e89810696068c4c084810309068e4b98a1109a211ac307840a827b015431b898108b2260c35488c112f204f402a86370376162c4c084591306155469d84811bae2fcc0b78689174210045d484b90aca2e342958b3517f6002c2f885fd195619ec1d18979028a19641a586011af6003c6d58d1109d22b641ad8b8706be195c67d8bdb0b76181c5738111127e0d8c3f38643090a1e1450982c1197e2a9414781a315d504f64b98a1109a2139c2708417082611ac26b813d04da2e1c1fc880b07c619943b28606827b260432b817507c615d409e46b185d2051427483b30cce01ea31ac65707260e9c56e460f849e077438242c199f6362c6bd8d1113022a842888d1f1a66238451085c3136e331c1ed8cb3166e2c5c58a418585d2208c4bc81450b1606ec02a84e915b20ecc3338b871012220c04382a91536067c16083af030a22040b24587918218d204fccd319aa1cd453887310e72027c307456f8ade21f2164c4d112e506fe20b813a832f071c16c887d1305003e1e1800e827b09841fc41378b0e1b1a007ca1d027a260409b800f12fe065c415825f12e6192c4bc811f0aea260c31d8242832f003c4bf898104be04dc530898311b2047c2ba89c50d6e090c4bc400f85ce04dc0cb8981068a242422c833f130606fc0ee811f0aea1654130860912f20b244b98aeb15b209a4401810d001d065e2aa8980826f1bfc173898100aa28ec4c181dd0e0a04dc13687670d622b644b984e1032d1ac65c389790856093a09bc981147215544c182e71476077438281cf03b2162c02a81370f5a11641738637028a195c3d781870b8a0f8c3588743049d1eb64bc864b12e60d6c575867903451bfe173834107b1068e1668546826f15544c182e7147607743828481039e1164054848f0932125445b8961026e0aa44b984d70422068c1608219040a25e40bd86570dfe220434247678152258409b8ae88e0b1cfc0a9427f92fe07641d3827b00be09fa37dcb35117d05660ac857c8dc30a0c35a45d78baa175c33b46b793062604354892508e22682357c98311a22dda2e2c1250b891a2658e84e9163518ee47d897c8c3b00ec4c546098a7204ea2fac7d90be916562ba842b0a53098421d44d588d6060a20ccd1f083110565a0880b082a13543f6441590161fb4107852d0df5102e5a0841486130c24038852908150a264a782890b290d6e083835a86cb1afc1b245df8fba215a2edcd9b1b3a1d9c4fd88730e09172e5ed8ae6896f07fc25b43738c1a0dca238c5db0baa28f2226c9c509b1048e092812310ad0c1e01d803f060d0dce3cf851111890d764ef861c86b7048c22641fd930602c444b86c708e2228c0fe411d824a1ada08dc2eb06e5025e1a5881d074e2ad41b98097023604741ae835a8b8b048c1f04301930a205418045bd8c761bf225bc6610b8109ee4bf81d9074e09ea24fc6e10d1111362e28308885f049456043ad902627b412788971072265a19ec44b04650b164bf81d9074e09ca096c97f069607641d382d1025a09ca149c637114a0a1c1d685be848b375c0048dd4838b1ff43f88940832f093c30f8a508187274432b409f8c9a191459740779052209c2de856d12ea05bc5b48b8d1742209c4148813104a261426b8573093e2c142dc8b3512e210ac5f98bfb12f20514226896112ce16cc2da85fd1956098406183a3112236ac69d834b041e18046eb8d7b10462b640da87ed040a2e1c4bb8bdb082a1abc09d85990c6e2b9c58e81c50c120cf41b18077045e190c04f8cbf0d0216c45508ac5085e08240cb84b701ee32cc2ef863312d60dac3c48a13048a0b1415d840d0b76195c149828d01c909164b889770c6e2f6c5828d3b069632ac5c6821f007e151c60e86ab1a0e34842858cfb048a2b5416845bd92e604ec4bb449f8696083c35482c3168225dc09d897301422b6430c87ed093d0f764b9808501da123218ac9d1062909464bb8909046609442e585bc8033006400b897307ba02843d648f1868a0aec4df4755938e1d52470c97f19f618046828b2091bf0f0c58c48c78a221812462cd1f137222ca45fcbfb0a5d22d668f8789083334cc5098a21083122ae0ec82288a1735ec28587bd08e634d46bf8b4c90d7208c4354617983a25d40b78b69166a185c29743df87be25e2452c27b133e09d44b8807f059a18dc25f487b8686249a43bc8c11189216e31b89d28cff32cc33f48578c6e2a4a426c3a70725212e46389768b5b0b9c2d64671917e2484338484191be238447d81f7061d))))) (q (q (q (ReplayFast.packedGroup 6 0x3d4172848d038e184a14fc05510160c641f6869105910a4e120895483f325cc3af41f592f2192c4b988a705d2097c0ec82bb0df21c1c2eb829282ab1b0c4b9866700ea021c06f807b02aa07e2078c58b001e26144c188c111360ba4411825f130218dc02a811301e22bd417e81f512f228d4404817b053e191c268879916c21aec37c429f92e62b620b8c12507fa122c0ec81c7153e24ba0acc98113061aa431b86550c8e139c2708413082e1174570842108b61014392872702e214c416d81590fa5012e2c18b370916071c0254013802613ea14ac57d04150a1e2e1836a83ff1ba416f871e832302940f041898faa050a09eca63141d035e4b980ab015a26144e883a701420b640998659027a051442d866715ca035c07c87eb01c205940c481910729047631b82af12720b341ae811d041507a60c1826114a1050e36683b6827b093c00081450ccd023e35086b480ef260435381e9143501860308440801f26040078983130a253c2a7882509be1d64127400f801e260a014c2d90c81003e00789810052047c2ca897f00aa04f40078029023e162c4c0859502660f041df89f103760aec03b827f02c901de4608119095d00a609e800f0aca1d344c0858b03760154014808f00aa06ec2c58981027a003c2b2802907820efc4f882bb03b2050c0ec8565069627c43a68119103a2bd408f80770401050e0ad811f0aea04cc0b2827f04c20cca047c97f0856023c4c089250232047c03b82fc811f056c08f8575049e09840a981dd066500a61a583c1077e27c42aa8295026625fc13f820103b220740b2400f9306023c4c0863703fe04f42b289810c6e0aec007802908b218840a14029827a162c4f881bb00aa00a20ffc97f08b2242429c8621023e15d4099824f02760984107897313ee2b64484897900aa0d2c3f6841508161714560402992f20d2c09986590401003e09e8981001e1d3404789f11026159435489790b1606ec31b805509361b543fa82a5053a018c05b81330aea0d2c427889d0cb227143e487cd0052260432a86470d7a0b02014c97306b60b94035885d0cee093c0ff89150d0e141c5a0822507c200a41434201857607641ff827b031b292c4e68224811f260c2b28621011e33ec688898112fe18044bc858b0d122e842008ba90972003c09e818d1a7635ec3a6800b0be217f4655867b074630745a28643090a1e145098dab0902375c5c6852b17e605bc30b8cb306ca347c6998a21136e234c6bf84731a5e346c682845906961aa431b8055023e15d4099807704c21054582820109d224d4235813b0b02025429688e5096508062e289810b160d6c58584c10a8e10a40ca86610b8208040ff86b30f521d94560408f92f204f40c68981011e159422c86370c42050e15d87e9007e290c0ec874d0b1601540e985c50a8e047c0ca84d116161d8403b84290666198408985c103fe0bf2047c13d004f0aec4f8827b058a0ffc0ec834b07b2273c112802707020de44e8808f007a050c104418d869604f43a689810c6e126c09985550daa1fd43aa897f03b20a540e983d907fe13442e4413d930204f414f818d12fe10ac29c824e831719e40c542d78cc62c520c6c18d053e192c4b984fe853f28744c0829f12fe04f44bc85391212116431b8621023e15d4099824f04c204ec10789f712e62b641a587ed085e102a14fc9830b162e84005868908022ea425c85f10bfa32ac33d83a303762604007813d12f205bc2b28b8d0a562cd41b18643031a0154409811f0aea04cc30b863b0cb232cc35f863305f2097c15d858b037601544d1829f069608d412082d7044a0884089815f039a00cc5408a7f10120e5a17cccbf198e04cc2ba89791a7636ac4c082f90c1225cc27f42f9995632cc688898119fa0d9468f879119fa097c15d83a706960ffc1c98a9505f2170c3f38d0504de143a1b1cbf317f6172c1b141d384be0aec0ec83a71486206c3f4418d827a003c4c0858b0936254c0c6864b0c8a193424b81d30aaa1b543fa8755023e15942ba824f0a9a2714327835b0d46213c15d87c9096a07743eb87cd0f7212ac14941d3893625fc484873d0fa214844fb81231369063609e8979070a0634307858b070a0634411800f12a626042aa849b0eaa1b540dd897900aa04cc32c8713167a0d3415d81d313760ffc104460f92a6126c3aa89810fea1b5441182e91306230435480b70aea122c4e286af057628d4403880887ff07641d3805e870b26042aa897e831b25e409e895309361d541d3818d072504f609e897f07fe192c4b9838509fd175e12f898110460bac57a8667130614d42ea8a17055a230435481c709161b821c2c3ff1302183c41189830fea0e1457a80b70d5227142eb460f827a25fc1d387868c0f0b1401e80de87ff04f41ff8607027a25fc12f897902660d2c24d83ff027a25fc1d381d9130218dc36a87f50576017c162807f0b92134430e821e8c0f0d2c4bf825f05760aa400f45c98b1606ec02a8659130625cc358887d0aa608921ffc13d12fe0e9c3c342c18aea260408f89c509ce138451f83ff049d0a3e30688c6827b04cc09e426d99660d920c5c851097d04f609e864b12e6260422c800f1b56162c5d0868908022ea425c85f10c6e01542aa8ad905822fc41c389830902249446086a91bae0a3c136825f0c0e32fc38882d9154a) (q (ReplayFast.packedGroup 6 0x85415987c10f862a6c11a877b024104b615d8637004e1fa4091c459060d0476007859b0c6e11ea08bc20112fd044e2cd895111b103d64c08983138a206435740c78786269204bc4590b2e18dc51881bf020e062c4b9400f8c3e003a03bc97f0dee0aec0ec8853097d01c64b980a107b9015e4bc8205025e045c02b8164809725cc333807b040900863368d2e801f260400780710e9a047c0788982801f01c41e180711302003c3a68c1d07820efc4f886c31b56132c688858b17421a242008ba9097217c40dd863700aa260c6c583310d5215d42b288c11af605bc5c6838b0a562cd42b48b450c42047c099844d1a7601dc6eb802110460ba4175882d167a228c0258981001e18dc22c87dd0306083c4e8829e809725fc67e80970c961914326892515ea1c8c4b98a690232175429a85d90cce05942d5816b0d8a12143c28a13009625cc02a871105b21ad417281e70239012e65f804b06e5025e2c58ba10d1210045d484b90be205bc5c6852b166a15a45a28bf3012e2fec29786c4812f25e40b7858b17421a245c6852b08022ea425c8b3517e62fec29781bb00aa19644118d3b0be215a45a28d7b130623043548d8b0d8636ac265897f19fa121404b89790b1606ec02a86591182208c4f180de812f32fc30685110eba34142e18cc7196607c415d82c504fe127c37b887d00fe059426487f1023206540fe402180aa162c007807113062304099833107820efc4f881bb00420b0404b800f13060cc403888c100420b0431b89f10b9a031a04bc0d712fe076415d827f02be025c0b240df92fe076415d82c507fe127c37b807f07ae18fc25f40d792fe0e9c1a581d9057609ec1ff806d07ae10dc01c8228818f25fc15d812c804301542c5800f00e226043a689830aea047c03b8dd70c42113469d8c1d17421a242008ba9097217c40b78565171a14ac59a8569168a0e2c1988d7b1b1627c46d584cb1a2206ec4bc8bf317f614bc36280c708b21f74300812309aa09840c181e907a20224249811312e6375c099816f1af6362c6d5802112e60b6406b80de804332fc30686ad0f0a284c3cf88b31b46364c4db8a211a66347c36585c3198e32d40ec802117b616c407a411399f608f424289bd0f0a284c3cf88b31b46364c4db8a211a66347c1b28cb50b962ada063c0711302003c4c186370aca0cc4099811f0c421aa41e083bf13e225fc1d389830b1606ec02a834b03b20aec55a82c5025a09ec1ff827f00fe064c21b8165000629dc08c80c701e613440ab8b0b0c7a10a425b86da81eb2b9c28b40778e9a26044c18575026618841c4837b104a10c403b4071930201c4311811f130603c62ba890e80e3188400780f101ea25fc007807101e2192c4b98981023e18843118575089a20aa078c07105ce15d44bc8133023e188400789810c6e03c422c87dd024609841338635053e2e1a078c97f04be26040078621023e188c2ba844d00e2222c44886c312f2260c354858b0c6e24a424389ab079210cc0ac81810a8225cc2a4817108522c2a038c575023e2604078800f0fba11640fb80710266188431b89830306083c4e8829e81e301542c5800f0c46188408f857503ee01c44bf825f0d86208c4c0844d13061aa44608b3d05d20bac078864b15ea14642ec89730ebe07d2078c00f0d8607dc03888231306230459e83311af626046c580550b16188c310811f026615d415e8dd712fe097c67e8c1d17421a242008ba9097217c40b78565171a14ac59a8569168a113469d838b1b56132c688800b037625e45f9865917f614bc362848502fa05ac137811302f6090432a84e7082603c4149887d034e160c65f81f105c509064b983b2822701540dd858b130234440b78623026630746d5800f0c42047c2ba844d17421a242b28b8d0a5610045d484b90be22cd42b48b4503ee01c4411897f19fa097c15e8983066235ec4bc8bf30cb22fec297838b0d8a12140be86c311822cf445182eb05d21aa454d8a3507620ebc54087bf056a044c0c085410a9210a40cb86550c8e139c2708413052621f444686b50f6e10b20cbc9731616199c0948197055905f66c589831bae34ec0af816502320bf451a817d17b6301c5738ab7196a0d943ae8d0503b609044d142bd90462604218838d06fa01de28686c3105a26040dd898307920cc4460891b086623cc08c88f502ca0af4322864d0a4623342ea807713210af60b5818102322e242a087eb0292150c002849d10f107de4c0811f0c4615d4487898280e32604038800f12fe099c2ba811f04c21f7422c81330c4218dc07a82bd12f22e1c14f40719302003c310811f0aea097c038826104ce0af2038c00f00e207da15ec7dd024611644c0863701ea18d44bc4267930212044c141f784be2604310811f0c4615d422683a7072625e4325897309fd01c64c08575023e10c400786c30c42188c4c183311182246c412843304ce20b44f188f3079206042f080710c8a193429188cd0baa01dc16d4071801e162c0dd8055026604640b287eb042605ac0b38981123615d408f84310c46209447988f504ce1aa412f85650c6e15042a18549087e0ed423b807105921bf403f844b057a0c9c42081f70ee10b264bc8193034a1852160c98114de126407a42af8df2151a07ac9831182260435481bb00aa192c4928a6f12e6041c1fd80a10bbe) (ReplayFast.packedGroup 6 0x1746d58c1d073e1e04242878514260fac5f88387168a06145fd8bdb17c9030e00783288173260c01389810d522494460800f06ea02e432f40bb95760b6440f814e812f260449284dd0b420f8c29a85ec80bb0b9c1014027804e123c4bc897307d6260c01389810d52230424c84d7091e25cc00480a912f200844bf8459000e18dc15381c705b2017405d80010e7e025c56c88088177009c2ba8960812f260c4c086a911822a6c51a8b2480bb122c2ad8b01029d015e3fe8670804f260431b800f00ae00844bf8cfb000e34ec6558d8b130612043008dd7004e307409585970a5a017404b8979000e0fac33c40978c6e003c4c1802112fe04ac2cb852d004e116404b84eb09c6134c2b181bf07da135c13089970ec60fe204bc97907d6260c010897f0c6e003c4bc8057020e02b405580c3146a04ac04b8827049d025e31b802112fe11642e2859713061aa4460800705fa05d42c485410a9210a458580bb012d041e4c1802112fe18dc0078057146a116409585970a5a009c00382a7038e041c413824e80bb25cc58d85631402106c20981bf0802135c130860910b22e8400089970d362ea46bd8493041607744de84b91a22042c51a826b00ba128c33d8b450c8612143c28a1317e636ac1ed89b7144234cc68f826d15222fec5ed8be48217260c35488c10dc6060417e405d82720172084c10d0215041e4c186a9149e230438f85c50dc60bf40ef8181041604840a88261020e0f8202ec2e71475009e4c1802112fe1c3c0138813063a093a013c7110e1e260c010897f0902375c3008637001e2fcc67d80071a7632ac6c58d7b00ba34446d5802712e62c6c42c851f082e106c200849309ae2e842d98ba9097216d433d85fd074630740958b450b2e28c432182610d3612144de878514260f6c4db8a211a66347c1368a9117f62f6c5f24027804225fc31b800f12f2015c3888459000e2aec0da85c5025604241358269004d04264c186a9118228d404b8a4f104e1cfc3c7827905f900de125803681a301445c3405d826216b2013c145025e1092010c6370042166424a800f0255008601080d10042163c15d80071a7632ac4c1800f0c6e097c013874d078617a46d58c1d0676079439b8575023e15941278ba1015209144b98b1d09ae2e345b4838b005205bc56c852b0b6a32fc59a88c10a5a15a459e8b450c862a8402e40d1930a260c4a7858f023e03c44c0405d93062304352872303de260457a85350212034444e883b106e0174092812709161fc43fe88bb027d04264c185351302249435288c117422c745c6852b16d205bc59a8cbf000232ac6c580551af604240698a7109161ab40e3812d0b5632cc66385c30d9604f422c87050e7e1dbc3bb865d0b9e16fa09fc66b08e904f667e83ff027904b60a288830409042629a81ef1616108c17083b5115a04240fd805d03861c141b382c480bb21c414a4027800e009c0548b7a804f008400783288043009c24c812d004e123c4b989830932135c003882b00ba1d342ba85870a5a123c4b98007015232ac02e874d105615b44c188c1167a18dc2ba8961048a34444c0800112f225cc56c8809130600a4460882b026636ac0da805500420514094811c825b26044c18985129e166c078411d840a020e043809080bb001c05482bb04be0aa2013c983004e26142cd894f023e03c44c040578b3a04aa013c98300ba047c2ba824f09ae14b401381250c6e074a013c637001e15943a68585195604cc4c188c107862cf4095859b1bae36ac2fc89810d5234440038055004225cc2d48027108e20f4427889d00ae054a013c98312e628044c081d3004e133439f87050ede0fe2010c979028a0e2c60e8b8d12ce2da42da895d168a190c0b780011742260c354825f17e634ec6c581b515b2199c32c8205005201d40438a290d2632fc5ed8b05152a01fc55085b90d5a2b9c30b8cb3198e26bc1b58d1f0f22020c49d8d1b0eba28846bd83cf077a211423981750041020e6828d0719fa2ca439f8ab70d3626f202ec9810106165c296859d12f201744c186a91182097c003800f074e28d450f82fd0dc6060427f80f592e606e44474083801e18dc095405d9306230415d8007001e18dc38789a309fe04ac11a89730b36105c26b805d11be2cf202ec34d03b2089a02bc6e3006724543c9850107ed00b62e58ab6800f001c24d800f0651001e0198585023a261424d800f0aea047c4bc863700aa00b4096812b0b3228c44c089830786204c53c889d036e1a9436a8953109e0f041df82bb026623041a5849b0eaa1fd44e28671075a1f2434386e30f9a08945a0821f122a00fc4c8800700ae08dc499832f074227d202bc87d04ae096427883a100be24bc28487da805b126c0078637005a1664095403392fe15544c0402d805a15544c0402d823e15d42c28133023a26144a9849b0eaa18dc4c182070d4a000415d86d511820d2c4bc805502ae00cc1a584d70576261401681dd0c9e2602016c225043e08dc11a824704920cbc0b38169027e00b453e83a114fe1ecc0ac40339302260c10386a50002135c36a88c10fea271443e848b0d0e1544112821f04a6095c12c803300ae1dec07a405792f22614404839707420e940d8865900ae0824041805d033d05660d8829682af0aec4c283d9074e076452188070402007c46d82251012))) (q (ReplayFast.packedGroup 6 0x13ba08fc40f09a9041e4c181070661044e2c7818e820f26044c18971023e04f408980c70d52015440582e7170e05fc51a839d11821b0c51e81190b12041c4c181b30d52105c500846b037e20640f1862508ca157a083c973036a0284083815b057205a41aa41139302047c4c181b7027e260c089813d04be24a209fc4e5049d04f64c0811f130625c40d9815512e6053c09481510fea04f409f415182a2014414d8a27106505464b880a113061aa446086c30e3e071c006414f92e2260c08f81b302aa25cc0a7815105ce25e44b881310142260c46084af02322b6c299415787a60dfc1448dd682ab25e42c7823f037d05464c18979124a1aa42c789090f9e1cf43fa84890176035423887130e1204fa0a7c98304be0afc20f814f0252104c4b988af027e20aa0a7c2e7057e097c20f898312f224943548abd06a6230440a87a515ed04fe360887c827b0b9c14d411f930225c44bf825f023e0afc09f897f12e2097c08f813d0826105c4bf82bf04be107c4c186a914c20e4451e814f102a1abc0b98430829f11f44bf413f92e62baa09ec2ed05de1dfa09cc7cb0bca11d2019c9c50065047e4bf89811306044c23e411d8c6219142f7866a81bf254c4d98290817314e40df405b92a6230a013c985123629ea003c98300b626040038027092a13cc12740818a4e202a02dc007004e260c00786370aea04ac08f859903062602019c447040d009e4c08983004e016c3a689850b36153c3ac8757049d009e02d800713060f0c19880270c4e009c2cd8dd70b1e1664007898300b61d344c083c300ae001c36188c10c6e15d408f85850aca093c26b844d01622cf409988a3006625e40a2898311821b0c000838b0b3a260435484cb12fe097c02a8667023a134c040897f0051020657086ed0dd202e435d8205101500ce4b98a0110b200cc3618b3d13c60202019c59f073600cc085408192fe0e9c12f8077124e037a013c00f1306016c3a689810786001c36188c10d52132c6bd86370aea30746d58d1119fa362c3178565004e02a42478499092a09144b0858502de04cc5c68b69071634ec4b98b1d09ae2e844b3852b0b6a02c459e8b35114615a45a2811d12f202ec2d589250d8a217c24283ef010225fc0144081997e1c7c30681c50a2202044ba848f197e05bc5b48ba1163a2e342958b350b562fc426586030272170c6638cb5156e2f6c5734139930213cc3c68cfd1a2234a415140818f1a347c2398d290f2234cc5098a21077901e64b9897f010201e441f8440823b30745c6896716d216d40b78ba1163a14ac59a8569168a00044b98d3b0786260c46089811af636ac6888cfd1b1601540a281b50cb204744b9897f0051047665f8781090a04e44b981b503e22b6408e4139954214443ae8d050b86331c30b8cb281eb1c04682405b80b612542cc800f0c6e04aa05dc979124a22f2047c85f16a1010e4a7804280b702ec31380bb0b3626142c789790b3a25fc12f8a9b075e0ec42cb800708fa1b3c4c08983146a2af417582e91046016c00786370d52230417e810b167a04642c485410a9210a407a8981130625fc12f8a35000e003c31b81f90322023a07ac0f50cce06d40ff813915c20e6c0dc86ed09b504e617582e904be01540aa89d1025e08340b282b5032d01de37c807681e7040428d408f92fe097c4c089a3057609ec16281c710aa01fc2e280f30506082c266808e820f015408c858908bd02ee4c089830176016c31b800f025602a44bf8b7a817726144a7882509be093a02dc05b000e165c24d898112a602dc22640b9810e01d42698aa30d25016e24d800f0c6e04aa013c49b12a615d408f844c8043166c4c24007804225fc4c18007130a12044c040078c6e001c2cc800f092a04aa003c02119f6009c3a6805b0bd2003c2b2838b1956307439b81e5163a2e845d484b90b6a05bc5c6852b166a15a45a28643090a04cc4c185750cbe209c4b9833b093225fc1448dd7078636ac1e083bf000e34ec6c5805513023444492860104c21a9c49b878511822bd42ca870502161c8c1a581191af607745788a13066605840ad816d02d2194c659826d1a3e34cc51083bd136e11cc6c98d2f0f4e346c4598d051b46170c6cd8cc70642258c65f405b92f218dc013857513e200844bf845919f6001c69d898300aa260468888c10a5a016c688898112f218dc0138575004225fc22c8cfb000e34ec02a80b90152123c4b0897300020b6406140b9930612046eb8601183a0f0c6d5874d1956362c2c28565049e2e845c68b69071614e4382816f0696259c33d8d7b03ba2d045a285dd160a171432185830b72121402e80ba80b702e4054848f12c225cc0008705036a15b40ee814502662b6432c8809040a04b40438693051a1234048805b0aa6089205cc575130612046eb860112f230741e18dab0e9a32ac6c58055023e16142b2824f04c22e845c68b69071614e4382816f02660d2c4b3867b1af607745a284150666190c58285c5065e12142dc816b0f0a01742c180b881872b6409640bb8f0a02e6136841880bb2fcc37d40279306001c0108027118225fc1448dd708b233ec69d8cab0c6e26046888ac7124a18043548973163a10042d980b90d1a209c36985390e7e1c145d0810b11ca35ec3cb81dd17522bc410584b90b6a17f406180a9017632fc09081c7054e) (q (ReplayFast.packedGroup 6 0x24943c1829102be12a42ae881902ed020600289810d522494161881300760d14018822111821cf43fa81290e761aba038c979130225fc038816d12e6192c0b087f9094a0554194808082db0afc55589fd0b4901c64bf82bf112625e44c0898300e2001412f841f02da055432d80a916f505b64c18979130225fc449807104be001443b867882d32b1c4b9403193021aa42c788ed000a0284161803107d218641088a73118214b438a416592f2249405d8a2e82c3260402182bf0c96260412f8887056202a4145808105090016003800482bf1fd436083f482b71e0c09f410982f204220aac973094a09c20a8c74d07860c02063c981018e010a0a7c88b112a053a09bc981130624941ac814b092e2244445824f06ae014c3538136829f1c54351824e829726044c1800710ed04961a582230249051e4bc8bf10c060fca05fcba10d5602546038c09017e2ca43088af0827b11ac29c824e8273261412f884c82531c5c51b871a824f16dc5d04125955a082208fc0070101002e00585fd17b60cd208ec0b90b0504662fd868e8227232c04a40f392e2123c07e80f2820f0bd41798444803b1b2c3fd836a802b007400d801512e2028451541058d8a025c24288b48203234c1e283d481ff232c3454097997e183404b40eb80760d2c0e78b2281b31b0c521405985960162069c50301d500b658383610b722cd42d5897112f2180c5f88973163a2444016868b03b5033665a8cc712d503264b882c30076033205fcc090a6e301a05cc0d301b22bc2057c101020a2bc200bc015002e2a52053c985102a19d204bc5110d2e09b2040c0051302010e4c2859b008501c64c2891d060100b60168cb4802702ec03580d4800b004c0638983066225c40028a4312fd001600989711306025c002817900a20f9c4c089d709020d2c4218b40800b25c4161801312f201c43258983012e1674040897f04be03fc05389710026025c4c18071010225fc07f89791302208400240a783c2268c4c080a9038e2494237811916a61a8435a87b504f502064bc864b014e15d4409859d121202040a389788103260405c811f08de02ec44f84f30d921df452a85af0d3101c64bc8013130625c44b98abb01fe05444bf4013815e105c0388097002605e40bd8983118225c402a803b0226041c05280c9068a020405f89810aea182205fc97f039a23c440680bf164503264b889830662032404b8013015e260c4b8807102f2015408980a5020e105c4c08439066225c401d82e9060a0e4a064ca4312fd02fe195872b058d02be0388097002605e44b8897302b101c6038897f0daa025c009817902f6260c460881312e2015401d834b059602bc083880b101207344df819d164629e439582c712bd02be4b8807112fe0b2c4c186d5069600ec04b801312e62b644c0880916e207344df872b164501c64c181b7012e004c4b8805500e2105c4058809019202bc05f824e8193032401d86f280e3260c46086d5069625c401d8565012e004c0bc817b0b3a01544b981b5020e0b0c0508ad900e20acc3158981038e0b5416e871f090204740988527067e0d440d5896d072504760db8331049e088448984430fb5032602a880b069606dc198824f029e2d02009c971023a25fc06482bf04be260c4bc80970b3a004c2098a010c962604354892508de02ec092827a802725c44bf825f02522304409859d12e62b6441580b506e2004c59e82dd114200ec4bf82bf04be0b143e3827f108a01fc0978684824b13e435a40c9823a260c04b805512e2230436a897912a615d4409859d13021fd4354892516e22a142f1848b151a07cc42f864d0c8a049406487250271049649286a90fea204c05b8a79138a227421e4033936600ca02cc03b124e076402c411d92f2260c563897112f20b0c09e8983121215d4460881312e602844c086a9124a14e422b8a8515ee2194092812708220474103846d14e61d043f8870d0ffa056a09ec98312f206dc1278783130104a61a781ac822705e429e410787ce202a05cc981124a11bc32585750b1e16a401d82c3014e1b242f780b90252049c207815502761a9c261879d05a618e408940b98176052c1a58a8a812f025c08389810aea02e204bc971027a25cc04b8979028a056616184bc812f04f44b889731302260c35488c11026041c29c8575124a056404b8125024e104408e8261040e11b4539865d0fe21c343fe87ab02b5025e0838983130214e4127858f13021aa404c874308da188404b415b92b62cf20accad91302028433c85330262289c086869482ab22e444c821a828f051c3688561130104f609e841312e204f44c1810702aa04f44c181070aea10440db82070f0626020aac97312f206d409484110daa06dc2ba820713020bc45b880890c5905464c08783027d04f6083813d130605544c18151020d05564b9881311822604354813f12f206d42cc82f1094e110c407878e82a306dc4c08783049d04f609e8980829f083c09987ec828f0704127413f93da2e4209ec1070e7a11ac21d4119902e25ca083c10712e225fc165803b0fd103264bc89250b1e204c4bf82cb0262230457a8af70232084c42f81bb144a2cb2002c979124a163c4b8803b014e15940e4820b000a0d2c06440ff84be08c2064c4a512a625c4165858f0c9604cc3f781470fd601f41b480c901fe) (ReplayFast.packedGroup 6 0x375c38141059bae0ea2080cdd7150503c62ed897081df12440c440db953a081a06cca1d01e1034624d875481971d2c4c240c7821225ea060c11f12f502f61ff897e816b0b9c43540af818e25ea04fc8df1309023e1a4897a808f0a044c14043851e025a018c3610771000e4c08003130a253c2cd8983104a153c26f8759049d00364c0846b008613cc12740038062260c001800d00870b0c1a5803b043e07744c0846b0e0a093a006c0311306000c4c0846b09e6093a001c031130225cc001800d00760d2c56c8b230116077410789830e0a093a00ec97301de011c0d4400d806226044c184811bae25e4492800312e630740b7858f0c062fc455d8cbf068e32ac58e84010c0234ec0028d7b17b6028c1c38b450c862a8400683c5078636ac021863708b215945c680c70196041c2d58ab719660334319801d0f12284c5218cfb1a0a34842858b29017202bc04f808e808700341e18dab078a000c6558973157632fc60e8b1d08022f6c0518387168a2a841a38643006226044c184811bae180469d80051af62c1c18180c109722f942d58cb30c6600743c48a131b16036c01d82c30fd100360018973183a2c742008bdb01460e1c5a280311302260c2408dd712f22aec1a38cab0c0234ec002800d008602d44c0898305ce04c409b83c30dfe1ec421581dd0e0a093a05acdab017a2f942b280c6801b25cc0018d1119562aec65f8c1d163a10040518387168a2a841a38643006226044c184811bae25e449286a9118202843008d3b000a35ec583830309722f942d58cb30c661e1450980c1003a347c6998a21136e0034354834b00760b0c0ec80b5002a036410e887d131a1f6a006ccfb1a0a346c69784731afe0f546ca88e71b561e9c0ab800d0a6619e46c581c704221d146c881690242367c59c8d9a81832c74200830309722f942d58cb3198e26044bc89250b1e2fc42e18729017202bc08c8871024d02f66c58d7b1a22190c67d84850f0a284c5f88bfb197e16ac0c28105002e0472001c00312e606d405081010ed6014c16c82e500f603440288b61155204b405e80c103961fac2b28573029904064b989810006260c01884f3020227c4361814505860d2c56c843510fa1cac31f824f039e22a2080c003028a25cc0ac40db99f634146908d3314420ef42398d2f1a22346a065c0cb1669000e50e89790c062fc458e840112e6260401886011a7600146bd8347157632fc26587810aca2e340b780db17b630742da88d717ca2d142d5860d0d5a041c55b8cb5019a00743c48a13130612046eb815b07860f046888abb0d8636ac01889810902375c46084f315b200141a5817f058602843008d3b1af6347c6998a21136e04046bf84731a5e346c6828cfb1b16364c3d388b31b46366c6ce831b033621d419183250a7e000c08882d1027a2742001c58f1302179c2bf80030e32001c483415b869600ec0bf80a10c0234ec6888d1f1a6628840ad825f04d609a467d812f1a0a06ac68d8d2f08e6003415b82dd1b1612b43cd415b8d5213cc05082a7038e29cc127413d841e093a083cae7019714ac2f48ba0802725e44928012806300c44bf8a428193075c0834031800a00c4028808192fe097c06b87c713a100c64c089830061010e12f82bf15d500c6361897f04be07643978b5f0e5621f2002c0311302010c00280810a7204f44b98ad9049e083c045c14501d60812018c0310662260a002c005010225e44c0842b0aea14e42048206810300c44c18331025100661b68b3e800b26040188043000a260c19880cb01021b4c4c0815b003211ac127401982b600c44c1833112e62b6400281b51302120440985650076020436c82c30da61aa44608043028a0d2c075830501920cac0458809040a06bc17b8395041e021c28e877b06ea00640d2819e82b700c44c1833112fe00ec16187e88197051407580a4810300c44c1881311822cf4450833100760b0c1a589810d52032c2b08909008600142ba81330aee093c3048a31089e25cc2e980a1036a059c04082210c3608e41ee40d5841e051422882048197260c0188331025100164c0857502be0014235852d1302260c2358561049d00160af898312f215d44c0804312e602840b4815f130625e44c0800502b625cc4c08043157500160af80311306260406a892d130200c44c189731026230459e8043113a00ec161834b0d52058405089790b1e001438a87fd0fe222ec128807f019621241cc41698d520b0c296808114e5035640988c1167a22740b0856112f224942c7824f013211b431080d500ae217c4a081c50add0586409889911722cf20afc03113060cc40944155890a1e220a7c34b115504a64bf8a42818f2e345b480db06c219240638b1c821314ac26285b8818f1bd458340b5838e1fd405a4031930200c41e18042806300c44c082e7008501c63dc82168063031c4c18071006225cc4c086a9118204240028042823f251c32a862e82131ffc2034071806225cc4c0807108d60a6c3ff811f029d01c6521897e8063260402180a10062260416180711306047c35488c101021c5417381090daa0562040c7f50c3100c64c080310786010a018c0c7006101c6028829b05de1f92018c98112f2224c0388081006205a44c14081930a247c0ae403192f226040388983000a0204449876d0062242439e87cf0bee)))) (q (q (ReplayFast.packedGroup 6 0x32fc010870b1522238c582803501fe26a2089cb05006a044c4d440fd916203a668d8a2112ca006a017ccfb006a346c08c8a21003603a407e802e8037049c0a68107003608aa01accbf006903a667d897f12ca1454017ccbf005d006e080801b1b162372073c2870d2e03a2072c0e50d2e039a082c2871352047c0408104823f344408f4125824a26a423441059426288408241439442021409c41418aee15d4077412f916204ba09ccb4b0f46041c11581011412049209bc8b1020e04be510812f0455041655c8137020a04940ab412f9572049408041298ad608b465a8298804315c40ac80208037369400d41059b460412092cda30035048665a86be820f36ac083411d8d5a047208fc36f023903de356878481db0dbc3c24031806215a2075cb350ad103a6380836a81cf1c0468340e58b86341a049c09312f501ee26b807a808b01144b940e38aee25ea06fc56512f503662ba897a81ab251433940d1877604f2067c2d91345010e58283610b722cd45fd85110086232c16b40cd8de21bac25f40c98aee1652060c97f12121d1c48540bb92ee11643f085f4800b252400240b792c22d5205ac9710c6e25fc22c85bf0b7619a4428840c816325c43ee82ae814b09f44b8401980320082002c7fd000900b60168984814706d452c84f6814318dc2e68575132a08ca04fc94f11f615d44be406b93062304391404f809e01aa04eca5f12e1026e354897f07f625c43ee84590c6e23042ba84f30e32101c130818314622584282886d0dce1e3435c409388d6093a047c509165d02362ba896080e325ec3248628809315dc2ba843112e2166c31b848f08ba093c367897108ba0a841d3850d04be023c06089830b8e261c05881dd11ea1e644c885010e9224bc3f980490dce01c2045c89f10261b344608b3c810b1ef4505408196fa047a03ac1d500e901f64a980d080f7081c296869a80f3071c16c812080eb0c8c188406195b2204202cc57701b1015656c804a80a3240c4ba404d8146042201dc24b007501260ee807f0ef209d2022c04500920822022c97301ee039201dc039029d00de58285eb12e100d60668d04806705041f0402f92ca24645018abf0f7500b64a7854e804315c42c6401d930a1d444a688250cdd006e6d58482802b135c085400d8ab22222002c64d08c5000e002800313060032001c01b12e60054076800312a6028413b82d90d0606ec07389790c52011406782c2803725cc001898101420054076801b010a03a402a88771305006e4b980030daa2604002873d01420054076801b12f2163c4c188770d5215d45b8892500aa06a400e81bb0176164200ac0051302005400189530e7a13d44c14015804226040018005130600b44b980a100f601440458575002900b64b9873d10ee1b542ba805501422dc400a803b06961aa43fa897315b20fac07582c3025a2024110829d0fb628d4468402193060084016803700762c3c0998124805b26044bc800500061e0c279824e804326044bc89250006001439e87f50daa1aa42ba8b710f4a1f6c00ec9810006001400a803b069625e43c182c3043a0774382824e802b13cc06f4005800626040028015016a0b9c010401592fe000c00a8981130600d4521825f003a001417582e9057e029403087d5091e26044a9857508c2050a00ec003130200544bf8983006a00142b2801d04be04cc064897f074e01444cc89d0803b12944a988230ac600b42ba8a79076e2dc42b9834d0dd2016200ac9831302000c01a8005003a25cc00a897300a60ba4175809d12fe0afc12f8b6105b201e200ac97f0296005200ec0051302000c4c1803505d20bac4b9809d12fe007403a89d1025e0134017401d92f200144c08003130600d44bf83a71046159412f8133019226644e88a4300a21b344928b710d5215d453c810b016e0fbc372874f0065001600289810006260c01a801d00a2020201ac9850b3621fa016c6c1148500764c189810d52000c3fa895311821b5438f801d094a1f7c01687510b36246c41284cf03e623cc0f5880105b500b64c18981003a158c00186a90daa1fd4460871f10ee015409489850006129436a89831182254c4bf8981013e15d41db8a4310161ba453c88e909ae28c406a84a0803b000c4c189810daa2304354801d0ea2246c412810b0fc50076001898313021aa436a87f511821c7c43b8055000a00744b9898512fe0e9c15f825f02fe028409c8a43053a0f04395880b01c600d409681d1061e066c17f809b06190076002897f130a0e9c4b980030296260c4c086a90daa1fd4460871f0aca097c00a80a1003a04c41a1887b14861d4c3958035041202340eb89b101260c5200ec9830006254c36a88c10aea36ac4c086a90fea1c7c4b9807d014233f42b28b8d12ce052c58383610b6a244458e80310ad204240a383bb027a12144bc8925000a362c245816f1af630742b685ab1742025c0168d050aee271400e8583135a1e2423c83ab0f3e041c11581010906368c55c83cd1a22346a094c9831302158c00189790b1e11bc49289e5134101f64bc858f130626040dd8165025101864bf807d00c2033a0acc16f11f1055e080822a803305bc00c414d9b161e8a093cd7f024d04f665f87810d2e190a09bc9b70f41049e4db8d94823f348469a411d9a3e1e2a08ccd1f1a6904262d985fc820f) (q (ReplayFast.packedGroup 6 0x97c15d898112f6260c240894f01ae012400f4093800a023c15d825f12aa08d44c18813118225ec38e81d90449023e00284ff130200bc4bc800512f625cc047814506961ffc4c185630d52230415d8971000e2dec38a84070da6068c093408f92e2123c4c188c10c6e166c22e80d9025614b4007886680eb166c04f406b9306158c235814c805f25d42b6897a802715b44bd401192e225cc247814a800b25ec2bb800480170044055841c800b25ec03580a91302002c04980951af625c44bf842b13060b3c58e89730b1e180c240860108b233ec60e8d3b160a15c456c816f000a0b6402984030ada15d42b28a1d049e2e841c5898f04c22e3405780010136031c65585b5025a03ac5f88013168a1c2c289864315221a2c136882f01ea055423c8a131442006c4b28d111a3500164bd89810016024c0b7806b012a35ec4b8897f0856260c26b82cf163a25cc3008cfb183a34ec58285710ada15d42b28a1d1742263c130852d00f62e34057838b018e32ac01885b501d62d1400284b1166623dc04b815514262c745d0816f160a2e3447b897b1302260c6bd897f09022f6c1168d11005d00164bd8981000a260c35488c1124a25c44bf84590c6e001c08587150e36182c3f888ef037a0f9404785a680d725c400582cf12e602b416c8605160a15c44bd83290c922e8401085b50c9a19144c08093012a35ec4bf842b1306135c58e86030902180467d8c1d1a760d2c0b785750c4615941278573131e09845c6838b00021a9c65580c7011203ac5f88b450e16190c548826d02aa284c05a87d90fc2100c12d8667021a362c035879f00ea13b408383cb04561a2c080882f024902d61a58983124a163c4b8897f08b218dc332854713d6026c01f8871044616f43f58213140a082c4ff89e8815b25c44bf80ad13062604354897b0016024c194800f0c9a191421584d70b1e18dc2ba86230a5a182c05d40ad92e225fc22c897b0c6e27ac332898313021aa4460800b01260ca4007864d0c8a10ac26b858f0aea188c130852d13c2182c0f68b2f08a902564b8897f0856260c2ba852d0291024e2b68974801725ec2bb897b0aea002a030c97f04d20ba405a400b8016024c16c8979130225ec4bf897100c2013c0008095091e02a40568053018502b64bd856d12e902564c0897f12f625e4005809300c2013c000808912f615b44ba408980a606d416c8971028a2b6433382050096100c04380d30cc9013e4f8874d04c20b644b884590c6e28c44b0813b040e02dc588812b041e02240278975069615cc0dd89d100a605143f6816301c2012c03781cb01f101864bc800b0126025400080ad00c225d2056c56d12f5026e4bf87a90cf901860a28060812b26044bf8261012625e44bd8971146225841038095041e05644ba404d97b6013204ac56d12f5013e16c80ad009d024e005898112f6260c4bf897308d617fc04982070306025203ccbf300f102564c089830d4e25d44bd846b12e2123c22c863711821ffc296870506960774224824d000e1c82049c0c5012501e65c6816f0129005600c816f00b9002e4bd857712f626044bf800b0e861cfc127400b92fe053c0ab8015013603ec6bd897b0e9a057c5d08c1d1a7605bc005857512f5002e4bd898312e2125426b800b160a15c4010867b168a03444c0897f0902180467d8587171a16e402e8007012e01e40aa84791a22284c07440fb92f625c424a843b1301026e4bd80150e9a057c5d0800b160a15c4010867b183a2d140688157029e260c4608cbf17e626044bf84810c0233ec69d897101f6165c2cc8a3109ae14b40c185610b0e32ac6bd8b8d02de16e402e809711c605540038a13084e2c74688809a81f700544bd874d02be2e840058b050ae2008433d8c1d168a03440ab814f130623044c0897f090218044b88cfb1a7618dc0958a390aea003c5c6842702de16e458e805d012e055407e8cfb130225fc300815f1742002c5828571004219ec60e8b4501a225c44bd874d14722e342dc815702de017404b8155029e32fc5f98983090234ec07d8cab11c6044c23c8a21079e362c07f89651a22346a07ecd7b142601e423c8a21003625946888d1a8137044c07e4079960a00842dc805d12fe260c4608427163a32fc5f98cfb0226238c65586c3013500564bd801512e21254054814f02ae26044c188c102b615d42964015829e25e40ab83eb02ae053c4c0897b0aea260c35488c112f205842ce8599146228d42968001002a01e20b0c983118225e40ac820f015614b40ad415f8ada25ea0adc9830d5225e44b88145083a071c003871480f3260c0a283eb0cce28d403c82a682b325fc56c83eb13a202d632b80b482af25ec2b68974829f25ec4c0897112e6123c4c188c10296053c0038866829f25cc4bf846b0aea14b20a6c9710a72168c103414b847623220a4c5750ac2081a019c5c50e2e04d401941479582061c2dd83e10af60c2209ec4590eee270a09cc9d104ca201201cc34b130625c45368b3708a617cc01c816b14ee06bc2de4031997e2c142b883610b6a04f43c08b45119600c2073ccbf14ba039a09bc593067903de36180f6824f007c403835e81ef292c0c6814914b503b607680f711c627cc4fc81a11521047642488990aad0466143811d020a284c67e879f0c0204da07fc1391af6006a01acb050b72) (ReplayFast.packedGroup 6 0x18dc22c88d5060e0b641118044803325cc4bc8017869625ec4c08005130625c42b689531026050400e849b0c6e15d42bb80170b3228c409f89ed0af2030400a876903a5005e4c18975002615cc1a5801d12a625c431b80a3147e058c09f80159446045a009c98312e2001c43b400983760d62002c98112f6260c00289850b360162002c97b143a25c44bd8051000e30744b8801313060014167897312f60054054802900a205bc58285e9174200842b885b5092a126426b8981124a2304354834b0576097c0ec8017049e03142c38b8d018e03ac5a28b1d071600c43698573167a2b641d3811b000208146bd8cbf0012163c69d863713c213fc0f886ef1542008c6c587230216077c28988f711c6006c1c08a2900720cdc1858111021e2a54082801919f9006e1a5898312e20b441898111017a006609e8704802f260c460897b12e2126424a84d70b1e260431b8575011a14b429c8b3d106a0b14422807f0b7500564b88013065225ec3248975001e0b3c4b9800504be0aec4c086371306005c00a85750aee263c00c897b1306005c1988014803307641d3834b058a046c03f80cd0032035c1748794803323045ba4017943a25ea00ac01312f625c4194864912ea0b3c4b98ad90376001412f82bb130215cc0ec83a70696005401480ab13a2006408b842b002e093c08d80010f2900566558005160a15c4009897b12e20ca43248ba1004216d40848c1d073e25d40b780df171a031c0758b450c86003c1678b1d12e6180c12f82bb1a7632fc550801b1306260435488c1069600141d381d912f6004c4b885770652249412f85d9002a2bd4411882700da29ac08b401b97e21c2c54888e30036260c4c086a9118225c44bd858f0c6e204c06482c500fe1464119401b9af613fc02e801b130623044bd85770aea25d456c858f130225c431b845900d60984215807b049e278426b852d132e04d459e8777028d006e67e8043006a047c5ed808114260e3c5108085003500660878069062d005e0648970802b17342ec8983102625ec2bb857512e219244ba800f0c9a19144c089250b1e18dc460886110ca028442581370da6203c4f08b3d0e66256a009c005130225ec4c1897112f200bc009848f09321254054897309ae00a40da88c1002a093c3618001167a051456c82050dde020a00acb050ae2013460e8cab073e25c44bd8013092a260c00f874d000a123c4b980a900520d2c4c086a9118232fc0178979036a126426b8b1d00120e9c0ec825f057634ec31b814515b215b42ba85650c4215cc1278ba10a5a2e345b48057000216e459e80310cf620241028617168a28a404384c70cfe238c6c58007033e024403f871500461fc46888b37002a098429c83331af6019454a8118802b33f400b8d7b113a211408e401392f6007c3a6802f12f2001412f82bb130225c40a28013007600540da879500020ba40e580e3162215d42b9804f02c602f410440158026001415d803b0c0a00bc0b783a703b2007c4bd874d17e625e412f8c1d1a7626044b8863713062c142b88973163624d42ff8019174219ec2518037002a2d1436280491af601cc01f80e3013a069c2c18d8b0aea15945c680790242135467e8095020900fe4bd8981000a004c024802f057625e40a2834b03b2273c11387e9007e097c15d8235045e01ac0204073930612041c180d6809325ec4c1833112e600140ec801305760d2c11389cf005e25e40a2897b04be260411a822f011e0106320813900820b12009c005074e00bc12f898112e225ec31b8983118215dc003801300921b0c59e871909ae1bac3788a44802725ec01780050026026c00f898115b20d2c1d3897904be0aec3f4803f00d61e1c08b83790702274408a83de80d715dc2ba834b074e07644b886371306116413085470ee61dd40a9824f1462083c4e88ad680bb260c460834b074e076412f82bb130225c44bd86370902166c4128383017a09ec09580f7086e003c59e871900ee008a009c97b13020014017809b003e004c4bc89830e9a01d41988d8b00ba260c4b8863711820d2c0ec825f05761ffc03580070125017658e8cbf160a2e840108c1d02de15945c685b900ba32ac47185710cf62d14306804d01a22b641a581d9077e0f045f9825f057634ec04b8d8b197e2c145d0802102de25ec2b28b8d0b7201744c183311956238c2b8867b168a18345f9870b0ae615dc2ba804d01a225e40da814506961d344c086010a7209841278333041e1a044e882051a2201cc076810300f2039c4588a210a4a03fc4b28d1b01ca2f6c05f409799fa045c04b811f02262abc0408a2117b614941c78142813700bc002898112e225ec4c189730aea026c003886e81371ffc4c1856311820d2c0ec825f057625c431b8007084e024e0e98117042a1a742a5408f8aee15d42358528802f32fc55080971a7632fc471811f1426362c082879f002e02e408389ad025d01d62bb8074803f001404983a703b235ec60e8b050ae2023c0678b1b12e225cc49a80190cf62d142518983130225ec2d48d1104be25540e382bb05520294302802f17e625e469d863702de00ec00f8d8b000e03742b68565143a2e845c68079006e005409086c5013603cc078809d0232069c04a409b800a076412f8955057608d4112409597b604a2024c9710c6e02c403b401f8696))) (q (q (ReplayFast.packedGroup 5 0x1644c0400b801615b44ba400b930600041e182e712e2003c4bf8981026228ec0ee8705002600140088ad90002003c4bf82e7078625c40988a3b13060034460800713021aa43f6889510d2002a009c9790132093a008c971000e25cc4c1800d118226040098866801f0004002800d130220ac0088981001a0004002825f07860aec526882b12e6260c354897111820b3c00989790e2a090c2cd800e802722540004005930200144bf89710aaa25ea002c971000a126c4bd40059302260c00e800507860002002c971002e00142e88984800b00344c18017119e26044b8897b0c6e00541bb800512e2005c2e8897b000201f4121400592f2095403885671286004c34f8004802b00544bd400f92e225ec31b800f0255005e4ba897b002b00344c0898312e2001c43b400d92f615b4000800d078625d4173829a801b25ec4c2859b130201644c14005919e25e429d86490b1e11fc006894b0009000e4bd80030ada25d2006c00d10e1004e4c087f513061aa44b8848b0066112c36b4009930a26044c18825063e009a000c00112ed00163fb86508003218c4bd8981000a005c00989710ada25d424b8983003a0d2c099801f002a07641d3811b0aea15dc12784d70d4e00044e289830ff223aa000c9730012014c4b980010056097415d866705b2081400d8606802b007c4b8897b000a254c009856d12ea04cc4c08015092e260c24d897f0fa21cf44e581c70aee093c00c8575131e02d200fc97b130200144b8856d12ea260c0038876802b25c424b89ee8027005c4c0800512f6260c00e89790ada25d40a285770aea004c00c81d9074e097c15d803b003e16742cc8a3109ae0004353801b04e609ec010834b03b225c431b849b00fe01bc15d89c5130600744a984fd01de273c00a8205042a043c40e803d09f20c4403381990ef612ea010c05512e5007e2b6897500260aec0ec8983003a15d42bb89c50ae6254c4b8849b0c6e028c0b184d90029006e4b8863708b20f1c18387e8803315b44ba80130aee15d44c1801d12e2126c4bf80190b3228c402d8001011225ca00cc97112fe1f442b68975002615d42bb89c5130600744a9849b003215cc2b689750026254c4b886370146058c4c1897f0aea15dc4e2801d09361b3436e89ed0276083c4b98159054a006a00cc83112e60224000804f00c100561a589710c6e0054091821e802f25ec00289531302260c4b88813002e125c2ba86df0aee036c4238062802f25e400c897b0ada25d40da8573130200144c1801302c600740a28053069625c424d8637002e0b6456c83eb0096022c17481cf002a072c2ee80b311a9006e1a589710936) (ReplayFast.packedGroup 3 0x260435487150aea14b2002c00105ce0014008800f12fe25c400580a91302260c45b82ab004a09a41358a3b03ba086438288850f8900464b8800b12e6123c4bd400f8022260c4c0800f130a246c4b8800b015225ec24a84990b360fc40138015128a03542338a6701961d6c02381c712ea001c00988c11305004e00981d90576017c00083411302260c00686a9080e1c5c2a2895906720cb40328552802b002c00789851306166c00280a913020bec131802c802725ec4c18981001e261448d800b0152001400080a702a22832008c971001625cc247897a801f002c054800500020f0c5bd400b92f6002c4c2859b1306)) (q (ReplayFast.packedGroup 1 0xc002800f12fe26040008983128a0f0c4bd898512360572002c00f12fe00244bd80050ada25d2002c97b000a071c4c1800d118225c40058495000e) (ReplayFast.packedGroup 0 0x12ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000008000000008000000000000000060084024000410200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000008000000008000000000000000060084024000410200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000008000000008000000000000000060084024000410200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 58, 74, 77, 86, 91, 101, 102, 171, 207, 235] 0x80000008000000008000000000000000060084024000410200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
