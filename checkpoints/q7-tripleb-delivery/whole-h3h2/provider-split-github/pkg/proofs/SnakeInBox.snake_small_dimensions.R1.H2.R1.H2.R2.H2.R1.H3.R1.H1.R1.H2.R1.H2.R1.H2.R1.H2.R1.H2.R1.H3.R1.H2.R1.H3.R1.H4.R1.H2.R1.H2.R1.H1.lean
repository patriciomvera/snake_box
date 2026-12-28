import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18622c41803) (leaf 0x145683504))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe0dba372)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c22844f821) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13583a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x73066)) (.fork (leaf 0x1422644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12de54278)) (leaf 0x1d239c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023e4748d9)) (.fork (leaf 0x16224447889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee5d5254)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb5d64234)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11f637270)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf61cc1d833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x132834)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xd55a3246)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13a66d4d8)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 39 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14585a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be36c678cb)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x117e2826c)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62744d81b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x102dfe260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023fc78881)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf5de4258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11d88a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x126645274)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xde1ac33863)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10d613424)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xdc5b124a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x142854)) (leaf 0x1ea3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15226444809) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xe3dc037e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x114e22442)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x11620c05803)) (.fork (leaf 0x13e2744d893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc9d8c240)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13e84c)) (leaf 0x1de39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1a625449883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf1ddc256)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb9d6c236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12363f272)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4b88f) (leaf 0x153876))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10a60d418)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd8daa248)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1418d2)) (leaf 0x2023c4768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2744680d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea5cd252)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb1d5c2b6)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11b62f26e)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf616c1d81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105603262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd1d9c244)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x137e6827e)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x87)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12e8ac)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc2d7e23c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x129e4c276)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3345688d)) (.fork (leaf 0x14227c4e899) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd219431825) (leaf 0x110619268)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x102a03) (leaf 0x14267d4f8)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10ea1b) (leaf 0x146685508))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822844e891) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x113e2043e)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2402803004003004)) (.fork (leaf 0x1722844c889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc7d8830e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x12fe5827a)) (leaf 0x1ee3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16228448889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12b8a6)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb7d68236)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12163b272)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xbe15c27847)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x152874))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10960b414)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x124818)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13b66f4dc)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x129822)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0xee15c1b817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x103e00260)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x122814)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x136e6627e)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023c460881)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf85e925a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xc0d7a2f2)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13b8c6)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10e615428)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdd5b324a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x14167b4f4)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(prev h 41 4 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13623445883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da394668c5)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1368bc)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x12222408809)) (.fork (leaf 0x13e2744d81b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1308b0)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x133e6027c)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf3de0258)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xbcd722e2)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643274)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1be2fc5089f) (leaf 0x154878))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10c611266)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12589a)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x13e675282)) (leaf 0x1ee3d4798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 40 5 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19e27c4788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12a8a4)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x11a804)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1388c0)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2744d895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x106e06262)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x123816)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x140850)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xfbdf025c)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc4581300)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12be50278)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c4e821) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x144681286)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x18624c41803) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12789e)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1c22844e899) (leaf 0x2bb))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11361f26a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2102202402803004)) (.fork (leaf 0x1722644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc758723e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13d8ca)) (leaf 0x1de3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16224446889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb6d66234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x139842)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x20230440841)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x108e0a264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xd5da4346)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13ae6e4da)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2744688b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11862926c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1035ff260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023f478881)) (.fork (leaf 0x16a2744a815) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x126e4648a)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023c440871)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10de14426)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xdcdb224a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x140e7a284)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 33 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 3 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1922a444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x128820)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63cc5d8b3)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x115623444)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1005f93f0)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcad8e240)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13365f27c)) (leaf 0x1ee3bc738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16a2644a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12c828)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0xbbd702de)) (leaf 0x10d1ab)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13a8c4)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c2884f)) (.fork (leaf 0x1be2844f897) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10ae0e41a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xd9dac248)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13de74282)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 40 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19e2444788b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xeb5cf252)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb2d5e2ba)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11c63126e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xda19416825)) (.fork (leaf 0x1422744d895) (leaf 0x150870))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x105e04406)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd259d338)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13866927e)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x4f01e)) (.fork (leaf 0x16e27c4b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfb5ef25c)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13c848)) (leaf 0x1e639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822844f89d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x110e1a268)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x142e7e4fa)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15224444809) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe35bf24e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x17a2ec568ab)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x114621440)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22e44c889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f725e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x120810)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x130e5a27a)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x12e25449883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf0dda256)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb8d6a236)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12263d272)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x109e0c416)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd7da8248)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x13be704de)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 39 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe95cb252)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb0d5a2b2)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11a62d26e)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xba16c0e81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x131832)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x17a1041e82d) (leaf 0xd0d9a244)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13766727e)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x85)) (.fork (leaf 0x13e2644b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11e80c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x128e4a276)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x12681c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x141e7c4f6)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 94] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3545a875)) (.fork (leaf 0x15623c45883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1a233c668cb)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11762726c)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15222414809)) (.fork (leaf 0x1b62744d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1025fd260)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x121892)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13466127c)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023fc778df)) (.fork (leaf 0x16a2744c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf4de2258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x125e44274)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xd219c32863)) (.fork (leaf 0x1be27c4d897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ce12422)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xdbdb024a)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13f677282)) (leaf 0x1f63d4798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 7 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x12223c46889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb4d62234)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11e635270)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2844e895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x107607262)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x139e6c280)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x5d03a)) (.fork (leaf 0x16e27c4b817) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfc5f13e0)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11f80e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12ce52278)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x14227c4e89b)) (.fork (leaf 0x14227c48821) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x144e82502)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14624c41803) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12781e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822844e899) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1358ba)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7506a)) (.fork (leaf 0x1422644a889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12f82e)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc6d8623e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13d84a)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14224446889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee5d53a8)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb6565234)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11fe38270)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1328b4)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd5da4246)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13ae6e280)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19a2444688b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xe75c738c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x117e2844e)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xce595242)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023fc60881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x12d82a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbf57723a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x126e46274)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10de14266)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xdc5b1360)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1428d4)) (leaf 0x1ea3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 29 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19226444809) (leaf 0x148689510))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xe45c124e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc5b8b3)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x11562326a)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xffdf83ee)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xca58d240)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x132e5e27c)) (leaf 0x1ce38c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf25dd256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba56d236)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13a844)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2844f897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10ae0e264)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd95ab248)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x13d673282)) (leaf 0x2023c4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 2 7 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 3 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19a2b44680d) (leaf 0x14685c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xeadce252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb255d2b8)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11be3026e)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105e04262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x137e684ce)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x4e01c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xfadee25c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12a64d276)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be33c4f88f)) (.fork (leaf 0x14227c4e891) (leaf 0x15787e))) (.fork (.fork (leaf 0xea19431825) (leaf 0x110619430)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xdf5b724c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x104a07) (leaf 0x142e7e284)) (leaf 0x1f63cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13224444809) (leaf 0x144858))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe2dbe37a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1c22844e891) (leaf 0x63e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x11462126a)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22844c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc8589310)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13065927a)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1a228448889) (leaf 0x148860))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf05d9256)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb8569236)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x121e3c272)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xde19c27847)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x109e0c264)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x124898)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x13be70280)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 36 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19a2744888d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1298a2)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x103e003fe)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x122894)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x136e664ca)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x5)) (.fork (leaf 0x10e195) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf8dea25a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xc157b2f4)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x128649276)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x134838)) (leaf 0x1e636c69853))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xdd5b3364)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x141e7c284)) (leaf 0x1ee3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13623c45883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de39c678c7)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x116e2626c)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1322240c809)) (.fork (leaf 0x1b62744d893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x101dfc260)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x121812)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x133e604be)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf45e1258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbd5732e4)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125643484)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ce12266)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xdb5af24a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13ee76282)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x19e27c4780f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xecdd2254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb4561234)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11de34270)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xde19c17827)) (.fork (leaf 0x17a2744d88d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106e0640a)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x123896)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1408d0)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x5a034)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xfbdf03de)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc4d82302)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12c651278)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4c821) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe05b924c)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x144e82286)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x18628c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe25bd24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1422744c821) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x113e2026a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644a889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc758730c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12f65727a)) (leaf 0x1ee3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1a224446889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12b826)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11b806)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1398c2)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xea1942a845)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10960b264)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd65a5348)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13b66f280)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19a2744688b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe7dc838e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc6d8d3)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x118e2a26c)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1035ff3fc)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xcf597242)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13666527e)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023e478881)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf7de825a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc05792f0)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13b846)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023e440879)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10e615266)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xdcdb2362)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x14167b284)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11e23445883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1288a0)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba354668c5)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13683c)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x130830)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcb58f240)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x13365f4bc)) (leaf 0x1ee39c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x16a2744a893) (leaf 0x149862))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12c8a8)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xbc5712e0)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x124e42274)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2844f88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133836)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x12581a)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x13de744e6)) (leaf 0x1f63dc7a8f3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19e27c4888f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12a824)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb355f2bc)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x138840)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x15a29416825)) (.fork (leaf 0x17a2744d895) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x106605262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1386694d0)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xfb5ef3dc)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xc3d802fe)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13c8c8)) (leaf 0x1d239471865)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c22844f89d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x110e1a432)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdfdb824c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x1438d6)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19224444809) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe3dc024e)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1722dc5a8b3)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xda19422825) (leaf 0x114e2226a)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xff5f73ec)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x120890)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13165b27a)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16625449883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xf15db256)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb956b236)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x122e3e272)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c4d897) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10a60d264)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xd85a9248)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x141852)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe9dcc252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb155b2b4)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11ae2e26e)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1318b2)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd159b244)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1376674cc)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x7)) (.fork (leaf 0x16e27c4c897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12e82c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11e88c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12964b276)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd219431845) (leaf 0x10fe18268)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x14267d284)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19623c45883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xe6dc6250)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c668cb)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762744c)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1025fd3f8)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1346614c0)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744c895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf55e3258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x11d80a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x125e44486)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xda1ac32863)) (.fork (leaf 0x17e27c4d88f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613266)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xdbdb035e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x13f6774ec)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 33 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14224447889) (leaf 0x14785e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb5563234)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11ee36270)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ba2844e895) (leaf 0x151872))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10760740c)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd4da2246)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x13a66d280)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x6a054)) (.fork (leaf 0x13225c4a889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xfcdf225c)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11f88e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12d653278)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822844f821) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x111e1c436)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x145683286)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21f22a5c2dd080d1526439873d093e130a233c32d09121914354407d80fa119c43f425d840209722a3c8310b61151640987fe8a8714d4194454181b614f229fc19911820652288c5110c4914f6149828f065514ee14883c3050914e63e78537824621e2297c847101a1f1c42d4519801221343e6882710bd145e405881f091914562eb856d0c49144e43d86b10d66166c2d1880d1016223c288c5d70a1f175424444cb8d4a246c35444c79026205c133448d900a249c400448b8ee21dcc19444898d6a1abc1964487885a1ad43464485898e21ca241c7030e0a0cb2240c4cb10e509760fe832684b7097412d832688ff21fc37a82e30df111ae43982bb00f202c211cc23704720caa234ccfb1a150fe61fc8b5088cb0fe45a7445187f22d32227c3f9169511361fc8b4886eb0dd4530444b86ea297a224c37514b9111e1ba8a5a888b0dd452c43818702294a221c38114a111061c08a4e887f0e04526443d8702292a1c6c38d1469108e1c68a32883f0e34518441d871a28ba20dc38d145910660058a24882f0f1c4e94415878e2742209c3c7139d10461e389cc881f0e2c4d8439187222682206c391133d0e4e1c98992879b0e4c4c8437f93060f341bf897488170f344b840f590de03d206fc86b01bd0216437808480ab21bc02a44098e4e24843954407910220b43278798880b1b7c3a88724880712ac42985f4880318e43d4866487ff0cc422d86d508a50ff65b3865116d10fe65a28001168d0fde51b852d14710f4e0908878879321bc1be80f4874326a44d5838f88ca21ea1c6ca29066628aa1c0ca4714920df629b888086f728dc45b8a3886eb295419b8a5686d3285c50a89ed116627ba005c00b1406284a005c3d306f60f1c4ea83c1138e0e844db8391134e0e3c1ba837d07020e341b4800b1a12341c49b400b801625121b4c36912a50e361c6895c87030e044b5437d86fa25ea1bac37513150e3e1c7899886f70f1c1e0838b07220e4c4f489eb13b2274c4e189c5137626cc4d0899307920dfc1bd897312ea25bc4b1818312c10f264c183c912fd0f4e1e383c1071627fc50089ed13de0f444f289d3138a26c44d488a713550f464f789ed13ae22bc4ec43cd879a257c1978960879b0dec4b143c989b621d21e3c9c9066a272a1e0c38b074226d21c5c3c1078e0e2c1bf837b130a261c4bf897312ea25bc4b1818112c10f1e1c9899487830e444d143a187420e4c1c7899687430e444d24393931a000c4c7439193360cc44ce438f86ea0e2c4c4437586fa0dd44bc437d87020df44b44381871a0e044ad438d871a0e3c6838d0512690e3e0058942871b0da44a8438b86ea0dfc4bb437586fa0dd44b3437d87020df44ac438187020e2c6828d0312650e2e005894087030da44a7437f86ea0dec4b2437586fa0dd44ab437d86fa0dfc6818d0112610dfe005893e86fb0da44a6437b86ea25541bd837d19fe33f4496437d801624ea1bdc36912910dd61ba837b1a0233fc497437b801624f21bac94b06d321bc4a3400b90d624e2004c00911d6002a19fc00911d2002a19ec00911ce002a19dc00911ca002a19cc00911b6002a003c009118a002a002c005113e001a19bc005113a001a19ac0051136001a001c0051132001a000c001112e000a199c001112a000a198c0011126000a197c0011122000a196c87110da222a195c86f10d62222194c86d10e2221a193c86b10de2212192c00b10ce0022191c00b10c60022190c85d00150c26421800a860f21040054303907e002a17fc83d00150bee3e9800a85ef1f4400542eb8cc6001a174c661000d0b9e32f800685cb197400342e38cb6001a16ac659000d0b4e32b800685a3195400342cf8ca6001a165c62d00050a663148002852f189c001427f8a96001a13ec549000d09ee2a3800684f3151400342778a86001a138c541000d098e29f800684c314f4003425f8a76001a120c539000d08fe28b8002847b144c00142298a1e000a10fc48d000d08662458006842f12240034211890e001a101c485000d07ce241800683e3120400341ef88fe001a0f6c451000507ae227800283d3113400141e78896001a0f2c449000d0786223800683bf111400341cb8886001a0e4c441000d071e21f8006838b10f400341a5883e000a0c4c41d0005060e20c80028303105c001417b800e10540024179800e104c0024177800e1044002415b800e103c002410f800e1034002410d800e102c002410b8006101c00041078006101400041058006100c000410380061004000410180060ffc00040ff80060ff400040fd87f2002207dc3f7001103ce0f9800481e307c400240ef83de0012076c1ed000903a60f58004819f072c00040cd83920002065c1c7000102ee0e2800081230404002408f81fe0012046c0fd0009022e07d80048113033c000407181960002037c08f000901b6038800080d701bc000406980da0002033c06b00010196033800480c70194002406180c6001202fc0610009017602f800480b70174002405980b60012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x189c3bd869303de07a4196848b059e0b9431887748d271d8439e86950d261a5c41d483f910220bc29985b10b7211d413f882889b7136c4394829910220bc24587e18f3a246c3d047758a861e7225fc4bf10ed0b4607d803110e600dc0198877006a00a419786010b1621d430c82d10eea20bc44042d190f20b4444183890cf90b4643988770ac618643b0849500060b4439e832d059e20ea3bac8770dee12fc2dc45238a46146a33ec67d1105136e26884db098919f61a788df06a512e61a7888285a307bc0f984ea846332d419d8cb683831cf44434167865a122432386690d5903f645f819281f700cc01a803100c600dc0148025004e0cbc430887910d221cc43b887910ea174c44087610006125407d88b9036e070409285ed0f9e08c42a780fd03de07a424583290cce192c35086ab09a21224168867d02cd03f643b8873092a220c3b080fd1102208400184eb0972139427a84f70fc21f043e387c9111e1e7c1a88775107e1edc3d1864b0dc6219a3f0c1f30006021c41440fb90e621dc43c88750ba622043b081290a6e14e41be80fb04621cf416881f30f0e1dec43687e10ace0cb432587ed0a9e0ca422b887a90d321f40db812902c20642430c03110e600cc43b85d310ea00dc39e86268cbf21f40db865e905719a439647eb98160a5460647a5990a321c3dd87bd06591e1e44087c10f8e1f24441835106f21dd43d246558caa220a23ec47d10e918ae5ee8bf28bc3312c19c8c4c8533335443041ed9102192c14c8686810b220c0428033006221cc43a86f110fa186443988770de221f442b84950c02162c2f7416784f21bdc34340878dee21b2042c32f0006009c0128029006200dc031803310f221d443b8085037a18a443c81bd08fa21cc043815d1105021e09488810a720df404381910b2221ec417845708ba16d424585c102ce1e62042c0850eae21d20b3c6470659057643c81bd0a6e0de41c287870252220429c837d10e61cf443b860105a207cc26c84d70ace192c323832d02ba21cc39e82d109b212542a785e1065207b43f5415d90de1fb2042c0851105021e43e8879036e04a40ae8190810b00c4439832f0006009c0128029006e018c01a803310f221d423e869500320034434808510e61cf443c8877036e06fc0b3887d024a180433182d1070e0de41c481f309ea13dc44088210c5621c43e087c70f921e7c447835105ba20fc3db87a30c961b8c4334085810a021c00b80f9110a20f4415837d024a0e1c1c488810a6618b2415c063004a006c43c832f001e0f2441581ea90d321cc23e86950e7a21e443b8629025214dc41e837d070a0de41c4888110d205740c882d103e621bc4364887892e19a43968863924e196a316c8730e7a218c43981f3092e13120f5c881105e16c40f5862c910b21cc39e88770c4e181c43d48718dee1a4c24486690d5518ae43b866305a207cc439860110da1f043e387c90c561e92437c7c10f8e1f2431587a590e60b4427b84f5110220843d2486d8ef61a4c3f087d304f20cb2434c555105e06442c885b090cf21f424f88530bdd219624f88530cd21ca2431c489065a191c33486aa8e071c0c66f48618e0633723d3c3ed07de125c36f872a8f4b15a441f47918f2221fa30fc7a70f4a223a0dec61f037a21f242ec4970989213e426885e8f3f209c40f888e8d0f1e7c44042e585ca0ba434342d190e6180424a84c4859f0b3c1688686908720bc2998798908317042dd46978d361a5c345483f910221cc3008495104213140f984f509ee0cb44478647103e1ed43d1483d896e12f4275483b800620ec22b887a90772204417877b09161e8c172832d08ba21ea415c389024920a639e81f3091219a43454821909e209c30e885e8ad32084440888f0ad21edc3d0482191021f4c3cc87b71041208e44086470fa61e643da8821904e223a3f6c8770ac209c42af47eb8cd21cc213cc27910ed1f4e3e988808fc3220432382e50fa71e6c495879e897f09ec13b855c897312e425f84ea8def1bdc43b47bf8f7e21ca3e8c49108a509e613e82790ab91b1e43986270c1e1814197800d092e155c26484f70d8d1efe39e86570c4d1e4e3c388828f2309ac463826c8f1b0cb424486670c621a323c3c879070e14da3beccc9077a332a349c6930d321a2a3bdc689123a1a1a3b1c70f111d1c0e66c833d19b51bee33686e70c6218ba363c8750cd21d5c35186c7110118a631488728d2b1a5443a46f78482097c2ae46f391061bc61f683ef0e7a1bae334865a8dc716542c983288d93122c3fe4569903e1e1c31d888f0f8215a43ea45ed8bda24542f946c7905e146424585b7111e0c0c24646a38d661f04345469589ca23f427346658b1e163419446278c4e21ca331c8730c02125426146618936130a32fc87d02960642314c73d0c5218042a44129825221e232ec5bb122616ca32dc4970cb31d5c39446578c0e21ea32ac7c905ae0d42329c21704ee0cb231dc6b10d66223a316c58d09160ca432587988c570b741a8462990fa21cc0ca88750c22189e26188fd0981175632888808ba7181c43d45cf90262f8a2d6c8211052223a2d5c31b118e0c722b3c6a3123a1a822b1c8730c0215222adc19510f91566440848b080d06460c8887c8aaf1ba42c7849b08a515562c5882f0b61154e373832887ab0cf41ea41998332) (ReplayFast.packedGroup 6 0x2cdc0038b388dc72dd40028b768d8f2e0c33a8b848d7f21d461f876118811a5e65082cb19451a56675833f19d9105e679800919e9105620789e7082e14341e089c2881f105434a83a1081d1a5628689c0874326a443d89ab074201f443943fd87fa2202349c193065219c4392466590f6204432ec52b0b3514364dc847d1375141e50a8a170a1a141c196465797662f1c5e48bb917762eb446a8ba4809321cc218886b0091048e40288070dce1992090c879024202340914655865a18b619a832a8c53078c10281cc8c2318dc34845dd8b86170424445d78d561a9416984370659124e35c84928ba721ec295887b1022182c2d045d18b4221ea2ccc52b0b41139e3dd87a289271afc19644918922124c194421790ea11bc27382170b6d164643d8261048216722b6c5610bae18ea2b4c59910f515862ec85dd0911154e040832a8a731ff4492880489bb158443b44db90ea13a425f84d989e60cb2264c4c910e5135e1b282d9062d13560498097064d12fe43a84e903e213921c4c6f510fd0d9e1db82d7075d0b9664287ad190d0b4639689050e5d0b2e1b388828417082c1aa428391060d5c468835083df1d2c3aa888e83d70b741a841e990a61ba42588724837b0b7425c41958ada15c444741938dd2154a0abc87d0a9e164c2f540358cda0ca2018c6e7006100ce0ab80318cda1c9a00bc88310ea005c0198877006221cc378887d0c0200d20b3c49b0dd21c9a0afccc919961df440a887e82ab17342e4888e810f21f430c858b0bdd021639e87a6806f22e40924035892a215c30c858b0de617ba013c5d1111d00963d787b5111d005e1978027004a00a40018031006e018c01a8033010a005c43b81550caa21cc32b88750f7e21d40b380870dee12fc13c81e91051057654e8ab282ab009c0128085002e21d4019887700c600dc018800300520cbc0aa87c911060d441a9888105ba1f3c0ae882f02be14cc3cc87a10c9609fc32e415f805200cc43b815511020cbc0018875105e21e444187c906a60e1c3e7835105ba057c0c9888103de07a4172832d091223cc32382d10d4d064e440802710ea00c4439803310ee00dc00181950eae18b20afc029006621dc0aa8881065e000c018803710ea20bc43c88830f920d4c1c387cf06a20b74439873d02be07ac172415f865e009c0128029000600c401b80630066021400b887502aa057443c88770c5206f4439873d0cc621f4313861103261644165415d90f221dc44187c906a60e1c44087cf10e61cf41c484d509ae13642b386510c9e21e40de812910e61cf443b85d30c4e05740c8887b02be118c141828111ae21fa26ac8730e7a21e41c484f10f821f1c44187c906a20b7444083530f9e0e1427a84f7052e135444088790c8e208c3d1837d0f6a04a444781b70ebe208443e44d5865a174c1bc84d5036e1d5c43e88730e7a189c44187c906a60e1444087cf06a20b743c382630f46192c371886689ab04a41be85690ebe213a1c4c8730ba6125c262429789ea13dc3cf415580c600cc0138025006221cc01b8085065e00a40018035002e0a5c043887509aa0e240f488fb02a9135601b803110e61cf4019887510ee189c303887a89a71d5c3984155910214cc417815510510e2643b84bf032b1804308887d032a188c1c444bf910220bc29984bf04f216d42c7882883d721cc26a84dd0991021e43a887310ee174c44082790fda1bdc39e862710f21dec0f58757092e19a434586a3010e131435881e909ea134c24583290a32153c441887d036e14dc29c83790ad221ec19f852e810f21cc39e887910ee174c31384db10fe1d5c0e0869302ee021a349c8810d2a092c0de81290f2614e42b386510c9e0a040af819102ba220a26dc46310f5021e34b8086852f00c401b8035006621dc14b8874897b11bc2db44b7910214d44144389897a12dc41e82cf91e613ba165c875006221cc01a873d006621dc01b86c6852f21cc2e9816790e61cf40b341eb910207b43e7867c82cf21cc33484970d161314278848882af0a5c165868882ab21dc13c827f0c0218442dc887d0b22064a07dc873042e080c26040f98e7a219207ac19310f9005e07d803310ee00a41978879059e1f24441835106a622041c482dd105e005c29987a10f3209fc325865d10e9005e43c803310ee0b3c014865501f6018c00d8025004e003c006887502ce06f430c812903220df407a859101f2055400b815682cf00cc43b803110e6059c303887a82cf00a40188873000603ec0198877059e220c3e4835310f20e2443a87610e7a220401b81eb08de136c0b341eb800600c401b803310ee00a4439873d11061f241a9887907120e1c313832f03d615e443d41eb910207ac29a882f0b6e080c19684890c8e1aac333832908ae21ea32ec665107e23ec2da42e5910211bc23a832d0912191c35582d18f32199c2a142cf81f6018c0198027004a00c401b8879065e0b4443a82cf05ca06f447d812903220df443d85911102170441785b485cb21cc43b82e50c0e21ea172c8730e7a189c37b84bf0cba07a413c86f710510b3e013803110e600d40128003006e018c01982d110f221f443a87610e7a21dc16781bd025206541be887b0c222204313853908ba21b40b342cf806600c44398037065e00d443a8877059e181c43d42cf910220bc43980030e7a))) (q (ReplayFast.packedGroup 6 0x276c4fa441799c6105a225cce1082d110e6718ce688473384673439187222a4a205c3911521002e1c8800b15290e4e2058a78872322bc211844b08860e4c1c88a42915f102c53e48a7881629ea20bcce5082d1c0e66b870282bf331c0af489f998a057a41dccc310752276660883a8463327c11846f5993a08c235fcc990de9143664b850c88cb30f42324451987611422f0cc390bc21afc62245e18bc2314244dcbe511332f4c44bcbbd0f6b2e9c371c3fd172511265b18448888f2d84223444196ba1102363cb59087d0ff622686c70dc62d5c1fe8b6a8dc71b8c5bc46c78d8e2e1a1fccb2707f11076592841c88232c8420846f3963a1032226c895089a1bcc58d87b516591bce3798b3a912b2c14449caef11232b64445cac511132ac4443ca9b102f2a1c222c41b14e510f650d83cc88371a5c40b8445087a28ec50c841a902f298c5324697940e1a564ed89f0874325bc1d0446992da0e8220bc469082e1a546784417882e33e2234c4690d2e1a546774697882e33da118c23119661a5c6544231846232f237ac6f519621a5c65346f5846232ea286c50d195e1a5c652450d846232e2232c4650d7e3122232c5e118a9114622886bf188d11462f08c52889f113c35f8c42889f178462744498892113c1fe8b72889f1b8c5c044498d8e2e3a223c44708920ff45b844498dc62dfa223c6c717191106220844707fa2dba223c6e316f911063638b8a887f10fc22083fd16d911063718b7a887f1b1c5c443f987f210fc3da8b34887f1bcc5a1441d88ca10743da8b32883b1bcc5a0441188a210443da8b3088231bcc59f440d889e10343da8b2e881b1bcc59e440b881611241c98a3f0881102e5318a68879b0f34223843f083a28f21e6ca6314cd0e86208850d074210341e6840b0de91d866558787195915063b0887484df033443f80bb019e09bc2a083168a23001c28840d1866603ac06844e79102191c273462f800219c4325862e8eeb204440b88130eea0c7a314c0010c511e9e43e88530f4d133e40884ce8a470ccc29148218662020c03946fb866201e412880728b47000437d45a186621f422abc3310aad0026004882088030014200434f869e220a1ffc4b10afe0ffa262c873098a23dc240431b8e4e240c39740f190f6168c47c85a081d303a4078831a8bdb17b443e459f8b3e21ea2cec59d10f521162d1887a8c4b001c312426784ce21fa3eac0010c5d0cee19d87d48f371e6c44047a38f4622023cec79d11010cf619e88448f331e6444047a18f4222021fac33f07e902d605a88728987130c43944c1898221ca3aac4c510e517be2f7887c8bd717ac43e448f866a123a28cc7550a31073600081cc8df31be443f476586721d92442c33301a10996132887e84d309a443f426b84d621fa42fc26f10fd0b3619c82cc84db09b443f454d866e153242dc33100e502be0578872817302e443940b1816221ca059c0b310e502de05b8872805f0cbc0174125824a21e20fac00503e90e5619d83948233046443b4113822621da08ac11510ed045e08b887686af0d5c441435186a2220a1aac35511050d4e1a988828a370ccc28d41c3800e070a2aec55d10ed15962b288768abf157c43b45f3867e216a2f8c00910bd166e2f8887c8a7f166c43d4197832e21f2277c53f10f913ae275887488a70cc422944ed89de21d2272c4e510e913a62768874886717cc43e441f89d221d2209c5e910f90fee00483fa808f011c21988768727107c2098a1f14420da443a8a03141227cc1c9887193ae12bc4ec44139406104a088c11110ed21be39c849f081121b61028209064d14e6417858b0a7121ae43985fb08c61212434c87901d60f4a432c725123e1caa3c9c88306ae0d5442c88d30f25218643c80e7025604a242bc2db064d213e00483e307f520f6441835711a60d5237ac6f51301104e2098a0c82bf057c667483b82be33321d0c3a11359143628689bc905321ec2e1859e84772ee411d8bba90472bac2e38aec902b21ec2e085270b451c1e605870718191f2639e80310e4e19bc19447c78cea081c39347bf800a0caa3dacb2b08322ca23d7caf915d6230c57647ad97721adc5dd47a7895617a23c9c6750e491e1e3e788808efb01c41e9477583ae21fa21dc43b10e91d2e43f824b055e09ba311c2b1057e064c2044611891218441964127824e21e22a3c80d1016223a267c813102e21fc0eb8316869f0d5c467834e896b11ec2a34421870e0d6220cc62310e9105643e81a101e9103e0a98151064d0f4616b8363062d0f1e1978420878321ec2d189090b3d0e36292859a811302240678326871714cc2e085b487031b54368832886f70a44146888c86eb1ca4491872480170dec3a5837507020e44522838d082a103c005838b07820f1c5128a2707a210644ec89d7142e28544d489ab014612d443944199362271420c89d9142e26ec26788748833274c4e089d113ce27ec5018a0e881f103c4f0841906d227da20ac41906d210544fd8a110016289a3a5ca6314d90dee5408a7f0e9629bc1bd8a708e970e4452084430896108e5318a6a8723108c3a5841314220e4420a89fc8e97288c2098a031419104e1c889f913ee0f441c9c37f13b90e461bf840f13c50dfe209874b0eea0e441c986f506fd1dd61d089ae8e9714344df46f590ea25f421d897e8de7) (q (ReplayFast.packedGroup 6 0x1d4c14546438c62190c3ea49f98eae21d24fbc2b1055527d643a89f3894a12a419449f1807200ba0c1c73f05621cb20c0c183030213924bfc87309e610ac4bf88f591ea1d524c4c46f131127ae27a84f7111d25fe4bf887292af21fc31f846307110e3e1c784630f2114a629488f512ad136e43a832d086e136a4f4c87509e211bc275404d802e013401749a7858a150424489a712b5168623a85a0930f21cc303842f0c4d255e43d85c112ad14a643d85c10a5217421dfc68b05aa1a2213bc53f04ee167a03fc87b0c0e261a03ac07f00e90ec61df83b08b8f171c25e43b187620eba4f3c87d0342156a4f2c88313c70d941a849e1886e21d24d2c4891349264e5ec8bf11806264a31cc489065a18e434849df8ece20024eec82f12d123c6478869093b70d6c44649d990fa06dc0c849d798fe24544c789d5991e31cc63c413f952e04fc54c49d3950a14524e8c11f0231273e1dc83d488c321ec2e184610979180e43d86030b7e03c24e6c3bb07e9272e5f5890797fe305225ec87b0b3a241c2cf43cd8912177425e437f88ea16c21b4c37f06d20f324e4c07b125d271e2348047074127165cc8bac816b2a5c2b58a98816302d403080b0938721fc03d82930f21270654b8133153126fe43b832b125e00fc08c49bd98ce31e24ddc423089526e65618aca936f194414549b58b6e09842d849b38c661f524d8c14702920c9a4d7c4370d491f4e43e81a10ab509fe130827f0fa5268e43d85c1134526b65a981d916a91d166198745186926ae5a9863f16a926a60d3819f1119147628e851a934f1504265843710e9264e475889911ee30ac47c84511325266e2df899a934b0cb4308863711e323c434749698b8225a20d4c1a110ee06a42cc887a934721ec0d481a10ba2149c43b40bf942e285405f80c50655268628d8328933f0cb424186458c8a1c024cec329065e103a4cdc5c5111d26666018c1880eb01d442d4997983230aa4cac883040e20722b2c489065a191435541df8abe077c2b249939206317c4c78c6b132331f4646498f8dea1afc381889d08460a64225498d8b860cb2247c5c3091d262e0dd888c922f2b2c56f468d8d16245c34649898b8616da4c3c5270a7d26162e184730b6d0786439842b0d1607840f388f50991260e22b8452930307d4195497f885613cc264497d91060d94141442186ca108240ec81d110525ee21787c50d1125e623b845292ef21cc3a1842f10e6118c30384c292eb21f40cf81b509dd20761c384b8877b20741de887e83c3079c0f08754840714fc10185d092e721cc278845d090902662658880812b025404c832692e317e44b085f492df1e1c1a9496d8f0e0e1c350496b829e053445749698a6616e24b3c14b0275250e1db8942823321dc08988b50231173643f81d5051e217a2e4c4890b9a17224b2c413121a17ba4b1c427078d1f863f0888092c315442a7832892bf10a41e3452f90fe116c40d852e92bb12ac43985fb09e2117439e84848a47153c291452f90fe18f429748418a6621024adc32d0912191c35549598e661cec30f49578a5216724aac7690ed60ca24a9c6350fa91be643f84610b3e087c37c495186c60d424a7c46f0b8616ee2dd890b0b6d25361de83b7100504ee04d8928816f018c03280b6826b04d409d853c9297051c06847ab8f521eac19649498c6a18ba4a3c38f10e5251620c81b70bdd00de43c80370a6d250e1de87fe924707fc04c892290af0b6442b4941905e220249fc87f126a24bc03d8790927b036c08b493b829e0534193493983a2073249bc6150bee17ba49ac12b025e14f2499c1a1036217ba498c0eb110924be095812f065524b61db83ae925306dc0d0819a924b0d8c0f54923807600ba48ec4a308a51d1615f874510fd22be106820f064d1dbe3b6876f0651226e2bc887a8b9318ec2e484889133306460d87eb17fe2f845f5452f90fe1cdc1c4433f8e760cfc304852e817321cc05c88a50165225e1b181f906a922566328c7a9127319463b444f98b630dc22748919822308a445cbe7180122265f38bfa910f2efc5ea481787fa2ea23e8cb9517511bce5ca8bae8d8f1bcc36347b595e22c1a372caf116191b8e5638ada8d2f2b1c570443d887a2aca118c231151d1a5653a8a8e8cab08c4544451594ea2a22226c44d11362ff2226c44d11322fa2226c43f112e2f5a21fc40d0f6a2f02206c3fd0dc62eaa1fec3fd081a10fc2268b5a87fb0ff45cb440d8a2a103444a8b1e8a2b14544498b088a2b12dc4488af2896f11144458adc888b11144448ac8888b10f44438ab4887b106c40b8a9e883708c42228a8a846308c420d8a7680e70cc40498079029201ca124c603000e1452122c2490d7a1b04122865487e71b9422b83310b0a11dc3e843f1820a040425b405787e6015a070c3f101c10dfe1bf88ae879b0dfc50483cd0d2e2872118c37f087a1a54505415f8462057a44fc231113d1bd637a889e922b320c64949139902324a484cc831921240e6408c9091ff318463848f998c231ba47bcc2f08c923ae6048c1e91d3301c60f48e798123072472cc07183923865ee8bf491bb2ed45e548db976e2f2a466cbb71799232e2248ba087f32c4c1fc48c5962a0fe245dcae915f922e65738afc916f2ba457f400b80162aaa459c00b155122be504843c86ff22bc1bf89de915f) (ReplayFast.packedGroup 6 0x1cdc13547e790fa12cc53347e38ff21fdc3f1887d0fce12ac43a47e790fa102439f873704d601f406cc87b01ae036443b85f90a7d16ae06b887b14ce21da2cac47d08a5018e1f3887d00c612ac43a40638b5621cc19983e500c6064c1f3887d10b20e941d485950fce296443d47e781ae21da2cac33310fa1654442837d0fb61f822cac7e70b2a1f223f3c80912811e8614388c9050916ae2d580630666064c1f3887d10b221f453288808bff21fc42f88a504d116ae1f28063011a0f9c43e885907320e7c1d387e70b56204c43d45ab8666064c43f88650a8217fc43285410cda00c439f885f03b21f542d588808bff0ca4311826b00fa114c23e8479050d16ae32689b6811f21dc1b280d70b562214047832b007e0454497887880c7023419983e507ce21f442c8399074a0ea41d380ff14ae1f9c3f287db00c6295c409887a80c721fc33787c90e4e21cc39f885f10f62044533887701ae07541b288850b560df404787a106561e1c01f80630bfe2932534c87f03ae29a252bc08d07ce21f442c83a5073e0ea41d3887b0b02299c43b80d714ae21f2534c87f0576217a533c10301fe299c43e4a57910a0df452b86df0fde22043ce8651050a21d423e887901a216c630c85b094af20244a04a538e7e1c9a046ca5707ca023443f86d307ce21f442c87370811251e43e8a5301ae21ec22d8a6710ed17fe2ff887a8c7f17ec23184c280fb01f44a3452f90fe1cdc43b86d30666204c50883290a5e116c1c483650c7e0c5a531c87706d6298a533c5f912c217aa532c58b105e2022531c0450221295e1f3887d095621d2529c0d901ae21dc43d85f90b0206b6409853e81a7000c196408d87ce023443e84ab10e902360698a5307ca0f9c43e885907ae0f7c1d283a910f6295c43c837906f602342f48874811b21dc04681ad010e21d252bc333110a298c52b88650eae21d2531c0d710ed298632687d494bf0de41bd4a5790fa17e452d4405880a1d44339869281a7294c1f283e710fa21641eb83df074a0ea4069887d095621d2069c35501a621dc199887d028a296c33a887d120a21d20a2c5f910f5050e3b6814481a721ec069887d0b0217ec433861910e9034e069887310fa00fc0a18a4914be21d2069c0d30a7a295c4424a5f90fa12ac0434a5d893e1cf439341458cda254a0a1c143028a0dea046c07100c6045c046853c94a70f9c43e885910f60d9443b887d0bf2294a52dc87d0ff6064c2a885ea94b321f42fc858110e6158c24f873d08ae17ac018896094af038c43c4a55883216e2523ca4710f5294e529808710e9294e43e84ab10e9294625588748ac721cc217856281a7034c29e4a4f905a2022320c6410b4502ce43985f90bfe21dc01f80b2949b21dc2f78879083204bc08a8071024d292e43b80dd022929262fc85ff0225291e2c086648ddf1bbc03e826a948b12cc0c94a438f5a2f0a4bcc4a512f1290641787fc947f21f41f6809b13cd28f6125809b058a27da26cc4f109b1275e0eb84c6932704440488112824720bc091441f90ea107c47d84e881e703cc19546fb81061bea364c82f0d910afe15882bf0cd20b424c7ca0306d1235e25385510872257a132c87f04ca235c13349058eae12ac39244338b362414219476190fe204c4ab474583b2282c3ea44698ec2275a1fbc7610e8a11a45e48bdb1786264a1c9c3f7150a21e443b8a7113820e4c5468aa091ef1d844c748a78e8a23da227c4690e8a113a286c7610a1917863a285e08d8f0fdc45343fd93561b1a1d0c3f713560e841fe8bae888326ac22044479356111a465c9ab1195102e1fb840a94770fdc1c9423187420fdc118439187ee0e42206c3f713560e84206481787420fdc4d58816896f0fdc1d084b6889b0e844d583f7089910fe1d083f7135610fc5ea465587420fdc32a443d87ee0e8421e441b87ee0e8420d436987ee0e841b4444587ee0e842228ae08deb1d8437a415f8ec2057a44fc761113d1afe3b086be91ff11a447f48f988d223e2228c74508a111963a28c3108c928e62348c5c946f11a462f41d98c7e076443f48b1894a1ba439240638222018c08b419990fa065c4588198946b21fc1948a2d0c660e222edc5df0bb60cb2519c87b0ae6170c1e0468791020cb43d586470d0d28c643b81a102211f3e3e784b8945f192c4d94a2d8db21b6c19449df901e277a515c87f049614f43c84245977209145dd4a2991060e1c25c407d80fa21ea513c87f05621e42512ca1709f228524e5c87f17c61fac4e54a238f561d9c3f045e990fa162c43e80870c3224342f4472b87da0fbc3954a2190fa287e0db8196943b181c2af4a1b87420fdc542843c943319cc509c7510e6128463378a0f8e6e1c9a506c88306d60d5211dc23b175a2e445cc45b38e06227414c8a0c8b1316cc48785b086ff18642c4837e9417199c33583288af715ec43d49c78b8611bc2da48b38bf221ea005c3f71166271c54189ad1416002a4e3c40b001526b64e08a6e88d3220c62b82dd18b10fde51b8a3908d20fdc43d446981ba21da1d0c3a1138e21cc2188468935726ac4d6887e8e8b30d461987450e931d244394a0d99d2105a505c39307212826252847508a5013e3fb87ef0f31005e0278017005d281e15b82bd111924f6095893c94030b0415549ff8e7e0ac418d49fd9386173419549fb8a82)))) (q (q (ReplayFast.packedGroup 6 0x21f451088ab13b115be54b856f15311b065dc86c117750b4639b866905a12b863a9866e9127322464582e518c6224a56ec9f30b2919be4f983290cde1cb256dc31701bb037443d4ad98e6e2b1a202c853020203fc259840495a700141964ac9836214fa532c85314c91f8e42987e2958f1d444154ac58b0616141944abf8a6a146a55dc4a911852ad609e87fc8a130ef41db88048a07140c28487a4956720942e285b495632c640d88b1687230e445428a8c95572f445e782530dae21fa529c87b102214fa4d0c76f134107960f2832c89f713ec27e832c894f0ac452944a38946129c1944aa9826204b44464aa790f6204c303858314f50b7e20782df11092a9643e809b034203f643e80fd0ab50e7e1c0839e906b20d42f84a9f84ee0cb2536c63307021f5252fc82f0af225a44c685b8932b10640db85b68e0f305460b870717ee22223b1c70b0ec504f612986d310fd04de09b813d0a79230e36f87530e4922ee44183ed132922de45d88b715d62bb457188c315ad28de129824b10c926ae39b86d30e6123fe43d8811040507ce3aa81f3098523e61c28a5e88cb119447f444188ca23e2208c4110881102e2058aa487230e4455348ff946e23fa2f0ca3718d911262f08c111851111e22389ab08922e8a51cc447173d18362238b9c8bc3178451c4451985a1142305c09f14d9126624c8874895f12bc43a41b18c1621ec30681b110e5182e43b860b10f512b62568874894322bc25041e390da0c9c42b81e29447288c44046f98df221ea4bcc6cb08b625e2534c3bd14d110ce219887c816717ec05940ef877a03ba49ec93d10ed28be3338a2e8a5314a443d4a9d8bf618342ad496787d2259a49bc93710f924762bf845b123925263b48948912f225c4414a9b8b0221ea4a8c88303fe25420a1c6e70285034e1a480d28c530b6412681d10c5116ae2d5887c952b025c4f842598292027c12c8820909f0e140dd884e92cb259443e4a938afa14842a7851a952315fc236845512392a3e2bd85e503211a5636386948aaf106430c84ee88f3116423c85569517200c544c3ef110523262bb88c8950f20b44034a8392fa21da540c813100529fe2c087fe94fb10ac3474a7b8a4214fa250c6750e6e1cb204ec72d05a2156c250809d10e529e6441825d14ef0d8c1a84a7598561142539c053005d29b6050832685bf0b7c17083268ad321ec2b4853e9193116c46448a7914e23e2535c2e51101299e60a8a5d9472309c2f04a5b8e6e1f1a0caca97032a2a62476c873090a23b42644a578c3217d2010c021003e02fc4398a2510e9293e52b84090e6e293a52cc61910e9265e601899708a123563d2888091232ee446a8bba889f22442274a578dae093c43f4a4f849e21fa01ac66f00691f0e3e1887887d70fac42c887c949b21d43ab84e4943b1d5c39c8730877b0ef443d490f8936115c2bb88c88ad3243c2b44a1195ae208c56f8af4941f21dc2178a1c93f7027c45749db891622024dbc75710e9251e01f812f0235248643d85c109791b7636e86e106512326370847908a522960068201007610923f1c4ab0b291ebe1b089da8eef2bec3d78ad715bd1db639b86d31422194601883288c47093c1e583668b57065c45581908b2b1b7c3a9886483c7078c12689388a5f21cc30383a48a5b1b4c5074425864e135401743a9884a0f1a1d2c8730e7a10bc3aa439f8e721c9a190cb03031e2c0218ecaeb0bb62bb218ac8770342044a0a2c48b149d037606e852d10ed034e1a3888106561eec06940ef902629a2047cc19191a30ac63e8451011b28dc635406381de02341f283e710fa21641cc83a5073e0ea41d387e311921db4031831510fa1f8c19987770b56165419440638eda23241d3839f074a0e641f283e710fa216404680ef0fc6018c1d4808f1192018c04683e507ce21f442c83a5073e0ea41d3862310f621f43f18885028a220443e871110ea24dc4ac87cd00110516199819311020df433786df0fca21f4394854105161944027832110ea1d3449b85f30c3d023e3bb808f10fa051443e85eb114a2582047c87706ca0c741a3808f0a5e21ea18ac315128e17fa3e1c38707a51dde199887d0da621fc3fc808f028a296a2f9c5fd0f8617ca311c3e70c461ddc408887a8eef21f442c877711011656432854108121d44404828700fa16523bbca6510f9188e46483e507ce21f442c87f710ca248446483e507ce21f442c87f70e4e1cdc43f83a7074a0e6404680ef00c60ea43bb87f90c451db646483a7073e0e941cc83e507ce21f442c808d01de0ea4373866d0062219439b887f0bfe07644db876d0ff2188a4dbc7d510ea17544fd46238c46023a464c3e710fa12ac43a47e38b0221ea077c3e710fa216443e8873093e03bc043887481df17ec43d406387ca0f9c43e885900c623241d383a9074a0e641f383e510fa216404680630fc6188c43b8365110a21dc43c80e311021d9c18e831701de0cac497803f0229232643e8873093e1fdc52e892110c91fe643f81d50bfd188e3fc87f7011a0f941f38399073e0e9c43d887d10b2232443e88590fce26dc03e87e710fa0ccc258845b10fe188c13549b789162202464c8c90962114c432847d0a8211e414348c990fa21643f3848b1101229643e84b110ca229423e845300fa202420448a58a821d4414348098e7e) (q (ReplayFast.packedGroup 6 0x125430c84da8df3208c57a45838566087223fc87b08fe160c13b86f8907708e410e429982be1434381883b08860a6420b431f863e22d418c4b938baa2d5a48ec475123926463d28c6313211bf601c86fc96d70ef41db865293a3253c4b4832c8f7f23ec1c546fd82ea2742316c9eb155d0d266428c870f4a0d241a3862c89c7001427d43ff90fa16ac2778097081d0b9e27183fe85a7220432382d30f450b563238b5705ce0b5437e47a9836203d2343c8810f52191c3d1431d949214fa0b9c17b02b605e4343417195d62bb418e817302e21efa096c12d16d52e3e2f08c7c971b10dc20f4b8b98fa114404641cb8396130a069c7bd01a52db6538887710f22a144e08b6c971321f426a84149487290c5aa4b8790fa026c20a4b85975a2e0a064ca1701922852585caa902310ba65d287ad16150b4e17482d2961f2c3c20e44db8ae617ec2f742cf89b613641674aa195422ada2bbc45b0aed2e0e5e18b549703011418a4b6d8a2a0572344c047008a1a222bbc577141108de11b81f48d1b1d0c346454d96da321a10ac5c10a99084e43b8bb9048a084c10a812b02292dfe4538a7513212df60ae8acc96f7119452e82e496f305743714b778a7a0a2a276c46f09d92dd65cd8bac96e71b8c1fe4b7197862d545f54b0b975a0fda2a9c0050a0d0a2e145828703ba154a208cb0b08212dbe0ae8acd15bd2646481808d132223da5b6c34706920caa346c4890d192ab6215868a912b2254644470797da2ffc3838aad18292dae0d581128947128c1948439078d15860a689308a1f158428740f18a4e03c25b4c7d1110d29863198a608cbb21ec40d865c8df31be419644eb90ea1d6c23d84ea96cf10642d549e991ca229a485c49710e9168648585a093771d5c39641cb839612121c6c81b07191d760af883b137517c63ae85f08b43056c0bc8b6289b727a426d445988b216825b2c1b1032d0b4e1698b5689db05e40bb84d909da23cc4f44b6391021eac3d187e10c8e14cc196468d8d1a10ac3084b61866a0cb22c8c81310f5124629a859109220ca426c8439083d2d465a8832c8b07160c2c28a3496872d0c43e4b5f90fa06740d981969463035c5184b5d8f661ee44474b5b893a109c26149e1891227825acc96907992d5e35388f30d552d0e0ce81b5032d2b5643e819d157b06d42ad4ab18d961d443964aad8fd62f8235dc5c30b82266c35d832c93771c0c14c89ba912722046398c791125227644e829895571ce43658a1b892e1d4c39642e596860b921fbcaab16860fda438caad10e2286a47bcb4311ed221e555888687432ab44388ab10741238655588e08c572aac315423190e208c240bc871155a205a25bc871155a12da226caab155a21c4558844c8cab21c432a443d90e22ab421e436990e20da20aecaad02b9111655688710889002e556800b157a2b52381cb430e050a665a1829896ab2aac5ec4ab9955a2ae255bcaad156d2d4e5558bda96a3191c4ad88f30d4d2d3e29a8798969b1d6c21fc4390d410f061e0843e8adb193c3d1450f8ada143c31d4b4b892a1364266465388fe194a4c6c5c113192b6e06b8884887f167c07883bd15b503960728884881b2ab45558871081a221c5a2843e8b672d0c44f85b2827726c409d4b49849e2ad2372c6e508210b463ab82d094ff19a44824311902229fa136c2530da609b2186c30d0622099a540c6d315012d1e49e89be968b22445d24b439102334441c8cd296832b943bb413790f61abc35a848908ba194c5574135826a04dc1bd4943876e0ef44a1892b10052abe24288ef0901194e29f86530b3d24c606b8930955b2ab42bd8aae967f220c1b58350967b023463e4b3b8ce219cc19442698a7a09a259bc9eb0c0b18141d247b585762cda1e8c1d707a10ff63da83fc9673075c59c4073810609440394b39876e0c7a59bc04104392cd642b835091530a24454828a9667036c08a4b31942e285428084ff111d2cbe44182d707ca2542596c3290dba1f5220dc87110ea280c512841a931f263c438c87110e92cae3068bb0965315f42bf8328964f11ec3804b2586d60d4a591c87700720442360c047008a1a3a35ecbc70cae2ee45dd86c117321af418e8b2188222bd4585424d849a0c9a403c8070ff92a7e4148a9e963f035c18b406f84ce01bc42f4411956210421fecab107f91076558841c918b2ac446243f995620fe2206cab10819205e5588816887f2ac421f4b1d906215e43fe4b1b84960a0414282c706f5201e4888806943b125c50e4b1990fe0cac29e81d304d92c5e24b873d0e612c5603e84530b0a21ea589c5c10b860cb20edc1db039927e614382850a82175435544698876014c4fc86a485cb31cc44085e118fa11a448a8c6711ee318c1728c8c954f21ec2318aa6939321f40db8190876b217c13581d313910ece1d983b515512c361da83f48daf21f41f388aa817321cc01f80b884a7094c36b887e82d70d941aa416982d605a41e94b09855e092c1554b0785960d941df8b05885e21da57fc1930666078a4f0c4cb13c2256a57ec729124e1cb20e0c75703812bee40986cf10012bde1038af3870e19f2578c52114951516369854495df214c36f87fc95d312542fd85f493732be43bb882313712b9e43d85dd01e129562ad80fd14a910b62448611085a1a3216ec2dd1105176e2ed887a9157) (ReplayFast.packedGroup 6 0x22dc2238ba5176223345cd865711c22eb41b28881105e204c40081eb03fe308433a8a81109a211c4118cbf18e62fdc0868419174a2eb46108c7311022c0c53888770f5a1cdc1748b83190a321c55c87bd0f76300c4758899114e29d41728a5d0d8a221c0f784bb13cd07be43989ed1376141c35d410d97ee19d44178cbf13ba084c1fb8c85190e1ee43d987830f761e0452f85b9021a16fc4cd81ef09261aaa35dca05102d1ae64f0894f10e90ed6610898f076a2db412d43b597ee2e4435c83b516a623a235ccb91076a105c55c86c5180622643ae41e783ce107a2c8cb8110ed128608c8a4b1591120e16b897c88870b5c53c4417974a1eb45b443c18d721aea18bcacb14210b562bc8afa84e3083416c835084b72b5c5ad41738886105a08fcb1110ee05cc1b282d710f20d4433a811f10e61d0c12d856104e20b5c1b2887b10260c5c43a427190fa197c4fd8bb884b721dc16b8365023e21cc3a18b1106a219d412d89bb10e9096e43c838710ee0b5c1b2811f10f6096c43e887308c61d0c58883510cea22043c3820d041e103c409887505aa0aa424b8bb70a662daa12dc877023e21e416b836516220d443c38387110219d4439874310ee0b5c1b2887b08c617ec2b983c10b82170c2ee887510e6189c2158b50823f2c4443b836505ae21e41a8811f10722c4416b887706ca0d4439b882484af10ec4b6411f90f20e1c440811f0c9e2c4443b836505ae0d4433a887b0f0e20dc12d8879070e21dc16b836510f6220408f88370c9e2c441a886750f0e095c43a425b894221d420c875b08f62d5c2c487010d6a120a12bc57308f618645ab85dd0b6d047e588887706ca0b5c43c835104e2047c12b8590823f21dc1b2887d0942068408f8315022e00e412d4271962221dc1b282d710f20d44138883916220b5c43b836506a21cdc412425b81ae096a41cc87d036e1282412c67510ea0a0642984d284e321dc16b836510f20e1c58883510cea220443d878714ca1644588887910ee0d9416b83510e6e21ec2b9867511020e1c3c382a110ea1d5c30c883509a6253c425868d12d2210441c882508fa0a042ea8b5712da18ec26885f70a2209c45734a65894221d420c87570af21ea64ee87a88b231cdc4408853081212c425985910fa7122c53244a190fa16ac3e9887502a605442578757094105360a7814d14f12eee39c89ba96d705ec087887d10f6083410782a9081e064420c8a5e91ef11045ff890311ed21ae33a8350862f21ec43984630e8615cc2fd84950a7e25fc43580dd16d60c5a5c3c49903621c1a519c93d137d252601c83148aeb0dac2ba46e590461b922c1c41d088d15d602285828ad312245a8417391060b5c0b98b110ad2220443b87370cd2203c5dd456982e6220c588856910ee22044078574907f1d5c30c87a9929e1a32269c4ab09a51a36244895b0c7f10dc265457590fa2e1c0a88153115e27922b4c8830f0e21e41c3887b02e62204588880f11022524334873710ee21f40d088750eae15dc396809d0cde12a420c8575129e20fc4f0438d982a11420b9c88305ae21cc43d846310362efc4418881129219a439b8787162221dc5e1838d0f5217ec2b9863f146609dc2b4842b065a05cc34647a9929221f43d4815102a622bc4f24bc590fa182c32f4bb790e603d443a81b109b21c1a0b9c77902e51ea643984630e6e21d42bb89e5041a0aa43d48bb701e92f0e0ff8b3e97831b142284bbf8e6e19a443989bb10e92ef651c8bb0977721f40d080fd154a12ea4dbc1af161920d642887591069203e4078a6c8f5321f41978af7081e1ea225dc4af136d0e36231881b0e6e18f424e849b065214942ba838d0b3a12ec2ee868e9377125c4dd4bb9895e26de4db872c8b4b1a5c37c456d8ae626342d2444b910220b42b644238846112a2d0ca4b0a7d05ce44085a102e52ede19481b10aea0e325daca11082113ee50b84fb14292ebe1b4851497172ec45b9cbc7156d287e50f887c91ef23dc60a8b8b19192d6e43d8ac110462dca5a9cab918052c46441873707ce21f41f283eb081212ac43a4a6d8ece2992462cc0518310ed637987ad17050b7e43f82bb0769005600a801305bd13b62768874914b19b40858a6c8023004400788a4888f231422343f987f2111a465c8c511951c0e1fc88ca88871c0c22144238e06108a470cb5311c12ae65a98bf0956f2d4c5f7440b88162ae21c8c39115711076588841c95472a8c55b4b3590722202248c49110e904de09b8872859f0b3c43a4b07966a220a4fcc7a113f1136e26d887c95ef2d6c4394aaf86c62c1a46bcaf7110522d616e83ef06ad1d16083810b0e891dae45a887c8aef1b542bb456185c21582383caaf10e5161e33588d68a47161c3b585350a45015621d805481bf037406f46c58e0e272a361c6c50d86266a2d8c5350b6120ee02282b31075138e50b8a1509c602fa5aecb5d190d16c623d85b0932331cc44087ab13210e361c6887a842721dc12280db042515362a68c8497571ecc6434ba98ae617d25d3caf50dc918fe31f8872974714d42ba85b49743126c24e8328890714cc2414b9f83120ca20aec15d0d2d2dee5628afa8ebb29d45bd450d8d7e14343ae42998d7e0a625cec64f1699241e4838450972f045c4508114972b06c408c439387262ada5accb5916ad2d565e28b54916b))) (q (q (ReplayFast.packedGroup 6 0xf7c43a83e503810f7e439866914621ca439f81d513862e021ebc61d0a310d362458329032618ba18ec6d310dd03b643c831d00520f9c43e83a707320f9447183eb069a0f5c369887f10ea12ac1ef86750e521cfc20980ed05262e02209c26b00f201ec48043df870e0d941aa43d7869a238c5e583e710fa0f941f586750e4a12ac43a42df926a0b7a1a6c75710e902a609580a8863b0f9c1f588730ed621d2137c525032507361c381f9141902a6073812680c70d9458f402987ce21f41f283eb00521b4c39b8409095621d2014c3e707d600a43b5887480530fac1f283e707320e9c43c80a9069a21fc43e8581039a21cc2ff89350526018c18e87e504de099c03e8079064e0cbc014819314922bc429f431d8cea241443a426f8cea21f439f887509561962054c0a910ea0fac1f283e710fa0e64255875704de21fc594886484df1dac43940a987ca02a443981c110e902a643f887907ce21f40e683a707320f941eb83df07d617fc09a82930cd2018c43a84ab0eae2414394873f04ce01e4193832f0072064c13780a90232153c35e426f807221d43ab84ab0cd227c40268a7308760cac440833710ea132c2448619097d07361f583e507ce0f7c1eb8399074e224c43d8bbf10fa07341a6826f0eae21d2137c8790cea160443f80f910e617fc1478293026a104c3f2826f095621d2137c7290e7e099c03e826f0cca228401f832b149614fc2fc893c84df135c13780dd007e0c72209c90510e907361f3887d039a12ac43a41cd87d60f9c43e887b0b02104c1f588e307ca0f9c1d38bbf10f200045e686e9039a19a42ea816b0f0e013c11e8329031221d43ab896c8827104c1f38a5910f9292e06e852b022d19962c08a490a7e19945254bcf86fa013a5e6c87d0cd2241443a4bcb870e05aa5dfc89303a221fa5dbc87d0bee184c2f7461b8c3614625d5c6190b112ea643c838715cd224e1f286d307ce21f41688874853331cc6348c791126323c14c4a318cd226aa1b7c2bd06dd1b0e43b836514610ade334842c817b21ec2cf86c3153d02be439807b056e02f40574b978362068426144ef90fa135427745318d8e21e45428a8d0a612b965658ae5137113be43e81a109dd2e2e43984630e72121209cc13910f12e063b5887310fa18642bc84ab010e25940d88877137e1be61b2893c888b263c3638a8d15422b3422286f910f504b6096887696d732342d9c6bf0b652d76441836504e12d6e441837906bf0d7c1a94a7d86f20d4a3bbc6b514f9107643b887914e228ec1c889c1150a2a345508ad115822b2c5728777083a16945b68a0306d11b9625b86e496a72d746424b338eb611c4380497b972e21da3eec2dd05ae20023ebc1d5125d172e2e585c8882f2e4420b47498fba1f5c3d145b3913e16cc44e885908450ad615a874892a7192c4a9413f952e2a6443c813f12f529062c58a4095df20b45774b29827a0a3c2ff4b118a7a17fa57ac2870a821a82573c12f00a200da55fc87d0c1626c44e449cd90ee14f449a8b3286df0dbc4e64ab584aa2ad2508c3651105247643d88110b39110e2218882910f151c44342e785ce081c42986750e6e1b4c39384ab10e91db62558a6485cf0b9c43d876d05ba15123b6c87510f62afc2fc88530da6299448e876d0bf228423b6c54f0ed92b264398743085e130255fc4ab10e929ee2b7834885cf0b9c2b9887a8fdb1fb419646338c6623c2173c2e710e9166e2458abe85cf214c53d8ac907ce21ec2fc87e70b36153c1c082e68a371dcc28d4ac9870e19f253dc3e511ad0b9e39b84ab0636259443282e70069209620c882494cb18645d44a2f8ece2202508c8bb010d203e369880e906718ac47245f1906617c232ec0e70655116e22d865c93eb02d42b7832c931706d44c544ff942e13fc50a41e5877e07922a2c58110a615124f0c58113bf204c35c49d387da0d624bdc13906552406031886c802b0354071801491931d4c2558864910f0cf4447483f90e6118c2b148398afa29ea412c37d07a50d061a083948a6314c44d68aa0902f325435f4783806a25ea3c0c5f9165217aa3aec737006a1cb2298c69513a62a8a28ec5310a391b165d58c848d7b16042fc859a8b4b2b0456585a510f51aee3b88a2e8d73200c49587fe8b3717ac480859a8caf2bd420e410d821a220a2d8c8370b6113b63068b8a892721cc21584f30ea90fde3348573107d043608686d3023d043643d8787021a162c440882f076b214c54042e980360b9600c801d137d043608688830da6047a0f7cbc711c1043643c8883070e1b4c440882f10ee21f443d85791026200454582dd13ca19d4086864f0ee61dc44fa887511920ba2086c87d10ee220441786d310f615e44098a8b10020b744f2867515020e1c64a8cbf03de21f4440882f10f615e436988131516277c6318c95021907be1da87230e3a0aa41728a3f0ab621cc0d88463105209dc09b870703de256a1dacb0310f6208c56b8a7114760e445608acf15c62be458788771382263c34a8aa1159628442088a39001622e42238387174a2ec44668adf17221af44708b9907690ba65a6848a85cb15e420c89dd0d71096e24c84ec84270ff4411887a83df071c352410d950a0e1c4c78b6d16062b0412d8b0310ee27045388a3b151a2a8456b839115a22b8c4dc8b0f159628442088a390016) (ReplayFast.packedGroup 6 0x1ad4416832d0b9214cc2da847b10e906f643c86b501da21f41f6873d10e6026c39b887f0e321c5c39f86730c9e1d4441686df113621d421c896d037a1ff455a865f055621ec23d841f058a1c041c5821908cd12ce3a8864f10fa10141f68673147a1aa421c887489470eac3fe44058ce6081c354843910e903b643a80ed11060b74339885309661b7c50c86e5080a193c3a8810301fe04042c384a3087221dc33f84cb0d5a2844103878706a903b6339885309661b7c50c86e5080a193c3a8882d020603fc080887b0b021ff443a8587094610e443b867f09961ab44418a4b040e03b43c384b88dcb214c36f84b30ce6193c3a8882d020603fc4b0818910f221dc441896d0df20b7416b86e50ff91be61b287928dcb160443d46d98aa2257a0f4c48b0cd207a2366c0a70156099a35ec25d148d1aee2818b528cd721dc4b0855e8ca7220c1048a288bd70b9c43b455591520a2423e86190aa900263e680088baf1d5c51845cb83fe055a1fdc3e107f500263af80088b4f175432788a887f70b1c1fd459b90ee036c095897a88db115423684528b2719ac4b1457582f205dc27d887488bf125422f874309e2146e2178601099912ee24484ca888b1d944cd436780520d9a21ec1b10bf603d2205c40b152e0e4451d8a7114de22f454c405180a221e21b7c6e510f50d2e21e8444864704042cd43038da62ca217fc43d0b4d0b964598a34854f0c8c2e542a590862202150c5930a350a76573887884e32f2c44140a9815221e20e6c76912a505ae0b58882835f1af443e4015801e00520abcb251105045615e89b6816f07fc2ba40b384e2220a058c09b097502265e1888280cb1b345304061835e0dba02dc6e90fa501660e6888280af1b6435d40558206229200cc01d003204fa00fc023003e04fa00dc01b1105012e3748982803721e415382a9041a083c02480b102c2006a024c87d1362276200dc0b110f615ec4298879053a0aa402488750956006c4a280b300ca018402d8a49069600da00dc207041e083405889b110f201244298675055221d4255829d0af621ec025887910a612ac49b87571016203400d805d0f0e22041eb863b09962d5c21d84390c9604a4032812f016621dc2f785eb02ae2584270865303262c5405b404b92d601741a588810d721ba417f8877025e04a402c8a49010d006e00d8419128a25940d885fb05ca21ca024c8750cea0a9414e80b1041e083443d89b10606012442984ab0eae26ac43b836500960ef44fe876b10e5012e05888530cea12ac3ab89ab053a28ac03488af0666083c044887f0a7a15ec4b5887905420a9444086b90dbe064c45484390baa25b441e4049840e07fc10780b1060615ec429887910ee04ac1b280db0df225ec08a81b10092175c025886100ae0152181c20f041a02c443d89b112d615ec4298207053a0a9433a833f0fce17e443a8757095624dc4d5896502ae18740c9865309a621cc3998303066e220435c880b0a8e18ec3e586ab0d1a192c5488328860721fc4fe894311010bfe42986e70e3e258457040b1840e21e414e82a5055219d417f833301d60c0c16d80d11262037406a88770162194c43a40b190f2214c43d85810bf2175c19f887f10e61ec43c2878706f20e1444088750162000c43a8b130eae05ec0bc895a81631d5c25583d70ba221141de880b00fa09ac05880b705220a344d48129126e216a329c8530eae161c329485b887618ec26547b1945627f41de83de8f0b21e402e85d794a22512181c8530da61cdc269887485ff081c15282a90cea22bc041885b00fa21d419888530eae12ac4d5887f0df62a6c439887b0e7a2c5c4ae85fb0dce1c1c57b83290c3221ec2fd84f509ee214c3ab8b1715d208a411e823f108a14fc44087d90606203428c87e113d60bfc31d87850f62175a5cfc53d1151144e43d8521158a144a5c0c5471005194e0c98b168397072c3294af1877a099a570c87d0bf215cc2f54aa58bf221ea32ec87d07da2a92294c23d173d0c162c0881110090c0643d88110a5103ce32e887a80df0c1406d83010bfe01bc0794a5993f6027c050860b10ae24e24dac8770a42283a414c1d911e11d5643f82b100f2099a32ec45d1051085e43a875b083206dc10b89b508cd183e439842f0c1e1d52028c037024e014432e405d824e01741e9437589561d5c1ba4a4b85ae220a2c8c87706d616423c0c87d10a616043f38780948f220c1b182d706a10c76429831c946b01f452348358c321f3441a4a0990b221f24f8c675137524064cd85730b7513163f58c1888b7116c43d448185960d4215ac4c509021d5403e82b504cd224e43d887f102621cc4bb8463154e127424d8a348fef040c07f810115c11f4e2c78a088ccb21cc39e897e8c5f15ec0a5848c850b175432782848b8f15e4417848c8a37153c28d402990ea00a41f3887d07ca0fac33489048b4f111420844d78baa24e225fc07d00f6158a219c07d0b8e21ea209cb3b12090f7e03e88b30a7d06b60d6887a85ff22043f0879905fe1f2c447402987ce21f401488770dce1ba44b087e50ff61fdc1f5887b0fce17e40c984330a422a4c2d385d0874f1b4c43f81d5165100a643d83e507d600a443f86d3074e1cdc20443a7805221fc40986d311020f9c43e84b309621f4a014c02907ce21f41d383e507d621e443a84ab0eae)) (q (ReplayFast.packedGroup 6 0x6162fd809282fb1cf4563413390ee10bc2ae40e5826615ac43b40e388761e1c1e940cb86fa2a4a053c87706e2029c43b40038006220c16c82db0c16135443a81c110e5029e49e89350a7a010c08c400380060aa4072402d8ee2192c3a2400381ca19d442985e3000615cc43d400390f600b443f825310a6000c44080e50cea12b40be80e30e7e1cf4399871110e6270c43a818f00fa029c06583d70dce1ba42fc89710b0e1854349848b030a0404289418583b6148426587d90a8e211421b87cb0a59032e43b8a110222035c26a80cb0176062c21c81850996007414786b700de07d20c5c8771422094c4e186e910fe122c0c58879060622941de8122831f094c071873f0e221cf44398875005a270c0c7887f0dce1ba442980031102039433a84ad02fa1e4414781850d26122c19984d501760994263850905f20b2c50888770bf225842908a93040614740ef879512b50be643a86e70dd2022c17c818b0bf22584290820306fd178e48288748a5b0b4c589437f8a3a256a0c5c18b0b3621e20c5c9bf10f106162c3887714222d1c43c40e3895a214c22d887481271174383408b8f0e0d5a038c87712c21f142958a0e805b214c0728675095a14b2001c85301ca19d40c784ad0bce19b443a85e7110203940168675031e062c0c284ad0a5a000c39e816700621962001c873012617942f1867511060a0c4be88d110da21dc2a8887915fe250c253800300e2022c17e830f0efa01741328221044a14f403d898080072214068837d12820dfc4b0848b10f6190c44280d106fa038c4a08a5f0ffa000c331466d90fe1cdc39386d10daa1962331c24f117919664b08a828bcf21d443d84ad0bce063c4be45e790ee17e45324553887621a226ec021016a154c09f4359826a0142048c3b7049e02420f6c363070e0d62048c3cb075d022e048808b0e3107860eb874a81cb21ec0c789e510ee039443a82d10b0e026c439842f0c0219f43c38481095a0e940f080e501361cf443941e18cc61dec0f0845704f21bdc0f68328874b21dc2a789b483cb122c0c041e18b0e21cc217860112e6198c24984570f1a0ca2072c85303c221cc43a818f13ca21dc43d85f90cfa1e1c24080e510fe12b422d891f10f2207453f8587032604f4199854f0a4213542af89390cfe2e4a0f0c73d10ea214c37540338e7a21dc21785f9074a158c0f9845703ca19b401983bf03c2179c3f641e58e7a21dc21785f90cd62584293852109ba00d40f2445b8cd21962072c18f01ca279443b883f10f504ae095811883b720e443d41cf839e076a168ca771105039604d88750da60b4206ac0d501c9098643d85f908b509061208260917b21fc459c3b713f90c56195892f007e0c52452c87f076e17344e18a3291472464345426184c2174216fc2df02252186295866a8f031b9c374887d12c21e0242dc87f077a075c132485595de2202421c1f915e5209656086970fa7263c5b647c38cea07fc48247b198fa24245b5479b950a102c2988ad116822b342f48b6c8f3327cc01a87288d830f6c030469190ee1b0434882cb02211e3e43989770c0e118c47e8ac886231d9c188478581fe00d436c470597562d9c2c44215910621b440e40a58a4e0852051c0a50146099a239c4730e0a1c023b4c94f12d20f345a8476387ee18644b4475f910220dc327879a8ebb025c01d8a728e3321e409388a302511bee05a8b61027d162e2c58a568df3103c1d746e58dbe06021fac14b062f21ec5608316834f069c1fa46498652192459646ad8eae19a458b459390fe0ac451544e985961e1c1ab44e582a22b6a25cc24f0ffd12ce4a3832a894712ac43a447192321a3a202c379070a22321e3c6b509950e661ab87870f31046e193885715b5036e09580db02350c261de839910090be635a89ae843f282c4d9420d90ea106423d84e4837b15ec2514181905a2a1c48887fc82ab0df43e140ed88e61d8c38040cf8df6078a066c18101da21f4339864f0ea220b436f832f020603fc0808875157627cc0e0866f0872213442388550eba21cc39f8733110608340aa87870f9621e41e380cd10ea08b4102821f08f61c0427284190c2e20942d5888f0af60c242da40cd8d521adc2448337080a22ac0db821f0196033406780bb06ae21fc23d81610e02270c02e8295065627f417c81f482ab220c43a84390c9e20b41978b4d0d5a1acc24481bd0cfa21e443a82050a66087c0aa441f94ba1fac60a440590ea14cc0aa43c78f0e19f20aac15508f613942da84190af616aa10fc87d136222aa10bc2dd12f908361068874830303b433987511106060443a84390c9e1a84103887d07da06f433e420d966611c410c84e8837b1a841c38878830303b443e888307da1e1c0c082a90cf9060643a80ed0dbe220c0de8723030221f443c8847109a0fb44168217031221f41f6864f0ea20cbc10684050092107c23d870109ca086420c84890b922a3c29985b4842f1e1c33e41818ce61d440c0843910e906062c983c712be21cc43b8a3f083221d423d8180837b1b7c3a881bd0ce6040c080873113e621d20dec8830e6e21fc39e887301da12cc0768673065e06f4103820d10f2085c21c8874842f21f439e887301360fb4024889b0d6a1cec38b864f0ea220b436f86a10f9a12e423982170e0216ac10f840f0b6a1e3c3fe44b98d5e) (ReplayFast.packedGroup 6 0x18b631688728e631d3439987308f3f151c3cf88048dc72de44d686e28e1f21fc12589fc887f03fc59d843e8e0323ec5ac442990ee1f14214433d867a1c3c386832c885310a423543c187822632370c7510dc21c023ffc42f0e7a1a2a3fec87d0956021a3ecc36915462a145d746dd8d8e2df436e8a6e8fa71bec3a088b70a26218a05cc0b910e508c642e82308f672f2455b479b97922ae23c2cbc911c11dee5e38ab88b9328e42e4476594722eca306c60d0b911d763068bb28817102c567474588162b42005c40b00150e461c88ace8e830e4456846fb8722002a34bc8710d2d1b8e43886e28d8f21c45664695931e1a5235ec98f0d8d0da61b4869486431f141904033806621ca33fc2dd0fb119ae33f88828a2b042c28a41ed83f207b2324c6bd11050dbe59d8648843f042c10f434b86960dba331c60b177118f63a087648be71ecc44045db86c61dea2e5c6fb110516be103866286bf0d7c441415790b2055a129c6df04a5120e24188828b4b2bcc441446d894a11b213ec27d10f9160e409885a8a63210c44144e5903217ca170c2e109c913262e5888283f707ec3ae445982021e1211ac7870469107636d845886e7132443942b985720dca011c1dd004506f616e81bc839b199c0e643f9821e176a190c52b0f5618f440d877e843719a4509401184360044429898f10ea12ac1fc4011910600440ff83ed124a086c5978881083a0044190821a883b214c520432190a62a14205800b15822b3c45b85810e3e1b9c3748875140618641b489710a6210745728446862f171c440421b90de14c45018368802320ac10d888305ae19a44c788531106004410d82dd0a8a220c542840b131e14c4568883f10f207e443f82db15822b942238583161e0c5c2d28b008023004410d82dd0a8a21fc15d8581131e214c03c825113ae20143ff87450fa60c842d7866a80231e6c43a84ab0eae0fe422d80110d0210ec26588808f37220c42b821a8e8b2a14205853115a220fc0398513062e160a2d2c0730eba078a235c8770bf221821fcca85081614c441f8b010f36218a12bc7670b8d086e542840b131e14c441f8ad107f2086c3c3887911060e1c440825710e90fe658183f9161e2b04572425790a62a14205898f0a622b4441f86690956179c3ab845b0d06095c560843915ca0d342c185a506462db210dc21b0a62280c1b4421b84362c04542840b107e2b441fc8b0f15822b92190cb01150a102c56b87fd131e0fe429888388437220c1b18a8508160d541a78897131e14c441f821b150a102c4c7853115a22b04572421b888e160c5878b0306420c5c0bf818707de086c33a887509561bc43a2875708b621fc340846b0132154c12e482b96062a14205882b07f22b045878acf15ca263c29847558eaa0c9a3e9ca8508160e4c41f8b0107f22c3c3e9885090df2c0c542840b107e2b441fc8b0f15822b92431cb0f07f120e641c8b0e90bb0da4363485195a22b345a043818aee1ce41c08b3b1375144e56b88230a250c8e2b981050a9e1484191483f80162b4445b40db86e2036a41ccad115c626e2415c00b116e2b0456747fd95ae002c45c88b710462b0c56741df83be28ba3fccaa912f51df63df8768835b21ec23181ac896f220c1d8877c842712dc1094501942e140450a47658d6214143b247ed8f0e15623ecc54b04c6112a3d9c7cb0f66112a3ebc63b111e1f2c35547d18f0e1bea210c4210bd51ec61b2808a8f5f12ac43a478d90ee035c58f87d712f5178e3c6887e88e3122423885e28ef70b2c1b28b050ef51e3614787f88efb10143d783568d2323c434843998c960e623bbc73b108e1ca23a5c4ab10a6175a3a2c4ab0bad1c6643f824f16211c465fb89ca8df70d9441e41f390e610bc0f946eb8ae618644a746dd938221e236ac0290c45163e5c18b55168a1f4222cc58f08b11b4641b8b268d4b01e451346778eae20aa12bc6770d021a92093c8790252095c09346a183f207b233fc85712f90ed62a2892b076919b61de83b70916171a335c87d0f022a4c522466387da28f2264c8f50991187643b810301fe1f14214866a8be3108c1f781728bb705ec2ed459990f6181c2cc43898f9a187442885f086ef02343d8435f86ee0d7a08fc87f0712047a2f2c4d500730c9c436803914e50e260ec838883d70d940f5425384a61b4c2f288a88cb3218c4dd415787da1b4c43740599106055c4718058846b10ec11a85668c8707fc4f845e78eae22c20b3c73d02cd11b6374846c8bcb0a3c43f4043808621da1ecc64d16590dce0d183d906e62c322e4c8cd11b62d145d845158eae192c59d86a0854f263c28a40278d661ac415380270b91178e2448aad0c7116c62d886dc8ad71dac43d44118eee1ad421588a287eb21f458183f5082115765468aa085df0bbc64241d390fe0dec2ff4023804600740e9427d8296287a12fc25f04fa1f82140c57910f506e643984d910b906ce0d981b911190306334828081730dec29e81ab018202e2296c7391561144e5718af8898f2e943d68b84895b21cc43f895712ee047a1ebc2c3051a22a21e5c56f0df50dfe1258b9e8607118c26642f988ae016a0abc1571105061626c818482af0e1c0fc8156846f0b743c387a283a714f40e9823683bf2cd41e5880483b70b04166418f886e0f1a0c5c8531185010e021812f0225))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc43f83650b3622ca013c8530ff90006015805710fe2144014802705ae199c43a864b02062d5c2748b2f00c60384014802700ae21fc12a82d7076e0004015866710ea192c0818b5702420ebc59a87710136226c3ab80f710f61aa44b4894f086e190419640e18ffe21ca015c0270cce21d4325810316ae2cbc3e5802b00c6015c43f83b704aa0b5c3b8802910fa1ebc274810703b218c4085864b10ea199c02b887f00c6009c0818b57020e18c40ec887d0f9a1f2c1db825505622a94133887b00fa160407087df1092167c4c6899b086e1d3c0a1410b90e610bc300868b056a1d1c26c82970dee09e43ce41078ee21f543f980e08207018c013887510f6061402b887f10a21acc35886af0d6a015c43f83b704aa040c083810b105e15e42ee89d10c4223ec30b838b0a8e122425e807d08ba21cc158826703b20d320c2c87d0206041c0858193069a19e40604067830a21ca015c87b0052009c02b887f04aa00ac16b83b7000221d4333864b0fa22d5c35a86af10f207d403383af166a0d9403181cd041e00a416b83650fa2000435a86af03ea019c02b887f04aa0edc1d781cd0ee2192c2b08bc512ce182c3d785f903aa087a107c5790bba274438085b501ee0df410741cd966a015c43f87710c9621f41cc87a304c6122404886ea80cf103c49d887b10fa1bac110832c80c7009c02b887f04aa199c43a802b05ae21e43258029000221dc3e88b5703ea018c43b836500ae21fc1db825505ae000403388ad012a270c3c6406790ee019c16b87d106ca192c014835110ee089443984990fe6000c0e68086844b21f44fd82e1179d018e112887700ae21fc1db825505ae0004373802d00c61d52112c873043e1fcc112840f0ad508963fd87ef05ae1f445ab86b50052024407b876910f5087e43986af0d6a015c43f83b70cce1dc432580010faa00b433c867b063e21ec10f862708ba0cb43de8221075e2cd43d142218af6103c49d887d0c32277210fc5fb087a103c43e420f85c2182a033c1f506ca015c43f83b704aa0b5c0148001005a018c193806704ce0a6c1a841f585ae0d94014820f06a107563f287ef0ff6013c3d18263026d07362fd887a83971cf410d418b97361bca0a1c667078d048601483ab081e083c3e740f7883218640c840e190fa1ebc2f440df81e62d8a069cb6501e500ae3258142804f21e4013802b10fa06dc014814b0b5621cc32f84af01be00a443c802b10fa042c0818193004e197c0db814b0b5621cc43d8a21036212bc3ef87f510a221fc39c846301a5037e338810302160e7c428887e81a7072c5c5402b820e042c42981030326104c43a40278206041c0858193004e214c2098874804f040c083810b03261dc4325821f10ea062c16b802910f221f443f83b7105e040c083810b069a07643b8864b0002070412788730bfe0a4c148828d004e1e1c3e7808b06ca0d6c1b0898b0b5615ec0a8840f10f600ac1e9812106fa0f243ce89c701ee034c07080df0631009e3ab882f0ce2040c083810b069a064c3b8864b054a14545ab868d0cf211bc33b831b09be1fd4423884d004e16da0c5c10b0206064c0e641418576160a06cc3b70df1033e128824c81971cfc157872c8153220c1f682d7108501de0a0834080a32dcc3d98039968a2eb2019c4ab0315003644080a907de0f9c006887f0da6278443d400d90ea00341c38878801b02a40c6886f00060fbc0068187006600e4255875710c900e609e803905b6215c0678051104100e609e807709560ccc0c980390aa6116203bc1e3019e2084028c07d00ee158c43b8879125e014201cc877126221e2019c87910de02a41f780cb10de000c05483e307ba0634006887b03ba1f8c0bf813d07ae00cc16d8857019e020c41088730a7601f42fd85630a9221dc2188b0a806721bc0ee80a907ce094c2a0813d00060fbc0c6800d10f600cc4408581076a0a3c0ea84ab0416218439488730e7e033c2f1826d12960ef401c40cb89561d5c432403980fa0362019c86f01520034255818d07de000c1b1836511be0b2c01980cf10f2252c18583a714fd003643d886f095602a41f7800d0eae2192006c881015218a40c381f5065e1ba42458193001e00340018879070e014c01c83d3019621da0fac6f110e502a60548149028e21b443c83870cf902a643c80a910fe07d416e86d300060e1c43a82e7084212ac43b8a5b06ca22d20fac0a910fe21ec2a2887905ce120c43b40a9815212ac43a40a990ea000c0fa825100e6208403e807710e621bc429873d0ac621dc5d48879070e06dc2d280a90cea1f1c195886103ba150412941f583ea21b443c83870cf907d6440886f10f6160442883b510a60ccc00782db01aa194443c8387036e252c075886900ba10ec29e866908b22bfc23f8943094e19f4112822105060bf418781f504ca12fc1954651801e19ac43b447f90e6127c42985630e7a115c328434390f621fc23188130856109c23f416f82de0d0c4e7486f907221e2431c207070e274a210c42113b1218624b873d15f9216e39e8a1a90a3052c36a43d181ba14ac1db83d09087220c45789e4907f0b74138483991060fb446b46958d2a2a8c54282a6905721ec4118b20894321dc1b884a086b30d6443c481990ea280c512865486ff2a844d687d8803b0b1400e81dd06fd0d66149828f06b1) (q (ReplayFast.packedGroup 6 0x71c5be424197362eb4521423f8342011406d401d803a0caa0fbc1f710fe092c159887706e2270c2cd81d7107508ee43f8877008a0b7a0f8c877127e04620bdcaed07f22baa05cc7ad16e5025643f887316ba018404a832701721a9201fc03f102222043b385c6824720bc112403f91060b5c091887503e210dc21c88f3007d053e11d8882807f05ec0a5887f110621cc11f814f0296220c1b2847f011612ac11e8883029e11fc0e2867502f6052c43984ab06ca21fc1db88810af60eb4408885300121d9c2f3893708b62194349873f12b21fbc1d3802b0a4a1f84343893f007e2924120423f90ee08fc4b582b104aa0d44172830c847f12ac11ec8530f0221920bdc57b110205ec43b814f1106071423f867510a60dd20bdc81b0bf214ac130820302f507c643a843703e108de569813e8453148c1d741c98e7613920e3c01f09c5069611b83508247048c441418987922b7a0bdc9550641055e18987f88247220440781230daa21fa091c15702f61e1c0c484350392071c09188811022214c3d78a6d0c36099c0c9869d07e225640d2418983e221d20bdc88102f60b5c0c4417b90ee17e429585230c3a05ea0f8c811110229b421c86eb03261eac1f8418986ca0d5a0bdc8110535055e43f86d502ae0e1c3c3888110ea15cc417876282af21cc0ab887710fe095416b852b0ae621fc158883d10220f7c186415785ae172a09dc389095616c430c847b106e086c3b1873b0e661f2c48041238bee184c2df86248063127c0184103905a2bea018c031110209e42fd85730206216426d85f50312048c1f38882820722040818573076a00c2091c2fd05cd040e091887500621d0c479888102761bac13c85731106040c23185fb165e235c16b817b0ae61d0c08184630bf6146c0ab828c82f721dc0e287d10cea256c3b4817b0fb62a7a091c669027621d421c803107021d0c47988810dd609e42b988830206118c2fd82d7024608a447985730a36055c0f8422990ee0d94045895b0ed205ec28f87db0ad9055e26888408247220c09185ea827700c413c85fb110608a40ab813b047908a60188463110209e42fd8229110600c43a18103047e09dc43a42298b02204c43a843910a617d418182290a7d09de3a184630bf60b5c59788130ae609dc14688770b960244369811e851b1d0c217845f1696269431b85db10d508fe18e8030847b21642fd85ed0bde06242be857f006a0e7a09dc58106a5048e241897d05ba1512018c49f081208f427c8875006217ec13c88830b020d4c21d88d70246160444185fb06a62d74433801b152a04ea11ec8750bf609e444180310b0210241a988d7051a048e44086eb0b0227742448437065a20bc00488f3087217ec39e885303da100c1fb823f047a0fc43e58123175616e4175880d09a21112146c27910fe17ec44180310b0210241a988d7174a13e44f686bd138221d45428a8d15421d0426f8a71054e2df45a0800b116e10dc21c8a25192a1eb465f87eb17c6220421d886710a607b41a0840312ba2fdc560815d06ee111c46e862b11ca280c1a58bbd16e6300c60c845110fe092c0eb82af051911465c88b99175a2e0c388845108ca26441f844df90ea10e42fd82790b02137a27cc8750872160413c85fb10ee137e0f6854f080510262c082790bf603e439e88530d3e1a7420485f50312099a262c82f0ed1059e27b84f50f3d00c624f82790bf615cc018816710b20fa42f74167806213142b9888104f221d421b86eb11060b5c4ee882f065a235c2b9873d0cd2059a0f8c57303e205e4557808b12b500c613c85730bf600c20b3c763009f2abc045403181f21a7c334873d10a6059c018804f0a5217d226ec15d10551316441887f04f217ec36a88510af6214c2f741f1931a0cb42dd845d03e2146a25fc58f17d5129e546837e88ff158445781c480cf05e4033445997c621fc0288c03098a23ac5bf442188760df409444138f0e0e1c35543a58e7a21dc03883a50c6a1e0a1e4c6c7135a2df21e3c2d705a10d4e42c83ed0bdd08de11b8352856b0ad41fe42418482080c196421f843e21fa0d2c1a50e510a36146821f8f22087c42f428d90ee0a3414880a7126a068c0ce8405006d0ebe0c9881114d90e66000882f0a5216e21bbc8230cad0cf65c1879a860f0c1c19e4367893e0d0642981ca839b2ef40e6431f803229ea028cb9900a10c6e5be84dd0d8d0c661bd8a2680a31d94028409191060f9416b809103890c16026870e860728b44f0409191a625ac04842fd8db62782173c48b0a710ad65608b788537064c53642798c3221d2136c3ed12a1071644182d713c5040e0e381c50205023e4818b73011d06960d2869b08121a64133c6e9110220bc0c9848b169d09363e287fe809f214c204824d0d32013a0a6c2d7029a188a126c8530e521c9c34e804e8477097459f42258ece0c12110c87f03ae0edc42f421f80fa0ef44a1853f0452064a107c73f05621cba0facb2f0cd21c920f6c73d032603020e5c6df0395075628188d50a162d4a0e6cb7304761eca047cc03011e16ca0c2cc0311ce30644538a7506ed050e16e885480272c0443c887713820e4c5be88251055003e009800f0cd5048643b83650b350086010813e818b13e406288728217144c5618ae4820f2e643ae41038bf60c0a070c2d703d9018e12783668057) (ReplayFast.packedGroup 6 0x21d2030c88300f6004c033887f024221dc0d082e90b2601e4158870f077214f412589c3137e0fb403083650b960e1442186c301ae02b408b80e903b62aa2033c88110ee220c1b2801310c61f4441788730bf60fb4251858110d621d430c80670ed227743468713092501ee36988530cd21cdc269887480b30d8c165807a8087092c00d89f6804706fc1fd401390a6004a00ec031007d004e011805910fe004c43a801d1102021c02181af0aa2153c2c084ab0f0224dc4b286b9101a202c0a0875709560024334863b0182132c34184e1162a0d32011c0130bf216040118883010e21d402c84ab128a00740fc8387035e1544440867d010221fc0eb83870576092c1f083db06b2087a040c757047901660098875035e15442a7801d1102220c1818a2d00521f0c523401390a60204009801d10ea220425587570cd202242c08875095624dc04086690eae004c0898881001201643b38811003a021c44180290622145c057863b0626116c265861f0d061a1421c826f0efd022604a80590111025622d81c10d0200fc265408180261604441808700b221fc40888810ece0a3401181df0101016602c8874802721d42558b0114e228ec00e808715820e442c08875012a214c1c98ae5161e24dc610888310ee0484631801118e622040118bf700b200ac43f8be3197e1fac64a801310fe075c15d804506d607e441f821d05be08e2009c0090eae116c33487770e662d4c5428185054e004a04ac0a70112016443a40899106021c2c0801d015e21dc43f81d7016e1adc12581ff024221d444087570cd2132c04484c916b610ec01882db070a248c04a40af90ee21fc0eb80b704960acc1b58045025a0f841ed80af144e17fc534807d0772128413b893e815f2734123837a814f0074043887500b207da048c6470d5e100200ec8750956214c00e85e910e9007600e85811102214c441808710ea0164011802b0245020643b8365024221fc1c38081053a0cac5bb85e305920b0c1dc83bb02ad00765808b9114e228ec37d858110ea214c1c98741116e1c0c255893710ee270463988810046021c4418bf718c6016443f8be30fd600ac65f80090f5a1d5c334806f146e00745d288dd0c562394053808710ea016443f88530cd212ac0378757146e0242053cc210eee0c4c4538c9516a62a1448182a70b662df46468b4118fa2c3c0468027132d0246011801b1106021c2c08875003a1d5c43f8877024212ac4298881105e0dc4174853d13fa0adc28486e905ba1dcc0f5848b0fa20a8c2d3843e803b270c43f88770242214c1c3801d120a0a744fe832b07720eec0ee825307ae0b241198aa9006d007643f887702420ac412589c317520072015c87f10ee0d94255885300520b5c12783b7022a19a42f1806f005624fc0d888a1035602441ab890511f21f9437785a080df1cfc158845a80b312ac42985d68087008c44180290299009e5c88ba50f5a13b2011c875004617e4013402380de008c053887f049e220443a804300de01643d7888310ee021c1b5885306e202bc11d838507360d3a011c8751102214c01140a780de220443a84ab10a6008c369875703e901be037888310ee16044408875008620bc04384ab10a61ff41908bb706e217f442984ab10fe220c43b8581010e0d942cd82e906ae19f429e82dd05ae19d45a4850913fa17fc39f82b103b20bd439483130d2204443ac879f05ee1a22037c74b10e9010e440888310b200a443a816b0047220c1b18619105e16040438a8101ba1ff443f88770362008c09e8b490f860b741908a0c804720bc540887f014e21dc0228a6306c6010c15d8a6903e201bc40286b9000a008c3b9819313a219cc3ab818e82d7216443a88810b02220c014882f09562a0443f816b0eae28da0b5c8830b0222044178875064221640148a8110fe1ff430c87a7121a021c09081b105d212ac0b582dd061227f439f82b108b505ae2c08881105e21644418029150221fc3f58bf717c62c044118ad710ea1af437d88b917221c0c3fe86190f4e24341c987410a262c3c306862b11ca21dc4e08123192a29c42fe84ab176e318c65f8c7302d6172c33a8c210626229c54282a716fa2ed40288c03183229d40468c7d122a16cc646883516a50c863c383870ec50ade43f894d13fe27f206ec3230bf220bc2c08a810fce21fc0c982bb03ae290435c894d0d92099416e84cf096201f458a80dd0642259203dc737056d007e3e0833a803321fc12783b70bc6006400f807b057a22f203dc66910fe093c54b8019003e0f2c09f81350e321abc03d8809105107265cc84c680570ba4015405980b221da089c84b039102be3ab808710fe0aec441887706d6093c02284ab0ae61dac1b8804314c608ec4c9811301ba0ef41d980af16320cac03e80050cd216744c685dd0c7d0dc62b9861912650d4e227889486831a04265408790a621cc24f85fb010e21d2190c5a910890ad615a8416863b21cc2b187c508ae0e9211bc0b50ade08da189c74d0e661ca2033c873092a05dc033430d97ee226401c8c0285fb2fdc47488e518061fac5f0805080731dec01c879a830b1724172862b030905ee5758aed02f6177c2b442e797ee2fac44c88f685cb2e945de80b88103020414987a085bf01ec4e1814105190a6e1428af4851b04f425c427784862aa2130cadf0d8e))) (q (ReplayFast.packedGroup 6 0xde1ec8328803b00dc00e40af91de0d0a011c3cf004502b60f0887e814f1f6418d409985ae050a025c49b00950256080843e810f0f7404340178412005a03bc36d00ed023e038869680f716142364075839a0b92038c6950d8d019e1188aa080c318ac47340479722072201fc75b0acd00c626580e30d550076092853706fa10642c440138e6623c2006c6bb0a0a0752001c01d110622042c0800310fe0b5c1da40039102000c191801d11060b5c2fc82dd10a6290437486e7148a25842c5887480072204429803f1106004c00e8581076a0034001887500e621dc0d084a311be0484174885716461d5c03782f3146e27f2001c01310ee00340d088810b0200fc1da8be310a632fc5388a3b0df6220c4e08c73003a0b745fb8ad71046171c091882f11720ef46318b490bc6000c46f812105d226fc11d853d13fa2e442ff82b105de0bd46108b2310ae01d434a818d0e822b042898acb11962b7c5428657054e18345bc862b174e325422c400d8026220c4298581003a0b7401f8881148221cc2fd88750c3220bc2e3880d0062145c4ae800d0de221ca006c047001a186c3ab866909961acc31d848902ce097c288404792ba21cc2c080311102220c19089dd0cfa19d402388d70e3612ea023c1c110e500fe00e82d71105007600e887f0e9621d200ec8531102011c009888300f6214418882250dd21b9c03089610026220c03d800d008e14ac04a86690ece20442c081130f8a00fc4b080470a5617e4009888300f6209c04a88110b0200341b284a30116174400e850f0db2023c353403f885201c423589a1007e1e543cb87890d4e19ec3bf40618026220c03d88510b0202543348047044a209c40f88110ece0a340ef800d00ce21dc09083650946068404582e9022614f400e829b08fa21d452687570c2a018204ac8811106004c03d885107de011c4178224811f1e5c4d0407b9102025402387671022220c2e38a6d00021ba4047888300f602541b2808b0ae620bc3b18874812b011c4088a6d0dd21b9c047804710221d9c2e3807b0905023e43b8429045102061ad837906ad01ee0098883008e0f9c1f781231101019e0338873038221d2033c4a31102019c023888300260fb44f2887712a20c72033c0471106081c33a857310e617ec4088a6d0e3600c42658301026d018631d8098808f011c2558874808f220443a80131106018400680090cd21d5c42981b70b0228c443f885100ce0cfc2c380950026220c030800d00ce325443a8a850b0e0cfc2fc875710a628c443f8a37010201bc42880730012023c33485810006318c021801b12a21f3c1a889e5090229bc639807b0dd21b9c0c9897112c2122c19985210a3a185428b855f134e18ec023820301320ef421d8089084901ee3ab8a3110fe1fac5fb8be30f5a2e9400581b71582102c45b8b9114060da41bf8ae51196237431588e515962ebc1ad801b0f9e010c163833f00de28dc4e18851197e021c0398669031e1ab435c89430e6227bc40585cd032a057403d802718060224053804d13620c9c0cd80d1033e0c3c0e940a786560d2419b82e7134e131c2ba80a6812b24142f3831303d21b9c04a8192814f0d2c5cc408990fe074449c827310bd019e04088530026220c030800d10ea1d5c518887f00de28dc4e18851197e01cc3f58be3011e19a40c78ba500062fdc43b8a7102420d9449481a1062a28ec045814705d22b042e686fb072205ec63983b9116e019c43b892906ca021c021801b058e0b040e78aa9129226c2033cc210d2a022464a8ae50cae019c0a78b9080cf318c465860d165618ac4f48066811f220404788750026220c030800d00120fb4014875710a606dc2c0833f0cd221942c383130bce1b9c0c9848b012b25c429082a10a2e18543eb863b0f3e246c3c580990f820cec2b88420811f1af437d80810026018444180290b020ed443f80730fd62f8c43a800d07da308465f83dd07c606340bf875710a62e946318bf710ee29c4174812106ca24c434a86690f5a01bc51b818f0e82270c4fe8171158222dc4df88c707722b9463980890cae111c64a88dd0c562394453806716562e442c8804504ba2aa4121821c81131a545608acb1382057454282a6810321d442988730cd2025443f888100c2004c441800d10ea21cc0188669011202043ab84cb10a2023a04ac6d31439023e004887310a6160419f852f0d621acc0f684f50ee61e7a044c87711060184044836510e621d43ab80f900360d42044c8730026220c3788874810f0d841dd82bd034d01ee411865680c322043d7807b00c2214c19185f910ea1db42a8819314fd01ee0098883010e01ec43f85af0c3619a44298061064620bc2fc8581067e21d430c85870dd61db43ab876313ba064c24487cb0e62132c4cd890108ea0e64364408790a6018443980870d5a21d2043c49f0b021ba4373827912e102062a883a880cf318c3d6854d011d0186440882f110621dc03083650b0221d4190835680c32204441801300ce21dc0d082e90242018442984a300f621fc2c088750c321bac4ee808111061604417806110ea0c84033887706ca01ec10582711106004c4298087027a2412043c187024221fc43b81a105d214f41158227045a05542aa40818cd21d5c2f3806f091228dc4fe84cb087219b2033c87300c2214c334873d0cb6) (q (ReplayFast.packedGroup 6 0x21d40098757095e016c4408875000e21f43ab818f000a21dc0d0827d166a0e8c2bc85ab083200243b4405b80de025c43f824f10ee06841db85e301b207c40e886cc80331b3409587188027001c002887710fa068413e888110ea03d42ab87570af6063c262800981160d944414005800e21d443e888111060f9c04c80e100120e1c002873705ae19f432982830cd20814165840f0b5610642bc89dd129e10b2002c66911060b5c441800710fa0f9c00482830596004c2d580e1036a06ec002848703b2016a002c009000e21f444183e7103a088c115888110ea004c2d58419013215e441781b5037621fc12789d1000a02041db808707620064503837b059a270c13580c3065601e400a821480b721fc127888307ce02041db808703a5004e0038883001221f41f3838702a60544436867c801319a4003887d11060f9c00485ab083222040708013013221d42bc89dd129e1d5c39b818f13490026441888101c2004c16b800710fa0f9c04c88750af605440a98757105e204c230805b102611843ab83e70cea22bc0c78737134a00244ee405b8f9e19a4016c18f0efa1a32004c0090c1206c429386030a661cdc20c862111f602740a68ab30fb618ec49086ed11e1004e0038883013221f41f3888110ea004c3348757031e00b42d584190af213143c3867c805b21fc127800710fa220c0098669110221d43ab818f07ce02642bd882f00020eac3e7877d0d1a01ec1978095081e175449c4013800e220c04c887d07ce220443a8675002616ac20c882f0af227744a783cd0eae1a3426587cb0872001c43e888307ce16ac20c88810a320cfc04c8579105e06d40dd887f049e21d416b83b7010e0ec404084b706f6281c0e983390f2207644cd807d0b72016c29a834c8033220c16b84b6802719d443f824f000e220c43e83e710ea15ec0a881530eae22bc1db80870026001c43e81511106054c4578c2110fe1fac0708be3160602640ab8ac10722144c587802710ea07044f7888100022a140aa83f5008e2fac4628a75067e0e8c3d68ad71046044c5c88703174a237431588e70122318c453824f076e178c16b86750eae063c2bd83e7192a06ec1c2884f06ae280c1b28a6f054e00841fe84171116299c633811513aa00646338115150a20bc43f824f076e178c560857b0cea1fac5f187ad174a208c56b833508de15d42e189c700f604fc2268ba306fa12a4227805d00de1534016808d053100663d2813b011a2fdc0af40138026067c0da897507fe12bc0e8806f0bfe028c1328135038610cc3ef87e50e49004e5f180e1000e055c43e81511106054c45788751102026443f8001150a05541fa804717d60cfc417809105ae0f9c0408087076e318c61086750eae063c560857b049e00640e981d90176103c26a832f00f6059c20c8175098a14643e5801314aa265429a84750699059e07087ad000e055c441809915ae208c0898b0317221c0c5d288dd17c618ac43f87eb0722144c587802711ce229c4408875031e1e944628a75011a2a1419f887d07ce3254277813b14de2fdc1538bff16f2299c1fe8c67082e04544ea815f91120d4c286413b831e1b7c327816708ce1594368832d01c61f2c386870906fa03c425a407b905e11bc03d85c317460ca2048c675110221d4003887d110605443ab818f10fe15ec04c852b0f8a00041ce88110ece02440ec81d10efe13540af87aa812320bc295887f049e17fc14a8091131a27442e9891d11f604ec03e826500df060c493806e81c3001c441887d07ce0384003887d11060f9c523800710fa220c440887507ce05c42d58419013215e44a789dd0eae19d446782d701161a320bdc88306ba29f20b8c00710fa220c1f3815302a2110a0b3c47b106e0532016c87f076e15e412787df0fe6059c25e807d0f22099413a802d03a22674496416b88ba13c426641678b86115425e415f8b86253c0d4855680270f04009899a82af280c42e415582aa1a520a6c533071615ec382414591060f9c0a88153042a0bb42f2413b895e27cc2ab85350b1103c630b8621111d00865bc80210dc5026643e814b0dad00ce24b817c80571d6c2548439041900262e080f0800f001c3a58874800f000c00388830b020262003c881001221dc43f80030ea2193c44183650cd221d4255838910a61b7c2c080cd0066134c3c986c102760de41c284130e661acc003802b1105001e35c81e50a8e11dc58a800704960c6209dc881000620dc2b988751106002443b83210b950026001858100120264441400990ea000c36f88531192220c00488750bf2214c45d87fc8013000c440882d10ea1d4c25585810dbe214c43f82bf0c9e033409d8009126e21440f284770dc228dc0a640098006220443a84ab0dbe214c10d8733067e19a4066864f0ea621fc15f8009105a16043eb83251016057c0a2815708ee0534370415f8dbe0cfc39885ad1701055e12a87af149d048e07c812282ab26b42ae414f8fb226b4033414d962a0a543c84125922604920a1c15f0283244c6394137974a1eb446e412382e63234091412d92062cf4092c0f9191a108c091c6bf01b9048660a8448822f178448441158bc231fa046c08d1211044e37d88b882231bec45b400b801622da07cccbf0de903a665f889e81bb32fc44e40d780fa114a060c96f08d200ba05bc7a10535) (ReplayFast.packedGroup 6 0x10bc4c3878f0a5e07cc351887f09ea13dc09a829710f201c60e0824b00361d5c33489c90cfa0a7c3c3838f0d1a0a543db85d9110d019e44188730cd21cf443e89e505b60b6433189c910f10176440801310e6125c00b85d710fe1fac5f180a70382006c3ab8665144a19a43d68ba50e7a2c0c43e8b9113da1af4501805d1102005c5088873092e175c43f86ad0dce04f405381c100361d5c334887d10f206dc0cc81b10346067404c88830de2008c0c8896f0142027c14f868d10ae274c49883790c1629641bd81d10baa0e3c42f809504fe0ef4562859e80bb21dc5378607085e0cfc29781f311061a5420d8071192a31cc351829711aa1bc443c8a850e822d0408888cb161e19f446e8b2b004e1e1c315817f016a1a34033810f1732011c09f401790e6005c39e8877014e21d4441898700fa070443c878f10fa09641f689c901420172041c87306e610c446a834908ba04bc5ca8484802f21cc00b81c110e9005e053801b058a21f4441836507da2d7c00780b30cfa0d7c305838301fa064405781a304960dec15582ad03660f0c0b782870516020c00b413f98c6002200bc01703c5029e0c687ad16062e4456b89ed0d7a208c089870310f22a140aa87410a262c3c3068ba5165607bc5fb801310fa06d443b8a6f054e220c44081af10fe1fac4728be3192a053463188730c0e21d450184970cca1bc404c80a711aa31cc09f41b5831a004c441888110ea065e41783650cd215e443e8873092e19940e086f1009e1d5c0cb895b09120cb43e887cd123625bc3e584cb05ba0b6c2d182a9115e10e42e3851701ee10f41988329101a18b429a85970b7106be439815b12ed0636439887910fa21d441c81c081ab1b4c40988011516085a068c87d11060fb416e85cb03d6276c3c388810cea2e72057c87d10e621fc3a1846310ea1b4c07e843d031a02bc5cb405d90fe092c42b8879036e21cc1c3873d03c6218c4c380eb01a2035403e805d06160c3c13440b590e6181c04c80b50ade024c5a840f38af2104440881b101e60c042388639084e1de43b7845714a506ae24b887482b7125c43a413f976a04fa0a6c81104ad050e0a6887480cf019c5be8b0310560bfc53789c10355026604c887280531174278848e802700a442980128053004c1f5887b0fbe1fcc0148883028621cc39e887d12160b5c1b2835710a212b20a1c87710e621f4485897710a221fa014c87b005221d4027888081a7013c4404029802621cc43a80290e420702014c873005221dc217887b0c0e21d4069815b0285034e00983eb10ea21ec014887711060b5c43987e90fe221f4069873d10e5034e0e08873085e261c22e832d077e034c41c887881a713a4169402980260fac0148675038900a64398875038221cc39e887310f621d4014849712fd00a6439887b00260fac3ef87f50fd221d444180d30fe20cb416b8365005220f43c382d2831b21cc43f874308c6126447e843d015e1302069c9890832034a04cc45d0131004e4398013038221d206fc8810ece20442bc882f01bd004e439887b002621e41b3800282af0ff420b8184802721f41f4887b10e621e40098883144227640d8849910a2055a087c87702ee043c51187c50ded055e439887f08c61d0c36980af0985024e43986af09121364049401390f621d40098881009f15e441787bf13b9004e334888310f6063443e83e910e621d416b88810af21cf424b86ad0eae004c3f281570d1a013c196419790e613c4439845d129e106407b8b87032d055e07981b1087a055c0cc41ab958205720d4cbf70fd6241a0d3c00310f10636439818d0e7a242c22d88748337060c53a418d91060f9446b8878830f21cc22b8660830b222c20f41838fd623120bfc7eb11cd05d607882ce82e327b450180bb0dc5008e1c2802282cf09b4441415f892e072a010c02107f9055e20c825a829b13cc5c641178eae21cc39e8117001a1e9447682110c79051637486ac82871cf40dc413f9732011c004413b823a003c06c413590e6125c59b888e825704742984123892e1f8c2ca887d023a046208bc873092e321464381170f761ef426c860e823b2a245044119910620e41c3867d124e19d442d40d991060e1c06c411790e600343028b52820b0f9c0824029910600a4241410585ae1a8207fc391022103d608080ff093a1f22070c1050b1a1b2206cc86d0cf9030e24e80c281571c8c24e80aa8187126c245400997ee2fac1868008817727b440c8872816309045f5400997fe0022051c6d301462eea055c49b0d91028e20e8b3a813b045c091409989e21c1a04bcc6318ce04544ea86bf01ba050c2f840918dbe2c7203cc83100f101ee4188afa80f31b3c401406f80f2160a02dc0dd0be100660cf8abc802b2ffc4628009871a11040964005800a0b5c4414005800e21f400283e7110500163348009000e001443b86d310fa1cdc0588415110621dc43e81a104fa07141b28357021a02ec1ff86fd081d004e21b81e709950026334800905ae220a004c00710fa00241f388828013001c43e80050012005404b887f049e21dc0d083b701b207440094015800a001c43e800907460e5c2d5887f049e21dc0d082e90026074426a801505c222f408e80ab0231004e174887f049e006443b4009800e21f4004800510ee06840a280f48013001c002887d10fe)))) (q (q (ReplayFast.packedGroup 6 0xae00a8a850caa1b740158878805f111c09b402b82ba26b40474029832a1c2c4fa4017902615e403c4015829e21e2009c96f0cfe0d42004c87300260d9c004401390f600240018878801b03342ac400991060034440801510f6004c43e8009029621cc43b8607085e1fc43f483ab02a2054c46088750382013c45787cf00550056004801310fa05440a988730152070443a400d91062204028866910e61cf40048001002621f40a5882f075605440a988c110f615ec43a81c1009e1ab424b8757028a22bc3f2897f0f9e256c0bc845d0922271a004c88310fa21cc00486f110e9002643d8009102621cc2318743002615ec0068877085e25dc3038aa700fe12f407d84890cd218cc5d0400d80120034367887b002615ec439807b002a21d443d887300a20fcc068401595b211e424e89da801b21ec004802910f2220c00a8c7318c6325444089c110fa01443d68ba516062e4435e8a8502aa1d04088870311ba004c0068ac115ca2c3c59581ef159605240a388bf17ee21ec439800908c61d0c43a80bb0f1e070426e88af002e210c5ae8b99008e0bf420b88570c160c345e08a9d009a1104096862708560d22014c8770f1e21d200ac881029a21ea006c88310f600244098873110200bc014836510f227046318881105e21f402887ad174a2c0c5c886bd150a05543a081110e0623740858b0f165607bc43d882315ae2fdc004881310e61d0c009857b0da601c42e38a81192a25dc4268847116a31cc538800d021a0a9c3b08b7d0fd62ed45cc80470072005415a8bec805f21dc0388976805322040a6887a801321cc00481c110e90026441887b10e6002443a83f310fa01440098029028e0524457803f10fa004c0148147029222bc45f800910ea1d6c1b2867d13ca02cc3c382dd10ae182c44084070ab6193c1be823502520424017403f90ee10bc3038881105a193c33e8787007e10e424587ed0896098c015c05110e61cf433482d3037100a64398875001221ec0148877085e181c069847b10621d6c43d88730e7a1b7c33484970372024c32282e30d1d00a643f87eb192a01445f18b0313da1af4501887310ea28940048879029e1d040858b0f004e21ec54280bb0dba2ed40238beb03061eb45d28b9115ae208c089870311ba18ac0bf802918c611044408c7300a221d43ad8873144a2c0c43d873d0cd2057c24b818f109a211c560817107fa105c445838d025a045c006402990e621d4004887b002615ec408883107e61cf4334848d13b603cc0f5802b0552156a00bc87710f22704542887310ea28945018a71160627b45608212801321fc3f58bf700a22f8c58189ed0d7a002453886950e8221cc43a8a251406106c36e8b41161e009c4cc87ad174a2e44088870311ba18ac472887710f2270454282ff008e2fac0d4846517fe2b0410984171112048400b8c6318ce04544ea814101d2108c06e8c950d7d005e5fb8be300a227b44398875144a00245388a0310ee21e44e08b03150a0bfc023887f0fd62b0410984170d7a1a543a0841b0dba2d0458787ad174a2e44088870311ba18ac4728c9514d631cc00b400990e621d45128a0310fe1fac5fb8be300a21eb45d28b03172227b435e887d0026002456080ff0e06237431588e5072205240a3887b10f22a140a78ae5161e009c4cc802914de023c415804717d606a45ff84650106220c64a88af012e220433e81210f0e22243348497082e02d41094083802621cc43d80290c0e15ec29587c5102204cc47f859904f61224334824c805321fc3f58bf700a22f8c58189ed0d7a2b041c88a0310e621d45128879029e2b94587802713322b2c54286550f5a2e945c880ff0e06237431588e510f6181c4e084dd008e2fac0d48465192a020c441801310fa00240a38149115e07ac014408398c631cc39e8497025a07cc4bf88d4805321f400988730af621ec4088599067e19a4126862f0a1e209c440402188de00a2004c88310f231cc4408c9510fe1fac5fb805117c62c0c4f686bd150a05543a0810b161e009c4cc8b91174a2cac3d68ad710f6208c089870311ba18ac47288730c0e10bc43e873d029a318c2208ac115962ed45cc804717d600240d48bff190a321c04b87bb0f7a0d1c09081b90a0e222450284170caa0082038c0c30b8d019e0d3887c80a3014443981c110e901965fb87eb13310146439805106ce21f441c887880a321ec028800310f1014643e883910f1005e5f68bf700a2266400b401591ca005200bcbc11112222c2328016802721e4439801310f60d9c001405d87e6122c0814013802621ea00bc121171e049408e809c802721cc39e806710ee10bc303801700261b7c02e8083110220b4066818703ca047404c84c303e614bc334848b00ca21fc42686a3067e21e443a84f509ee01c44f5409990e612644ec887880cf005c3a8805d0dbe21cc39e887d110606ac0be872b10f22764154806680cb20b40328b7a8107005c439887d10f2020c43a408581ea079202ec013002e20c436f88730e7a21d424b875308f602144398875110621f402e81971101021643b8607085e034c0dc86690126191417188f0810720e4091405d8ea6220c042897d05ba024408c8878801b21cc00683730856020a00bc875002e19a405388730e7a125c0e0801b00ba04744938847109a220403388770c0e) (q (ReplayFast.packedGroup 6 0x2c0c3818a6f0fb21d040858b0f0c1a1fac5fb8875000a013c4418ac100b2245c02388b516420ff42e381070316204c03d4085974a1d5c3d681c116562a1404189ef175e229c03e8b21138a0cf40328a7500d2299c5ff8b7117c6015e409873700ae15dc24687730cdd01f650187d904c221d203dc08317c6018a02ccad7140621744118113000e2c0c3818a6f0fb21d040858b0f0c1a21dc3f58bf7000a0534631857910ea013c4418ac1122e2c840838083114e011c1fe818b067a019453a806914ce2ffc5b88be31026118402c4047940621d45bc81c7008d01e635a81b10b8e268c05e848b08aa1222038c2bb1106215c03787dc80bb220c1c3889702560b740484055813231ca01ac7ad17222e9451d855d122e2c844e28b7118420a9c53a8b7902ae01a2005cba50016102c61087eb17ee220c5c887ad0d7a1c0c46e855d10662b944538b0f006900fe36989de806b016c01380aa8013220c0a68349001100864538ba5177a220c03182e516ea01941fe8a7516f20c7c02d400998c6016a000c881110600041f383ef000621ec1f686e510e6030c36f808510ca1bfc01f4001801200042988878802702040104001800221ec2bc805d0012075c44183631102000c327882d006a21cc43a847b0eb60fcc36f80cd092e1b44364848b052a213442385c70a2e0ef400986750402190c065873510be094442b808b0eea0a9416985f302e9004e439800310ea1d6c24b81431102193c36f86d108f600244418363105a0d440d2896f0026152c17582cf0a6a0cb430b8b3b01da0bec3554021914e2dc40cd805a801b2e940588b7503060204010400191060024000810510f1000644182d7000600241b1887b10e6243c04580031106220400080cd0a86003201ac87b0006220c440887300aa0f9c1f683ef0da6060441688130e72030c3b98a8b0e4e161401a405590e621ec001888100fa01c443b8aa700f2030c5d0864d00a901e643d807d00e225dc43b40719026000c440887300f201ec33a80710a5901f64418003001221cc03e867503fe056c296407d91060f1c0044021914e008203dc0031106220400489250af2040a03cc881000620b414080e080bb21ec43a8079000621fc440882d1106002402e81ff07da249416a405d800622044398aab019a19c4562805c80f321cc001888307ce002443f86cb10ea1ce43218a4680cf0b741aa405b967a023402d40638fd62fdc19e806514ea11945b88078807b2e945de80e88043240c01e400390f6000c43a887910e6008441c81c0804321ec010800390fa000c43c402190ea21cc01081c0807b023c53a80fb0be1008601e800910f6220403181d711060d8c3ab8873092e008443b8579105e181c0ff83ed04960abc4b78925085e050c2e3807b01a201f4278881500ce0cb438a82d280f32ffc53380dd023a026202dc093012e016a034c0dd18e5019e439842f0c4e21d201ec02110fe21cc43b87391125008643d803d10f2220c010887310ea1bc4004888303f2169201ec87d000621e2010c87b00ce220c0318021023a21ec2bc80a310fe00241b5888110e621d40e081ff055e25bc03c87230eae050c0eb8879000619a42e3803d0142160c58384c5013e01a407b402190ea018c43d8579110220bc051887f110600241b5887303821dac0ff83ed12de01e43ab8805077a02b414a80210cd200b443c8003014102665c78913011e02640b940a18012075c441836b055e02cc06f803d8012220c0ff866906d600f405080c1843a1adc06040df80922afc07580de81c3002444181ff06d61b4c03c8800814721d443d80631026220443980a300c621ec44080e1023a0024441881306d607fc03c85c68147028c3b985c681bb2e3c489808f0846026606e8093013203e44de40e190f6018c40980e081f7040406e40e191020a0436986b881bf028404f89b10235018e441887b10f2000c43e83e70012018c0a981510c91018e0048879110621ec001887d020a21d43ab8873092e0f9c16b888106c6022c031860701be03ec1e8824f10a224b459c8579166a013c17c8143035a0384196864709ce025424540fb90f621e4001887d0012220c1f382d70cd221cc43a887f0e72254432c40df90ea1d5c439849710f6181c0a180de80c721e443d800300c603ec004887710fa0ae444183e705ae19a446c83c510e621d408481ff040207f42078b430cb21ce439f822100960dea084c88310ee0f9c0e240fb8012220c439887f0e7219a443a80fb03fe196207dc00910f2220c43d800310fa0f9c16b82d080c721ec43c8877110600241b5800310fa0f9c43982d7021208040fe840f00c621fc39c8463102603ea084c88310f621e4001887d07ce071443b4101967a024a07dc87f06ae1b4c08f40f994d6318a005c40b001503d604e874481e71b3c239899e81a3034443940e98f5a020a070c24f10e6125c004802112e60a5439f822081a72c8417240d18e7a0dca05dc18b097d02c65d280b081031fac04040b5802a0622057c709032902ae0328a7481530d2c1098b9b0741029e08080e0813b21e442e84a68133323c40b4097991a03a2049cc8d102d023e64a80f8810707bc47240818f0a239a03fc58f0f3501ee4098af080f30b741a8400d801a2202028c71f0155012e0408882808f1b8c43c403f8b0a012a01cc11d0611) (ReplayFast.packedGroup 6 0x1b7c2bc86e5002e029c02881e5041e1dc44f9824b01ae1e42009c8ab028e29e2007c8ab0cfa051c0a4886c801b00142bc887500321b7c23d800f057603340098005029a003c4418c73109a211c2bc882f00321b7c43a805d0ea6193c3688295001a220c125816701de1f72006cc2115ae280c42e88230226001c5818a8501ea144c587802f174a0274631804f0cd200cc014818f13de2f8c00e8ac1122e2c841728bbd008a0032009c6b903ca160c2528b14801f21d400c875308f6001436f882f0af2013c007864f019a19a4368818f052a03cc0128ac110ea00142bc882f00321d4c00786690dbe193c3688847109a007c0c7801d11060fbc0038b0314062a1407a8513161e217404e87d31722183423d87eb009e03cc5f1802700c22e9459587ad029a318c4118ad7122e2c844e28b71030611040108a3f18e630840094021800a21344238be30dbe20bc14a8669019a15e44118ad7000e2c0c43b8a6f004200d4158824b0e461c5c51380d70916171c1de885f03b223c401b85dd174500964a6805103ca083c12584a5162a09aa00fc18f0c9e11ec20c899513a216fc2e287090fad007636287a5130a185c076400f9582001443a80191072014444183ef0052001c23d86df010e20bc2bc801f12fa085c2d2800f034204ec16c87dd09aa2e24198806d077a156c56a8419037612d429a8883070e0334116836f003a076409881d2803f00140a6883918422e440038b03140621d400c8a8501ea144c587882315ae027448b8b21020e013c09189ef14de2ebc02383fd031601fc0148be30176060c53a8c6310ba1f4c3068081114e21dc19f8883070e1d4c36f83ef109a19f4034818514de21dc5c88875150a11ec4178823009e2b5c501864f045a1b4400e8021081a15d427d84e309fe140424480250e1a04e444787cb003d014636f86e5014e1dc456e40298dbe20bc2bc82d50e6e25e43fb848a804315bc01085c510160c1a010c0af00510066441801907da3084002814d18c61fac2bc83ef007e2f8c5fb8ad7140621744118113000e2c0c0108ac10722144c587803d005e20cc4538ba510ea013c0e08a8513de027448b8b2100ea019453a805514ce2ffc058804587fa011c153865514de08fc271403d800a220c1b182bb070e07e444b81fb00ce215c03785c6804331cc5608ad7140621744118113000e2c0c5c88703000a15e4441801907de00fc5f183ed18421fac5fb814d18c621d41c880210a26285c50a8b0f09fa03143068833150a229c04e8009122e29d45908065020e02e2010c88300320fb46108005029a318c3f5857907de00fc5f18bf717222b5c501885d1046044c0038b030e0621d40e089ef002a1d040858b0f0c1a20cc453804f122e2c8408380b900ca29d402a8a6717fe02ec1fe8047150a195200cc883000a021c003805103ae008404d824b02ce07fc16e8b0902f6171c16383bd102600640e94021800a0144008814d0a622e9443a804f00d601140d080db048a237427189c1184231cc3f58bf710462b5c50180071606070454289ef01ea195405a85130cae2c8401e8059174a2ef432a8be30042018c5608a71015101ae56b8a0310ba208c0898007160629bc3ec874102162c3c002814d00a214c40178877184231cc3f58bf710ea013c3d681c1150a27bc5d7807d164200f401080598da6015a010cc6317c62b0401040518fd62fdc002814d18c62b5c501885d1046044c2bc88751106001c5818b910e06016441c8ba50eae1eb43348a8511ba063c07a809d0a262c3c59580831582245c59089c5067a01942208051147e1064639894f098a1e943e8805b05ba06a42e385cf16e1014656b8a0310ba208c089800716062e443818005029a016441c8ba50f5a23745fb87eb10ea2a1407a8513161e2cac0418c63013a19a43ab818f1582245c59089c5067a0194220824b056221dc537806b175e2f8c4e187eb17ee00142bc882310ea013c56b80071606245c59089c516e206a45ff8069024222245b483fd008e2de44f782370e7a10bc028860702d501ae33488750af2013c40984610e6e269202cc005029a016463989c118422b5c501885d1046044c0038b0317221c0c3f58bf718c615e443a88830eae1eb433481c113de01ec441800506ca0684043882f0af2001c1c380d50c5225f410b85a5001e171c104822b044e088c06c84d5019e2e241de89e715aa178c03581bb051224d4149837b072a01dc17884b280f72e940c788dd150a03d404e8513161e2cac04188a700f630840a68c6315ae2174411811317221c0c3d68ba511ba2fdc3f58a8501ea144c5878b2b0106229c04e81c113de220c4938847109a015c5f1802700c601944e28a751642016c5b78c85190e1b1432a87b9166101ee01f8be3004e018c03289c514ea2c8402d8b6f0f4a15d432a40578eae20bc2bc805680b33084002814d18c61fac5c88ad7140621744118113000e2c0c3818a6f0fb21d040858b0f0c1a2fdc2bc8059007e2f8c41988a710ea013c0e089ef150a0a9c03e8b21020e02e40328a7500aa299c5ff80bb07fa2b04023405997222b5c501885d1046044c0038b030e0629bc3ec874102162c3c3068c210fd62fdc002814d18c620bc2bc8875009e249c0428883070e29bc6108b9110ea22440e089ef150a0a9c6398ad7140621744118113000e))) (q (q (ReplayFast.packedGroup 5 0x2b0400288751106002c1f683ef002e1d5c334818f0af200fc5f18c21001e05346318a03000e2c0c00e81770f4a1fac5fb87ad174a2e4442e80ff0e06237441988a70722220c542809d15ca2c3c013806514ea016c639401d9106002c1f68c21000a0534631800f0fd615e41f7803f17c62fdc00b87ad174a2e440038b031406217407f870311ba20cc453839110ea1bc44f786690eae208c00681b7003600540158ae50cae2c8401389c500ca2dc453a8bff14ce015200dc57509c61a3424480e701c6132a00cc82f100e029c432877113e5005e441800b07c6003c043800d036e0e1c00c813d003603ac1e98359002d006e09e8883070e00340078073010e06dc0f1805307a60d640b4816d0f410066441800500160fbc1f6882f10ea201c053877113e61d5c4324017846608bc454400b801a003c441808710ea001c455816302ca19a400c813d0016026c00d802301fa19f40cf878706f22c6c1bd80b70baa10e4133400b800a00643698be3027a21d40a6800d001e01cc00388ab028e03643ab8669031e2b040b2816102c6318c0db8a03160630840e089ef002e05dc19b87a5003a02fc1478285001500763f58b9110ba03fc3818ba50f5a23745fb8833114e0e44441801515ca2c3c013806514ea016c6394019800a00344418007115619a443a875702ca20bc2bc801d000a003400780731106001c455814701b219a443a875702b205940b180870af2211c42680190562026c00d8023049603f433e8a01033e1e1c1bc8b1b06f610142ea89f907720f541a280950e9201e200cc875000a0534006800f00e6001c455814701b21d5c334818f140606dc0b08ac1184207044f7805717c6005c0bb87a518c62c0c00c401d807e201c053894d041e06f43b889f30096219451b809b0036008c021808901fa28044d48049052205bc182400b831e05dc3d281b71106049c54280e518e6002a00cc7eb1722217407f8703174a1eb446e8bf71066229c1c88883150a02745728b0f004e019453a805b18e5002e54c800a802f00140a68c630fd62e440038b0310ba03fc3818ba50f5a23745fb8833114e19a43ab839110462a1404e8ae5161e009c0328a7500d2299c5ff8b71138a2c84015857509f612243238030801f21d43a980050dbe00340db8883002e00144418007070e20e402883ef001d005e32780cd0cd21b4414a801707de19a443a87530c9e220c00388ab02c200c42ee86b30d62049c36f86d108f620bc2bc8847109a0064426884710ea1d4c36f800701da086430b84eb049212bc4f388768033122429980e50b7a185c07885470f6e1f74052875f0f6221da00bc75308f6) (ReplayFast.packedGroup 4 0x26c44183ed000e220401f882f0e3a21d40c7800f134a268c07e400f8cd21cdc016818f009e13a4308400d85ba0c5a005c881000a002443f86d300ae21d2004c88110ea002c01e875711060014334801700260fb42f380190dce002419981930f3210e41a04009800a21d400b800f001600f43ab888300260fb400c86f113de3084501885d0af200fc560839117c60d8c0068073105e208c0db8007160609740048a7500ca004419b8015010e285c50a80c9017e031c1d383b9007210140334015802a2b9458782e500562c82008ca0310ba0e4433488750eae208c0038b03003600540158ae50cae034a004c883001a003c039800b04ba1fac01e8ba5000a00443d688dd17ee15e400b803f17c620cc0a68c6300260fb461088a710ea1d5c334818f003a0b6442b8c7309aa0134004401d910600340078073001609740028875002e00f43ab801307da006409e87eb174a00443d688dd17ee15e401f8be3106605346318c21114e19a40c7836303ae0d54639800900821ed435b805f0826135c2124013801600340398883000a021c4178579000e22ac009814705ba0b6412e85c71692135433e817b01de03f41c2819f06f5005e005866911060d8c0eb82bb001a01cc4178579000e0fbc49388ab0026051c16c807104ba135401d80c08017)) (q (ReplayFast.packedGroup 2 0x14000887d10e60d9c0014005800a21f40038878800b21e4002800910fe204c441800b001e0fb40068950801f0014004887f110221d436980568017002c41c80050af2002443f8813001a003c3348883000e197451f85cb10ea220420c87870eae1ea2007c877000a002443f88130af2118441c86690e6e) (ReplayFast.packedGroup 0 0x10f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000008040000000000000000060008000000010040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000008040000000000000000060008000000010040040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000008040000000000000000060008000000010040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 52, 87, 101, 102, 174, 183, 205, 207, 219, 234, 243] 0x804000800a000008040000000000000000060008000000010040040000000 hsat ?_ (by rfl)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
