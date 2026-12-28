import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a626c49883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x105603262)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xea5cd252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb355f2bc)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x138840)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c72869)) (.fork (leaf 0x1722844c889) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdfdb824c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c4f89b)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x110e1a268)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12e82c)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc3d802fe)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x12c651278)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12581a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc5582b) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10ae0e41a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x85)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf1ddc256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xbc5712e0)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x13224444809) (leaf 0x124e42274)) (leaf 0x1f637c6d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17627c4d893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe45c1380)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3946a8c5)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x115623444)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xffdf825e)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcb58f240)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x133e604be)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2744c895) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd65a5348)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11b806)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x1398c2)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2744d81b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1622bc568ab)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11361f26a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1322240c809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfcdf225c)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc758730c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x13065927a)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc558a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10de14426)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x6a054)) (.fork (leaf 0x1c22844f899) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc05792f0)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0x15623445883) (leaf 0x128649276)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe75c7250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x118e2a26c)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x102dfe260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0xcf597242)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x136e664ca)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x10c145) (leaf 0xd4da2246)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22c454889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x106e06262)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4b81f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12a8a4)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb5563234)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x102a03) (leaf 0x11ee36270)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe0dba24c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3945a8a5)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x111e1c268)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfb5ef3dc)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11f88e)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x13d84a)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee39c63867)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x10ce12422)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x4f01e)) (.fork (leaf 0x1822844f89d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf3de0258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x19226444809) (leaf 0x126645274)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe65c5250)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a233c668cb)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11762726c)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xcd593242)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x16224447889) (leaf 0x134e624c2)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16a2744a815) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd85a9248)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b23542c855)) (.fork (leaf 0x1762b45588b) (leaf 0x15687c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12b8a6)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb956b236)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x122e3e272)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe35bf37c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x17a2ec5a8b3)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x114621440)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfedf625e)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x132e5e27c)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x145683504))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12689c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc5582f) (leaf 0x63e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1348b8)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x79072)) (.fork (leaf 0x14227c48821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf7de825a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11e88c)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x12a64d276)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x129822)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xb155b2b4)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x620bc1682b)) (.fork (leaf 0x15229c52889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x103e00260)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xd159b244)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x137e684ce)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x123896)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a452889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x105e04406)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xeb5cf252)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb4561234)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x11de34270)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe05b924c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x17a2d4568a5)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11161b268)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227448821) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfadee25c)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc4d82302)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x12d653278)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdb5af24a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10c611266)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x87)) (.fork (leaf 0x14227c4e899) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12c828)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x19224444809) (leaf 0x125643484)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de39c6786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1288a0)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c678c7)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x1368bc)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d452825) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1005f93f0)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x121812)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1346614c0)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1418d2))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x124898)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10960b414)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xeedd63aa)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb8569236)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x121e3c272)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17e2ec578ab)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12f82e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x13165b27a)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdd5b3364)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc5588f) (leaf 0x2bd))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10e615428)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x73066)) (.fork (leaf 0x1822844f891) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12d8aa)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc157b2f4)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12964b276)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2744d88d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe7dc8250)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c728e3)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x122894)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1376674cc)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd5da4246)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba15426845)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe619431823) (leaf 0x132834)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17e2844f81f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb6565234)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11fe38270)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12781e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de39c578a7)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13583a)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x18620c21803)) (.fork (leaf 0x1662ac51883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfbdf03de)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc6d8623e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x12f65727a)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1da3345688d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x10d613424)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x5a034)) (.fork (leaf 0x14227c4e821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf4de2258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xbf57723a)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13b846)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe6dc6250)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c678cb)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x117e2826c)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xce595242)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x14224446889) (leaf 0x13666527e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3a473867)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd95ab248)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc558a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x101163) (leaf 0x10a60d418)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023e478881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf0dda256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13a844)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762744d81b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe3dc037e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba354668c5)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x10416f) (leaf 0x114e22442)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xff5f725e)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xca58d240)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdf5b724c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee35c5b897)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x110619268)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf8dea25a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc357f23c)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x13c8c8)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe95cb252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb255d2b8)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x11be3026e)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x131832)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd1d9c336)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x1386694d0)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x123816)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x105e04262)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xeadce252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11a804)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1388c0)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb836e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f636c5d89b)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a432)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12e8ac)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc4581300)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x12ce52278)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12589a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c440871)) (.fork (leaf 0x17a2b45288d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x133836)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf25dd256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x15224444809) (leaf 0x125643274)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de39c678af)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe615429843) (leaf 0x128820)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x13683c)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b452825) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xffdf83ee)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x13466127c)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744c895) (leaf 0x141852))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x124818)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b45588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023f4768bd)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee5d53a8)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb7d68236)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12163b272)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x17a2ec568ab)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x113e2026a)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf23e2)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x130e5a27a)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13225c4a889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdd5b324a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2c4578ab) (leaf 0x2bb))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10e615266)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x72064)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12d82a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc0d7a2f2)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x128e4a276)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744d895) (leaf 0x1478de))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe75c738c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13783e)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x122814)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x16228448889) (leaf 0x13766727e)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd55a3246)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x20230440841)) (.fork (leaf 0x1d22e454889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619431843) (leaf 0x107607262)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4781f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xecdd2254)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb5d64234)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x104a07) (leaf 0x11f637270)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe0dba372)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17e2dc578a7)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x111e1c436)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x14620c11803)) (.fork (leaf 0x15629451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfbdf025c)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc658523e)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x13d8ca)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x10d613266)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x5602c)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf45e1258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11d88a)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x126e46274)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023c4778d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe65c5388)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c668cb)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x11762744c)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x101dfc260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcdd94242)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x13f84e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd8daa248)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x20238440861)) (.fork (leaf 0x1762b45582b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf05d9256)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb9d6c236)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x12363f272)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x17e2ec5b8b3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfedf63ea)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc9d8c240)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x13365f27c)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdedb624c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c4f897)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf85e925a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc2d7e23c)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1298a2)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xb1d5c2b6)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x11b62f26e)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x103e003fe)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x13866927e)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x109145) (leaf 0xd45a1246)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722c454889) (leaf 0x154878))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x106605262)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4d897) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12a824)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11e635270)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe05b9370)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da394568a5)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11161b434)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11f80e)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x12de54278)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb024a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x4e01c)) (.fork (leaf 0x14227c4e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12c8a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbdd742e6)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x15226444809) (leaf 0x125e44274)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xe5dc4250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x116e2626c)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x130830)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x121892)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x14224447889) (leaf 0x134e6227c)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x109147) (leaf 0xd7da8248)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb215c2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x109e0c264)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12b826)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb8d6a236)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x12263d272)) (leaf 0x1f63746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d88b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11462126a)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfe5f525e)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x120810)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x13e84c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12681c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2c4578ab) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x134838)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x7506a)) (.fork (leaf 0x1c22844f891) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf75e725a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11e80c)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x129e4c276)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe7dc838e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xb0d5a2b2)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11a62d26e)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x15a29416825)) (.fork (leaf 0x16e2bc53827) (leaf 0x152874))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff3fc)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xd0d9a244)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x137e6827e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd5da4346)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xea1942a845)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1328b4)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be2844f81f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xeddd4254)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb6d66234)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x139842)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12789e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x12222408809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfc5f13e0)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x12fe5827a)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdcdb224a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10de14266)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x5d03a)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf55e3258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xbfd782ee)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x13623445883) (leaf 0x13b8c6)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe6dc638a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b235c6a8d3)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x11862926c)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1025fd3f8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xced96242)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x16224446889) (leaf 0x136e6627e)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd9dac248)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf15db256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xbbd702de)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13a8c4)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62744d81b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe45c124e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x11562326a)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xff5f73ec)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcad8e240)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x133e6027c)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x14227c4e89b)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x110619430)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf95eb25a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc357f2fc)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x12be50278)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe9dcc252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb2d5e2ba)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11c63126e)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1318b2)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xd259d338)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x140850)) (leaf 0x1da394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba668382e91a11110627a85cc887f115423d443d915e064c0dc443b8c8622b221cc855060e22ca21bc1d703e20a5a21ac55b12a21572219c71f0e422312218c69b116910be455852712a21492215c71112d21c3a214c8a70c7a089a212c1bd115d0ffe1ff88b08837135c14286b30cf61baa0dcc1b9115d089e45387cf08b611ea110c227044209ea039c073083622c2115c2310455108e15782ab052910762f6840288331c4c4b2871688071c8c38e8296880322bc0cc815303710ff623f88a684eb1de41fe427384e609d413d43ff84921d541fec77d052d0fe624188a6845708ac13d406f80de167a1fac411082a0fd44584319861e22d41838319116621e41fc43fb821a043c14a43f98d0620f440643f78e761cf4142426d84de09b413d424991621d44124875487eb229c170807301b1098e132826304f50fce6948d3887230e445cd43f187222e621f7c391172d0fb61c88b9487d70e445c940fd81fa2ac21f4c0fd155d0f9e07e8aac87cb03f455543e181fa2aa2180c30115450f761808aa087b70c0454f43d786022a721eac30115350c0e1818a84878b0c0c54143b986062a021dbc30314fd0ed61818a7c8767002c53a43b186f628721d7c37b14350eb61bd8a1887570dec50b43a9867627ea1afc35f13d50e9e1af89e88007000c4ee43858006276a188c9cd070a0c444df43a5870a26ea10ac8a30429081644f8204824f227c09343a38f7225b43de43a185f203fa1cfc5651266158a1cec56909b614aa1cdc681107a1ac21ccc2b5081e1d042024397820622a21cacbad0d362eba1c8cb8f00022e421c7ca8709c62a221b8c5db0bba177c2f082970e661cd4462402f915203fc0178104869f01b4034434193e627d419bc41911590c0e53c82bb14f50c0654b84f715310bd654388f715110bc65598ab50287050c28a88aa81fb2a9416d8aa6815f117405788ae81d729945318a3711e228e2005c00b14be293a005c38f01d60dec50f837714220dc4500835f13e203f417a830106060cdc178800b1a6e34d44c0400b8016263a178c2f113390cde1a089a686070cdc4da43018606271217ac2f513a903f61a789e281d70dec1bb833b06be000c5198a351442288c50e8a0d141e280c4fe89eb13ba03ac1888301137a26fc4dc89ad01fa26aa075c9cd138e03ac454438f86f60ddc19d8a49149628dc51c8387145e287450789fb13e6237c4fa4387947228dc51088eb14450e161c289a9053226aa1c2c30113590dee50982c114290dde19d837113fd0cee1bb837b06760c4418089cf13a227244de89bf137226b407d89aa86f7000c4ef437786be27b21b8c37100060d3c4f0437186be27ba001c9d7000627621afc9e5056a279a1a7c2f50676274a17ac30305ea270a181c337060626ca19bc341066e26921a0c341069e34d4699897e869f002c4c6434185e2266a19dc2f50622270217ac30305ea26c2181c3370606268a19bc337067634cc698897c8677002c4c5433785e22662188c2f5060226ba17ac30305ea2682181c303062234c4697897a8623002c4c4430385e2265a180c2f5133e0c041818d2d1a5625da181c00b13090c06178899285eb0bd41808d2f1a5a25e2180c00b130d0bd64ca82f191462642005c89f13050026004892900150bb6004892700150ba6004892500150b9e004892300150b76004891b0015001e004890b0015001600288d5000d0b6e00288d3000d0b0600288d1000d000e00288cf000d000600088cd00050aee00088cb00050ad600088c900050a6600088c700050a5e45288a111810a56451889f117d0a1645088a5117909ee44f88a3117509e6005889d001109de44c800a84e31fc400542678d5e001a12ac6ad000d094e3558006849f1aa400342498d4e001a123c6a5000d09163518006843f1a84003421d8d3e001a10dc66b0005086633480028417199400541fb8a16001a0fcc509000d07de283800683eb141400341f18a06001a0f7c4ff000d07b627d800683cb133400141e1888a001a0edc443000d075e220800683ab10fc00341cb887a001a0dbc43b000d06d621c8006835f10dc00341ab886a001a0d4c433000d069e1ff8002834b0ff4001417787f2000a0b9c3f7000d05b61fa800682d70fcc003414d87e2001a0a4c3ef000d04ce1f6800682630fac003412187d2001a08fc3e7000d04761f2800682370edc00141198766000a085c3b1000503f61d7800281f70eb400140f9800e0eac00240f5800e0ea400240f3800e0e9c00240ef800e0e9400240ed800e0e8c00240e9800e0e8400240e580060e7c00040cf80060e7400040bf80060e6c00040b980060e6400040b780060e5c00040a380060e54000408d87220022045c387001102261c28008810f0d7c00440858602002203cc21f000901d610d800480d70864002406783f60002032c1f90001018e099800480c30484000405f823e000202ec11d0001016e0458004809f0224002404d810e0012019c067000100c60318004805f0184002402d80be0012015c031000100a60168000804f00ac0004025804e0002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x127e41c883b0942127a313c2b500da0974034419d832606721cec39d11550e6e002839a88930c3c45c43b9849e09541dc84488c4b11bc2c883988b4f0a94470829e8b4b22b42d389370b49168e2d188ac8b43168445646178b4e22b2296c52d11550a2e14588b08c27000433842e785ce21ba301c80d116517f641688b48bef20d445a45f5905e22d22f9c0050d6117c641588b4871b20cc45a42ed85da0e3223dc47b114d11f623e88a68bdf18ac45745ed8eae22c22f3c753116117963aa88b085130a24458428d851a22c2147c28f11610a4e14988b08a1b0b6c28645cb856a01a206ec0dd114d036606c88a681b7036c45345c9853200d20b3c167115505860b088aa82bb0574455416382c622aa0b2c16511550cd619a88b6899f0aec26745bf901e22ca2dec811116514a629488aa8a4b1494455452b8a5622aa293c527115516ee40988b28b730bb444a40098012226a2dbc62d115d167e2cf88ac8b6b20244594101820222a207fc0ff115106fe0df88ae8383070445741bd837a22ba2d8c2b5080916be31788ae8b5b18a445743cf8c4a22ba1dcc96b0ddd0eb64598855095e1292024c049079e22aa1afc3b9075a29b45328a630b5a0eb453680eb14de22a45278a53147a0d7c51080af144516b6453811311510eb61d68a4e8b57077c0e141079886041c622459d915e189c4aa862a82bf057c455459b8f96116c1d14233846608e413d40a78156029c13d4599914e18dc20b83fc8b2f1edc4b587bc8b0722a40f5805301fd15b6573856d15d10e4e0048392820b041445443bb85321adc1ef83ba8a47148c4e543ad875a295a283c50719f916062838cfa85e30bc44fb45018a02281a2bfc8b10d0a1f5c3a84575915a10542b3c8ad0bbe168a12bcbff04ae30022b2cb370bc62ce22afc8ad0bba136c2d3455598861dfc622454f8de61bc442a83cd11560124453453f8d8208d43dc45378af6062c14b8005052914c65ba81e916e5135e5a28b3712122ce2239cbff0e4a300206bc8a701b2239c06b435390ca0d4c45a43b38806135c14b41e98cb222bc0f488a8875322bc0e38486837722bc0e381bb072f066c0cc827a870f13d42ad437b826605b43744377860e22ca1a0c29907750cee45685a71292168a181c4d90b3d0c06030806704f50bd627685dd0ba104263a0873f050903f6454839711c20422070c2ad0552230a05ac7bb12e21eda005c2f50a6203f41808311152a0c0c1d4834100160cec1bb837b14ea29dc1c380e1144628845328a6313e627d405a8473114d03864fd8a0f076628845318a0301c222a21d9ca1d1416286c5188a45149e296a1a0c34114560ecc0758a4087530ecc07583a9148a29740058a768a63051c55f42f595a62b442988ac105ea2b0a298c31115220f741f483c5828e2af2188c3c50a620eb452e83110752291a298ca73075a295c52743ad8622290c520838706bf000c513431180060d045164003875a14c429b835f0006148c188453785e227e2298c5011411148e4e383e31391001e5c080071705146e5dd8005177914565e486c11795142e4548c7305fa31c2284c5091166334442b8cce8a13333c19f8cd08a0f22e467c836f19ed0ec668c82ed1a350ebe69080091a450ea61a08a31076214041bb8a0c86830ebc1a082f107510d062808a0a85e327cc45689f5068201cc45341479566051c55982f1115e146c55a414791562ad40a388b6872b2ebc1ca88b504262eb2282c4e10b3d140e27a86510ba914065018083140913fe5318a65098a12fc14b44fd97f2302c6068bff18022fcc48a8bea89f71aec3e783c10dd513e61e587cf088513de3e783cb0d721baa26ec4eb0ac1135e33f86f2899b177c2ee84028997169445644c389c21692260c8b3101e258440844bd896a17bc21944bb8e9e22c225cc59d115912de2ad81ed0abd12d62f885f508050dbe1b784af11650d9e1b388b880eb0a6c03a82a0896722ac0a0834502c112c60a1851b115d12be43d88ac8903120445344ad8132027413d44ab862e0c5413d44a98e621cdc14b44a78ea222c2252c80b1165128e431855a8943130426188c4893f20fc41d8839107a0a5c25d84bd1189127665a8841196d126e3c58791052d12663df89430f810cfe19f88b6892f22bc0f18135037912563ed87e51189124e2ca859308771ae4142441b89ea22d2083c7830f020a5a01ec4030dd900ee5768b028073041c4544037807222ac01d8037114e00f414c88b9087210ec217841b09b622b220dc8ab117210e4453843b0f9e1ad4376840308361044456441b9172106c45b4491915e1444317448f861e22da246c7591161122e34c88630855122618788b6890f06ec4574483905e2594419447f89ae133a23cc8b7123a0cd223bcce305ce3392236c905037511ae35a87be88d3310c1588c4488cf04244544465852e19fc3ac44638cc20e5a230c25b06cd10e621c88b68107020c454445f983a30ba20dc8ab085e229c23d845508360c1c459445d98fa0b7463f44519a061142081c8a903c6040a174c2e91a1911461748d0a85230a44458444f907620e4462444d906222d2224c24f04aa1ba20cec19d089622b2101c2030891112e2ee85d688931a2445944478b1e133a220c88508810a46147890f05210c8e65a8323196d111638c89330e2d110e37589690dd1) (ReplayFast.packedGroup 6 0xa123fdc6ad191e1fc43facc9d0fe732b465e47f18d8e14041748659078a11441f447ef915e071c24b47ed83261ef449e819c8fd7177c14b450f8a1e144c14247e9962e2caa3f3c6ed12ba1bba3f1c4150eb51f7645383c70dda1e540b6893509011f5e20585b08fa712940fa85ba8f8f22bc0dc88fb037d0ef61de83408f7b13a42ee85d483df07ec0f785d488cb1a140a6c6eb029a1bca1ffc8b107fe09d420a84648f5722c43428879094d1e9e1e588550dd51e8645387d50796229c20b864308f50676274819c86e721f41b988b08cab22c420a86548f2b05b40a6847c8f1f167c0e584ca8f1b22cc37087368aff22c443c857e892318d424847898136027c13d478786a60cd23c2c7c70fa6113a3c1c197032a1b2a3c0c4ed0ba91dee31a87798a2218c23b9c3530669059e455816111ea059a3b6c8b103fe0aac149476b90c60e1a3acc3c106811d5e28f851d050904f609e827a8eab22cc462844f109e16fa3a9c2f3012a0b1a241c48311691d4628c851705091d3e1e183408e9322c420788790ca912be05384ae8e7b22cc43c86850c0511fe28b847e8cab22c43428654889713b4225473b852e100c34787188e6f22cc2dd85bd0d021cce26f8296849f16f412784a48e631f143e6844e8e4b1334201872189be168238bc7f70ff20a1237cc67b0c251b960a78139115618d425885ae8dc7175c4a785d28c5b19e431646db8fee1b6a370c83d107e0a5a36ec67b0c590cde19b88a68db719f431646d9807e027c09b85c8860b0c1445c46d7832e065413d418382fe060c211415d82ba23e40af46d382fe060c14a46d1815a12be17982c683bb07740e3813503850dce257837311651b3602081510b910b9617287d711611b2e11d823d04f519866268c4f08d230dc6108c268cab22c43e484a68ca722bc28886350b6d193e457851f08e20f3a325c8a701ba237406d463b992e32a21f6cc8b18d20fb229bcc4718ad14c66128c388a47309461a451b9806305a28ac00717dd14265ed8bee8a0f2f6c5fa43eb87d61452278cb3d16a5111e59e8b5887e70bfc59343e196262c9a1ebcb131659098e1318b028133026456f43d5958e2b7a1dac09915b10e9e5638ad8872b0e2c2988c048717001c28d8bf0800f0e541c583d7000e2e921cac39517b90e2e1c483a70caa2daa1c4c3890ca62d521c4c34f0c9e2cfa1a7c2ff0c962ca217fc2ff0c762c5217fc2630a462c12131c22107c22bba110c09907aa2b6a0a3c2b50026098c1a74099876a051c5644035801e003414c8055044200d2034c2b5013201b40c88068857715cc0c3853683e714743fc82bb09e2136422341a183e6068210bc2ff042d081e17f820686bb0e2c1ae4129871204a2001c0030cc10e160018a53070a142453543b580060ed41f98a5488ef11dc283450b8a16141a32dc4770cb51b1e285865a8d6332cc66146af99663302356ccb119811aae6488ca28d53324465046a798c20fc2352cc4118a51a8e61f8c528d433104628469f987e314234ecc1d18611a6e5fd8c0e8d132ff4607467397f63042338cbfd182119be1f38be687232d7c1c8466d96c20e42335cb35169119a65998b488ccf2cd45a5466596162c7a005c00b15f5198e0058af88cc3294c1da40038cc2000c5144661944a28fa1d7cd11075d0fa668783ae87bb344468a43c59a1e3452188c31115c50e961888ae080170c440058ae486bf0e9456543118cc20f141f483dd06be0c445494661874a2b3a32ec3a515990ebe68983ae85d33414174450799ea141a32dccf30a0d160667885808cb333bc2c04477999a11da285cccb08ed1406664850089cb331c27243f198de0fc21f7cc6d07dd1176635845d0a1631da22ec45d190514c65f6851b872a2f621f3cbab07cd0f965d483e487b72e9c1ed451597460f5a1cac0070a2a146c5d083951761146e28d8bbe8a2b14545e6439196e20e421dbcb6f076d0eae5b683aa87d72da41d340078caa0fac0038b670a622dda003c007170919565a886539676193e592864b962218ee580852395d60f8656b83d5828e2b121daca690709051e284814707c20f545458a670769051e0a38ab68a1329441f9ca2514750bc64dc82f0876326dc17843af87e60ebc1d88d1e875f0ebc69343f387e614241d88d1c8a130ebc692447788ee33842848cd688ef11dc67545018a02337c2848cd48a0311dc67444e589ca33742848cd289cb11dc67343f187e2142c63d43f188ba321a1f7c3ef0a1631e21f7c45d19090fb61f6850b18e90fb622e8c8087cf0f9c1f6839517710fb628d8bc687cf14545ea43e587ca0f9c1ca8bb687cf146c5e243e58a2a2f4a1edc3db07ca0e545da43e58a362f0a1edc51517a10f5e1eb83db072a2eca1edc51b17810f5e28a8bce87230e441eb853116fd0f5e0038b8c876f0fc41db853116f90ede0038b8a87570fbc1d5853116f50eae0038b88874f0fb41d3853116f10e9e0038b86874b0e941f3835f151e0f6a1d2c14715750e161c283e507ae0edc5464385828e2ae2178c3ab0a020bc41d38385074a148a189c4e511590c2618988b506121fec459462f99b20d4c66d42fd85fa22a2316c0010d7a1a543384409915e05041d44405856a102420244dd8ad21372315c2b5011e01ec03444a380a60f8c2514629860e22e223fc2bb08fd128615a807f00d1))) (q (ReplayFast.packedGroup 6 0x96c458494584b622c24a0c8e308771aec21d493f8ba6252c2e8437386e622b249dc4550816162c498413b827604fc13d44b992ae12e249cc25b11621d0c2cd4935964615945958b408feb140434387f485670acc458493389d6218c2ae89550ac1157e45686430abd1d1e3a28747050924c63a3842d0b6124be0aa800d046201041df44d7968e135c5918b2a91d3070447481b892531b841c645eb914e190c4934513815217221dfc27b095a17221a0c3df0a260efc1a045e98bd217ac14b4927914e1f3c1e5847c924b1f2c3dc4923814a2472271c8ab038e058206cc0d909c622aa48ec07d0b95246e047809104f524466268cbd18ba32b41f7890f8d0e3272486c2110b4d242e31c88510b71241604188f891fb243414748e788e211bc14241ff916207fc46e410181fe239c08048fb8426169a47cc2a112220a7a46ec8b10526237414648ef91de22ca47bc8b50bee25342fa48f581020a82479c081115123c631b8337882e11ea039c073066d23ae455834511d5193e32788ae91df180c4a385ba91d7011c0af46978d2e184a472c7df0915238e22d87cf0f71238635c86f886270c4c45748318a2214aa214c8a7079610a2327c6510c9d194e22d8831114d0c4e3288652824b22ac0b180d9824a0c4c459402f81b200bc46fc0750529025e04b88a891b311cc60342538de60534129829681b322a408680770209013e06c804f01b5235645780a110ed062e5738ae9030e062c14a48d385f2020414d48bf82be018c0b048598d6a1f3c3dd462780fe189a3fdc30711711fc6021862f827e057a1dac8b30cf60eb2144c8b10512245c14543b185b60a5a1c7c095015a229c05785ae86470e3c1d88322871f22cc1d88caf0d6222fc3f84263871e2b54453885914720ed401d881104c50b961d882e50c5e303460d8c070ff51a9e1d887f08a170ec4285465d85ca1a9a1f6c62f05ca0fb2272c3b109c91176172845c87d70e3c32e42f18fb20faa003c38f0fb20bc40038bf487b71f641ed43e58fb20f92337c7d90cdd0e961c783a486bf0e3c1af409985e20e3c04c4311871e0c421c5c38f0fb20bc41c5451585e20e3c3ec851487e70e3c17883f2869f0e3c178834e872b0bc41c787d9072a305a468c2f1071e0ed21c4c38f05e20e22467c38f05e2098a110c38f05e20882001c38f05e2000a17fc38f05e20bfc596466580161992363c3b10d8d11de1d884768cb70ec432d450187621402355c62f0d551aa631786a887df0b941f743f185ca318c1f848cd8c5e3232343c62f191d114e22984570509080e34382031161232e453810f008a0372464c4b11156050445b415382a6055413d48c7961a2c5a460c8ad0b0e17962ef833a894f22d414b86e10d1e1132218c8ab038e05040af4213842610c215cc5e712ba1792159c7cb094d08be15982b9118501ce03988ac845308a4117827a90cb22c4611846910c922fe65e8cbf093a329c65548bd85e20e3c110856d007522ee1a28141114b248419a47c38fbe1f0a451c25711432fcc44fcbd717bd2276174865908a2227a411c5cf12ae1732331c6b30d6e0a122c6c58d1159002e1c7866310462b5440f889d0015208e1d2800a903f2124560462f916e0c24644438f950e18bc5438a89103e0e3c456481f824a22aa317c8b306262a221d8c62f116d0bc61788859114e0f341d847d9903e208c45842e598ce319417287d9114d227e68b83ae913b0d7c188482b915e024c0f1882a902315b456141cd839a20442cf47ef916210543c884ba8edb22bc04987ee85230a443b68294841b083415585a6913729940898a62848b09141c6489985a60b1a44bc055112b00fc2e4425591660a5c39b868104aa1bca449c93508f9129e20b84a6848f094c12385e690af132c49a8721915a177439044cb915a177426f84ca906f1a6441b433f90ae0cfa323c8ab10aa1384217433f867e22ca320c6410c8e10ca448c6ed048e1baa445c3cd07961724444c13f115521f645786490c86109409a88aa83e3167c0f885a290f7010c2e44245848a17c243bc8af038e0504212486f8ad213a41cf47fb983230b461d87fa90db100c14b86810de5205640a86f2873b22ac2b484db073a24b4296486b8ad20a5a191ccaf0d621fc465e8cbf0646329465546758cea184a2f4cb370bd22ce2432cc2710bf30dc6244385915a16844a285a281d7100c38c4003800603ac1c24811838e2044456485987620124178484f97be2fca425ccb5109632da148c8b100e20abc148484995ce061457442bd98860af4622416791560a54369804502cd211e454808101fd21161e283e890330e1c27a881890872b9c2bd8ae890832c3c58b483b89d217540fb8562906b06bc14b4833807201d41fd4831821e22a22f5cb370bd62ce224dcc43093631120eac48d03aa129a0c7c18f032209ea417c1d9084920b638989630e2920ae45781c7026a1092412cae70ae62ba2411cb9d04062e7a172cc6505ca319a40fcb9d0d0e2e7a268c4d1099d206609085628ff71a9433086a718ba1aa41f787fa9017176c4054815925a1bc2409c4df107e16d23c0c5dd0f01204627088aa901f071c45581cd098622b20fac1f50995203645481e301fd202e2f088c4901330ec6264805915e078c0a781b880af015c36c480383be10f2346c403052e1a3438c47fd89b2) (q (ReplayFast.packedGroup 6 0xd3e4e089df069d23464e088d0871327044ef8388919f27044ef88ce80072704001403b93be00ea17fc9df13820bfa332c9df0cc9002e4ef800b16162c82174c9e505d111464f2845093ff097c60c49fd93be2c224fdc9df160d27e612f8c1a93ef1f541e6847a897b1f543d5441d897a107421949f5809617224f9c249086d0b5645a84eb107e0b524f8c58d032616723f5c5dd0fd527be0218034872b010c05580348717277c12f89c10716146c4f38394913b279432d889c93db26ec4a949eb96862c3c1f049e987c2111e22383aa93cf14dc5f549e593ca22d467f88871a01279667f83831a01278e59884d693c310dc0fdc3fd12560fe20fac1fb03e910de2cf84370b45277e57e858d15fd277645c826906fe247e48f88b893b7083c13d46bf921e32b235ec6bd0d7e0a124ecc3071171275e07a80ef0dc20c1c45949d5916620f42dd413d828a04f2278c7cb0eb5097627882f080d301fc12e806893a722bc0ef80af0f8d0d0622c86bf06812746431868f0d7e0f7c38a49cf8d1e1c524e6c9c10ada22ac0c5811512a1272e45781df015a1f1a4e4c1df0282071c04981c2938f087c13388f6938b048c0b14221938222a4527889b0441270e19f83348c270a143a38612936f26dc4e0ca211446025c454446186fe11824dfc8cd17ed26f645887d5082e12ea48fc91f06cd26ee2c78591050926e645884bb12e2179a4dbc003149d26d61e086bb0f9e1bc24d9c307116d26c645887c90919259e0a086c5868a0cd22fdc1d30bf619aa361c6c30d8a11ea16ac44d12ce0e32165c2cb05a918be455803f0c5d26be02480470de126b61ef8758808b229c08780448eb311643ac49ab915e18dc2ce49a984261c524d3c0810539260e1d58b4116ad245e12d8982853b0a6c48b829c9307108c10682a100ee0a52484c56712110ede1f180550e29016e145805b05250eae35583aa87231aac3338b3107222d143378b5b0d360edc22f88cd0d3e2fdc32e8c0b0d5a306c4c186a685e31aac17849a58d560eda336c6ab0cd9268e355839087171aac1c545158d5614521cac6ab072926861088444933f0e5c45c499d85420a7c17e82130e311ac665288b508ba32b419186b119321a9c64a849d1979266e05580530b910bb61b582ec808b229c022864a89271aec2494999854a013414d49759156011c2184841968a135c2b28840925b22b426685a4908b22a402c80fc8e57100c1d983c90fcd18ee18488b6861b0f64186456389d615bc2b1458595ce161457445f197fe1cac60045818d7e0f7c38744e5916a17c44ba85fc89231f2435a849888ef161c45786510626250c24843ed8d56329445a83d716822d5c1d58bdf17e6301c60c8c27186e31244a5845d195a1ac41f084f105e2142428d852307da326c6558cbf0a0211dc174884508a216042728cb91976127464a863a8a5b0c3c45b452b8a5a24b429540d981b222b24cbc7c908d71f7c23544a997fe12a460044db89b617742b4850c932b13cc267499390fe17842e846ab96ca074c5b143118d560c444818adc86230c4457a490395ce2ba44818ad484bf3054609825f0e8622c24c8c4570eb1263e45984e10d0a16d62da8975094926163288985115d26360b58296834f069c0f2828493171aec1de4989828a225a301c91b028d16f6459860312be16f24c3c08304261dc417c829a881b10342d84985815a22a24c1cc2b197a30ec6568c4d12ae243a4c0cac307aa22ac5788af310922b541d3497f915e02840e3846d915e11b42124925821224924bec65f0fca220c0044803900622ba4bdc575121307c414b48ed8cf2042430947d984b6038415145559892312c2aa8c330a450b5616a88c28e4b19ec3d3466b915e121c47681c08ccf19ac3338b3716722cbc4848b22836f11f40db847a8d5322cc22788c510e2180a343c72511590fc61f8868687b70fc435443ab87560f6a1d2c3a515e91aae1888af68d0f1a1c355445d8d0e327a1f3c45d188e316a1f2c3e50fb20f9c5f4497987ca2f92466c3e517c5117622e88cc87df317c1f7495581622552324c0971151191604b88a883a71914456864903a6229a322c8ab0c8a22b24bbc097115124c607689308cef1a2c33b47ed8b1a1fb24b2c7d512c924e61348938912f024444b48bb917622da42bc857115921f631b887c911318dc45786490c8622242124953892222ba316c73f0c591b763fb86dc8d9b08c43664147801a051a474c05312a5128647488ae85730ae4458426b8b16101c20f85b083230644058826b09411b6e2c784d50a2e133a30ac73f0db50dbe1b78366828716340a1861503710f561f583d491b7162c46d496b83d2077c4114969895622e24b2c41712c1258e1e386f092c31a1443c875a92bb0c3c45a495798ba0fba498c93111652556059827a92631b8426f86028beb13642674561916a20f434885f4861b15ac2b0421d843a0a5a185c30b061a09ea25cc8ad0972167a46dc40f1261041617b82c6815f0294054827a812f025c05788a6807322a408288db0071197632e86a892a7024409b889492a30884467803b10922b52102c20304092536624894b919a316422e410391520164081486b8ad621aa4a2c5950b260a1208aca6514c604544544915928e0e8c3e489448cef1c5c33b86128a6f2ffc48a8c0087db14dc1f649478e86) (ReplayFast.packedGroup 6 0x15be2b7857111892a9e45387d5078223c2509c8ad0b1e18dc5094a7f838e04d453f4aa580060e9a551cbf71543302c4fe4a69915a163c18146a78d4e31245348cbc953f22b458685651469298615882a08c972f5c49b457f84b6038415040dd83e6298206dc0dd01b6192c039857e953b1f7c2484a9b916a221434c84e495330f8c2ae488785420a8c443821309c9298630a88e6936330f4626418995ce062457449378a0e11cc52545ed8f9226c449b85ec949b293457349f9807624be573857315d1143626f850c8c07004c00a860291db1ae407288ec8637028c18d46778172033c33b466d8022003c49743e58cda0f924d1c9a307c919be336866e87bb268c33742e985d20f721e2c2e907891a764fc869c941327e461649fd93f230aa1d2c3a513f90c4618889fc934b2d744d249fb95e627ea1c1c383110e22d2501ca61114d27864f088a6933b23e44ce430b861622e24fbc4ab117117be2f788ae8cff19fc45840678c76019a4f7ca03114d27263228a08935b064c4e4497d93ee229a4b3c307117124c635d89ac88c3118445c486992ce22da3e1c0f312611d66434897c833f16340cf45f58ff217d201ac091006912f625e88b08bf716342fd41fb83f6229a2c9c6bb0eb111de23b88ae88ff164c3fc84f308fd049e06c81268d9b1b3443241a78236069a09fc13f13dd1936169857e8b2b0f7c1c345638f921f0a216c595085a194422043d18c9a158a1dec3d107792a5e453849f0dc2104c0fd4303860622b2192c32519691fce32e8c4d0fe52a0e5a68a26910322143288a828c6319442c38630801322040044a959682111a478c8f1114d2a4e27985890ba12a4622a845905091dd621387748e371c8c1ec871a951f1a7c61d865d189a255c546cca5116a22cc649849d064d2a2e16a8a8984ea2592543c03b07ad2a1645781df03261f1a4e5c8af0326272a541c4f51045217e42f83ee91af0114211404b80960a520b2c16511ae058a4c0c98113f52a062b28b40923312f448c8964822f299408b8a628cff19fc3c589b0863702fc18d49ef815227ba017c8a9010228941f1829b005e084c16d84030e2929fe0f181c2875711cc1d54a7d917209a448f4a7b81060a820b5c16b023e157253cc06d123929de45784970cd606640574a75820222a2512ca251151097e41d825e94e7074c2434733916a20f434785f689831ccc26049dd83d603fa180c8b913ba065c18041cf949e22f2080c08103d60402077c0f901de03d425341818302073a538c45d195929be0e281c294db064c2304a6b8076097a529cbeb075517d62c485f48d6328dc5618a53007600143584a69995a0fbc4874a67821611ea530c8ad0b16115450ac90913ff285423d429d84260a721d4c8af095a0ea246cc8d913fd297e45780a1075129765f98a4a948b0bcc5224a2d97d611cc5164a5b82f22b5252cc2db0529295e5ad89a48bdf161c31b85ee94ab2bc44fd4a53946e229c56188ab007622f441284fe94a309bc5224a4d85762ba2525cc0713fd107e02384e2880b107c2024a498f92239c1d14a47874e00ea18dc4551249019e033831a8733162c1cc4a4580fa0a6a4fac7d513e9290e0ed875a864b0c9465b4a4189da20fc26f85dd0a19029e053891c947f00ec58c421580ea0a6c1098214947b00ec1f04a3b97c22fca51ac3e104b928ce60389ff184d28c6370844c945f2b9c574818b058215ca1d5cc33165e21045ad89a5119a2cac5a0868917ee2d5c60583ab13f22f7c34e8a2d97e60b92515cb1913d52446356883b12221a9a2c1c90f19da160a3f8c7f1115520d641a88b493d72c8c49a8b2b13d528a661b894c944f2d5c1d5489d80762c6459547f392ae1ab44878583995a32f4280889c871302042c142f187120bc2193c6ad121e1fcc3534325864a0c9c14a49f5880627d24e6c3c70dd921be328886e8d9b30a461b8555139a31220e7c1cf02c117d627985f4896b01dc01c441d80a602443664041896a107201ac04100692896040810094470f444c545158a2a0e2c28d825717ad288640c86e08d17142428d46578b12162c14242b98efa0ae2282c8ad10f214122f1cb370bc62ce2004c657001119d63458674943f09a416b875289df13bc2674a1d915e02b44024a1b915e26ec4d544bb8d0a12ea50cc4e10971285e22488b49413116c40188a892f7253c5044133915a105c0fd847b026625ea506cad51419285609983fc9427105c181c879060528463e5847a941f15cc2ae4a0d91a2282a25ec417097920ee15e8295056f310c15b8c44906b20ec2818245106a1732505c03b102222f2504c0ef01ea281a4eac0ed01e6281a341c8b30d0627522b9c5730af60a5a503c8b50dc217dc241868f09da0a5a4fac7e7078e0eca01bc03713e9281628a851a940711641e0847a9403087c22649e5910621fc32049df878e0a5a33ec57b02c10ace33e82b2905f22bc0e2882e939b11a461047278bbe17744058727052d270608e865982921572228c65908a125462be82e68d63277c4e643ed93ca1ac212fc9e504be0fb245ec9df138225421c8c25f13ca0e42191c9e506450b9612f89e505c9098e4e089df04c51aae4ef89c111791a9e4f286a68a37097c28d400793be270435580068d3b097c34e445f84be117a04cc9c1013114564e089df0a290fce4e089df07e5)))) (q (q (ReplayFast.packedGroup 6 0x226404f809b0955182645b8913115a22ac13380db0f921eac0398645115117e606e85f90b4a22a22fcc6dd0d6a07cc3a486550eae0a144a88a2307be1f8c1bf8269096e22a40f4809505e600ba2d2c26105a60cbc3a94147812a0412073c8af028225fa059c8ad116e16a445a80db04ce1f241a988ab0166036c13388b71156244c3468147115102ce35a86dd01ce090c24c81f314920bf445485a504b61d9414082b108c225840cb840f0165169645a80dd03e61b7443c87490caa1d5c14283df14461f8c26f84b7126617e430481f70b491f8e20189d1052d051e18b83151312246c255819700f6051a346c8ab116e099c06d88ad12261f243d58073115219164c48645032e12aa322c317062a262448d825e8c5725e45fb40e7953a039a2d4c921116d0ede0cb862a86570f6438a4243915e26b445441f1882e18dc0f840e7915e05040e3846d12fe19144cb40db916e22b407380db0486248445b424391520d4c12182690d0a1f2443c88b509ea07cc17986dd106a0edc3a44243916a13d444288810ee213920e8c1d105d9090627485dd1555036e07388ad04ce22dc1a988ab115222bc0a08a5f0336066436588d503d221e434282430d1a09a406d40e7916e0d4c3e488ad0482039c19588b503e613d443c86850b52096c36e8491106a0bf41db45a9915a090445a80e703e622dc1a987490dba20d21dbc40f0c4a1d6c04182b1110d0cae1db85a90931097e18b84ab01ef09b448e40e7848222b413380e7115222dc1a98ab304b622ac45781c70282024c3358877065e036a073cb4f116e090462a88ad0aca21e45868b2304ce2b0c1af8ad515ba1f241a98c21097a1eac32a89b7074e27ec58b8935144e2acc61980e71156244c12188a881cf22a42398ac306be0c4458d8b2f168a2d3c52b897917d62fdc60589fd001619a41f2868908be30ec35286b515aa2b744db83a713f62c5c03988ab115e071c0a08cc50f921a1444d80930cd621dc465819b0332039c195822b17ae2f7c5f98a4b0cc2255c1f880f705b6209441d8a6a81ef100c4d78a4f117e098c12f40db8336024c0e3814106c612ac01f85c901b603dc07889190541039e04981c7028212ac06dc03f0b92039c06d4243915e050444b8093062a06ea120c921116d035e121824101ad1a3635a87c90fbe1fb4346877d8efa1f8a346c4030d1a0f64416493d83e60a122d9c44f118a21342df4277927a175a133c8a70f9209dc22d88ad11e20f1c4b28aa70c6e105c43c88b706a6161c48485a3043e099c49088b509ea11342fe87170b661892529c71711c20a12249c8b50c760c1c3e184928d770f6c54c43b78d760edc45a4a0184b61d9233bc677052d1c9e19f834509f5197e209877d0eb5124e500829688eb117c4fe8a8e86f7229c1e3837b09010ede2168717116a1ae421684930ca213d444287570e4d09de45b827712420cbc45488b5114e22b425e8261082e246443c88b70d6a22ac45781410f921a141a980ad09ea0edc45a88a7115a105c43c86b506a6116422a8717062a1b743bb43b78c760c5418b86dd15660cc42ca858d06c60e5c36882f3026623ec1508889059e139407889e50a9e144a13bc8b7065e2d3c561835f0622002c56a8add136e0e9c4fd8b1d0cce22dc66288ab08ea22ac45b88af0282229c3e48353117618ec18a8317116a1ad43168abf115a21e425e8919082e0fa423583a30f7e09dc17e825b11521654542858d072e0d8c02185c911f60a8427a8331076e020c4c98641026511d65eb83dd115a2ac435a88a9114e12f41a9863b062a248418b83070cbe096c5eb8b4f116a12746498ca5082e246443c8c55115e1f240578a851646159423986dd08ea1efc2ca82fd06c60a94676824b14a523d6457829913de0e5c539477787d211d23b2c37f11e911d620b88790f921a1422c8455050a13642c483030b4211d426686f08cbf22d4453841712ca22bc3e486850eee2b1c34b8a8b109a21441e388a90de202bc0b68a850902116445a888509ea24ec27282850eca2a4c411865f10152b1e34288791026229c27d84170f921df412982750d720f1c1bd8ac508aa1202562c2850e2e13642524abf815e22a255ec8ab02ea1d5c55a816094b72b0c1af831100162c6c3338b2f168a19bc34d89a5119a2fdc605869d115622f41f0844717be2fcc5258a0918761a94330895707e20fb44a586cd0a36142412e82f1169a296c55dc397038e070a55cc5870fd616924a8c6990fbe07cc4a84ab787ae2a0241ac757106a0a1255ac1d3038e2aba4a8c581050920d61ef8651070d1dbe45f82948b5322d4440888509ea1dbc27244d38b0e1fac2d444cf89a6133a393c819106919f62c3890909720cec19881250e4e202c3ff89508b2b22d44578141015e19ac40287c703a607a4198847b0972280c26c8285021616521f4c8b5115622bc0a083450c8a116422a88a9050a0cc426c858909e612e42d081d30fd6121c212849707b20e5c0f4855d008619f2059c285053212aa058c0b1016612aa1e2c3c507d12ace45a84f5153525ee092859e866322d44bd80ee82e322bc1988317062a22ac1a28047095a06ec27181710cd90236093808d02560d741ad4ab1961a2c5a557c8af0b0e19442d74aad8d22139254cc3ef151915ce2b98a989557175c49e87bc95532f7c2b8c935144d) (q (ReplayFast.packedGroup 6 0x2c5c49a8a27149e000c1d3803b075e2f84455864d0eea22bc46488b919da1594591831116362cbc5a28a5712f213f4005866907ca2fe4338869d0162331439c8c33115211cc183808c820b22bc46480b081e322bc0cd80a50f8d02264b8873f0e7222a43a188b510ce1ebc4c280888163331439c8c3312e207a44568bd7126e282461d86a50cc226cc4598c9307b62a344ab8c55130a235421288a703a6105c29b409f93de0422045cbeb08e61a2a042cced115e22e4326874311921dd445a88670e721cfc4b8808b0f521e7c3d78085016202244544085915230cc45788c9116a219c27a88ab05e602b4417826306aa0d2c4d98235020a22cc0428383115a21e41258a510b4e09f404f88a7131212aa045c8a918aa19343a0873f0e7225c445788b90e8623243ba88ab0952022c4d9813f11660c5418b84ab072e248c1d4866b00e6074c18182850236299a045c64d198a1ce46198ced11721dd42398307011a293a044c317062a08b445788ab05e6287c368882f01160d541a5839505960e5c13d837506ce01f4044408b915a229c20b8307116621e418b83150c7622ac1a288af066216540998363133e074c02187f1111221ec45f812701e204b410b82148113022c1504085915e26cc45985cd09ca020c10989870546022404288c303920d8c3354263998a22b45a788b5060e061c52788ad116621e4649856516462b0c1af8311161a2c6c5978b45001619a452b83e517ae2334239868917d62fdc605869d116a2b5456e8003074e27ec58b8935144e2f7c5f98a4b141230ec352866107b62a341f786cd0a3614241d7803b0d622ba44128843113614d439d82630e2627942ba418789ea17342ea8781035e1334353408d916a22cc24e8c93115a15945918ac306be0c445868b1b165e2d140058669169e295c1f28beb0d3622ac1a288af10ce329456a8add00060e9c4fd8b17126a289c4bc8bf718161a741728bf317c20ebc01d86b115ce2ba4049840910ee25d404381870332023229bc9ef06060422254cc55198a33b4456856516462b0c1af8311161a2c6c5978b45001619a45a78a5707ca2b5456e88ab17ae14dc4d982f91166324c25483a7136d14de62a87fd149d12a645a849d115a15945918b2f168a295c4668b0d10ce13d465289fb162e24d45138bdf09fa2fe4338869d09520e0c61988ad0a6e092c172829b1332141c04183af0bae1ffc01d44a9915a15945918b2f168a295c4668b0d162e24d45138bdf09fa2fe4338869d116a127461984f5194a17342ea878109ca06bc25482e50a0e1a3c4fc83ae8fff177c52647fd915a15945918ac306be0c445868b1b165e2d140058669169e295c1f2847317d61a6c5eb88cd17ee302c34e8c3319da2b5456e8003074e27ec58b8935144e2f7c5f98a4b141230ec352866112ae0fc41838a8c83df06bc0f74777845a287a04fc685115a027c4de4775924222da04fc8570d0a22b420b87d50fde1e2c04f82968dbb2c5c49a464d916e193445c424588a626aa0f7c38d048a07bc14b46a78e760f6420c43af96462a7a174c2e9075d00be017830711651a361cb860883ab08ec0ea467f915e18dc22d8aae8c9b00bc18388b28c8b105c45341f183e222b22bdc57b0ab90cae201832a8b4b0f6c61b86ad0d4d111e328858704810ae612e893684871acc35b8ac483ab22bc1cb8a5e81b721e406d41858aca111a0b1c9a507c903ae1ef899081b7105415c40b383aa094c246409f8d0e258a017c8b71156027c05980db115a22a41a98359065e00bc3428351116a21e431d83070f8603ac134837f0f92169404082f3030a19fc15040db860e0cbc31d835906a222d43e4868506a622ac322833101b622b443c87c3030a22a206dc35306b20d443228c3316460ca41978317062a331445a86dd08e62fac455884902722b0c62a88ad161a159434680db19da28e44548a4f136e088444d88e912360f544fd803b095628ac15a8a5b17ae011c0b18abc81d71ad43e487df0d321df4075402f8f921ad41218317062a1a1454e849105fa0dfc45488ad03d623a448d8879095609b40cb8765005e189c3f7418584d20c5418b87890d6a0bcc4748753143e2264255864d0caa01f403982970806172c3788363023a26a4522416381ba22d206dc4910fca1f6c2c388790d6a22ac09c87c90d0a166c20b863710ae22342d188c10972100c40580db01b226bc426883905ce06140b1468d915620ac454467d98920fba322c6b5116a1f7c34c888515361c642768723080609d43ba4609812629fa059c8a7115a259443c80b3116e027c1a888b50f921a141a9863b062a0c5c18387c30662182422d859911e2076c4ef46098662229c43c88b50dba22ac3e488af12aa182420b88790d6a1dda304c6090b1a04cc0e984971151182650e88a88bf31ffc19845a9909a20e42dd42678d9a0fba073c84d092902ce45388b7013e1ad41a888b5115604e43e4868506a622b443c841712ca02cc22d84910b3618dc2cc88f112fa1f6c3f2888d03b6127c1e380db0cf902ce45388b7013e0d44456841710f21f2445488b50dba22ac09c8353115e18ec18a8317066229dc05781d311ea280c05940db90f20cfc1a2833d102627d2059c7fd0971027e45b83531156099c06d85a9116a22b443c80b301ce17e445b82670166244c304826105de) (ReplayFast.packedGroup 6 0x1fc2e582b5107622cc0f9886300e60dcc3168685050e037414289510f8626e41de87e30f220a8241dc8b10c4e09fc45382a112621d1c39689508d7730ec52586ba906727fc4f9415d82ba22aa415c85d05cd1aee64986ba8ddf283439746bb9866198443286ba8b5b080c1454567827222aa1fec3fd115911f649586ee87fb10442b341df83be063c0dc43cf8b5a25641e742af8c6e11f41fe83c708221b82147c2af051d1ffe0368922842b22ac1a282148ffb22bc1cb80af10091fce18b88b68fe30c1c45b47a980da0eda3cfc80b0b0e1b8a27ec4fd11591dd609c8334802f005c008826d06fe0a6a3acc2fd05e61eea3a4ca550ada26023a1c1410a4222ba397cad511562b042b68a468a370c1c187851b11651cb633d8696853f084c34c829e8e1322d443184e4809701d402587088e570bf43ef82a08e5322a448d827b00a603f2282c2330a09034e06980d502c11c4e23282968e1320cc454460380fa180a37cc91b11d229e413d41f58f1e07d414b46eb86fe234a2a3c6b50e550dc62a3872d06e111ee0e981c708f50a3645888fd05191b6e58b8b31108101de00f801900ee108c15046c5916a218c55946a7915a190c50c42ff936e0fac56e8a5516320bfc54088ac8303060445545d7997a14042eb439d915614441ce468b87962154297414785a6051a2d8c5910b61197e3ea865e8ce70c3c45b464d916e04e41a6833986720cd2078cbeb12f203c2322c72312c5190636086f08827229c2098a4307f917ee0d586e2830b0d3c0c244b584c626920b2c8a9021a12d203dc8a900f62772065c1651155031e06380cb02bd17de6198a2c8be309ec365899a8bd322a4527889b11a1022e5eb808a8baf196c22883c48ba30c3c45b45cf91621d043a445958d2a1be20c5c18b0ada22aa257c259095d162621188dc8ac70a8417e870e830722ac21181831389152645688b9060e0c3c45a84a9895222ca2a3c80b0e5e0dc229bc6b50ac514ce39c8a9c8a3711fc45a45098122172216bc45f0d3d09ce16b8273028d05f609c86d302f914164c4827a89fb103c28244a990f212a2269c4f30db5134620b8504895322cc42a898e88871f541e5844289432f7c27e8bf913fa19c461d869d0d4a1fca22bc46f11b5052e0a8814a859722a402c81eb0595107e662850087d322d4384870303c90eee2e7895b0ba10ebe238846f14a50eae21d87a6872b0de4461435382721b1219bc7c908761efa194c3d50ada2952172c4e709a10b2e45482f91449052e0a5827a85470bbc1634263961a2c5c55b88ac84432fac34d867317fe30042f88bf70e5223342f48217968226920f2c5f7129e1132017c02f116d07564668aa281e32fdc078413381da137c26940f1986604ca042c8a708ae2a9a017c32902ce03c404288b9005e075418388b8813f229c3ea809e83ab22cc4568971042e1d0439f88ad11660d4445a81f301ba1d5c0f281d50211085e4538637082e284c04f41e586a222d447f80dd1579075602483ba834f0f1c23e416786a622da078c08501e20d4445b411b914e28e4110401b8036059a078c8b5115a046c0d388b30bea22e445b802f021202144558299116e22bc45481e301e212aa0e0c96f1379069e45b83071171061e11e81d482cf006400e816682f3302c34e417184ba15944564143915a0fcc2b2825c82672f5c2398bdf18161a74516411b842e02140bc88b7115622bc09a811b026616340f28143038212840e988a7115a105c32481ee826722dc0428351116a05e408d88ab06b215242a3854b117222b42b28b2315860d7c1888b0d16362cbc5a2800b0cd22d3c52b83e5153632946628849136e0f5452a8133060e22da099cc93030e02140bc8175117218ec45b88ab068a02141a8811b12e21cfc4578135115a21e4198831502e2229c20b83e90266074c0e0816100860e5a0c3c6b5161a2c5c67688ad0aca12745a7809718aa1e7c3d688d5030e1c4c3ac88a710fe133432081a6842f22dc45983071171085620f88aa83df25c45338108834f105c19d411b805e22e204bcbeb16462f5c1d54085810a025c2c388ac82331a143754097915622dc4578141010a16343268971023207a43e384a1115222b404b88a7023616241e08108823319344b881a7116e02143ba88b510ce22ac1c3811902121624456411981f604640f788a8834f021432688ab116e25c439f81a703ca042408588a903df22bc0a088ad023722bc2c6866b0bf6071c19b88a6810b22dc3268775116a219c04288b9115a22d43a0873f106a07cc18388b2820b074c0e3864513dd02c645a84f5103202362e681ef0ba9021645b864d115622b445c80850eea22d443389b3116617d408488af09ea24c41ef88a9114e156c04981e910ed02260498876810b22dc45788b90c9a2d3c3ba8ac306be2b5456e8b230622002c45588ad161a159458d8669165e2d1452b83e519da02140f485331152293c574800314aa0e9c58b803b126a0ebc5138be112f213f45fc86710d3a03c40828089027e12aa044c8ab0c9a1dd445c8ced010a2d3c2998ae915aa2b0c5278003074e00ec1d788ad161a0d7c56e8a55162e24d45138be10aca2c8c1888b1b165e2d1452b897909fa002c33483e517f219c434e8105115e2324046808918a902365a788ad161a2b0c1af8ad515ba02142998ae914aa))) (q (ReplayFast.packedGroup 6 0x2d3c51384d71302000c52749118c760c3c47b477980fe1d4a0fcc6510ef107b60f681f90905240650888a68b6b16d445942bb82ce21a2027c04f057512364588739091923fe5978b4489b713a426d48fd8dde28d247acbeb08e62972477c8b711720c5c18a80af115123b645985cf0b51236e26f84a691af2f5c466847491ab1f2c467c417090916e644685b89197232c45b46bb984630cc5eb847317be302c5f989fd0d7511d66498beb08e62fdc34d847491970d64112832891931b840f24897861e22e2420c8b1115a229c4208790911303640ae487b8c6e1f3c28884e1079610a434581b7081621ac34083aa8e5318dc39445278a4e22aa41bc1310e3120ae31b81688bb30a5c3f584270bb1139e45583cb0a49133e27384ce896b0a1421d84b490471a0414b40e381c6293c53186aa8f7316ec4a485be8eeb1eec4b987b88a5f13842974475981611d239ac8b108460a32394c41103f5149e1e5852689fb22b431a84fc8dbb02044544693850a198c075429186da0a42147c8b100e20a3a287c95f0dd905b60b6829689df143c277465389c218fa2ebccad0d5e175a317c8ab135e1bcc19f815c8c5b0c3c45a46238212292230fc145046221ea0d7c5d5035e173230cc863142e22da309c8ab0796191a28cc0a308761462307c7350af220aa302c3e300aa23922fec8b5110a1a642fe41e583ca22d226bc19309a722b458686dc89430a143498612884b16ec477833f0eea22aa20dc1e90ca210921fbc38306fa106c411430b91720c2c18788b4861722e41fb830b02461864307861f115226b422084270c7612844d988b88943128445944b58e8e0e22250c88509ea218c510883687ef116c453430b86161fec459430b9172048c1fb88b5115a127456a83a5149e000c1f58add0e922c7422d8a391152229c44d85e914162c6459884d70016199c1858ca508d230cc307861f0c4605044d684b513d60f9427a8ced161a0e4c4bc84d3001a003c01f84a30a2619b406e86cb17ae308c62a8cc50c52324c25044d3872e180c4b4430b8002239c1fb88b5061607cc456430b9166004400a830a87ef0c3c45c4393964615944f4420d86fa096c106435787ee2a22028c05101f90d363468325847a23a2091c8b90246206c45a422185f60e4a0eec95f0de1048e4bb81411172048c0c981dd1392229a0bfc34d06ae230a0b4c8ad08222302091c1690c3e22b445985f502461a6423784710e8e294a0b4c3071171048e269817f184222c46768c33164622e40a0846f08e2116c4548a4f114e28e40f18003038e182444d83eb115a2c340cc819b01320c442b2866516361d2433486db162e24d459589a507ca18145f5862f0022107401f814b0e522f5c62a8653021a11cc466822117ee117c60589fd18761a940b48717198a206c4598c95194a048c192865d122105a622d88a70c5a05a4473462f917222a422d88a70c12066c255460583be12aa269c17f11621864302833d116622b443c84cb0aea1ad41a28403067a22cc342833f0f921bca0bfcced18662c8c45c8977028211a40bf8c5508de11c422d88a9149e229c51c81e30006071c304889b115a2c341f58199033602642b2866506221d243348b1b0db62c5c49a8b2b134a0f94269822b04662f5c5f58473044223345fb8c0b0d3a1a7c4448011007e1ca431d8169050a18b461189fd187631344ab83f1110e229c12d833d06da048c46b862e911322e4454845b114e18240cd84aa910f331440d8a8c8c5f07fc1fd44d3917222a422d88a70c12066c47484aa82ff22e412d817f05a6116c453417f91521b4411d823d08b61a344534169838e186430f89950bea134c06c88b3067a18ba091c17f024605a208cc7c9023121de10989a090e707a40f1876a90cf11a4624485d84b222623a7c2350f51146628c874e90a30e5420884029083284c084483b87060df4272483388b6223c3f288588c7f22ac3a885268b731f5443988510c7e16e240dc30f116d204e45b83290a9222aa3d4c261028d1e4645888a708b61f2c31b8417106616623c1c22d065111f62058284872b11f4379437586ea0e52065c8ab024605fc06546ef936e1bba355c6ab117a22aa396c89b115118f61e5863d090917c640d8817085517b620184188b67074c31b8486874b0e94573831106be2b0c560890115d1124e18784928097012c45442738b6622ca121c243116506160c288ac8447088c13945a9958a22ca17fc8cf05fd052e0a585f0820b1f24082432b81da0caa099c0f90265165655c88ac848b09144574537860e22da1e7c7f70b290e263fb872c86b70c5c45b43538e7214da199c30f116d03ae28f80ea86530d4c45b42e3868a22da0e8c2e303a10c062d488b2858b204c45940db81b622c2004c86100110b0e0b3835a84ef0f3c457426584ca1ea211bc2770ba9015e11b805683bf08e44c44021817223b200ec3291301006600e80190315007e010801f031506461c488a8831f17b4458407f916e08f411d8783031e08d415f82c3058a1b0445c8301089218ec19984ab116a077c0c888b906fe0d9c459807f10760ad43ab87911159077e0ef88a88f0722dc11a823d057e0b0c16286c1115e22e4180837f0f0618ec255830f11660d9c15a807f0b9622d441d87570f2222b241dc5950c2a1d14458827f05411e4645981f310c6) (q (ReplayFast.packedGroup 6 0x5fa008c8b30d0220f43dc4005800a22cc18388b6800b22dc5618a4f000626041c988a9004a226c3558a39005618ec1878863000a2b541d3803b104a210c45684f5094e18dc0b440059156009445480671586293c00189810726226c3558a3911d2107436087cf018e00944548ac3149e000c4c0839311361aac51c802b115a18dc0028169005500165278003130222ac0338025115223a419688ad060e0c3c561839311361aac51c802b00460d8c1b0836500c218ec370806b0dc222a400688ab007e00440a5805310c60514048829903e601e414285cf000a0134455873d072a049417e80c0809b237402d80d30da605bc02640c78c8a1c8c1e3850e809b013423340c182ca1b4a02dc8ab00b60a2c36980d102c101ae4548067115623a41968145060e2b0c527800313020e4c44d86ab1472008c1b083650c76033406080c7051622b406c873c804b293c001898111522b0c4558393146e22f44538a6314ca13144568067053200ac0f9863b00c20d9435883a715aa12fc31b88b7061e1b840358079050a102c09b84c9098e045400683630b1a033c012832d0d9608c43e785cf1066218c00286d3024a038c43a859e81c7049419d859f008221c4462884d01c621b2067ca4f000626044548ac311560e4c51b88bd114e298c53284c5115a019c14c802b03e618ec03083650d620e9c56a84bf0c6e22dc18783070dc201ac03c82850816014c09b84c9098e0d8c2c680ff10c61b8445582e3067e1ee43e785cf0d0221b4067869681ff0cd40ba80ff0086144c09282450b3e22344478871044e1b7c13940ff90c6229c14c81f3050a102c31b86e100a622ac09b8011001a1f3c11383cd0296144c0928833048a0cec2de888d008221c413988c5100e0b9c0fb886c800b1b8400280cf052d038e2b782e6819f13ac16a844d055623ea03cc6e110c61a540f2406b860e293c0018981115a019c015863b00d6033c331406b914e0a641428453114e102c31b82270d861b243dc4067936e26040148315116d008e35a802280cb127c157402b915e2d3c26b8a268047008c18788b68047008c4544029872e0c845414023916a038c032836306ca018456188ab0b1a073c1c9802b0326066c1cb813b015e135c5138b4f0ca206b40d88023000a01ac2208a4f0106109c00180ff125e014c23a402380ca02bc45a84f5040618ec0148023110a22dc52783070d2e15844594023915a22d431d88b7060e22cc011833f0f7220f434b8a4e804722b445a81f3116e00dc32882991156019c021803f0046229c44587cf049a116c31b86f1036e01dc19a87950dc20a540b381e505b60872015c1cf0726038c5a68a27149e000c0328321001a22d41b1836500c218ec56188ab116e0c1c4598079005608c443186c5066201ac5178205007608241d381a115aa06440cf4079916a218c362833100d61a5a033c037116a13d42e48161117e0f8c02982950ee60b041988a0e80530194455802500520afc0af88bf063e049c0968129040e0c74102861f00cd01ae035807905491a5e0018ac3115628bc01d83a715aa23a44538a37117a045408b8a5909fd11d656a8a4686431b5c26942bf865a22da0e7c9810006293a071c0e30006293a0bdcadd14a9038e4c0839315860d7c1888b1d12260d8c1b28ced00c222b458686db162e247412880e313022c340308065115a2c5c48e8913039e22dc1878307116a22cc0f988b104f60a642e786150509038e45b80650c760c3c18388b5115a22cc0f98cc5116e229c561835f0622002c4c08b1d0cce2c3436d83e504f60a6417e80e30d9608e41188c5508b61f3c1ca87bf1162308c3a3846908e9038e45a88ad116607cc45588b7027a331451b8ac31152038c453835f0622002c4c08b1d0cce2c3436d83e504f60a6417e82030f9e09340bd88a70c6e0a643a386050d2e172414283cd064105ee619846905e60be462a8499057e22dc45583450c3e05ec19a42bf82120afa23acc3311ad0c862058226857f308c46b424d914e22b445881090979073e44a8921039e22ac0308065115a26045868b17123a09ec1c9836306ca22dc19f813d057e08cc12642bf915601944c08393057e0b8c4568061161a2c5c48e827b06c60d9409e822b04990afe4c0839300ca244c45681f30642073c561835f0622002c58e8667161a1b6c12883e500c22c5c48e827b05320bf41b1836519da22ac5eb88b7067e2334187813d198a093415f8c5508d20e54611847518661d1c34c8851093124864598307116d225645a830f116d214636a8444872b0424248425194ae269426b8b4c849b22ac01f833502f61424454417b82ce0bf456183e3049a05ec3878ad504261a641d3803b0032007c21185a71151073e455806100ca22b44c08b0d162e247413d83931226080c1b183650c76163445b830f0c5222d4459813d0f72073c5618251111a223c41f88ad046222a444d8a4f0d5628e431b839510a22252128c251123622a20e7c8ab027a0d8c1b2830f116a018413d82fd158622a444d8921057e24ac22d81ce92572b0c4558859147222f45274921923609420e7ca39039d2256020833a84a322ac44a83e305fa2b0c12888630e1e1a6445488e9006e23ec56a8423074e007c01d47b98f7222ca48ec19b032e24d45414393915a2c341318a270726064c5a64913915e) (ReplayFast.packedGroup 6 0xc1c1878a311165044e08988d48acf2a844518566830330ec3508c4d0cba255c0c042af8a620abc62783ef0ddb0f6c0c042a585fa0bcc248418d8d2a0a9203ac2fd0fbe23cc03a418995ce2ba40c4818d03151b5e06f8b0f0db51b4e5ef84d68d8718dc467463f87c618fa35cc82b11590cf60f4865103710a4645481e31089032e45588b1067a032c14846b78a2221ba257c19b02a500f60db803c87fb22b41fe81d30c6e29da18ec2cf095d0abe18e82ae80af152402b88aa8d671b0411a87ba8d630c1c45b46ab87c228f408a8a4c896312c43a188aa8d4f226c04c821514ae085c1288b4d1656182456084ce8d3b05e434085548d2f0f540b08ac2870308441c082f9134d160656a85808d132a842b3868193ce2fca33ac43b0cea0a12243c1d30c6a121a2e9ca3f1022133a2a8c8b309c221d442985b48777174c2a883ba86ef13841bb40519152043c02843d587aa29544fd890300d519c645780ad03c606e2332c8ad0aca260a329c1d3111119161b983668bcf20fc3708275082a179a10aca55103e000a031c21500c623aa2f3c8b110f2179a31fc0590ab50cb621d832c8c5f10540da87c905c511b6455885508d917ce321861287870f0c323459b8212166a0f0c1cb03c226e2236c3c308d917be17e87df019d0e8602c83a08bbb1a143e486f2881b115420645cd8ca217322ebc8ad082e21e435345c987961f3c376435185fa0bcc2cb417d86a205f22dbcb2b042d16260f980248007000c52a89fb12062a9204dc09b095516062198add13f605845618aa483830704458456f899e28fc2b68ac283831a1443c81c10979052e332814a88831344269866701be110201dc5df0075026621980988acf30344fe4561981a28222aacc0d0d3914be6058a0881a725e4069452b92f22fe228cc8cd01a5135e4668bf8874b0e9458d44d5874a2c72005c3a500150c461888b1a89a70c4458e44d18622002a1ebc6ab07ad0f8635583e0899f1aac58c43d5936e0f521f5c9b707d5000e00183d4899321ec453413d827a22da13dc65704f5131e3c888ac89431af425042ff93da22ba0c2c2ff03090fde26888ac879f12ac45c42e385c622c21d3c235116d05fe0bf88b684e709cc45a4393860e22da030c061115d0bb612c82ec869f1ca4453422183ce0882195c87512150b7e3c188b6816f02dc28c426386fe0fda044c089115d07de074832a838707dc45340ff85be03fa0b1c7f9099d04d635983ce81d71adc075401d82c600745a68b0d162e070c09a831083870e4c58e89a313c6295a0b1c163003a11da0b1c9810006293a09ac35f08ee2b0a00ec01d012622a200ec13515820d7c18888ab003a05841c98a4f00061cbc1d3826302c5007645488b7026a2b041af8311001622ac20e8b0d1636199c00e87f1117100764db801d162e1b6c0b189351172112445a84a9116209944b44135838622dc09a8ad5074a22e445489ad069e293c00183eb02c22c740a284d302c5130e45b886312b9070e0e18003149d070e45b813515aa0e9445c898107262c7458686db02c6134c4d688a8826b22e445b8135033612ac20e88a8826b04d40e381c303c622a2189cb4d136e0fac18888a9149e0d9444d87490726268c2c38a57074e1aac1898ac289771444435852e89031ae423ac745071111b645586350ca50406179810088cf2c343f4414b8cce052a0bac1c702e908261048b4f07262c744d18a57161a1b6a220ca571345052e0a589a28867000c1f543a7963a2c644f140df9646159447f4071821a01c406f439380162c7433343659152293c44d8098869f2c8c00586690cce15945878b1a869715242b343498faa0f0423d4171869e05c219ccbeb17e62362196c7cf08b61dd2191c52b115504f61a2813c861b218c18643218866231442d871883ff07fc45842ab8806077401f41ff855607fa18fc8150c5d0c76298855485ef218c41a42ed85a61de2173c433092a1c62171c87909750b6e458825b0b110b56619886483fb22ac0fe83450edd0b0618788b8857f16dc4a185ae855f308c458853110cd0a9641b870e836f229c1e581b6852b24a445a428d928e22e2145c8b904d20d9a13dc28509aa13ba139c4f50e11003e0078013095622e2126c9b7130109163ea864484631a042f9878b056222c2117c67b05090876201841910c60f6439d420f99263264191420986220fac4db40a7825a0a8a00ac0150026029a103c4f512b90816453845b11e107de449848083b322cc26c873c839f099425541bf915602e40518855078618fa0d8c1d30c6a06fa0d0c2f7015a0984163419f915a190c261419186ca0d84146418d831a08ba0c0c90f0bad05fe1a5833882eb0504236413d827a0cd20b7c3970811058656a856d02f5052e36d8a56828b2c3436d413b919222d2018c1d914dd00b6016803102c104de37783e0825b22e445b8315062e02bc454412987060d9a00bc0170dad049634c88630b0103fe0e4834905d9038e12d827b072e1ffa069c6710d12279c5fb40cf86fa245a066cb0d0db5030645a8885155a1762048c0830fd61b8a03cc25b128e12f200bc2f90102083c00b406b936e0e9a033c637082e21e4099403b8bba133401d406188b617ba02dc8c70721013622d87df10b100fe201803b939a21b2002c005116a0c3c45b40259162042425e40238302))))) (q (q (q (ReplayFast.packedGroup 6 0x5404d85cf0f21026e30a83e313b212a4455809b05520d5a04dca7505fa12443a08790802b0f641dc88b5012e185400a85cf0f21005645383b9012e005404d8beb116a33b42398a3907d6134459185650cd2127465283e30ff6324c25488ab158621241ea84d301be22a4527811b113618243f886a7169a0f942b88113114e180c45582a90955044e34d862b18aa05e466285f707822f8204dc6b5116a1f24342854906961c3437e87051156026c342854911561f2435a86fd135e1c14385858700da12443a5874d07361fac46586f3067e0e1204dc5cf11961bc407d8717062a0c5c0f0813a80db096c02b82d30135005604b83b9116a0054098811d0a661f7c0364015914e0ee404b8015116a221434c85330b0e1a1443c87c90e72115c3ef85e707fe1e0417a84ed0226120c37d871701f601b634c86850f921ad437a86f10e32215416f88aa802b14cc13088b507c61fec25488ab055222a4255806d002907862c3868510f218bc0f088a90dc6246c19e41bf826204740df88cb0dd106fe4658641138504863e4848c812f0a8c455863510aa138409081bf012e22c41dc88b504b60dfc4ec86450b6a19ec4dd863b0c8a07d2151c8b1012e16e461988490546315461183b914720fac45382cb11520d9452a84d30b7b18245a6826513b211a46768b0d09561b6c0a5841d14ae331446b45b987721b122d7c54b057d025e2dc83d90b0e22c41dc88b5012e2b0c31a885509c2096c3fd863b0a1e00441b387eb0706140a04bcced060e324c18b8315116216bc12d8a3907d60f5426980df09a215945918669054631541dc88b5093a329445388a9149e226c30486030df2141435384cf169a08ac1f28cc5012d16e6455863510aa138431345af87721b122abc6030a090eee2c384270bbe0eea287c3730b6a132c3c788228483155c2a9855904820302242cb2307c211dc5614357801e0c541ab42a3914e22c4169826111521d4c301823d0955026e11a809b05451196398832b089d0ee644b88b6871f0a5c1dc8736855b21e434287d30f921ce4232877d04a9051e11a814683eb16f412781f4855308f436c429380460c3c45b41eb8e722a220b1c2450cf2114a05dc023061e22da011c45b1172152c2c385570c6e16bc011829303d622cc45480bb05e61f5436183e3015a058c4064293860e22da05dc29311661ae42c385570c6e0aa4011829311661f5436188b50dc2080c25488ab1152161c45b83e303c602ec3c583948553152c2d74293860e22da144c1090ce907ae45c81ea847f12ac36586d883d708fc2ab863707c622a40f585870a960e3a11fc23f00461ad445b87d5116a0f8c53a82fd0f7e1d0439f83070f2222ca11fc0230faa22dc36188b511520c1c04285331066105c31b88b30b722a5c101809f072a009448c82fd1401080e45987f903b1040608088a8834f0e4c45c41638106058a011c8b908b6008a0c8c8b50662004419f878682c7155c2c388b50dc61fac431863b0661047e2c385df0bf60d3a011c63b0aae22c431b8587106a20dc45488b70dca1ad43e78163023e04c41e381a7018e12141708047083a0d1403981d10956180c1b0819105120aa41568203047e1bd419a88550045058e2ab88b5052618dc2c38835116e0c5418b816310c622d20b1c3310fd61b8c0418851129e058c1f18557052622dc2c388b10c6e20d441b850f062e0c5445480af0c3e172a287c54b0b5d058e42983310fd622a435a87cf0b0e22d431b83e3015e203435c852506761d6425386f70d2a102c31081630a1e0a12429c54b0b5d214631b8169140d20de31b8612906b22dc18388b290632a1c33242938b0e20d4454883111660dfc458825b116a155c31b855307be152c43183d90b5e064c31d86090c8a03bc14989e0906b20c431b8613116520c618388b683d722a417981ea90572b7410a4781910a1e02345c6370d151c660b383590e31204e4e182df007d201e446888f0f9e116c032468b8ea21a2a3ffc2650a0907ae45481eb108d1fc6267881f147d1e461ef893c87830f0412e45c18b8222da3c5c7070e02116c3e586c3060e1e4445945cb91de096c2c388b50c760c543c584ab072e03cc22587810276020c1c1829f0b9609fc1b347918c7614923c5c6370c760cc40b4829688fb22d431b83310a4a1fac34a847d0c2d073e20e81ce8f13159410b46279156150441843578f12189c25541f1942607c41ab478388220d3c0eb833a8ef3292c2b0450f8f9e03ec28789b48e530fcc54a45678c56159a393cbdf0b7d171e51f8a868b8b2c5c2db45c3823e1ca2292c6b902750486090811d0a4917061ac881283f722ac4bd804703f516fe295868884a71c5c33d85be83b7076c12943c1961a28f2167c22d059e1b420afc5c70b861392089c5c50b82139205ec30f116d02ee459868510f222a445b8139082e18dc1e080850e4e044c40d80fd116a02f405d84a902be03642cf476f860e22da3a4c28d0f7e09a445c41138f96116c31b811304091b0e08f811d0d851a2e270868a834f047c0d3474590aa17223a1c6a1189a19744ab88868e770c3c45c472f89be16f2394c11d07f1194e31d844c852722cc45a841108161b8438b88db0b790806458820106da0a4a2d0c40b06750e16456887906760e1432985a08e132b0c1ea45d395aa160446885d28ddf) (q (ReplayFast.packedGroup 6 0xa645b813911720e4c45985391482153432884f5114e18dc465820303e60fac26884d30cce2f5c1ee87cf06b2116c06f811f14ae14641208c2308be0a7445b823518aa22e44658bd7072633b45868b170ae21c9c014429d803614b44e182970c761f7437f844c8483229c3e7841710f2027c34289ff0926259211fc8a708b6161c4d5422f914e116c21487cf016e102c11783aa840722cc45388b1097a105c101809e841f30cc107421587062412107c66103ca30ea100cc330d461a7c61d846918421c9a0f2c52f0d0215820f0ca65098a298a0b1c7d502c627fa0c0c0d3012e117c0c041bf8806273c14b415d9866309c33085a4812f2fac315809682630a7c2b1410188321c5417e829c81fb13140e140cb97c22fcc46c40b588e6281204bc473154101b600a88b88067324c6198469151d00a66498c3308d230ec3a1401b938611e431d8010802b229c00d82cb002a206c3624015802a293c51c88a707d60d9410a84d300362c3436d82511152065c0148033184622c40c98b4d02960f8c619810108d2315440d805d998a22dc676862911ad00ce24488b50c2a229c00d83e3020229d417e84910e821e42014c8b7083a12aa00dc06d016a006c45a88850aa61564440877109c9006e02e8bd7002a293c51c88a707d60d9410a84d301be09440198c23003622dc45481df00521c9c268866707ca146422f88b1016a0e4c6498cc51866096c234869f1876051c6268c5512ae0f6c6768a8c80db22ac31a84e110aa189a014c8b7062a00a2019c0b5003622dc09c801506b2163404b8241114e005402e801b116e152400280b5116a33b43e4813906b2025c019806d03e61c2c1ef8394806722a417c8a3907d6293c4538365042a134c06f84d10cce09441f28bd70a322f7c295869d0d0a21e445a88b702720e4c1ac8cc507c6308439380cb18aa08d4134835b138618ec1b1823f0f1a00cc3f782a081af2f5c32585070ac1032e6198c3b0d4a22d4649865d151a255c62685411482126a05ac30f116d017645b801b114e0054454841d119622ac23b8045916e066c255401b8036206c362401b8036138431a804510aa189a022c01b114e005445488b707c6011404a82a90eee0bcc13486b5016a22c444c823b072e11da022c01b14720fac52788a706ca085426980df09a2199c00a825107ca315402280cb186628e41f58a4f114e0d9410a84d301be1344333801504a20f945f58c5508e61a6c454801b008a308c22f88b108d21a7c45b8cc5083a02f4676805d192619745468957189a30ec550862b062a00a2065c81b1866308c4588469116e3314676830711ad02d627086350b1a1f24342892d1029017618388b6808b22dc05e88b50c2a11fc27086350b1a13f414283d30632165200dc01b0d6a011423a80b48037006c5f58015149e28e445383eb06ca085426980df04a2001431584d10cce0f9406988ab1586159459188a91136331445b858d07c630cc239817901960254154877705e609a45eb8bdf17e6292c2b08c3b0d4a198406b8015116e22a445380cb0eee0bcc04a88ab01fa1854342854b07be03740f98ab500b903f624488b481af22c4611886508d222641f7823b07e20e5c5868b4d07c20974045852307ce035c1f180fd03d216ba06bcced07d9032e5f58015149e28e445383eb06ca085426980df04a2001431584d10cce0f94069847302f230cc62a813118aa00545278a39114e0fac1b2821509a6037c128800509a2199c1f280d3003622dc662887901961274676881b194a06fc5f58a4f1472229c1f58365042a134c06f8251000a18ac268866707ca034c23981791586159459188a91136331458683e101ae06b45a6825d17c217dc3b78c9281af22dc4558345114e011c0ae80d9097201cc06b802f065106fe0788307192504c64588c2308d22a8434f8c3b189a255c1f88ced0ede221a065c81b1169006e00d86b5008a11d405ac42d0f21011640d88b480372fac00a8a4f1472229c1f58365042a134c06f8251000a18ac268866707ca034c0e9847302f222dc45581391586159459188a9113633141f18c33003602543bb82a905e609a45eb8bdf17e6292c2b08c3b0d4a1984022801503a622dc45488a700361ddc17980950d0a02d430a854b0bea0f7c02e40459162308c16a846905a6226402283ef019608ec1f88c93072e2c344878b4d07c20974045852307ce33b4107405d91ce1f2443c82690d6a163408482850b9e0ad4207826b11321b2c02e8687063d02d624488b4803730cc5f58015149e28e445383eb06ca085426980df04a2001431584d10cce0f9406981d308e605e445b88ab0272331462a801b07be18cc0df854b016a223c2fa881b0c720e5438087db0e0e113c31d81e4803722c4611846915421a7c61d8c4d12ae0fc405e88ab19da04c45468a4b0036228205ac6b50bea206c30a88e7016a1c043ed87070fca119431d81e4837f206c45a41838f9a0caa098cced05aa252c22e813107d9006e458825b05c2011c1a382010036060a0bec421080e16c2098c305041d04be26980cd04a1047612d842311f104364ab8ced064d03f6454820d01fa04341fd812f02f9044e45b82250b81023e2558317011e01bc07b409b80d219b44fb405b88d23314676805a802b22dc00a40978d0a1f240df4015812e0ee445a8615114e) (ReplayFast.packedGroup 6 0x94462a80d3047d04a6561835f149e000c26988b9003a22dc58686db060e22cc676863b029e229c35c8079028e0dcc43c816d02ce0d640ae8beb198a27540b2812882db22dc45c83071166051c4a488a70f9e00742c388b5006618ec0b686210bea164c35a80c710c611f20b6c8b70c7622d445c8307115622cc4538079028e0dcc43c8cc50f9e1ae4561835f149e000c2698b0d0db633b435a80c70dc205b445b83071166007418a831711521ae405781e3024622d431d814f074213d41f4808309061acc42c838310261914328819c82db2fac0b283670706218c5034165916211a46198c2315860d7c26884d30cce2f5c33784730d36117c34f800504a218ac35d4147914e22dc45c83071166007435c86370b0e22d40a784cb02ba22e42c388a70c6e22dc18388b3003a22ac26586b9024600cc0a3415d8f9e0c1c459863b065e064435a80c7052d051e18388a70f9e22cc0a386b5018e218c0df4147914e1f3c18a8317115202bc0f183070c76053c14883a100b201f41e782331116270c07e838e82231c444b68714821f1ae422d885507961f3c2e4872511220a14205855f02da18f2078c0530c3d01b603e83a08047008c03640e78d1e1c741cd40c597ae2fac23981d4812b1f242a3401d88ee007203fcbdf11e9007645b88b9061e007202dc88d030500e61a181d0806702ec036402991661a1443c89c300360b14389401d80723154561835f149e000c26988a9194a22d426888b7115633b445c8029169a30cc2b2807f1162308c23480951166324c24e8cc5003a3314561835f149e000c26988ab19da232c1658bd70882037c52b851908be00cc3938571161a2c5a00ec05b003a2c3458b86db14ae06042b880050b79025645c8307116d01fe03f88b5012a0374459409592ce22da03fcb4d15860d7c527800309a600a445c88b7115201fc01c8b0d0db6295c58b8cc5012a22cc45a81130c2a2fac43c849d1926107400e856518aa226c6528ced0f9211cc342869b03e6031434982b50955031651c806d07ae0314454808106fe22cc0f984c30d6a22dc20e87f30c7612ac0e7826d0f860ad40988757050a1fbc4c587e2818b260c242862b04ba2f840624095916e0c1c45c407f80723154561835f09a2293c00184d30cce00a4454889b194a22d4455884919da2d345eb87c907ba01fc5f584730d3602544598c93093a331407388b503e6218c30a86b50046019c06380eb0d2606fc084826a81cf28e408d84cf13c6295c10180f0812b22dc18388b880ff2b0c527800300522d3416581a700fe22340738571161a2c5a03fc1a719262d34561835f09a2293c00184d30cce2f5c1ee80290596037c52b85191152161c01c8c55113633b403f857117be14ac34e82010cba33145468957041e192c4d58a390129039e66288b30d0a324c5a68ac306be1344527800309a6199c5eb83dd00520b2c06f8a570a3222a43e485870aca00e462a889b116a33b45ef852b0d3a080432e8a8d12ae083c325825d03e62c342428a390c6e105c03386b90cfe0cec28f85e10bb61ad4122839501ce21b2064ca390285031623988f5186605e4297820f1876255c35186ec812b2d342b2825d161a121203fc003099e26ac51c4039916a22dc0148241116612746498cc5115222e43bb8bd705e602541348ac306be293c00184d3194a13446768b4d0aca051c45b8241116621e445c86850b0e22d401c86c1046a01fc062845b08de11c43d2861500da1c5c14284190f8607642fa84f3080617c412940c5916e00a412088b3115222e43bb8565116a12746498cc5169a2b0c1af84d1149e000c269866717ae0f7444d8ca519da30cc11a807f17d6037c239869b14ae26fc0bc80c5116e22a445c80290eee08d42398b4d15860d7c2688a4f0006134c3338bd707ba2fac34d807f01be295c4df817904761b0412088b310f21f242c3856519263314455889b116a04e46768c3308d21a7c5868b170ae22f7c47a820f07b62a341f786cd011609742428a390c6e008c1fe8857018e06fc2a68aae818b30845508c3b0d4603142c384bd0f5a26aa062ca39099e15c45ef88f5184e0abc045825d161a121201cc8b7115200a43bb87c9012a0bcc0b2826911560c9409c88990ea6193416c82cd02ba0cfc255807d0072043c08880c9018a0dd445f88de82bb22cc30a86b510f21a142c382c511da02cc3d6864e828f22c4611814708d222645f58473118e0572129c60d035d090618388b8847f33140784169916621e434186e10981016e45a88b3093a324c5eb8ca518662fac239805a805300a445a881b117100a601488b8816f02dc2144029847e22cc0f9802910c6229c22d86370b0e19fc2ce851f0a9614e45208241116614e4520854b10c6229c22d86370f9e1ad44ff8169037d0906453841108160a1435e86950e1e1c543cd87930f2a19da11fc307116d02de453840b082222cc22d85eb10aa02dc11f871701ca163c28b801105ca2634345423f91661384453845b10aa02dc40382530509086645984e107461eec10c87db0aa21aa413c875482bb30cc4f1866714ae0f9434d845f137e2a8461d86a302ba0e445258c5517e601fc5544203961a20c2014c477114e22ac45c823f072622cc4038ac307aa2d3433f88a90a9a13d445c88a70c6e0e4c101825b00520e0437582130ca5))) (q (ReplayFast.packedGroup 6 0x8fa122ca4f07c107664588c2308d20762036c8a903c6029403642438622058a120c23b04b908fe16482c684772b544558ac300d6080a117c1790d3a095c44f422987b6099c011c8b5194a008a101ca3d1022080a111c35d0585032e0658c268433218c27a843484170f7c4394117822e05c2104c68510aa110a046c8b509ea218c32888b906ce0e0c41d8695128a18ec0464203946e229c1018a3c840b09641674203904a0f8435580f509fd07564048a95012d02d65f580b483a30f6421a41bd87b215ea0ddc3eb0d2d05161a0827a82730e9406f40d5818a2022068c315062e22bc25681ba818303044c140c386d60d9a047c20307a9008e35f849d03a9000e001801511521db4455802309520c1c45b40518c562f7c1008bf30cba292c356820f03a1008e45a830f116d000e45b8015115e22a404981e3100a066c0a781bd000622a40f18093108a030c04784aa800722dc00183071165000e527801511521db45608003116e22bc04988050056308c21984d3029e051412880970412034c22f88b108d21a8412d820b093a22ac27081e3087a1594200819b164616340de81d3161a2d3c42a8023198a0c3c652805106da04e46498585147a0812028c015115e22a43b688b1116e078c049814f037a074c402843d0802066c105830f194a331401188ab10aa293c56080030056308c21984d3028a094404b820901a6117c23486a104b6014424e856516462c3444d8b4f060e324c10283e1147a28e400f80d10e6a0352105c8b7061e22d2011cac1004508164588469184609745f08339184e26c41ed86ad02ba0f140a38501197a1afc4ab867d18aa14c416987530452022a06ac0d501a216b427c41d58d5a075200ac8b9002a22cc18388b68407207c0bd41ed828e0ba203fc003103e01fa0ecc69f1542197440486ad12ae160a086c69f1012197408641d582ba32f40ea83c483a305744ab81d107890756280814683a31fd40a34191993206420e7cbeb08e61a6a0d3c45d0d5d067648786ae8323243c6574183987a313a0c0cc3b0d4505b661d8c4e82cb1344334400b801619a20b1c4d10ccd057667686c682a333b432d414799da114202ec05d116504e61b6850e8263058c4534101905a0402094c8f90261048e31d86ee81ef18d425d400d801a03da090c0a308d9044e18988ae817f02fc07284ee821f0afc45740fd8e82103206dc8a5116d030604c83d6817712c43b940b78ace025a04cc3d5099d005600a88b680ff026452a407b8fa6095203cc3b51375015e5eb807e8047184c08d4015915222e400e8079002a01ec43c80b70d0a0c9418780230956099445a83070c761f0c05d82b502721f7c060835900ae1ad44e182ac81831a6443c842b02ce270c1948243055902ee18788b50d8208d43ef84190e4609d409040b7917222ac42a807b0d0a138443c863b060e129203dc01500f20bb4458405d8e46010409484110675005645480b700f2005402e834b06b208d400e88b900f6122445c407b916a22141dd80570f921ad4014405780ae0c5c1114015917202dc03d801d01760054342848910f21ce43e4877d110a115c1a980c108e2290438b81ec817719cc45a40b780f222c405b88a9046a1ea445c40b7803a02dc3ef88b9002a122c00e40b791720c3c45a407b80f2007445c87990f5a1ec403d80b7115208d41ac87a91162036c1a58113034e00a205bc01d11720054472407b91720c3c45a40158176005203cc8b7003a03f403c88e5021e12040f988e7117202dc45481df00b20c5418b84ab0ffe246c15a88b100f61ce417e8336821f007407e848103e6239c45c8447085a22044428757050a109c51182970dc21a4448840fd916a0c3c45c403f8f9e00fa03cc079117103063ef86b50bd902de455863509c2191c1ce851107920c8c29d85430a7a22e400e8587017a0302047c05902a208e428440798526005202ec3071171014e59185650b6d012645387cb040900ce45383c701f9007645b801d061e22e200ec049116e22e418388b30246138431a8587062a0c5c00e88a900f218ec45a88b711720c1c091801d116600cc02488a900a6017203cc41d01c60e5c4588879011d0176453845b1166138431a88550952249c21480b70a4e139c3e786b500f222c4105840b0ea20b3c419821880a7048c45b88b9003a012418a8317115202bc0788147072e097c0398428809322e409188b5116e0c1c25488b104b611a461188b3003a00cc28d822f17ae18d42c38565062a0c5c6768c331152293c44d80e308662c3414c84d10622199c0248a4f0866134445c88b7060e22cc00e88b50066048c28d822f11522c341888667062e12a4458831501c60a642348c2317ae161c2b28c33135a0d3447481df1646037c62a86c10cde043c02e8a390d4d01265608003028a2c5c33780490d6a33140878a3907ae085c46b8c5505a608f43a94049862e22c418a80e300a60c1c459814f047214240248646828f03c4346412991661b8439784028247007445b88ab0246161c45a88b9060e22cc18a83170c76053c45481e3015e04a40788abb072e097c45380730c6e0cec45386370f9e089c4ff86e700221faa094cac306be1344527800309a6199c45c801d115622dc18a88a9161a1b6c45a8307116612746498ced194a2f5c33781290d1a182419281df000a) (q (ReplayFast.packedGroup 6 0x308c03d88b5194a1fec22f80531166324c4df849d03b104c644284f50ca21762073c8630d3207dc0f980eb043a0a5c09880e70fee1c5c3b0875d1376114c3eb413190c61a640fb821d0dc20a5c47b875f01cd045664982591165027e04f8307116d027e35a809f1162229c0288939115a22cc45b889701d61f3c063808d06e60392082cb0d0db5039645a88630b0e13d442b86b90c76129a04fc6b5115a01444538939116e018445388ad0c6e105c4598897116a07cc09880eb1152027c0468283050e1b44491823d0955027e0758588811b225c230808c80a3014418388b680a322b445388b3055a22a44578051150a02a405289f7116d0146014809f18aa324c4598b4f17d622b46628b0d00a20c3c45b4051916a329424e86c508e62f5c2b283eb164605941ee869b0622037c52b89bf02f2229c619805103b215c41048709162d029e0e988b1097a105c082873f0212195c181409f916622b445382ad013e272c454409f916e027c4588b0d014e0fac1888cc51846324c4598b4f005211cc5f588ad17ae2c8c2b2816507ba1a6c22f80e5112e22da072c0df14ae0314149857100ae309c14e83db00461b14619846910bd029e58b88a9143a06ea04fc0a7005222cc036809f0d89029e4e588a8813f0c3c45b406d914e22cc10488b7198a22bc44b8c3308e62fac5a78bd707d62b0c1ea84d302c60f7434d86d714ae26fc0bc88ad0aca2c8c0a08c93116622a45278671161a2c5c11d857104ba2f7c02b8201011608a2014c06d115a027c04288a7014e039408a802906fe29f208ac52d116a01b44598685115a21e4053809f010a229c31b87d5082e089c22d863b03e60f1c4d587c30b22045445380850e7e286a08ac41305120a5a072c45b1356286c2c880e4814f26cc03688ad013e045403688b3115a027c04288a7014e00a208ac8a7010a22dc20b87d50c6e116c4ff822711661a1443c8897116a07cc49281090c761b24209878c814f0dfc134828b116e11241d388b5014e0a0c2c4409f915a027c45382ad11660c1c45b409f916e00a418b831513a622a2014c029136622ca03dca370376229c2e98a3f14ca298c08a84bf149900a6456806d114e1f5420b80290e7221e445b809f00da00a439c8685114e22b443c865f127622dc20b87fb04421fec34288790faa116c3d988af0f4e07740a6863b00f508863d088ab0a5a018445a814109020a84454866b03ba0d242d4409f874624ec324845b08b222bc15681410b6612e426c84b5061e22d2014c06d115a027c01488b7114e225c45a8061044218dc04281f3025a2494360843b058a22a2110c8a7115a01b445b8029013e1e844558061028221e420b88a90cd6074c1a484b909b21ad4492409f8052315461988b7115a01b443c8b2307d615940b288a7082e2f5c324845b08b222bc5a788a9149e0f7440281bb055a134c36b814114ae2c342eb85b30a322c5c11d84b90ae2097426c8bdf0c960094295869d041e11a43fd869f12ae225c64983f1198a008a014c8b700da22b4453823500521e844558061028205fc04f88ad114e00a43d088ab028209a411a88a90da202b4018823f05a20a0c1ba836683bb22ac0a08235005e270a04fc141115a21e44538417097a0c5c18a89550b6612e426c809e805309a444b88b5046a0bbc34287d5082e192422d87b30f5e0b1c45788a90f4e1eac4b0828311561fec01783670f8e05040148383040e06d44b5406d916e088445b806d114e22b415681dd062e0c544e988a88443276445941dd915a229c45888b700da0b0412d837f0c8a18ec45a86370f9e161c27a86b909961ad430c80c7094d030e0ee88a680db22dc03687fb116501b635a88a7115a22c445b82af01861fec6498c2316460fac2b2816517ae2d3c1ee88a9161a0c4406f8a570a32117c5278c5500da192422c8455100a06ec58b857117be1c9c149865d08d2225c45a8ca5093a1c5c6628023021a255c619829d0902309c13d8241126d01b645388ad116222dc15780c30ff6324c6118b2307d615940b28bd7169e0f744548b0d0622037c52b851908be22bc3e78c550eea30cc2348897116a329424e8cc5021a1c9c2b88b170376201403680a9079d030e45688a7055e116c31b87cf116e22c40308631025a14744d988b306560b0c12d80c3112e081c11c853f116a22a41e7825f056a01f43ab821b059609fa061c8b1114e22b4157845b0c6e18c428e82c304b61f3c030858703f222ac4d988b3065622dc258812d091e05fc45a84f5115200c417c863b058a25043ab867b04360b2c1b380c30c8a0da4180822109ea19442c3857f1186020c16e85cd11061e7a13fc36704fe23e2165c8a7070620ec488886100c90b1645387cf056a0a7c255805511150b0e49d832c857f19746138023053a255a0eec3c70fba1e540ee42af916e08d44588261115a229c3fd88b3055a22a40308141015a06840bf8031047e0b441ba836706d2230c110c35504410186457865100c10ab62f988aa855302ec09142a386d21e34461835513850a8631b845b03e610b4318851f09690a7e453840b087d0396072873f12810a7623489b0852711a43504259901219f412c4291916e0504018817f06e909e6426860e84eb185417b4229841e08a212cc3db0045095645780af1005094e26b868881fb020c07e423f85d6) (ReplayFast.packedGroup 6 0x18dc22d89ff0b3210a401481b30b1a22cc43c88b71172066c0cc848f086e08cc45a801b032600ba010c029115e00840c988b88043008445c89b3091e1b1445940218156210c45381e1169e22b451b83eb005222e4586831101be295c0198055116a26cc254800517ae2f7c2958b230aca05941ee85190d3a08045618c931166331461988a9149e0f8412e864b041e0f6c053863b17ae00a445c8033115a015445a88af136612a40028bdf169e28dc1f58b0d0622037c52b852b0aca2b0c45380ab03c22c8c3ea8417149e0f8412e80d7115205941ee85190d3a22cc24e8685116e05040cc819b046605fc6498cc5194a30cc234810d18aa008410a845506f5029e4578b0d115a15945918b4f17ae28dc45380a70046255c1338c55071602b424b8ad4815718ec01988ad114e105c45788b9136622cc43c80290b1a1c8424d8b4f07d62c3418880df14ae015445a84a9000a2f5c5ef852b164615940b283dd0a321a7410086850332066c45b8233198a30cc0708033115a229c20b88af117226cc459887900521634390849b169e0fac586831101be295c02a88b5095200145eb8bdf0a562c8c2b2816507ba146434e849d0d0a22dc0a08199033608cc0bf8c93198a329461988a9149e02ac12e80d7021a315410a802102d21d0422a840481c330842df8115186e293c61382b901572b0c4598a37114e08ec1f081dd107a13fa010c25b11661a1443c84a9115e050410a81a1015a13ec2d4827d05920b44417802106ea23ea02ac48f117100de20b88790e4207aa019c8b7006600dc4558477115900de01b8033117222bc45388ad0cfe24ec28f851d0eae0e4c3a3843b11660e2418788b4806f22e418388b9115a00cc457801d114e00a422d852d194a22d445884691866308c5a68bd707d606ec269816307ba041452b851908be1a7c4548cc51166324c24e81f3099200143938115021a30dc62a8c27115a22bc00e802905f22d3401b8017034602ac02a8846806f2f5c01488b3114e116c456852d116a07cc264800517be24dc2b2825d15aa2b0c0358b23149e2c341014033917226cc459803311720c3c362403391720c1c45388ad11660ab40a08c93116622e4458825b0052229c3e7846918662f5c1f58b0d048622b40c9831101be19bc2b28199033608cc5918c23044e1274662817f091e3294454863b06c60c5425580af0532293c081816706b20d540dd82510a32117c34f803308b611545a7802b105e2f7c393810d022a315461b81a10f5e309c168893701c2097447d81ab047500ce45680290332066c11984ab062a02bc453805511160d8c17c82070282096c3e781c3006e194420d8463105e072401984bf01c223ec091403783320c54057819b04660504255803706c618ec45981930b1a05ac198811c8207293c4538055111600dc28982f90052123c66288b108d230cc5eb83eb161a090c45681930622037c33785651646308c19a801b02b6055c0ac8ac3000a0934573841b17be094429582530a3208bc34f8115186e309c49b810308b62d3c24b82408207293c4568029032615945918b0d0b1a28dc45381c3023a078401982f102062b520d5c8e104f504763f586e3010606ac1d8811c844f14b445a4221986611a44044215805e270a04fc8b11846027a0f4c8a7078e20640b5861d0385045e42a867b09ed00a601488b881cb293c4548019022d030604c8b2a811b096c1b9836f08c20e0c2c386510f7900a60148307116d01b645387cf078e03040614029915a01b445988a7005222dc18788b503d21f3c31b89430d6a030c12d80eb011a0dcc07241f990c6100c10e81bf052e2674380823083ef22d4328811f116607a445387cf00ca07cc31b8417010a21e434288f10b3204244ff83010b761b2424c84f1052e09c415889c7042a1e7a0f4c8a7116202142c441dd86b21092032c065114d07663d887a3043906de45a86e1052a11341c1898681830a7c21d406d916e0c1c03688ad114e0ab4459406d80da0c1c45b406d916e22a4457806d150a02a405284aa80db22cc03686c5061e22da036cb4f17ae0fac45b88a9161a090c1ee88ad0622037c52b8519114e22bc0a0866b1166029c2b28b23192630cc1878469116a329424e8a4f198a07640dd8b170ae22f7c295869d03ba229c45688af116e050401488a90cd622cc053846918662d3c5eb83eb161a090c1ee831101be295c28c81d903762c5c2b88bdf0a561a7434f8cc5149e0c3c2b28b230392074c3e787b50f62030c0db88ad1166229c3e788af116e050401488a90cd6074c3da87b101861eb405381c910f21a140368413018106de6118727022a30dc6138057126e030412e81b70475077662a810d0e4e035c611825d0bae08ea0ecc8b7115e22a440280a9014a12aa060c0ad04b608d411f8235028205fc1308897116a1fec018829106ce191431d82a2813f0a4c15f407b961a23f2029c8310ada178c56180c080a3109c2ef893e809b06e40f482188053229c0288029013e01345eb88ad17d611cc619801d08b6245452780eb00a60dfc48f802917d611cc5eb88ad00a2229c04f804d003a22cc35a87cf149e116c0638c33122a03ac029837f116e0d9c1b9889701c9014e1f581bb09a6058c56a88a708b6315431b80df0b0e18c40fc866f116e331428e88ab15861a6c2cd806b112e)))) (q (q (ReplayFast.packedGroup 6 0x41c62a865d0d5a02141e28147013e1afc4ab8809012e308c3e5841710f2285208ec8a7116e22b44b388b3015a218c27a801b11560d141b782c1099618ec08b40a5916e029408683071165029645b88ab115e22a454280a5015212aa08bc4a707b205ac0de855d03f605cc20586630201045645b88af11522a1405280a913ed04364568587116202b44538a1310f200a4263874105ed041e45b801b001e0c72081c0310afd023e04784d4815702ac26a40eb81d6157207ec84f01e7171c33240f1986611a406b40098fc20022003cb0d000d03ae0a483f881cf22bc0cd80a5037103863ef812481af11cc03340c397d628ec06140cd8b161682065c18d052d031e5f580ca814f027c05381ec818711cc3bc40bf88e6015a05ac95707e21ab404280b5078902e60038a32816b1afc04f8146815b22d445c830f116d001e0c2817117c2001a047c3eb011e06ea055c581086620aa053ccbd02a1027e65e841e81332f842954085998a057203fccc50a1501b622f818080cf05e434f40658aaa1a7a02ec09913c5015e5258c2880ab017445640538a2a02d2012c02500a500ee2c38130802700ec456400d8026003201fc0b902410096012856e807b0f940e740378296073a019cae9003e14d41be85ef019e108c17c88fb0e1d00a645888790e7e0aca012c07f0375008e05480f0803722dc01280230d3222e400d80f301da218c2758122804722dc45c830f1169006e45b86b5115a008c01988a7003600940148629116618dc2c6803701ce104419d81d708b60d3a01bc30f117100ce45b88b9061e22d2012c8a7115a009415688b30a6e22e2012c8ad114e2f5c014801b004622e41f5801d03760094097847309a6058c066866f0a322fac4df81790d6e001402b820117be079401988b3060e22da019cc3300ce308c6138c37116e18a403388b108d230cc0198cc5022900ce18788b6804b22e44568023114e18dc0148025006e20cc22d8033120e1b744f8888d116e00f400d86b5114e008c22d87cf115a03ac31b80290b1a162403280c304b61e0c0fc403d8c5222ca019c8a7004600dc45b88b9004a20cc0198307116500ce00d88ad00461ad4453845b0ca2047c10e87db080613d43e7886301d618dc2c4805b00ca030c019825b052e2134347879f107608c4041872a806f00f401488b9006e064c01288a7115a008c31b801b0052163422d859d0f06076201ec8b312ce22da01bc03711661ac445c4037915a008c01b8025114e03ac2c44037806e22cc35888b8806f00f40128037115a008c01281f3116e13d4453802910c618dc2c6830b007601b418484a6806f008c328801b115a229c22d811f006d00f645c830f116d00de0ec8060804b22e445a830f116d008e45c8023004a13a445b80f301da00dc34c8863024500de45c88b7061e22d2011c8b900460c1c45b4023804a00a4456858d114e22cc01186b5006d008e35a8c230046006c5a788ad005222bc45c819307d62c3418880df14ae031466288b7004a229c4598c9308e62fac5eb824307ba1a6c4df81791152100c0cc819b0f9e1d141558005061e0c542558057116a027c057860511161b2c62a40378faa031c01b4023803611cc5f58b4f17ae0fac457802911722c3412183dd0d3622b40c9831101be295c4df8179004a229c45981c1018a324c2b28b230b1a03a407a803b020e13fc3218ac3000a015c6138023011600f412e402385260a741ed88b7198a14c433e830f004500f651b8244807710442f24025916e22e418388a7004a22bc662801b08e62fac5a78bd707d600a445c8b0d04860f7434d88ad03260c4406f8a57137e05e44598c93041200145ef80570402083c1ed803d0076006c4538029115a22e44578193169e0fac586831101be295c2398beb17ae090c1ee869b137e05e401288b31926082400288b70402015c5ef820f07b6331461985651646293c11d825d0116099c1878022807b31544ab881b004500ee4568029115e22e44538025116621e420b87d50b1a122445a86b5018e22a40f180ad10c621f42d189090b3e17e401d4025916e18a40128c33003611cc5f58b4f17ae0fac457802911722c3412183dd0d3622b40c9831101be295c4df8179116211a434f8c23018a331445b88b30e7622d408a883f186e309c02b84db0009009645c88b7060e30cc00d847317d62d3c5eb83eb115e00a445c8b0d04860f7434d88ad03260c4406f8a57137e05e445884690d3e308c06288b3198a1634453803f022a30dc61380570f9e1ad400283cb0c8610e427c84e1022e009401e8801017e2a4201fc30f116d00ce35a803e804b21542c687cf0d6a00ec0cf401b9172006c01488ad0066229c45586430b1a0fdc4598307116d006e45c839300350086258867e8037006c01988ad004202144538637082e1f54014858d1166116c4ff887903e1006e45c88b7060e008445688a70c6e00a42c6845b117200cc20b87d513fe021445988790036241c29689e1108229a445a825b02122594158821f11f203f4529401b806622cc34288ad10f200a445384170042006c45c86370b1a116c2ce88b7111e22343ea89ff0b32021433f820700ce14740f7802512ca104c12d8055052e087c45b87b10a5a08d40ed88b5067e0aa202ac52d0c7607da00dc01b136622e200dc8ad114e00cc20b87d50042) (q (ReplayFast.packedGroup 6 0x28a2024c8b3060e22e2022c58115aa22ac560856d154a2272001c0031171010e04988a8802722e445b8307116e004c18786c5116500c616b8727004100a641f84da8027004c45c402397d618ac06b401d986e060c4ab83f1129a069c53880a6803730cc4df8aa100da1974356808505d2051c04f86bf12ae20240b682bd056e30dc0c580fd1465004e45b8307115a229c0148643116e004c00e88af029e006c45984e10046010c0cd8199045622a4018805910aa011428983cd085d00c600d8031116e22b4009801d115e22a41028c55114e00a44598643008616341fb8c23186611a45a783eb161a0c440118ac107aa052c36d8a570056034c16b80ad093a324c04b8221017a329405a4043915a22dc009801d115e053c45481e301ce201405484aa804722b4009801d004622a2018c029115a02b425488b0805322b4009801d115622a4011c8b7062e0c54457801b00461ff2010c8090169004e45b8013060e22ca009c8a7115a008432180310b1a004c23b819b00522c8c45b801b0e7618a431d84ab1926010c454813f0559010e6528a3707d62c3418881bb0db6090c45685650fd2085c1f288a70bae22c42348c23015a127461988b70036073c431833105ae22a4527886b040a290462a84ff026e075405a4031804222dc018863b062a0c5c1be8383115a11dc4538643116e02b443180430e6622a415a8455081603343f580af02a603ac2e1804c808702b4453834104e61c5c34a827a806322b401088a70bae22c412d84e10c8622dc18386450972102c27080ad114e0d0438b8367076a0512014c021114e175c458825b115a138423b864306fe064c32284b90822102c056863b09ea22dc4538863028a1a54160815f03a2048a010c8ad116e02b400d88a711560d1427a8029044a00841c1837f06fa010c22d86510b0e140c0d785db014a02b427a802106fe0e0c45680430b0e17340418379003622dc0148225115604b40a082bb13660d8c0bf88b31076012410980ff11520be401887d8814b018433f888d111e0e4c05d863b11660e3414a849f0f0a27040e1404380420de41bf801b116e00a411280ad09ea22ac4578141057626cc434836302fe22cc41d821311520be409f866b095607140e4807d0fb200bc4584021916e008418388b28043006c45b8029044a02b427a88a7115a22ac1a280430ca2161c35c852d0092096c01088ab116e006c014822500860124096814110d203fc0bf8355062a22a417c813f09560e5c03e810280430184010867f066a02ec31d88a90662092c3e781e9052e234c0db844a809322b42c38651015a006c45388b110f2012442080fb0a3e19fc15d83868087006c45b8029044a22ac4578141008603fc434817f062a0c5c1aa88a905f204fc05784ab105e01f42bf4043915622dc4578141003600a411288b110d20c5418b88a904aa00ba014c0ad114e22dc45680a501b6116c2c380290706140c0758307116500a645b810d015a036c45488ad114e00a412d83eb161a0c440dd86db048615940528b230fd2085c1f281cf10c62fac45b8ad5158601ac00d849d0d7203c445386b9015a22a4328886309ea22dc455801b0282041c0d6819b033208ac45d863b09560cc402185130ae612ca083c8a70d7202b445681f30b0e194431b845b10c613d445b801b11560d143228857112e18ec25383d9037a05ac2ae81fb02e6102c083811081e32d344c186290c56324c078863b062a0c5c1878331194a24bc51e825d018608841ed86ad010a0f140858146821b18a445940eb8ca2229c31b80ad10c613d40f9883b0d2a1a3c17b87eb08160f640b580ea8217027c35f895718aa08b418e41078d2a0bda06dc02907d62c3418881bb0db6090c4568565014a2c8c3f4821707ca073c5f588b7169e260c31580f1020e0d8c06d83071165036e05684f510c620ec347849d003622dc45788ab1152081462a837d194a050423488ad186619ac0e98315062e0c1c0578c93016a06e44048097184621e406d410780360fac586831103761b6c12188ad0aca029459187e9042e0f940e78b4f130600a45f5862b01e222ac45b88af08d202b461981071166324c24e88a9040a3154085819b033208ac45d8869194a02d44048097005e308a085c8b7115a00a445788ab0282041c649801b07d62c3418881bb0db6090c2b280a516461fa410b83e5039e2d3c4c18beb0c5603c412d88b31152081462a80ad093a218c335864503a618ec18a8317061e02bc65283310372036c6118097044202d206dc8ad015a229c3e584170c2a280c25c84d915220a1406d8900820f0c1c45b4029916e00a40868307116500a605288af020e22dc454810b115622dc4578141114e22b433581d31162105c3e580ad10c600a443c84b909b22a4423d89ff0c760c5418b830f015e0cc40dc890901b6195a085c3071165041e45588b71162006c0cd8199045600bc43440db8216082a052c0ad10c62fac45388b7115a006c455834507d62c3418881bb0db630cc1bf80a504b611a408a845b0c6e19442c386dd1152036c05686dd115a161c32888a70c6e116c12d837f10c613d445b801b11560d140a0819313b222cc0f986450d7218ec42b82c1022d036e5a6867f14ae00dc4b385210a3a22cc649849d0d7204740ca8005032e18ac11580f101b60c2418a8ca50662) (ReplayFast.packedGroup 6 0x50402384e30862071c03180890cd6079c0cc819b062a0c3c1158127027a04ac043822280870c1c45c4021827e05ba006c8b70042010c45985cf0006003445880a9116a0c3c45c4043860e22e2006c8b9116e0084458806d001a064c0218409115612a418788b480db0c1c45b400d917222dc01088b1013a0c1c254800d012a22a2006c09d004222c418388b3095200346198c5500da22a204ec30f116900360068021013a22c2010c021014a22da046c8ab0ada22a4527889b0179008601088b3116e0234362409d8fbe1ad43e487390f81008601088b313b222da010c8b9004222dc04e89ad1151027612d80a7004222dc31d819306fe19144ec88ab09c221542da867b10aa138432288b700d227dc0578299013a055407484870cae07d2053c8b5116e023618788b880cf08341be825b0032062451785ef0b4e1c7443b4049949e160456a85e90182204444e4031826e1cb2010c8b70192000c2b28b2315aa00840dd8b0d09aa1b5c2e240219152003401885870ca222dc024830b0ef622e45eb8021137e1b4c5f5800503be180c4fb4021916e225c454889b011a1274001800d006222dc0248ad50aca2c8c005846918662f5c62a8ca5149e160405586d70cde146423986b500ce029c5f5862919262c3401080b30fd2213c1108a95154204dc6118a39063602a2064c8971169031630a8622816b218c35a805b09ea161c32883831076140c0d787bd0d1e17842ed8297043a125441c8278814f22dc0ef88b9014e066c25540a7916e077c45c860312d1023645b8629116500c645b80c5116e00c439d8ca48063012445b81411172029c5eb8031038e22a433580050da6000c05a8c93011a127456a85651646002c5a783dd0a3211a46198c5508e600844278beb03be0342062c897116902d645b8307117100c6046849d00062f5c56a85651646002c5a783dd116e22e40538469186631540188629116d00c664984a9184622a40498a4f005600c41878ca4814f000c56a80a6811b22e445b83071165012600188b718aa22e402488a9149e226c04688ab0ada2b54560835f02f62c8c1568a3900d622742b283f3152a135436b8789116e2f5c005866f08d230cc24e873b194a02d431488b6816b324c25480c8811b0c3c45a4049916e18a4459404582ea02744fb400d808a22ac00688b7117226b4454400d8092003445c88b7061e1b12006c8b9001a012404688b10d0a21e445b83930c760c3c3e188b4801b22e402288b70006012404688b1001a22a461985cf18aa01b4054830f116902a60f9827480db22dc2398beb184222ac0a0800315aa1594591800b038e2f5c5a7866b014e0f7400281cf018a213c0368a33186e060c0548c93061e02ce45a8ca5093a02d2054c307116d01be35a88b10d0a1f240a685dd10da133420a82e3036a1b8c18788b4801b011445b83930092023445480950c0e223430d8621111e02cc45581410006071c049841b03be081c45886850f9221e42e781f3087602a419f831509560e5c006807300de0cec06c8371135e10c2059c30f116902a62e7843b11621a143e488790166177408c810906e203ec2ea855b102e20843dc4095915622dc0ef814101a1023645c8c550092011406688ab011a22dc2238095012622a2046c8b7061e11a4619839319262f5c0018ad50aca2c8c0058ac306be20940bd84d50dae19bc26f884b01f203b445a8ca50152035c303861b0b2a132c61180d5011a22e206bc83f08d230cc45588b702820e4c6498bd700062b542b28b2300162b0c1af882502f6135436b866f09be212c31d8315062e1cf41d48c2301ab001401840cd916e0c3c31d8049000622d465284f501aa011445588b7062a0c5c066855711510356362886301de035430386110c36188440c82970fd623040d486e281ab000c56a81bb09aa1b5c5f5856516462f5c5a78a57137e03544278983161a1fa206ac47317d62f5c0018ad50aca2c8c00581bb09aa1b5c337869b08d230cc024849d116e315401083071925033645588b70336141445440c9984600c2015c581169e00aa05ecb2315aa2b0415680c8812b071c0a0840908361fb2022c0450ad2012452088b5116e0c3c45c4045808a025405e88b9060e22da05ec8b7009202f445c8193116e138453680690c760c5418b84ab06e60ed40a984ad0532121c32b878e817b22c42548897116902ee3a3817d096902560228049116e21540578095116102b642a829710d60f2407b80ad012622a2057c8b9032621542708a6d0582276431d8315062e0dcc45a878d049e12b41e4856b01ee02b2032c7c9081e1d6a022c065009222e402286c480a3109c07a80e909ea1204442803b115225ac02880930112163432b81b1078502b642a84e10812191c29484b1090d011618788b68057260c01584090089029618388b880cb22e445b8065061e22d2032c8a9149e02944588c2300ca30cc45c88b7009231541878c930ada32940018bd7164615942348ad50156160436b849d001619bc45b80a90a3200c416b80ad0006226c45c856516462b5418a831701c6077c56082ad008a28e439440ad81aa02d2054cb23042e2c343f440a7969e295c5868138814b019445c84a90c5a22da032c8b7060e22e202cc40307661f9c1ec865880631464018402180ca1de40104049809222da026cc3308d2))) (q (q (ReplayFast.packedGroup 6 0x4007802d008618a400788b3093a00044578c930056000c1bf88b104b60bb462a82651846226c00a8b4d006a250c586863b066612ac6528299007e2b0c0208aae806b00044578015001e11cc5f588b3093a07cc649802b00060dfc458825b005a0bb462a8469184630cc44d8ad5169a09dc22d88e7149e28e409a86950b0202ac4688113161a1e7436d80250d36111452b80b705ae1c74110865d12ae067404283c5028e027c35f8191194a013410680c7145e00d2021c26503be12aa020cad5074a11a46198637147206ec03586db14ae00dc16b865d0d5a02141e28147013e1afc4ab8221012e0094527403f916613844a982ff0b1a0ed41b3402d915e22ac31a810f0b1a16444ec8367116600fc270871700f1003e18788b48007000c18388b28007010400188b10e721a140c787630ece02041bf877f0f921eac03985cf000222bc0f9802f005a0ebc21d829905f21d2400783b713b60a9a020c30f116900d656a8b4d02e211dc561402d81c200ba001c045000222bc00a803505da0994016800303be12aa001c1f30902239c02d800901c21ad43ef86990e8e111424c86cf008218a40018042808b18a44594035861e22d2001c8e507b214d42a286990fbe1ad428e851f0e8e000c1d7817d006a0872021c6b50fbe1a64222871f10c6038400488b303e602ec3a3821d08d60f4426f86d50d9e0c8443885b4806b1b84286402f83e612d2016c001115e22ac288802b0c6a161c087402187b60082015c0010ca222ba010c6ad0cfa0082014c2c1116d00264478008804f255c35680218d7e021404f81470789004645c808106fe23e41408366801b149451c400381c21c5c250400180021dbc45c40019152000c00888b7000222cc41f84df05e60084458863b0e79000e001876f1171000e001801110c613d445b800d0282000405081c7083622cc01386c5117209a445482f3005226b435a8021116212a443c86850f9200b40c385870056100c02c854f067e10c427180d9037a0c6414b402d800622cc4548029002222dc006800105e6008445884a9117226b40a080a1038e106c2e780a908121634037802f138500ae2ef81af0fde1b8c1c18a7a804322e400080a10042217411e89f6805322dc00087771171009e45b830f1171004645a88b7061e22e2006c8b7115622e400680111152000417988b711720284010885d062e1b2a008c8b1060e12a2006c8b9116e0c3c45a4001800222e418788b68003004400688b9115200040148021004e22ac28888b5116e194427a88b90042218c31f866d0955009e45b81df0955000645a8011000207cc01588b28003000c45488b711720044000802d13b2009c459402d8fbe22d44318447085a220427a85fd0d7a0bdc21389d70195000645488b9116e000c45a8029001a0044010802b1166009c00086510c421dac1f1866d095500060068011005222e44548021116e000c45a8651005a22d400184f5002219442c3800d005200ac45988a9116e218c0e38047068a0504185877b12ea12cc03181bd006a036445a84f50ca2161c45c802110c6024c00087f70d2a0cc409d87eb00be0fd430b80e304560efc30084a2806b0bdc01a82fd0d6a1edc0d286e30896177c10e4035800622d443184f5002219440de800d00520b840e388a90126011c03888b70b0e00ac45988b90042096c31d84ab016a0cc4048804a805b22ac10c83e30cda12aa013c8b90052008412d8003116a218c0498011001a064c4d6837f0c76191404d88ab09ea27dc1f18511061a009c26e84350b56129c30581cd0396203a015c8b9060e22da014c8b7005222e401588ab135a22a2015c8b711720c3c01588b1095222d2015c8b9060e22da014c035005222ac458802d005500d645b862d117100b600180110b0e13f4054402b917222dc18388b2805322dc4548029117200ac18786c4805722e418788b1005221e445c8003002219442c3800d116a13d401586070c4200b4112813f05f20aec31d831709562064058826d00fa0e0c2ba829b0426048a016c943116221e4328886301522064312874104d605dc09982970d1e091c12487930f2e1112015c003116a024c0068047038e0044015800d068a011c00880030a22180421880d910f202a43128177097100ae0f984f50ca2161c30a80a9073e239c051874104d61dec1d1859b09661f44027402991720c1c4594011802222da010c19b0c050046008800d115605040e38063068a011c02188b105c222e412d8315062e03441d4866d06c200b414781fd05b5004602188b1002200344ec88b31172064c1bb806914da18ec18a8317008a054c1d684ad090e1b7c3234011808600ac00883071171004645c803511720c3c45988551926308c45888b90c760c5418b8011095a00a42348003001a095c2b28b230ada2d3c45c8c5515aa30cc0108ac106be0584047806b0dae110444e8a571306034c16b80b310122a8404c808c806b0c3c45a40298052003402880ad11520e5c257803480430084454402b80da324c4598473008622e462a830f17d615945918c23116222e45a7800315aa1b1461988a9149e11a404984330b0202ac01581050882295c34d809705ae0884059406d860e22e2021c043117200340368043117212a42e888b480db22ac0a0806d01a204fc454406d801a000c45488ab068a) (ReplayFast.packedGroup 5 0x1244c1862b001211a4005803d1866008c52788630d6a11cc27a825b1586016c24e80b5061e32940078473000222bc00a800311522fac0048469186615945918b4d0eee18a45eb8c93109e1de458682210062008412e8017186d003e62a800f15ce2ba400c801f0afa15dc21188fb09ca21fc44182e6802f022c05f401180320042007ca3917d6050c00b80c31476003a00dc30f1169004635a801f00ce0bec0674009916e000445780030022002418388b2801319442c384f5046e10b44408009088e016c0f98481005e0dc421d875711ce0ef401d86910ed20e6a008c011116d005e51c8b0d00a5004618788b4801f015c00e4003916e22a400088af0b0e0e4c00d8003000222bc00785111156077c28e851f1166005c08480110b9e1d5c4ae869514a5005e458800f000222bc28888ab0036077c13284aa8023005c12d801080370c1c00d40258b02293a00dc001115e003c28e851f000622cc00d81090d0a21e415280250c2a1d5c2e7806504b60ac43b24025861e22d200dc01b000222bc5a680151136000c00788b118460bb444785ff0052218c459849d15aa2c341d28c5508d2096c02d8c930d6a1444561808106fe30cc5278581154a1b6c52b803705ae19740128a3900560014079864515d218ec29a8055020100ae2348c33000222bc00a8ad5161a0e945a686db006e0b5c32e8a57012e08844ab819d010a0f140a3809f0d7e0b046524029861e22d200dc001115e005456a80031162003c28e8029161a0e941768c5504ca308c64988b308e62fac2888ac31156226c5a6802b093a218c1608ca5062a0c5c255891b0082167422d88e70f3a28e4527811b0226086c0dd805d0d3610ac52b801b07c6187c5eb402b861e22d2012c06b04b6293c01280970442255c0ce8085078a051c04f86bf0322329402680c701ca00cc0b84029961a000c45882ed18aa324c2348c3318462fac23986b5000222bc4718a3902261a6c16b865d169a226c00a800f0a222b0c56a808f149e017452b811b04b622cc28e837f004a025c11089570052127409a819d11ce165c1a8807500ee062c0b880c7009a064404f807f028e0f12014c0291169003e183800f006a00044578015116607cc01680030056010c4a1803e80870004015800f006a22bc45980dd04ed00fe45985cf087621e434287c901020dfc4318615050a0a641de83df096e00fc32a87ef051a04a201fc1bf0dc2100c14b82f90d1e08c43b2826f095500d618788b4805b003c040837f000222bc132825b05da00b44b388b30d0a21e40f9861509560a640848395050a1cac1588064805b0c3c45a400f8d6a22c412d837f0056)) (q (ReplayFast.packedGroup 4 0xb5c32e8473113611dc56188ab0062097404c8aa10442255c0ce8085078a051c04f86bf0322329402680110171005e00088af002a000c2b28b23169a06ec00b84671305005e00b8001115e005400d81f3000e096c16987ad0ea604d411e82f7056a12aa00bcc55001230cc234847317d600044578015000611dc561835f169a006c0dd84410d36096c0038943016a003c61182d70cba2b5426a80df14ae127404b830f04423294013400f8f9202a434288790732103c3a0875b01060a9453040079152001c18388b2800f00044578015000600942b28b23169a001c4c18b0d0fd1001e5278001115e005400180090036003c3a78019186611a423b8ac306be2d342c3802508822b5426a80df14ae034c32781f3018a308c16b847300c2226c00b8ca5093a315417c8a3904b61594591801f044200744ab8a3307e21ab404283c5028e027c35f8c9306da07fc003401f94722a8403d80988033218c0f984f50ca2098c41d87050e061a541c3875711ce06942cb400784b601dc0c58006802f016c17c84f504b619442c3837d0422243414d80830dc617344c985db1052209c40e888306e208c43f586b507b21c6c2ae85790929003e00786291165003e0008b4d000622bc00a8ad508ee009426a80df14ae2fac2b2801b1152226c0308a391646) (ReplayFast.packedGroup 3 0x22e44568013116e000418388b28003000c00088af002a22c42e780a912b9000e00280031151001618388b280070c1c00084771156324c00b81df0006001430184aa8007324c00b874f000222bc00d801503e6001c447888d1286000c27a86510b0e1ad443180090706098c41d85030d1e1c1438186950fd6157417b8579034a202c3e287be8013000445780150036218c35a80170e9e315400482f908ee22ac0ef849d03e6001c4a1825b0072003c6118b0d0c760c3c25582b514a20bdc10981350f36293c38d800d001230cc2348001169a000c457801515aa0e9406f8a570aca2c8c00583e501a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008080004000000004000008008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008080004000000004000008008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008080004000000004000008008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 99, 122, 158, 175, 183, 205, 207, 219, 234, 242] 0x404000800a000008080004000000004000008008000000010000000000000 hsat ?_ (by rfl)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
