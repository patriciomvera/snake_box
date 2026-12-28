import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x149e8c288)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1aa15429815) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1be3646b897)) (.fork (leaf 0x18624c41803) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2b7)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14c868)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xfa1742a81d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da334658c5)) (.fork (leaf 0x102175) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1576a7290)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642b855) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13e2444788b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x176ee62a2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c61cc35863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61cc3583b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 43 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(start h 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14f69752c)) (leaf 0x1822c457831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5d03a))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1962ac45883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21b43582d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14e86c)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x117197) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ee1dc33857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15deb4566)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61742d84b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae31c61847)) (.fork (leaf 0x1e61dc39863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63d479873)) (.fork (leaf 0x14e29451883) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15587a)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e636c69893)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc5382f) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 45 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 49 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14ce9228a)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1aa1d42c855) (leaf 0x85))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c63857)) (.fork (leaf 0x11e23445883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x165ec4586)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe16c2b84f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1dc39837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15aeae292)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21642b819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c698cb)) (.fork (leaf 0x14224447889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f821) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x153876)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x17627c4d893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x102a03) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1181f7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 48 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15369f28e)) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x19631461883)) (.fork (leaf 0xe21bc3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x16fed829e)) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac33863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762b45588b) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x160eba296)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xfa1742d855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x13a2644a893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b234464889)) (.fork (leaf 0x1e61cc31853) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x188f0a2ac)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c53867)) (.fork (leaf 0x17a2844e895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043e841) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 46 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 50 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14be9028a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xea1642a845) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3646b897)) (.fork (leaf 0x19224444809) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2bf)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf61bc3584b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x164ec2582)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc217c2d81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13e2644b893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1da3346584d)) (.fork (leaf 0xf21dc33857) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1596ab292)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21842c857) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4780f) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021c437831) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4c821) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x152874)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1a433863) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d2394718a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 44 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 51 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 48 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14785e)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x73066))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1b42682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23a472869)) (.fork (leaf 0x1be27c4781f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x16ced229c)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842f859) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22644b889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021e434839) (leaf 0x124898))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15eeb656a)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d232463889)) (.fork (leaf 0xf61cc29833) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c62ac51883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x185703604)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21a433849) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2744d895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043f861) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2c45782f) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 49 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14685c)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1aa1742a815) (leaf 0x4f01e))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee35c63857)) (.fork (leaf 0x13623c45883) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb4561234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x168eca29a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1dc33857) (leaf 0x123896))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a452889) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15ceb2294)) (leaf 0x1722d459895)) (.fork (leaf 0xf21642a849) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f636c698cb)) (.fork (leaf 0x16224446889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61d439833) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1422744c821) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f43a86d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1de2c4578ab) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 49 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1488e0)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235464859)) (.fork (leaf 0x19a2744680d) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c631c61883)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x172ede2a0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619c31843) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466851)) (.fork (leaf 0xfe1ec3983b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc5582b) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x161ebc296)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1ba1742d81d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21d439855) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x18c7112ae)) (leaf 0x17a2d45683d)) (.fork (leaf 0xf61bc3686b) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2844e81d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2bc5388f) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14585a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xea1742c855) (leaf 0x2023fc7e881))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235c63897)) (.fork (leaf 0x13224444809) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2bb)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf61b43582b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x10813f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1646c1580)) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742681d) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744a815) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21dc39857) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x149862)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x15e27c4888f) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f899) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1776e72a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0x101163) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62744d893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 44 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 51 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15069928c)) (leaf 0x1622bc48831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2444688b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1b43582d) (leaf 0x11b806))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x16bed029c)) (leaf 0x1822e45b899)) (.fork (leaf 0xfe17c2781f) (leaf 0x20238440861))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1181df)) (.fork (leaf 0x1422644b889) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021e43a859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x15e6b5568)) (leaf 0x1722d452895)) (.fork (leaf 0x1b61ec2d853) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a232463889)) (.fork (leaf 0x1e61dc39833) (leaf 0xc758730c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16629451883) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x184f022aa)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe21a433829) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043f87d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 45 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(prev h 49 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14d69328a)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1aa1742a845) (leaf 0x87))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15623445883) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2844f897) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1686c929a)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2b81f) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3446684d)) (.fork (leaf 0xee1cc33837) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14a864)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642a819) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844e899) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x10c17b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1546a128e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19631c61883)) (.fork (leaf 0xde1ac3384f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x150870)) (leaf 0x1722d44c839)) (.fork (leaf 0xd619c31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1616bb296)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xba16c2681d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2644a893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d236464889)) (.fork (leaf 0x1e61cc29833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1578fe)) (leaf 0x17a2d45689d)) (.fork (leaf 0x102169) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744a81d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x20220438841) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 50 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c69128a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19226444809) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf61ac3184b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1656c3584)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2b81f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x159eac556)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b819) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x107131) (leaf 0x1f63746d89b)) (.fork (leaf 0x11018f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021c434851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a6ed2a4)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xd219c23827) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1762744d81b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b635469893)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 44 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 51 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 48 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15269d28e)) (leaf 0x1822c456891)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44688b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21bc3584f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x14f8ee)) (leaf 0x1822e45a839)) (.fork (leaf 0x1021842c821) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1722644a889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2b45582b) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14b8e6)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xc21742d855) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b232462889)) (.fork (leaf 0x1e61ec39833) (leaf 0x120890))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1568fc)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21e434867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3a473867)) (.fork (leaf 0x17a2744d81d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba3544a855)) (.fork (leaf 0x2022043e879) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 46 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14ee9628c)) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa15422815) (leaf 0x5a034))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee35c4b857)) (.fork (leaf 0x15626c45883) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1696cb29a)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3746688d)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15d6b3564)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b617c2e85b) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c6585b)) (.fork (leaf 0x16228448889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c22844e891) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1816fb2a8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2c4578a7) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 45 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 49 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1566a5290)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a859)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4e891) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x173ee02a0)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e6394718a3)) (.fork (leaf 0x17627c4e89b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1626bd296)) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742a84d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ea1d439855) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2b3)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xf61b435863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744a81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x18622c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 47 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(start h 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x149e8c516)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xba1642a845) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be3646b857)) (.fork (leaf 0x18628c41803) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2b9)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf61b43584b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x14c8e8)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1ba1742a81d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21dc39867) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x157ea8290)) (leaf 0x1762d459833)) (.fork (leaf 0xb215c2a819) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15e2444788b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x19a324628c3)) (.fork (leaf 0xde19c2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e821) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x176ee65ca)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 43 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14fe9828c)) (leaf 0x1e22c457891)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6704e))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x13e25c4781f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x14e8ec)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x13225c4a889) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da3344684d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x15e6b5294)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f636c6589b)) (.fork (leaf 0x340580a012223846010) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19231c62889)) (.fork (leaf 0x1e61dc39853) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1558fa)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21a433849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c69853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12789e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 45 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14ce92522)) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1642a815) (leaf 0x7))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13623445883) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4d897) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14d8ea)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2d857) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3446688d)) (.fork (leaf 0xee1cc33857) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15b6af292)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a849) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16224447889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844f821) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1538f6)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce19c31827) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635469893)) (.fork (leaf 0x104a07) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622bc558a7) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 44 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 48 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x153ea028e)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a631461883)) (.fork (leaf 0xfe1bc35867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1706d929e)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619c31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x160eba572)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xba16c2a81d) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16a2644a893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d234464889)) (.fork (leaf 0x1e61cc31833) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x15787e)) (leaf 0x1822f45689d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1ba2844e895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 46 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 50 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14be9051e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215422815) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3646b857)) (.fork (leaf 0x15226444809) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x63e)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf61bc3582b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1656c3298)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc217c2b84f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e2644b893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21dc2b837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x159eac292)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b849) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x104131) (leaf 0x1ba36c6585b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021c436869) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844f891) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1528f4)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xee1a433827) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12681c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 44 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(finish h)⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 48 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1478de)) (leaf 0x1622b454831)) (.fork (leaf 0xbe15c23817) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21bc35867) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x14f86e)) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842e851) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1422644a889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021e42c839) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14b866)) (leaf 0x17a2d452895)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1a625449883) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a232462889)) (.fork (leaf 0x1e61ec39853) (leaf 0x120810))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x15687c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf21a433829) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2744d88d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b23544a855)) (.fork (leaf 0x2022043f841) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc558a7) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1468dc)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1aa1d42a845) (leaf 0x5602c))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15623c45883) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be2844f81f) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x168eca592)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e27c4b817) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1dc33837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a452889) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15d6b3294)) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1b21642a849) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b634c6589b)) (.fork (leaf 0x1a224446889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61dc39833) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1822844e891) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1548f8)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622bc5582f) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 49 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x155ea4290)) (leaf 0x16e2d459833)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e899) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1736df2a0)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe619c31823) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x161ebc576)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742a81d) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1d439855) (leaf 0x121892))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x18ff1862e)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde1b43584b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 47 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14b68f28a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xba1642a815) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c63857)) (.fork (leaf 0x15224444809) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2bd)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1ac3182b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x117e2844e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x164ec2298)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc217c2d857) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3346588d)) (.fork (leaf 0xf21dc39837) (leaf 0x122814))) (.fork (.fork (leaf 0x10114b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1498e2)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b819) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca324628c3)) (.fork (leaf 0x108a0f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844f899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1776e75cc)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x103163) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d2394718c5)) (.fork (leaf 0x1762744d88b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 44 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 51 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x150e9a28c)) (leaf 0x1e22c457831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x72064))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x118a2f)) (.fork (leaf 0xda1ac2682d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x16c6d129c)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x10aa13) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1722644b889) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021e434859) (leaf 0x124818))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x15eeb6294)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b616c2981b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13625449883) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b232463889)) (.fork (leaf 0x1e61ec39863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1857032aa)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d21c434867) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235462895)) (.fork (leaf 0x2022043f879) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 45 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14d693524)) (leaf 0x1622bc56831)) (.fork (leaf 0x1aa1d42e855) (leaf 0x4e01c))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c4b857)) (.fork (leaf 0x19623445883) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11a804))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be2844f88f) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1686c9590)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe17c2d84f) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3346288d)) (.fork (leaf 0xee1cc2b837) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22a453889) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14a8e4)) (leaf 0x1722d4598a5)) (.fork (leaf 0x1b21842c855) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224446889) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca33462845)) (.fork (leaf 0x1e61d439863) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e899) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021f43d875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc5588f) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 44 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x148860)) (leaf 0x16e2d459893)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646a859)) (.fork (leaf 0x15a2744680d) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a631c61883)) (.fork (leaf 0xde1ac3382f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1508f0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1c61ac33863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ce394718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1616bb574)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xfa1742d81d) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2744a893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x18bf102ae)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1b435863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17a2844e88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x20220430841) (leaf 0x128820))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 50 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c691520)) (leaf 0x1622bc568a9)) (.fork (leaf 0xea1642a815) (leaf 0x5))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c63897)) (.fork (leaf 0x1922a444809) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61ac2582b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1d239c728c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x165ec4298)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2781f) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1dc39857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15a6ad292)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63746d85b)) (.fork (leaf 0x12223c46889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021c434831) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17aeee2a4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b62744d81b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635469853)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 44 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 48 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x152e9e28e)) (leaf 0x1e22c456891)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744888d) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x18e31461883)) (.fork (leaf 0xe21bc3582f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x16f6d729e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22644a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1606b9296)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xba16c2a84d) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d232462889)) (.fork (leaf 0xe618c29833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1887092ac)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d21a433849) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744a88d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x2022043e861) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 46 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 50 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f69728c)) (leaf 0x1822c457891)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5b036))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe21b43584d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1696cb594)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3746684d)) (.fork (leaf 0xee19c2b837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1722c454889) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15deb4294)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b61742d853) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a228448889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1cc31833) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x181efc2a8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5388f) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 45 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 49 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x156ea6290)) (leaf 0x1762d459893)) (.fork (leaf 0xb215c2a849) (leaf 0x12222408809))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b23544c859)) (.fork (leaf 0x10f18d) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c634c61883)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f89d) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x151872)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e639471863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc3585b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1626bd578)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xba1542681d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da344668cb)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2b5)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xda1ac3184b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744681d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x14624c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(prev h 50 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(start h 2 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29e461a43e7872a27dc1f1ca2704690dbe1b7821e812b025443843d38f1a2b0c3b543cb871630921d4c80b19b620121d3c15302aa08ca1cfc953161e2b6a1cbc3f507e6087a1cacc2513e607cc4fb438f8afa21c21c6c3e707c6087a1c5cc1708fe0264087438987d60fa410f437587820f1c1194363a1f6442a155c2ab1e690d861558f3286bf0aac798435d85563cba1adc2ab1e5904be0978e4486b304bc7214357825e39021aac12f1c7d0d4e0978e3c84eb09d471b435184ea38d21a7c2751c650d3613a8e30869309d4717427984f2386219fc2791c2d0ce613c8e14866309e4709432584f23842191c2cf1b610c861678dae863f0b3c6d6431d859e36aa18dc2971b1d0a8e1518d7e86330a8c6be42a9855235c217fc2a91add09fe6b082ff04fe354a18ac2ff1a9d0c4e60783308313303c0c44311983202b4187c49f02890c3636c8bef11b90c2e1f8821e8613308c29a834b07650c1e3a5874d18690c1611c867b139a19ba181c14918310c067a48f4b05cf0d3461142ab9e52000479542a19132226c44e889f046a26dc4dd8c34805730640a2802b02950a66049808c850f0f6c21f8339086d02c634d80b1183d09e6706823b1c1d09d67158e2d0f2909c670d8c6d1c3909b67238e4903ab07543d68c1a825f38e41318e3a823b378408e8de28017002c6f98de11bc609b400582b7059e37cc0978da11b62370c0058df51bb23732136cdb518ca36da097cde31bc2365c62c8d9880170c0409782cf1b660adc6d282ab1b2a0a8c6c2827504e209e4143829904da002c88491071a29002e0058d2284db09b46984299853234ea143c2871a9109e613c8d5884e309c46b44275854235da097c2cf056e0a5c15182a91b8e37246da8db71b6236846d18d971b3236446bf8d71025e09fc13a8d511aa635346a081351a7d04be6b08d5b1aba04bc17343019bba373217fc2ff1a7a08dc69f42ff84ea3502173c71d18310b3e6d3824d1b510ade14b82ab1b250a5e15b82cf052e09fc13a8d631aca35746a88d531a9a35040998d3e859f0aa46b942b785463602155c2ab05520a846ba42ab8546360a154cd6b000635b2151cd79047235ea150c271052e359a138c27904e2355a13cc28704f2351a143c299050e34e214cc2990542441c8828d128543002c690429984da34ba14bc27104fe3552138c27904e2351213cc28704f234da143c287052e44148818d10852f002c68f428784da34b213fc27104ea350a138c27904e234d213cc27904fe440c8808d0e84ff002c68e427984da34aa13ac2711a6609d413c90ff21fa342a13cc00b1a3109d61368d2684e309c413a910121fe343213ac00b1a3509c6694826d98263492005cc0f1a2d00260048cb1001509ae0048caf001509a60048cad0015099e0048cab001509960048ca50015001e0048c8d001500160028c45000d098e0028c43000d09360028c41000d000e0028c3f000d00060008c3d000508ee0008c3b000508e60008c39000508de0008c37000508d660a8c11186108ce6098c0f185d08c66088c151859087e6078c13185508760058c0b0011086e0058c09001108660058c070011085e0058c05001108465ff800a840b2f7c005420397aa002a100cb51001507fe4ba800683f325cc00341f792e2001a0fac96f000d07ce4b6800683e325a400341ed92ce001a0f1c963000d070649e8002837f24dc00141bd926a000a0ddc92b001506e6494800a836f1e8c00341b58f42001a0d9c79f000d06c63ce8006835f1e5c00341ad8ec6000a0d5c6b5000d06a63598006834f1ac400341a58d5e001a0d1c6ad000d06863558006832f1aa400341958d4e001a0c6c6a5000d0606351800682ff19b4001417d8cce000a0bdc665000505e6330800682ef197c00341758cba001a0b9c65b000d05ae32c800682cf195c00341658caa001a0b1c653000d0586328800682bf193c003415d8c42000a0a1c61f0005050630e8002827f186c001413d8c32000a09cc615000504d63098002826718440014131800e183c002412b800e18340024127800e182c0024125800e18240024121800e181c002411f800e181400241198006180c000410b800618040004107800617fc00040fd800617f400040f9800617ec00040f3800617e400040f1801217d400540ef8bc20022076c5df001103ae2a48008819712b400440c986c60012063c35f000903161ad800481870d5400240c186a2001205fc325000102f6191800081770c8400040b9863a000205bc319000102d6188800881670c3c004409d861a002204dc30b001102461848008811707040024089837a0012043c1b9000902160db8004810706d400240818366001203fc1b1000901ee0d7800480f30604000407782fa000203ac17b000101ce0bc800080e305dc000406f82e60002036c0c9000901ae063800480d30314002406781860012032c0c10009013e05f8004807b02f4002403b8176001201cc077000900ce03a8004806301cc002402f80e20012016c06f000900ae0358004805301a4002402780660002012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x19ba32cc7371831195e3968c188cab1cd460c46538e5e3062328c8db1841193e3988c188c772354610463191a230822f1c0090bc50ce667c89aa863f309c59f85a70a9d0136026863b18350aa619c831f1c02380c6fc8df71b9a305c0ad8c191bc2379c6e882a91b6a1b746db431f863e37843188c171b9a37441548db501aa36da326c2eb058d192e61088d319c6235a103c207183518fe1bb837d043d18f65358cf914e118e673d88171cf9116e22d8c268297052c60c46378a32326c28b46038c06357a18fc31f1bd517de2fb90ce8c6b17dc8664631863e37b2136c26d1b1517be2f78d9a8c5f307c05682f904f518ae6128955152627ca23ccc2508f225544fd46299f3a0f247cf46259d9e228476846239fde28a47f8462186fe0de4536461f904a091411a861d800a08ca30dcf0f05de3c3230ccedd1dbe3b3c7688ec319123aea30bca371869185605780ab0c27222c60f461192262342307c00107b617a2306c6d911a1182e47188d28a7f14fc6114609983e167c052827a8c0f06744868c1e8c0b2e5c5c98c348a3b146464b8510890b28945108c3485ef14f40e5851c85df245c61082ef05ee307c4908c188773308416684e4857b308416682bd0643097412d821e86371a643964247983614841238208859f1e4440042b78772308a14bc2370c4509e660f87891136223a13ac485183d09c64e689c90461053e60c830318ae053a097c441087a30ca08ecf9d07ae3e7a08dca6f19fa29aa005c2710c0a04bc13a82a31c5209e4190831b00160a5c15b82cf1c1237dc7058db51b9a046c6da8df71b0e03d460b411b9b1e368c08e8db71b6a37e46fb8d971b32046c3898c18823b36c46cf8daf1b8a376408e8dee86370c6c6df8dcd1ba90c866e683211bb237c40058e0a8c0b076472942719cce39943028e5504e2395a302c2a31c4a0d441ac833f83b23942151c33f0c0a0c7c6f882a30642376a302ce07063e37ac6f08de31c0a37e46358df6863f0a8c6ea8dcc855309fc6dd42a384fe0c6c6e0427f863e181430382a30552180c13f460784da3632302c5ef1b39180e3018c191aba19246ad46039ab6018c6ae46019e36001c78e45ff9eae00147ac45fd9eca0dfc7b345fba052128481545f9984e428c5a090a08bef309c86585a7219117d6875826b21d90c8e879800921e90c8618d8dc5064617bc15b8da086370c842fa826d063517d62f78d9e84db361c60e8d89088e305a0ecce4703b2391c1368c210f6639220eccc1b03b2392213dc27b183d17ce60e8b9b0efa21c22f8cc1f0f222434449446d88da114c5c145ef9b2e02bc6cc45ed983e1e4448684548bd72e6c41c8b8a8bd30d0c1bb83268bcf21dc60e45e58f2a02bc442827a8bc330745ce88728bbf309c56e8cf515bd176e4378c1c8bb3091c61945d7814a08ca2eacecf1da222dc60e43ed9fde3fc426b8a3d18490c2e1f6830a850b0a1460f45cf98321b642e1c9130e5916e621780c3086916b660d81d30a4e08222d5c7c9183516a60ea87b31841169e5d58c1c8b4b2e645598b8c8b33238c4748c171836012c088458d8a4e073c289458981ae036c10f4581897e12f410f457f8a421494619457d936a26fc11a437f86fe308a0c6cc190e620634396456393e630922a7cad9184d15368408b132105152e1f18431147228fc11a454994e6334453a4547947228dc51f82350a83207c61a45318a323264289452998420bc40e3841280c7018c611450d97de278436f8a6a852b3b3c14a8ed088a72784229450992f208c201bc037182d13ee4ef84fa8a0743442d190d289f725e453643bf8a6a0efa27cca31145a08d21dbc3b71845130655084c089eb3a0474b43bf86960efa0a6c14d183113ce61087a911b513c625884ef8a6a1442276c9fb184913ae25884e98a6e1442273cc1f12361a4c428847088df2ec423744e5857a3082271c1f10469137e3b9876a8983248c26041a18302068439944dda16a099c85b44db99060af226ccc1905d6053a26bcfef088a3fc226ac14f1831134e11a894f13f5052648d891f060502c660c8c55029102be05780b1183113467e08fd6899f40dc13290388997435426544cd912a307a244c48921bd132e24490dc89932c345858c348943128461144c78f4e1e3420e44c197d2300a25ccbb9175a30d225bc91b122624942348c1e895712ac39944ad83ea07e44d244ab99721cd2254c89b1129129e5f58bb91232300a251c957184d125e57f8d09160511c62388c1e891f20f43b54489a1b209a486d44878f222bf2242c91b08e111f642a8853046111c65df87911115119e4ee846688df2eec61a446d90a2213c11844699842094c15d446793b608c2232cb3f184d11864008cdf1005117e60d87c719be1f12145cecf05163b4222dc95517322b6215fc2bf18410f9e1f38c2485770aec6104459909a236222bc91311a9115660f884d177e222a229c9df04610eee1dd8c22858b0b14610444d86da0d9c10f444781321a1c612436f86e60dba216c093012a2e74612442b983618cc40987ce883b08ec42287710ed510664228417973a2e12209c2c5190e0afa207c443087e08ca202c7a707a5100e5f18b97168a2fe21ffcb93175a0fe21fdc8ef11ee30d21fccb8b1a062e1a1fbcac1158608c21f8cc210b82096c0f482ba87c7288c1f143e99502) (ReplayFast.packedGroup 6 0x30921c0c3810706087a39ecabb157a08c20e0c839183906f60de81c115f91cee7fe8fff09ae3f8c7e28fce8e73309453f85628e6f30843d488e30ccd100e61087b70dc218c2135ca8504d623dc2014735982e045c62881108de3416c83b46efa0b641c21aed04b203e0d72376cff520111bae7e58fde8dd33e8c7dc430186023e32373cf771f1918067bb8f928bfb18042fe461f9daa3baa30dced51de1182e7548ebe8bff3aa4762435386a63a5a0ecc1d91ce517e672d8e7286b70764736434d9cb639b218cc3190c363e9218cc3010bfe3e3a180c30106320d341ad8f3e86030c047bc43198bee0c643788f028bef17d43778eec8beb174c3768ed68ba70e243758ec087130e243748eaa87130d4c3738e9886a70d241a98e82869307641a48e6e853308e400983890531076619281d91cb9079e0f08c210396079c3058c1a806b003c006823700ba113401a408d8472035c04982510119174640e823d0c3d123e61087b712261b5446843338f6a2adc11d878d0eea123a125c5d304950bfe2e88332831717440c5427f84fe379c17f85f91bfd0c9613f83250bea37a226ec4dd0bed1bce37985f68def137437b47338de61bda398d07f21211cbe83e90908e5b41fc8474729a0fa423a392d05320d11c7e82990668e3b40541b0471b9fda400a38ccfeb20051c5e7f690008e273fac80047119f823f62387cfc31fad1c367cc8fae8e173e6c7d747099f363ec2383c3571f050aae77b82aa8e0b3be415547039d9a3b82380cecb1dc11bfe7668ee28dfb3a7c75a400b80163a3a37dc00b1d1909fe37d827f1b791bee6dc8dd28647438c1914359a1c20c8a1a8d0e321cd0cfe87090e685470a8c73b4315854639d2005c2a3001639e2154c3151cbd0a8e37d833f06b20d4415482a31c4d1bee18a8e628df30c547304323a1ca0c8a244d0d7091117de86385f68def43142fb4635a18618d237ad0c10c69137684f84dc8de7427426e4603a136180a2fdd0990c0517be84a85ee86c3409c1b0435fa04a0d7a267d023099e17ec81844cf899e40fa30dcf8b0bff0c047ba43579e8e0d5a1aacf4506a90d3e7a0834e8bfb3cf41a6430186b617f42ff8f3b06023d322ffc5ff1eb517f62fe8f6885573c2c15543319e120cc218ecf0506391806780831886b71bc41ad86011dfe186c78846018c023c7a378cee90ddf3b4c376cebd0dd73a9c374ce950dcf39fc1a9ce6b0693076472c43259bfa0bfa0ecc5f903b20d4c1a48e1f1bf60c920ecc1d91c9517e66f285f59b72373a136cd4d04d90d8e6a5826c86470d8c19185f521e10c8e19190f886c70d8c2fc85f521dd17e619190f689bb137485985f92151137626e90bc8c07180c85885f9214d180e26e90ba8bdf17bc85785f9214917be26e90b886c30d842fd903486c3133c821435f86be17ec819435f899e41021aec35d0bf640ba1aec4cf20790d5e1ab835d06023d521aec5ff1ec50d5e2fe8f7086ab0d541ab83011ea50d5e2ff8f6086ab17f47b7434f869e0d541808f5086ab17fc7af434f8bfa3db21a6c34d069e0c047a7434f8bfe3d721a6c5fd1ed50aae155834d0c363c621a6c6011e4d0cc61b083310c363c5a198c6011e490c761af831d0c363c5218ec6011e450c661ae83190c363c4a18cc6011e410c5618a83570552388c1a7431583b2393a17fc2ff06aa0d341988e2085ff0764726426d863a17bc136831905fe0c5430146e58efe307236dcab9184d1b3e855853f2159198e55e8775108a1a1230bc003104a0c1c32286628a832894510854107c5151e51e8546830708ec0ee819903050fb67f78ff107da185a33acc2103a60ee223cc47308f119be11c86750cdd183661089130c1917a600085e88d9b08e406680a701191b2e6108bef0c191b26074824f05d617240f482c689bf08ec26f44c1847202ac04644ad8472024c1ef808c8013002426044a78012129a202cb9b15762e121e9c23b07a50ce611d840483f307d40fc833909591b1e40e823d1bf237dc3a4861f02d2305a362c435192610da361c6df107e0c1201dc03b00d610ca360c43918ae10ca35fca6d199e29d2160cc2109ca31e416046bd983a21e465f8876816302c40a641a183423062263cac3098d1aee4498c1e8d73223c60f46b790ea307235ac87318391ace4488c1e8d63223460f46af800e24b2356c7cf183510862108c248d5700044a046a984ce2d5a353cadb184d177613585dc8227044c60b46a591ae3082351c8d318411a864fc8c248d3f27d4612432780020c9a34ec0030cc509961328ab08d3708ec0c1441f883e3092211c423184910962128c24885310a461244af84ca12ba213c42718491a3e13187a48d1708e4046410d821a305a08bc117182d043e0878c168223044460b4115822a305a343c23700690d9600283648387098c0e1455184ce1542107c20f183508261048c1a80fb000c03e420b8416306a106c20d18351a1611d876a85030a0460f427d84fa307a18bc007062d0a0e1418c1e876b0ed4611468395ba309a33fcadf184d19f63e58c1a8cf31f1460d46778f9a306a338c7c7183519b65708c268cd709ac5fc43bd877a308a1d9c3b3184519a60048c028ccf2364610466590e23072330cad7184d051e0a38c18828b051460c465f85823082161c2c31841104e2098c208cbb1ccc60c465b8472))) (q (q (ReplayFast.packedGroup 6 0x24ec49c827e871324ec49c83891d891bf600586fc8e671b3c39944dd8d9e137237bc6cf0ded180e36786028bf71b3c2fd4725927a1c9238fc93d0e3d0d7e448835e86c3224480b836093f724f4827459b927a414224dc59b0a66126c17e85bb0bc527e660b8155008a045a4fbc19d0d3527d61038031041927ce0ed81df043d18463088c2093e316a40e98c1a9343309411889a11292158a4f6c1e903d6087a4f2c51718fa146a4f1c6191d463ab24edca4314822e32458c8b5116208d24e9c4a1153e308c1a5842e9393306424f814b060602a402e821e87870f0c2578c32938f306c16681d3040d26d608a8c47022526864e889d3046123be5cc88ee83cb14f40f285109327111c60e4991909a307a4c6cc1f177e1e4435d48e1984a3f1c26b88e09317307c2cf819f04f9260655987670cfd25de61081e112eb0ba4161497392a608d24b8cc2105d6034432f496f927224ec1a4863909e90f1661082cd03a60b121e1c3c3078a30ca4b6c97b12d729fc53649698a4e072c28b49679072210460f825505d20b124b2cf8918463eac7d689638c523e447b98f7a92c33e9c7d486291ee61b9a49bc4890dea132c49b49598d623394309483b907630724a2c89d0d1a1ae24a1c49107b210ba4a0c4a1076524d64718c1c8df7309c5cc894d0a9d002e49d86fb128239a449f89350015250618a800a927f08bc72a493da08a1b6c823493b9c36309c3728e1c927309b460b48919122305a49bd0e9064524d615482a292671b4c349865a9147308406882f1114524c636b86470f4924be31c8e56925b0b4c1b186648803074447e43fd88020ff4087405380a600dc34348d9983a307c44e88d903021aca23dc47b090230ca294cc2101a214a2495c0af0d3210ca494c4a1153e10e2493c6d70c8e0a5a492c94312b61aaa0adcdf902b637da479c8f31609248602f8c22923f11cc235491d984e1dec0bec94b0a9d04d60be81350461038607080df14d9245e1a584910871240636986d7046123fe02e88fd807e1a1a329c16302ea194a47dc1350266195a32ec65d02c2195a415cc1f0d1a20aa47bcb41184d117e60d8b3f0efa117a1a2c345064d23d60218686813f1e44401408f813e023a479c1f115f923c661082cd03a60afa476c8ed183d23be5598b8691db2efc3e943cd879a08ca438cc2105d221c235bcb9d0d6d23ae407823491cb251435548e19f9e236e7f18ff891b3307435a8cd30d6d235e349861284ff373413f48d5812e1d12442c04d021d0d8e1668885183909b61b1804d04d9234e7bd8f9091a342045999082919b044c017810e845f39ec1178e7c91933fbc2288ff0836b1e1c58281b51011230e82f9074917f0cfc1ac488b859e1e4444548b79cf6209473e48b39d4a3ab2457c2e7087122ae0a685b9074d22a60aa8c18914f0bc415f41a589da06942b148a5849e094410f42e185c20afa451cc21059a071c15f48959cf6207473e48939e6e128c79c4891a0320e0c80d488f9d9e22c4768488d85a20b2c619476d8eda1a12445c16310112226057842e90fb226443e48878ef62c4433047d3983e226c3e948858efa306a0b6c67b046105a66fc8df702d205b411948838d0a08c2440c1b10bcd21fe2d48c1a90fb227c61a48799fa621de7f38ffc811f023c345487586f22032439cc2105e221c60f082ba90df14d428d475d80be1d721a3c347064d20be0b3815f0ca516ae60d85ab183620bc610446985d611a20b5c67102d619da2d5ccd30b55218e8318861a0f2422a42ec7330bf6122437a833f09960d62294cc21059a14a242dc89d046921661798c3290af1e9c3d5823090a33ab4761482f8cf219f416985a9082520ae44e86b29053153c0d8866c903f308415d8c750cbd205e3138296902b307c3c2889b0d7506be0db81af0d75134e4aa8173934e05cc4d743e7984a0f9c1f1868109a5204661289551752158a406c1e10a7a1442405cc1f0f221a645e58612900f306407482eb0289200661286810f3d1fe633281a30bcd1fde61387670f391dfe3bf8c1e8fdb30945d4862a8fd7238c27947e99322263433647e581b2037410f47e191c61eb446e47df984e19fc3b3816702ea19e23eec2310f860a5a3e9c7890d751f3e05780a90cad1f3647187cb8f522372091c0af0246195a274c1cb09d11f260b8816f18651f1e3dc81d30c611f163188ce10d491f0e3db87b504611efe3dc85128f7b073c10f47bb892a034c23547b3831a193c0bb87668f5b1ec43d782308f4b18b414b419b83361a6a0e2c1c50d351e8e612867b17521e7a0d3c195034e19723d0cc271752255435344df8f5e137a3cfcc2512aa1ce2254cc1f0f1212a23cecc270cda19fc4a8879b8ef608d20fac67f03ea153a3ccca7b150a13223cbcab5156e08c23c9c94b0d551e0e0f081cb1836238c2d486508eff1a3444e876b899a33743594769849e060a3b3cb0f162208d2337c6890cdd1d965cd8b848133026460b4285983e0a0c62d82848ec7144c63d851a8ec32efc60f42e385c60bec619475f86560c9a3aec03f01ba0724343475b8d462374129890f183d1d6612c8257043d1d5e48388df0d491d56113822b081d1d4616682db0d491d1e0cc869a8e8b089c11582328e8726644cf854e8e830ba416681c7058d169e2d38c268e7f2acc61344838da2196a1c1c4831526) (ReplayFast.packedGroup 6 0x1ea451880b10606307c1778458813328d460d840f183a021c420828280e700cc28581fb0b8230845f985af0b6e159c2b68099183a290c60d8c17008a01ca04ccc2101323074610864b148623a460d8a29148d0bfe177831685af257c35541fd83fa309a04dc8a90db21b8c05a809b144e00a4181411597362e3a04cc841183901ce6108c1b147630744208a230c9500ce0fd802f0b7e17046108bf30b5e16dc2aa85670aba15b4039850f00e600cc1b58c22806701cc04c8c1b05ae103c21f823b1842293441d86e30db21b8436f88a9183208ec1188c1706fe005c0078c27167e252c1a982e707ae045402680290066269c53f841f06260bfc1c38385093e0ed2526c0991836290c60e43d7951211744d78c2300ae0f5c1da4a3191c63072515cabb0f250a0e61082830e6d0b5e60e8c2110820b5c5158736813301cc1bf823b184230744208a3114763084420823b0132305c0228c21108208ec037820b148620ec37086df04620fdc6138b9b0efa252c1a98b3f14922e3a04cc69b0132061c41d86e10dbe309c1188b9b0e7a2e3c4a583530d4e2ba2518ca35081e1a6c16b8c27146220ec0fe4a4995d22b8a523ca350d351e4e4bc879280e701cc28b81cf18363074521cc211082238c3254a3b847e090c0974099984228ac3528099144528c66108841145223a43254073946201cc28b4a3198421b6460c8517039e306c2828a3110823072518c737183928a6039806f145128be039806f1842307447188e9145327d4106807f081d1416177890d145107ee01785bf0b8230845f985af0b6e15542b3855d0ada15ac28281fa94570bbc489890d183228a65158c1e83f730740fd8c1b184208ec47b8c2717361df451486e10dbe05f661382310e7a05f2514cc211082238c325495788a62e3a3b0ca8914fe10821adca2f18410b5e610818f145e307a0fecc2110822e6c5598b8f081e28ea0fdc23b184214846138a4311ee148411d8c1d03f63084037812f05ae1b8c36c8c170ec230620fdc69b03f6061c0fe8c21144e309c60e8b9b1082000c1ad8c1d184e2e6c5b88b6d0a9e116c4ab894b08422a24536897b046228a21adcab30fee2e3c1ad84530806123c177890d1461290e51a8a43183a21045cd8a47156620ec5c74a4798422104524864a94633064515c0ad04f528a66138c1d1736308442087f70ce6291c35a4a278dc622a408b476185aa27e20c1c06f03061d82203c2ef0d750b5e61088410c96238c16b4099808a305a017c5c118422fcc2d785b70ace15742b6802f0a0a29346108a29144e24d46138521080e026452788f7184e08ec610800314621a6c0c38c1d17361ad45158a4716fa114c0fa840311620a0a527ca49183929362e08c21183624d404c8a290be6309a524c23b184228d45cd88e90d362acc5218c17171e114c2478403081e04bc60c82ef010201fc0ab8316948f309c5cd8c2115661fdc2a78195116a252c32d82830f8618c2515c6e3115228aa518c52100de0b5e097823f05ae083c0228c16944f309c2908407013208ec6108c17183a289c5cd864b10761b8c37086df0e7a2e3c52180451152044416a812e943b287460e4a2d8f5219da048cc210dc61b640978a2d184200a439a80b501221cdc3d4890d183e095c2cb8281015a306448986d911b928b60a782ef0e6d115e36c8c18805f02642e08c2117e6159c2b68a29148e17046108bf30b5e16dc01789351836073c60e8c17008a288c11f8243025d00be6108a290132115c0e78a27184e17cc017864b0dc628b222bcc211452115c454864a88af306c22b8a311839291e5248c211452291c60e4a49983624d42f98c26948f073c11d8c21146a309c34d8b9b1566290c5c78453081e063c60f8a45921a100a521c1cf0d36103c51dc18f0ec128d60c2840e94672acc5de8b8e805f00e4017820a91531b644548c169463308432586e31461115e61087a908ae306402b8c22946330843d484570e6e0bbc0a74a2f921a1cda516cc170132306c022873505aa289c1058243025d289e60e8187144d28ae60b88e311d2306c02281109453210460e4a278cca2e6c6134a2391c623a41044a1d908217ca372c6e5184d20ee37084528dbb287401585b90465035606a86dd1831119e5de8467171d07de4d7817303ee08d212ac83b04aa307a510cbbf1705287660c81530146052a032c10f00ca044250ccc210b92037c4784a1787b2037c248891e942739ec73e823d142309141194a0b893e02b4217493d840e021410446559832193c66086549277055c0ac8c329273244c3e648918b9a17045c2485d83a2081a192c27f064a056c6f0428385de2434141431f984e252c18f441f984a107c64e842088bb2a24250845d14e9115e36c84568be3098c11a435b8bda06542f843538e7a1e4a136c93b1cd2305c1368dcd06b613d449783528d9f1b3c42e46f38d9e1bca38ec8910e390d7649e889106b917be36785ee899f224426746f992761be22fec8930bf90d3e449834e8beb24ec49c85f51de10d5644983548e0f224c383431592760c52154c93b0551076649c893b03b10a8e49d82a2860324e449d88930601174e49d89390ba50c6649c893b11260c647dc4a09927224ec1ad45f7927624e42fb4a07927224ec2fa8eea940724ec49c8352869324ec49c8348864b24ec49c832484ff)) (q (ReplayFast.packedGroup 6 0x11621a9c10b06a526064c08c2681e3272c0784ab981b6305a0c1c841080901d603a818292631eac4984945928a307a47fc0cf11fd0b4e16682d306c619c2558c7eb18411d5e3ab8c20955f20fc33d8482955b2e645598b84873f0e7c6134299801a0a621a2c3770689072602d81c89457277c5154993932630820cdc4b50335100606d84008f8b1f146104aab907e1a24339848283ab09540ea88c505750cbe2518c0f065d17e637c85f8922f0f6448b4aa985de0bac4acc959183d2a9e5de8b8c954b2e745c44aa3896612d410f4a9d90822e1254cc173046903c65f780f0952f16041934a9592aa2ea44fe4a93977a0fe21a2c4b306892a46808835e951b2a3461341df83be2a3e02f8686951b1d9c3bd86a695171dd4342478191e608d23b6c7810ed9176e60e85db0cc92a1e60e88f90efa176c4964a83893211aa071c0e301ce087a06ac0d5182d1c7638e871e8393033c0e488fc95030f441ea8c3294fb0d2450184f5045e39a226acc190296313426a4a799ff229d64fd900d099d2966425863094af29fc31048eb902623aa529c05d0775212e42588490461251e010801f02d2305a1eacf9d07aa3e7a376c797128e1aaa1e8cf9f1f3a0f4461143d587aa308a1aec6ed06b9293e61087a9121a199a284c97b0a11171e2e38bf318411ace3598cd90d710c9660b8dcd01aa36dc19241cd839a074410f49b5936a305a2edcce50bb5293660f8eb90c4a291e7618ed8948b305c6e6832490c7166c4314295984e2e6c336428b852a0a2c6194a35984e1de42a749d993aa27641184a3183d600341b98041115d28be6108bef046211f436f863094531b641db46199dbe186475c8ec2944f29fc4e5896d09f608c24c9c2c318be0aea4b5c76716090ede4eb8a9f0c790ade61182b7191e0eda255c4ab183123a60738686919b272c4b548b186560e62457c21f0b121a1a454c0e30acd1b8e77382b91dc919ae76788b11da1090e60d82cd041108fe11f82431865159e054868a88cf0334067821e8847166c8314211815a0e1a0c3cc1b039e0242014cc27005217046108bf30aba15ac0c38c210ace08ec2298c210846275c10883871845108e2478c18876b239c59d866a862702bc1c34211815e02b42f641878dc6108c1da856b0aba17046108bf30052159c11d8313076a16fc2e08c210dc615ac2ae80290ace061c1088b9b183908466108bf30c7a0842189c231183a2e6c1894211971e084407984a104763084233809b086a307c0568c190c962a6c60e88e711be1322371cc271565108e1da856b0aba15542df85c118422fcc0148c1713be25e427d863d14fe0f5c25186e31576309a1dac0290476170461085550aba15ac41d86d90dc21b7c1da8c19046225e445486ab12be108a454c5c118421b7c11d86e104622aec61346e389421aac1c245679082307222cc4fb14da25ec23e4187830e1162287c6e10dbe08c20a3c14518ba051a0cdc1dd0335138e5448a7f084907ee61086e103f511666138ab2830f15ac2ae80290b82308411d818710761b6460c86e10dbe15541da845888bb2f045c74459847608c422c89790d5511664af842385ce1b021dac6e104761b7c1188c17094625241eb4187830e305a1c3c435191e10ca0c3c423076a0e1c11d818708a600a42e08c2117e615742b58c1d10822e3c5de8439086a0b9c057864b0946116443586a688b308ec229865b046228ac6134423876a0e1c2df8187005217046108bf30aaa15742b583d70476114c6108a7f09f611f41188b8f177a10d405786c318390f5e612842918a2108a1dac23b0b7e061c22985c118422fcc250863c870f30745cd8c26870b257c4574187830e30745cd8c26830f00a42e08c2117e6159c2ae856d0ad6307442081fb1836073c1c28187184e1a9c679867e83f703f407981fb18410e1634d87950626275c5b8838516020b9c360848f18310e16610860708050c4e6108b8f177a1edc30882831832307c0568435093e308a05ac0b5184d01ce5838cdb160100ce0568434805301cc01985bf005230944e5823b0b8230845f9896d046230944e58c1d0f46309a058c05701610c0e6138b99156602d217fc993182d024660d852701210a0e5228c2083fb015c11941fb91c61eb435140f190822e745c740b58d4e3354336409b909a2efc5c74099889608ca048c04b040d01ce4bc80330b7e00a461289cb0b8230845f98a7f14d900ce0148c250b8230845f985670aba15b42b586e30db21b8436f8c1707ee307460c89cb047630844208b9d08ce2e3c5df8c1f015a01cc13d82ef0e6e306c0e7869b030a00cc6114073983202b40c78c2300673064017849f018608cc1d38057029900c605780ad0bd900be24f8a0b085e02bc2f640298b8230845f985af0b6e159c2ae856d005e07ec019850b00e63084370823b0dbe08c460b883b12f200a40378a2f013222a40fe80f100621b8c05a809b08ba2332018cc1d108200c416a8091183500c661088a913ea289c39b803105fd07f6097852d184502660fe8c1c8053308434d809918421b8411d86df046225e436c8c190dc620ec4548029184208ec41d86e10dbe08c44bc80030db2306460b8283047608c460e818705b62104613873d12960d4c5cd87f90bce1a9c0db84e28507306c60e88410a0a1cda014ca2713f223340148c1b08ba) (ReplayFast.packedGroup 6 0x2c445c9460784aa094c32545a19136216a021c04300690c665fd8b15176e3e2418c44ef8a061bdc49b419197de309c0c88b470b422aca0c8c2b50572308c60185350562035c288863f184e30ac06a82b50572037c6118c030a6a0ac406b80d1183213bc61285110c7e14c447b834b184e0f742bb85a7183a2acc614819d185a2dc44208795032206743038c11128a000c3fb4c2d8136307a615c34b156630ac559819d183e21345df8b4707f130ae6148b9b183930a6599869b182b2c4c609c6e515b1304660f89cb16e230944ac840f1255303e2078c24981b2e6c60e4c0b8eea2b12320c641102d2a76305861b8c360c724c8cb9b153916865f789910b4130261f089cb084d301e2d389550cd930160438284963b2e246838b1c819303240458232893b12742f14c03896a12cc2c444ef919a0dfc2774c0192aa2e825ffc19117fb061434d4aa593962a924c8c59f1321140e28190d1179a434a281c503183d1866764861891430bbc15386a491031f0c48988dc836f06dc440429391420a4c60f4bfb9d22095474947638a4e1d8a5fccc1f1d763b1c4f14bf7884641e21f4c3e909d92fd66138b0f0cd92f7623f8bdc8f7b075c3de4be58dce187e30f85fc811b02ac1ef808c97c3087c2c4839709812f7e041808b05092f76023839897b71bac1ae4bd9984e2c3c05a4bd7886e316c21c4bd582d20a3e767828f1da12f4e1498ea31da23ab45234bd1982e025c23f89b4979f0bac0e982cd01a217041634bc985d603441e24bc784aa33bc61085cd10e12f165db8c191bc6056c1a44bc391ee1452317c5970c5d2f061bf880d18452eee5228bb79b6a36dc06a46d19d5e3b0c593425584aa1b446104b29815a2ca25d9c8f91f2919a648a8b4b0cd12ec610f8baf815610ba41ec83d107e08c25d5c5890ce92e9e2e08b9697471b940484ba1984a29fc276493192f624c25cbc1d3172b149c28a4b93960633dc582480b983e246c405485d983600fc42e45f1889628e42f84b55982e05545aa4b7f8696167c5054b79984221043254b77815a2d825b9c31d1db23bba5b7c3db043d2dae03b827a96c310bc64e84308e4b2d845c140678842019c214431d8e4a0c722fec7250bf90cc639283308e0b1c9438242ab8e4a0aaa180c72506010c66392831896cf30945ce856296cb17444014b6199d22e325adc255112117c62f8823280f701fc03d820c8577308417482ba91ab10a4212832d11a90916022824504852d662bd85dc96af30842e0887096ab305c0228734939f1e2c33143e187c2273c6124b5398421ed43064b5195b207d40db823488bb275c22e4863833e1382027c439009e10ba2d0c5930b422e2a387cf7b1f2e2d3c3848fbf0e1e3f4c3898fe70e3a3ff43948a9110c61b3a5a7cf9712c9105e4e58416969b2fbc4eb8b828c47188c7ed48b39dba186431288b2880f0afc26d8406968f2e6c60e4b45939630924bbc52703a6144a438cc2112ee317c43849e793ce341445f48319cf620c473e488f911e3072593cedb1d46182a57fc7a9164e1efa4f4c8f70cc1279e4f489e70cc122fe4f489e70a9d1fae57e8d0515fd1cc64198c21121a0d6c66887ea8ddf1c9483585ff1db23bbc18e8f7b1f223e9c7de8fcf1fc63fe453a84cf20f21cc4305861f0bfa1b9c37486eb06ba418483a908d0bf6137424488bf099618d42f783cda10e42242a690570ddd04767ce8f9f023a0f325a0cb99146521be4378c7709e1116622c88530a1d1ab63568cb70ced2cf660e867b108e199249ccbef108224e259cc6e112d92cde60f82eb0502020413d4b338a6a1382597c0d118312cb65f7847d14652cae29381d30a612ca6175827a961303e408387a70ee61e2c5844b278a4e306a514cbef013513565f78a288143028426a4b25908a211c118457d9f3a15f47cf4b238eee226c407868e9643308c2a1806107652c764b98b8296370b3460d8ba9150d1c9677e82db1df50a8e39282a3162e39c2151c2a31d112c5e73d8e7d190239a258acfb51f660f844e78c2496131cf44414b01984e1df44aa8afb8cc22bd6682854e93e327c43df8c208e931d243a7823495e714fc2884ae78b4e154c5c54ae18a7e14d4582433b8d321972061c0c10186109a086c33b064d01ae04b810d00d6109a56fc97b102d21be258886e95bb075c47f4adb88ce0a6256ccc270d4e33cc33f4843815e0b9c50d849f085d1b464218c1c845b1b4436a8230845308b41148c3295af306424a802a95ab395c2fc8c1b1d0a3a1c1178e6906992b3e61080df059a136e61084db057d2b2e5e3866888d311a461046ab929209c43554ac9983e2efc41c87d310b61aea563c0d508a629aa324cff91ff6188c7ed86ea80c719240318c1892e70f844e58c248607309c5cc876713020c0c3bc897290eb30842728c6305851c0e2e488748dff1c0c37f8ecf1da23b1c75d8c891d712b166138b9b0a9d2b0e1f083d90c792afe53f89cb14ed26f660e8b9b0ff125c6129897091272e146768b8c8e3f0354351459b9f3a26f47cf436186c2166a1a7c3610e3d0c7618e834e862b0c54744472585463a2a2cdc59b0e49133e2cd906486af133c7fa900e86ab0d5444983571f0927ee1aa8f8091f30d547bf44cf899e27ea1afd01306bd0b6e47c82db182d23e660d88f918392a360908a8c8ddb256c376445999de)))) (q (q (ReplayFast.packedGroup 6 0x3e243734b2794fe2e84350ccbf0d412c2675d8c1f193a2f4c5934adb990239ea0e6c1cd082528c673d881d1cf92356612847f11a901ae60b806b1849216e009801515b51aae4bc81190d55213e08c884f16111bb607e810b0dd91c16008800f14610d56382835485570aac1aa47078e0a1c1a244c2ab0e0d0d462448350867f122419f471190b61c4249bc85b1fa9226e42d8fd2862b0c5449b42a3854624da198cef506611ade743889a8b472f342d18c1e888f307434584ad088e1adc6124be1914a2f82596c9d7165930fe61f8c208eb709543ad4c4d998630824a7c94f184930b66168c2481cb039460c4c3b98763082407c80f1835312e6268c248c5f18bc60f4bcf84a62f3a603c8f7180d09161228c1a93cf279c61349398db224e24b8c97118412a360938a8c86a703f41a944c38db6130a624c9cd18f52ade55b8c4a9143033c624484981aa22823b6c7a70ed91cc63988c2080eb01dc03a44df90922adc3c784de83131b940c446498c922382064c06d0191074637289f6808707440214a39947227da2feccb50bf9310e23987ec900f05144038c42816330640aa80b0902f191432746438c86205a58ccdf91bee328c0b4450391f2182c28143379632420a193c337064d332616d82cd0d45281e50385fc998f3b946294c47983e2f2c4868c46998b243446ec83311b9330e48688330c61330617782eb0c61323e76c861a8beb323c368431d8bea0c7265ec78d0cc522b67678ed10baa22b265dc93b0e6932e63898fe70e3a3ff454886cfa0d6309c82a854d0d9d32de27a85fe996b3a8c5034cb38846417c83c90752116421c265c5fb099512ae34a84aa9963307c5e586991236311e3c8895890f3216c43c8a9091b7236c1af4b5596aa103a105c20d188e082a56acad5113525167d489448b33305c025859902220b3433343698b8a0da264acf7b1929323e6538ed8832f065c4fe40cb8196323a637c37507312f4e27a800517a6284a363c4f50d8e39f231acdf91bee31bc0b444cb89ba17bc244863506a2132c1914c69893e31a251cc6e50cfd253e4a78a391741010e0738042995f0bc41634aaf8d262aba3e9c77f0fa608d213cccc104f132b60d6823082eb05d40b088029957098c08e4c7198e23062653c6251d751b1e72b86c7183532960498566994700143a44ca1841e1b942a74c9f9842264c20980db0641051e0a38c188f371e6c2ef4033892a00ca64ecebb1db22c9c64e866a988b133c83c436989220da46224c4b906a312a64ec8b709e90ee661085890771325e61080df077132567c88c78992737e40b88df699231124647c44f18651b1e27a8a7d0d8e39ea646cef30661322e8408b13210517c622885f097633a1444d430b86162ec2634c3f518d1322605184510861320e20784389903174473e4baf87ea2eba63dc67b078131e67d3894498eb2e744238b8498e7012c1214c7185f20c42637c2630e9131b6183876698d70d3427a4933807a01b41c344638942118c2a4483794fe1afa1e0c83712650d961e0836498d302a421745038c36140a633c4f51d5d319627a860a93730f642ebc40f0bad166e7ce8f9f0b3626e461a48c99fde3fc446485f097cb18d426546e997ca1ba251fcf7d1f2117c651f85f098c7182c30f4c619fc631767d389451f9d25864b08944985b2e646164c5b89722e3a62cc64510050eee611833d07820eea62bce7b1cfa284c126881c98ab3f8c53c45d7887210d419e85d698a73bbc18e4c5184660dd41b24c4f89ea3abc7614b37868610ba430c0ad166d1e061a183268bef17dc2fe41b5836a1e02072c0e501520512367c729084621843674c4d92aa2e640d24bb785ca052a407c80f0ef219f2324cfd11fc619245db8ff898971e3c5454b15962a087a624c041006931161f7847501be11aa0a3c0ad028d310e177863095bf190c56f4c4191c6307261fc22d187530f634a8aae9877244c3088ce70c750c0618083190dd230e63148f72986f1b9c37441ed92920b5a0f1c1ed03c613b21cac92502da0e52618c95315c52ca60a38c1885273b3c1498ed0949f30844268a4e92b72ca460f48e592b62392617c3ef08ea1eea342c78b0d092ff62688bfc915b22b461a45db983a2ea43be85da97fb1c4c38e492f9cd228244974b418dca1a6a4e2c9c5168124be27a892f14f925867c48c231efa3e444b0418f831e2ff2616c9550ac530ae264867e9853309c09081270ef62602608cc2712a62fd22d2c5a30b2e169240ec81d104a08d25fdcecf1db12c7e139869a85932fec61040518592308201bc03700a10b2616482dd05852c6658c8b1f1869300e0f68b0297f70b2416f82c285c3308416482e0976f135c7e24b15872e17a21e6d06b20ea0f3237ac6f50995291654f8a728e1f2edc5224503962a140c38746ef8a062c543774a7d97f62edc53e426d976e2fec136496f97f62edc4b746cf8a061b3a374cb150dd117d65db8bfb0be91c4658a871089a32c5426841d9976e0762180cbb717f60c022e9cbb717f6174a504cbb7141117de5db8bfb0bed281e5db8bfb140d280e5db8bfb14050d265db834884ff2edc13f44f597f613d21c4cbfb176e0e2237ecbfb0df9002e5fd800b1d3e3ada244c5030911132e28184ca928b2c547de493797f63a7244dcbfb1d35216e58a8fbe80a3014434347878f0e) (q (ReplayFast.packedGroup 6 0x12a419980a718320fb42cb83dd089e306c25e84bf095229fc2848bef0d7d06a634385390a5a307401d8c1701da306c0d48c1b01da305c01d8c1d036a074c0728c20836b306c29888f701ca25545d4888714fe30841668253179e136c4c98c1901aa0bbc54f8a7312f625e4665867b0d2a06d44fe41a987ba183c0d481d303ae073c6108b1506662fbc11c82590156024c34580d5144d06a61ee8597175229fc4aa853111ee149c29286ed066606a45d48a7f12aa1a0433d850902e62acc3fb41a993fa11141088387183202bc36c89130d86142466a8549134e06a4494865905ce04cc67646ed87ba165c61084a9059a094c64f805115662b1409786e5163e0e1a053c4bf097a2b74233858104b2029c14c4687983603b460b803b183a32645d48a7f12aa2c9c3d1881110020bfc34385070b1a29fc60d84bd097e12a43d183330a1230645f786be8d0f0bfc53f83af03a6075c0e78c21072e2c541998259098214245f780d514d9163656e858d04b216022c6c4bf097a2b742338c828abf12fc36d85970b020e5c0558baf070e0b9c4a7879319da08d43e18ade8a8f081c10486e5103a1e845778802875f2ea453f895519aa0ebc3ba85088953308412983b8889f19ec3618449889e27f21f6ca7f187a2a7c2848548875f14c447b89e68703128455f431393f63e520f1cfab10f106d632e83e2832f32ac2be40e594fe2fbc22440cd8a6a308a065c2590d9900ee60b8a7f12aa14fc0768c1b183e30745d483ed0076243441980cb0a6a308a065c7910666065c1c083ef036a14fc1c0895514fe2ea460f8833121a1e440cb8c23092a034c1f78c1f0f2220cc486853f0a5a14e464c8a83123e11dc62184790f460bfc38d831303ae31dc0e7850713e22c54167888b0152018c06581e3129e33c43f540cb846a12a440a87230b46039406683870166032a189c7a30666243447f8cd50db616046418a8d0152157c1c3842f129e0b9c11a8ced0f6e222a0dacc19155e2fb43cb823119da00044bc86ed05ce308c64c8491075e124460f890d18322b2c36c83ef0f2220cc5d48a7f12aa06c40da8c1907de2ea44aa84bf0fca2a34235823508ea05d40b986450cb22cd459d8803015e151c21b41b58a621efc3e3888b17ce08d43e981b50952168c51b8312875f2c9c48f80dd01b21f942c081cf0b1a14c454688f715310e0660f87911796311c50d87ea85b30b645ac403b87da30745d48c1f182e29fc4aa80ed1836308450c81d305de325c12a803b0a6a308a01dc791032e00ec61081d3192e097412d838119ea308a01dcc191962308c1f78c1918921e4412e825b0702037c60d82cd03a62ea453f89550a7e285c593803b18321e444bd897914ce29543cb823119ca19140ba86548077335427b855f0b0200fc34387ed0412018c1d7803b16c90fb660f8cd907d906d63c8888b10322ed40da4cf18b460e1a66ac53111ee149c44381f6990712fc2c083970acd1dbe2c08b148e3725ec4bc87970edd0fb660e8c1701da320c60f8c1d0c4a3ae472b82a905463a8c7588ec71dba3b9c6468e691ce237345dd834d0d6e3ab45268c5313f62ea44008a7f10223f14005870106aa306c61081d319e2424c3c89005182e14fc0768c231f1232647ca90550e122594268889b19ea30646f0891b19621b1c7ed860b1fce187c38d8cd50e3a1cec5488ab3177e20e4476898d00122e3c57088f30fa615f4432889917c62c2c322845b07da200c47b86ef104a31cc7b94197983e1a0444e81970999320e60f8791175229fc4aa8c1b1846326467b8c19123632c46248c831842074c4bd89790462332c11d88f70a6212f42b983b89907320c47b852702e62acc5fa8ac899070f7464c8c1b18420b340e98531097a12fc2c483b9057a157c01f868700a624f41d883af190533de61082cd03a623fc0688875057a097412d84bd162933d661082cd03a623fc0688875057a097412d84bd162933c629a8c22909706cc11a476f90961dba677c4c9186a2cd43414bed921a1edc32382ce8edf24343c887c30462220c445876e91071f0c4414acb97da2a845654ced8f2e1e4c1184ce58ece2b643b7c7670f1a1dba0d8c8f70a4e19b42a781b103ed337e0038c3499b32e6463d48198f22222c40488190469300e55a81ec8edf1dbc601823499ab3e246118f7d17423e447b9862918f1334e44d8cb8999708c43cb87750a9d2f4e2ff85f4819b30640668bd2998724f41194cbf8dc21b7c2878797129a0b5a65ac913183e17b43c8888b177e1a340da4caf973228a25fdc2370b010d663c888f2867f0cfc1ac46e989ea182c3744b0996122fea40dcdf90e9237da40cc819103630d264ec2cd038e32ba64ac27f0699318e7d5889a976f32547e749759842071c4ba4a958b421ad24e2cc1d1d46189463140ed984e327460f8c1714fe307461185c70b7e17046108841138a15ac2ae80ed0666289c33d86c30f462a54227c0af088a0e1a224c9c508b225e44af835281db308c2e08c210dc21b7c3cb86d9183203544aa8a7f0b5e03b429683330a1e25e43c9846303da0b9c2cb80ad16c210c4593844f089224ec5db8c3299470f740978434993b309c2e08c21173231ea3f6c11702221cd417f87ec99031b7c28787c3139d31ee5598a2897a702a40a64bcd9fd23ff2120ce7b048239f25d0c601128a) (ReplayFast.packedGroup 6 0x5345ce844f0052307c31f86cd184d337e05180a9199922ae4558c18829b30640a9814c8be7210447185f2997702a442d49ff81521a2a3cac56d194a110c6664037917e15b42e08c17194a1ef461088410aba16bc2db85c7088611040148467043e08dc01f8037081e1e5436f864b13fe0b6c2908cba8f2b305c61088410f861e5428287370cce0b6c39a893d0a4224ea3cac79519aa309a66ecc21189a18c460f82ef0a0a02b40408280994b02a442d41c988ce0724652821e999b00a410f48bf995222fc6664cd98dca1df41064ccd802e004400a8b15184528ce5cd8a3284cf099c61a48bf8b8230742b5855d0b7e171c05b84a30002308445f8cd912f6308c6138b9b1566029c6108841173628cc559864b066600bc47388df08a63064666863c99b3308c6138b9b1842210432588e711be2acc0538a33005e30642b189e1199a143266ac84104621cf43ba8882999b2e3c54d84b89467275c5194a0191ee145a45fcc270002143c199456398421f0c30642018ac613b443588bf04021a9a1f4c48507d127fe61088410c96290c16d893c93d72e644ff8a0113d62e3c32d873c988719ec51344cb8f1a220a1e6d06b20c241d41e6908d099506de3fc81b704692cf660e8ba9167a1cf24d8c597141525de2e089768543310c4d882a0889b11343c0481f897a17a20e6cc210b12207c12e81cc906b20d434249f393e62a3a459cead17f23b2445941cd98420b340e64ccb803e0064051840f086932fe03183088f831b9416d804d0f82081a659cbbb0df239c45d88eaf071217d460e4cab896a12cc3f24ca791ee116a277c5fb09dd32765f789cb170906d623981b4907f20fc32d4811815e02b42e746cd84b21b3460e82ff01262042648cdcd0bf928f68358aec946f28dc6488a3d19bd14be0e5852f1933148428a416d8eea05b2639c52f0a2913a625984e8935b0dfc4d643958ba60e525a6c9f10661284e75d8a06866f0cdc840420b8416306a504cc191bc6056c50444ef8dee13bc37a8bf3067d273661289cd0f45022e50986391835020e045808304f928864268a20912f0f841ec86be85772ef45a641c184aa0aec0e08c1e80ff01fc044827c8d1b2efc346889698db30745cd86b48d7b1af46134c478b260d2c634863e988721f44d982a0987b2cfc3914c2f8f5a2862603cb990e7a2e12601ca7f0a121afa5cfc2e707652c0660e8c2717522c0246ec90f11b9254e613895317b11f3e23e8b84895b1f3c2564a35939633620eec4d10e2505c60b884ae8027004c00b84bf03b928960e587450449223656e821e856f0e4c15b45df984e1de458885de90b30b7c42c477793822a7c539459193822e7c5128c00894b164425285e283ef25545cc872303ee18b439e8a348d7b2ea45804677911a0b1a0d9cc1d0eee19dc0d986bc97a7309c5e2cb3f0efa116a5dac84117de105a580cc27167e2c025d7c59d09392e564208b65973a279a58fc64f031a2afa431c59f0696218a583cc27167e1dcc55e845a95eb00a431f4933926608ca4f4caf513d11e0e28481f68d431b643c143e787ce0f8c35047839066243c3c14aef9832018417c873a8d73424c2fd46b18d621ae46758c1e8b4f169c2a74acf946a03b255fcb0b161a31b2367c1cb1729078e36788f903c52abe5d48cca8b2b165443146a391c620f43514a7394fe142453947c99d5a291c62943178f920c5a54cc52705ed2a0e2fc86391761028660c815301411cee60c849f028d077629e81e503ba1442324cfdb0c921cec53a835f196507760ee821e94bf12442354a199082238c4a749f19d463ab45e98c1c93cf2e246848b84938b30640698c1905f202b424a86dc929f1a8c66686668e3f0ae438f48f39db20cc2445c7c3189921e65838cdd1605078e7ca81e2904b012c23a81108ed71dac60f481d97de2a9240ccc171b9a2f12401cfab0e211e4e30f862518391e1e6398c1a800f166c0038a808e4725544d3471b94c2297c31846ed983e1e4444581af8c2606bc35d46c781a223c22afc67504b609742af4695983e2efc3c88471131a222c0d7c195035d1a1e3db82708c1f0dc4617458d823a09342be455f86de25da2a3cead149906be58288f3035e08d2283ceb9138a307a1a8cc191bc21b1a191c35106450926001882504910536051814c8953165c1cb8576889f0fdc51443ed8076309a1d7c6930cad0e5630d8ca70639073e198835481db06940fb84ec807700ec29e8c2281bb1d9c56c40cd81a23272053cb35161619b201dcc23183a306c0768c170076029c0d483331932033423983e5036a306406e8c190db20ccc53f8a9f187a14245f78a7681bb165c2488a17123e037406c8581162a21040e782570a6215dc5598bef01e21044603848f070e2ba405783ec819b326429c852d183a033460d80ed182e00ec05381a906662ea453f89550a7e2c9c3d188111002142417f839514fe06a419987a30a122ea429f8c03197e1f0c1188adf07ce2acc3c343958b2e0fbc24883af0db612f425f850709ee2a343f2846b08ee163460c86d91226157c11b803f11fa0e541188ced00c60e142a382d519210ebe1f782ff075e17a40eb81cf0fca087c12c84c0888b10442bb43ed8d8633b20dac0d3150506a661081d3159d029e6118c1d175200ec60b8a7f12aa03b460d8c990d0e06a425e84bf0a0e))) (q (q (ReplayFast.packedGroup 6 0x2fbc42081fb0d451c565cc8c9c8d9b30744208c1d0efa238c4de46c3952e087a332c0930195188617f8a1c8beb1df45cd867e8be7308c24883088bab2fcc610456b983e21f4419876a8acf135c7fe43398ee60ce22aecc2507b60cac213455583961452289c01700220e5c2cb842e89e32d0c61344cf91ee144a246cbb10c722b52233c1d30f723082231c4bd097e15cc1dc44599cd2306c72a863918d5114631f84f085af252c16b44479262131c118442d84aa094c1fc415990722efc1fc403798320564246814a805300dc60d85c10b8e30840148c190db2290c60e40c79566309a014c5c1184200a44208c1c8053170461080371836171c3d48c170c1a308c2b5855d0ada32a424f8c1d11c607ec3988a43081a1c7c60f86df05de141405680b101420a04014808104660cf421d80c7087e159c2238c2505fe10b44338a7f0ee22682063cc230c7e127c19e80c5018e294c58a442190a60f4a206cc2110821cda023cc17008e055408843cd8bea30720fbcc2514fe309c5cc8b3f1802312c0fb43c185fe24d433243ab908204521aecc2111c62104527873705de0a0219bc5f318390c0661086850506243451742678946153c59f8c26849b3064233821f00b6053a01bc037183908f65c08458840710fc19e8928806f00dc61141f1982e24f40f842018efa2b120f8c3a70e69030604b89b4806f00dc2e08c211082171c5198c26806f080453f85bf0b82308410089cb173a171c2b6855d006e128c60b82030ad60934133802f006203041c381f10dc21b7c2278c1f117e13b45b3845105fe00a4065815c83e32e744e58c21108207c43da823c83e3127c3188c4d03e1099e2e385bf0b8200dc1008203049a272c61088410db22d4c31e87270d86300a126cb9d1396128c610884118321b645a9823d98861ce2101c2010b8230842df856b0aba00dc2068387015e1b0c4e588410b8e00c460c8b531805080660b88bf0ad615742b68c250402127c6528ccb0405080660c85bf0b82171c610884116a6123c22986d90c9618f454d88e70eae080461380370946170461088410b8e2e6c5c780a70971080e014815c84032acc61341c98eaa23520aec63f111905360c98a2480cf14f41b58968806f00dc1018c17184600dc0ae814d0a7a072c2df8a890b82308442088bf0ad615542e38a7f0842019c67c8a8514f6024c01481c9043e306411b803f151e017c36c875716a6183456387ef0fea309c2508aa1173e0c24100420394fe3092100c4c915662c0a0aeca890ad6155453f8c170842019c0498af4829b00dc544856b0aaa29fc2148e690b7e17046e68bbb0df239c4221843f01162ec4014843d09ae305c01b8a891846308442088bf0ad615542ae8ee5200a16bc2db85c708420bfc049863f043e3a8c11b8add19f22a1453d8c191bc21b643ab893916a6135472b84531fb60d34535909306a227c4629814d0ac60fdc6138b9b0756252c05384b8829b3f1c7c48bbb0df239c45d882a31d6622cc64689fb1f2a259444d8fe71ffa002c37f83550e1213443898a9106c22a8419b89391cae1b6461184e7107e0f0405787151d76274c6fc85fd20d6258439488e114ea133c83c83cd06ba1bac18085d504ce0a2a01bcc230ad615542ae856d029a272c4eb89df184a057460c849f199600a460b83d7194a18fc01b41c9984a22fc2b585550ada0f5c0e4837d0f2905760a689e113be170461088410b8e158a0a6cc17049a30642e08c211226170461088410b8e053435288e70b7e29b41268c190d9605745388aa115361d5c6138b9b0402080c2e08c211082171c35288e70ea21f145508a9b0eae2e6c45f856b0aaa2db411e8b6d173625540538a9b097108f61eb84430052132456c86e50eea21ac28482391556196c3de821f0e2a1c8401f820f09722cd4053898312fa1e74001869d047a103a101cb8f156508065cd8c25180227344aa873d075608041018c34849b05342df85c714e2308c3108c27173617046108841117e15ac2ae8c1715ba09343ab8a9b0e562a7c35288e719be0e1c3ca8c2515662e3c25c89550401093612685c7184605343108add184e22fc233802904762e6c2df85c714e2128453685c1184221042b5855d12f614243d18ccb08c6255433d89eb13f9118e2b585550f2a0f5a126cc23029a309c2e08c211082171c2df862115ba29c42508a6d117e15ac4bc824d0b82308442088bf0ad615742e387c304721e8c10f8029199628ca126cc4d0c62307c17786cd014233320f8ccdd05de2ca4140805700da08ca0a6cc270b82308460b86d91832308c0a68add117e118c10f8029049a08ec28787bd0dbe035437088410b8e1cf4506885b129a2e6c29388f7052a2474284835303e2152242dccbb0e6e0bbc486885a997732a41f68516941b22fc2b58555184a1e541eb485b8142307a2a4c4d30469118e2e08c210db2306460b80d50ad615b46138b9b197627fc17f879e829b170461085bf0db2306460b80d5184615ac2b685c706fe15240a684630b823084611837d0db2306445f8cde88c7118c36f86e1108208ec2878c2706a628341d544638c7e216c3458c2505fe2e743cf8c2687572e6c39e8b8e829b308c1be85c118421b6460c88bf19be308c2e08c2106fe118c1be86d91832305c36f80d50dc222fc2b5855d070e10bc3ca83ab184a) (ReplayFast.packedGroup 6 0x307a1b9c90d14b1075e0eb837311e9065635d81950c25231e5598990915313c44f4485b8c4a19ac60f8003051e08ca411c0f30a120d8a3d2c37f06c5129e5a584a68f3f191440983a88f1f26ec41188a8820b18fc40640ff820a03fc20f47878c7e1442020c0db00820042391cc2104aa31044a7444993ae112236ac2530a8f307475185468bbb0b442ee4555982e054c5e84341868210fc21940b58cda02d447b855518350afe177890d057d1aae60f85a30f222562353c73d13211a2647b85308ce7307475186108c57276452746158b4230720f1c33103c5184660f8eb90c4a2a72227cc270db2306460b86e10dbe18445e78c1f183a2e6c64089df089d184637086df0e7a232c4678c1d132232f422945f387ba2e120a7c9d1180d015602a814e8be32cfc10045e3800a1d12249c0d5092617042f182530e82305a2f1cc1f0926170446586d91832305c0668c1d04b609742f1815d1845178e0008c27156e143a260cbbf1715124e60e8c270dbe1b841fb8c170db22e6c0ac8c1f15de308a23ccc23093e0d2c590447794fe1c8a232cc1d0da22e6c0ac8eba88ab1b5411a42018402309a224cbbd154e33a45c144379842034433a87ab1835105661088a510e10e0e5598c2687030f6448f43638f621e921a9c63f011a305a19ac0d5118e0b12197cc1b0f5a19c20f2c37d03c90c1629b84b10a310c0e25a851084970f940da424997ae10dc60f80af121e115211ec2f900c20892060cc17074e0304119422396a6114a0f6c5bb0926178a0d8c6730d12196a0d2c2e715821aaa09ac25704b218fa08bc7870be503ae5dd885a81cb25bc53e8c1a803f007c00c89731396303c1c340cb8256049c0ad881b183100be07584bf0ae612f40148117005e272c6138b990ae21b6c0728bef1452307c0658b39005e272c6138b9914fe08f407289550ac215c409a8333183904d628782311846307433d83050892273208bcbab184103ae60d86bd1839032e08c810b0d56300c17388d5184500be0178379184500be0d289cb005e308c5338a6514aa25e409a8c1901d612fc25e87e5184e2e642b985610ae21b6c014867514522cb423e8c1f0e56297c48f84790c560bfc08b81d30f7a032c60c87b90c21045e260821f007e23f40298063096e20443278751070e045c3a785f0834b306c35e8c1c826b272c09a84bf097a1f946138b990ae615c40148c23036a1e7c17f89ff02ba306c35e8c1c826b0de461140eb9396308c1bc897b005d027634584c1183e1e3c4878614805f00bc25f84bd0fca309c2b985710db600a404e8c1b0cea0e041c18473185a0bfc3458bef1732026c0558c1e813b1af460e402f897e12f43f28c2712aa2e642b985710db600a44e58363097e12f410f823708ea0e0c3f28c2712aa00a423b84730706309c4aa8b99034a11e423a84bf097a1f942b986db00520c0c017804d070625540d289ed115e02742328ace813b306c1c18955059a0b1c11181b1009a25541038243127a1b9404e854f15b20e7c4ce89a30a2a2c4401d80eb082a06941978235066a092c124402f9842309c1c18473185a12fc25e821f046e15842b886db18361ef460e86a7066604d40f6835305ce308c01784568d4f11cc1c18c2712aa2e640d286db08f2306c0d88c21185a3074199867b108208c43538b9906a62ba45f78b8e8d4f1a9c3e08bef16f111de61e89a7183623dc59d87bd11fa14540148573097e12f43f28c1b0cea309c1c18473185a25545cc847908ee1b6c05385610ae23074199867b108208c46118353076214b429c8bef070a2e3c5dc8a3686c70e04610867513da306c272846506c6153a1c0c46b07021b6424a8c188607309c59f863306050e06529846b17de0e023eec2310c8e1f72265c0f909950c5618a8e7b05460aa472b8e5518fe39f21f4c3e91849280e6778c26872b0e5460e43e787ce3092072c9cb01c90c7618e89f3940632ca008c01113e5113600b844c836706cc60d4935939632ba433c86715a9188649a86208beb17d46134a5397de2332527cab505ad218e2a18862943328646104825904a305a343c7b50d0d270e1b58a9885b3120416c491992322b2a053c0a7184d221e4438c2683db270c0f64a2f98023092512c4bb04ae27da359cb8b1a022e12332c6b3183d18ee31d8c2087d70fac33244218f6a108240fc3f3103d16462c88c248ebb12845cf437b86f61d724a7c94f184128761be8adc8d5703f43554a0d95062b524f5cc2104a601424e9c01d0032022a4dac023003e022a4d9c12f085126c653d891c834f2e6c60e41a1834e068463649a18b46165c55242298b3a162c114497d86f2308a4b4c40f17ad25365938c24925f19ec1f684a316cd24763028c5a805b0ef401683b291ab26c460c451b8a2231dc28d48bf984e2acc5cd87f691532d24354488d95662a9a433c6f91506123472a8e711cd214f4367407980f22daa42dc92f08b1214e1bf84ce907f26cc35447ef8e7a2b123e2c6db0b022c945c247799846072c1bf853d0a21132e3c684cb15a62c120d4cc210b9206a236ac7791301170e60c86470daa170a3d1c1cb18351e564208b9b171507c660b8c1b009607c23c3c37918450436194810c8c7718ec67386308ee7110c212476b812622a239ccc1b0a4e1e1a395c4a1092218f238fcc270efa2e6c0fa46a39842)) (q (ReplayFast.packedGroup 6 0x237c3728c2a84f70ac415c8bef054e20345e08353047618bc0cc8ac70c3a09ea03acbef184e2acc42085b10f2a056415882b917de309c153880d17820d4c1998075158e09ec4ad861c852b237c14a461d815e170a2f3c703184517761a1875e8b63168c2cb8b8a8b57307c052827b183a168c2cb879483c7309c55990bf08ca078a2bdc97b124d08965f78c2715662ef44eb83ab1839016602c822b0449153e04380890419140e29a85028a0f04ac09287f711ee14c2281c3790a210ca660e88410bcd0c9e19483268a0308c4284862a896f1ffc3fd8b92895f19b466b868289031df43e843959d460e5221bc8f70fed107e24889b88817168c57340bd817a009c10f43cf851e2c621a0c5a3070d0c76147861d0cd50bd6198850285c3064c602400581ca3a8c3058bbb141a27c460e861b063a0a4c335800501150a56483830c848714fc28d41ef86d62bfa0d6cc1b11c6117a0a0ce7d1cf63b3c7688293116a174209cc51b10fe1442089cc25012e1dca07ac2330e8a0114121409f813e074c01489df13c21f0c23185311845027e0e98ea30dfa395c15482a31d621bfc60e80291396309426b8fc713ae3f6c5b88b8113be278429088f70a4e309c82a8f73022605044a881ad1832378413f8ad51d5a22cc38387c31dce118c64688f90272027c01481d308c60b340f789cb184a2d8c5be8b7113ae25cc2cb842d011a136c4f585771326036c2bc82ed025e30cc6118c0901ea0d0204fcc1f149a246c629881510563dec11a857d169e308c7c4864502f21c2c388889b103e3e443898fe718f23ff4470834f06be0b8412e825b052a1e1c29f809e85c32e045b88c1d1832307c48d882b102a08d40bb864500063e24611857d1036189475c89df13c2424c01481d30f86118c7738de11ee63a8c4e58c2509ae3f1c4eb8fdb0cea325c1dc80d5200a196405782f50dde03946e641398052074c4ef89e10f86118c6138951035a378460c8f7320aa07bc4e58c2509ae3f1c4eb8fdb16c62df45b889731f3e1c2c268871305c2035406f80db01ae401438e81390b2e10b44f58577132615e4176812f1866302407a8341184504e67cf89df13c2424c01481d30f86118c7738de11832309c4a88f731d4630744e58c2509ae3f1c4eb8fdb16e22e0460f8eb9149a189448d8c53102a20ac7bd881b046a2d3c001889b1fce3ff4548813904b61dbc611413998461dbc11d84530a1204e44d48a411b9a197407280af05ea3e2437742e19f3e277c4f090930052074c3e18ee704fe0b3460e89cb184a135c7e389d71fb62dc45c08d0312e6136c27284b7149a20ac12e825b18a628c47bd8c8b169e226c7f38ffd069e0a54734834d09ea141c5d088e106be108c3968c230c7e114452f906b05c10d062cb876f0682165c13983868683122c34d84af030a0f3c2eb42f5939630944eb89730b262ffc1a0801f04650a5614a8c2285c3401461284d71f8e19cc7bd8b4f11363f9c7fe8a91084641e484585fb09ba0c8c5f285ef210e41d482f8a7511c231e47c48f90852b096c12e876f0c7e017c20041ad83de272c4ef89e112e61f0c06881d300520b846124141822614840e9802903de272c61289df13c225cc0a080d10f860b820a0c9e10a4e00a45b188f716fa153c0d6850908a604e44d38a41183a0a540fc89ab027e050441481d316e20f04460848085c319d436382e10ab20bd44d941138a4e23dc60e8b6316fa278425182950a9e20a40d684530a1204e44d389ab03f2290421b89e10a4e00a45b188f716fa128c2a781ad0a12114c09c89a71482307414a81f9135604fc0a088290a42074c0f789cb184a2dc44ef844108161f0c24082cd01a21b1c20f8112886f04fc0a0823703a600a45b18b7d16e2277c4f089d712e61f0c24080d1086e0af42b280b70d81120660c83c105de246c4c9842d183d107e17a893a878306343278177046907be60e89cb184a07bc60d8029078107260e482088783149416c41ef939630942bd848116c62df45b889df13c2340c4b981ef183223f416885b10bba0f0420f823b0a02107c3b889e113be2df45c084128a03307c2cb842d0aee13c628084bd0b12136a20fc1ef183224c422943c19a0627844ef81ef183223f44e58c250af612042d885dd16c62df45c089730f5a238c36c88dd0eb6307c2cb808d0aee16ac5fd845283df272c612857b09022d8c5be8b8113be0f044e58c2509022d8c5be8b8113be278416885b116b213c40f788e30b5627fa0f7c5b11396309424082d116b215ec4e88b7d1702277c4f081ef0ee2104a0f7c2d10b6225c44e58c2509022d64278857b13a203445b18b7d16e22e044ef89e108a607bc29282ef184e1c7c316877d10ae19f446c88ea87833084351850f0ee20f04133841e8b5713c4612857b09021dc41e0841f09460802209c8570d0907be16884130b5216c44e58c2509022d640f784f10af62d8c5be8b8108a6309c100871f0c5a1df425185ab083e204c17f8a9493ff114c2928c270c5a27a63be832e93a303445b18b7d16e225cc60f8597085a0bac2bb8501058d1a8e4ef89e118421eb4351462f983e066431749bb9736309a4b7c85b0c3d253e1b58c2290b70a4c42d48fd985e308247acc2115fe183246acce10cf1233e4e58aac919724042848a6e8d770f74207843a8c27244c177890d0622) (ReplayFast.packedGroup 6 0x1a4c3558ca28ee714f43c34513893e02b41a185128ebf307472b8c1b15aa0d3437e814109e91a965dd834c802f09542e38c870d49003e00780170d811d6e29385168e3f054c05181508e17309c4a88b0f095d1bf660f8ebb04a63a8c77287c88ddf2c2462946d585ce31a461146cf98423b9c36a8c528d830c8466387590a8d1a167388bb0875f306411683af0461198e64683310daa3b92137c26f04c23aec7678a46895f12bc613464984ba09645268cc68c23307475189f118a618441298ee48c5f15cc85f43d7984a04bc1eb45e790c2307a2f2c0af0d261a5c60c849f16c1173e29f813885772acc15d45cb92fa1eea2e1c90d0f95159e5cd8ab30b610d96011801d06c913ce129897486bf3f6c7e38fcf1fd2159c1a788e106be108c3968648886b2bec61342c384aa213416143938b96172431843259842244c279431b984a270427642f59d8e3b7213dc90b124630d2103c785164506fe1c98f7280db306448d831a807b00f40368434804b00941d940b996c23092035ce7b1cfa20844138c34803f007c06f8c16803f007c4208c1c803f305c0688c19003e24e460e401f984e305c55980d118322fbc00f82b9056a0354611863d037e25cc4f085cf01aa2fbc035863d13c2007c0df8f7318460c9437c82a300162b5475986ff2126309c1128c1703222acc83580d11832035c06d8dcd05720ad415882a70536160405c80d517de309c60b80d118320bd42108775183902e610384a30172125c2c481b915d208ec3368509119626743ee4207a17e03545f7863d1396309426b8fc713c225cc0df8e571836309c559854d1bc2306480282e71fb6415460683f90b462efc57b8ae9183e3aec5fc8ad90b5a1c1c372820711ee149429084f70d0a2ebc14585c3087e18d4072827a8b870e1c0578c1d0b863352103cc2504c627d4103840f01f6109a2e7c6890b9e2fbc31e81bf1832129c48986cf08421dd460e45cf8af6128c2f485890476142446589970fb915ee6138b470cd901ae6118c1b182e035c06d8bef184e0ae415a80d5053615ec04887390096149c1b58b2b010a160403888cf0b12309405f80b9116201ac1ba45ad891610f45eb449781b6035c0dc858117150d064b983dd16390c362c0880c85eb2a2453884fb13c2232a0dccb47184d01d61ec89688093306c11580490b59007e6118075182e037c0c885e70db60ac41538497044a035415c8c1701b601d406b858101be06e43178c2509ae3f1c18688f71b9a2fbc80281910bce30644898de104fe1be4151800b21261b6c7ed8c270ffe3e242e780af145618f456186c11836395c56a85271d663dcc37f8341031a3e7c0cb87b305ea007a1a0c1e314fa179440d8635162210fc1a08072892f309c5f78c19094e244c06a8a2b0dde28ac5f7863d13c21f0c60c84a712262efc60f849715d61b3c3318c1c892f2c0c24b878d0a111bbe03987eb0f1a1b3e31e89e11832232c2298a850c8e1432232c5e51035078e82a8eaf0c321c1c0f1870d17f906e61868dcd182e037c06d807501ae160411281910bce424c36d8fdb0572035473481b919b63e246f0827f0df20a8c0058e71091a3acc37f88f717de401460c8913184e4154515863d13c2272c3608c251f8e306c72b84d70a4e0d347b983511d5e119430c83310e0e23e47ca870909a21c4c38e81e31f3a3e7c4df8c1d117e3354323818c8373179c60b80df17de064460c8c2701aa28ac31e81b913c21f0c465878d0cc630722bdc47f184a2a244e58a70861b305c06f80db00ea035c2c08bef0bce306425389130db6309c15a80d5145618f44f087c3183a0ccc42088cb04620c341ff8a7b150a15ec3e088df132e280a360c93108fa0ce42294685984e18f44a88b5d0cd9098e2a7807b050909261318233081e0cf45eb82490f12307a341cbbf0bd519ce25c8c3517222e3a334c0a5003d18be5f789cb0c7918ae29e836b0d9d18761b58b968bcf034460b450d963e30621b2c40f065a0d921a9cbbf12b50bd62d1807280eb308c15c82b50a6223dc1a985110a6a01d46138a2b17de0ad415c853111ee0bd406a85e712f6143431e89e108a61f0c65e8c1c8bcf06e45f780d514de037c60b45e5984e2acc4a88b4717e9143606f8c168373309c5158bef15660ac415380d514f62a1467c8c1701be034431e850d18321f0c48984a7196a125c264809f031a191c23e8453061a1e340dc8808892f30644898073092e168c3c685e5046223ec3ee4353984e03541bf837906ee14345158c1701a2162460c823b12261f7411886270266063445f8c1c85eb309c55982b9056a03545798b4b06fe0de41bb850d17de28ac5378a85182e03442c48c190476244c3ee8231132e04cc0c681a7013e19b213dcea313e20bd208dc1a1013f30643b38abf102d01d62f382b901aa01d46128bc117de046a03ac5e70572035403a8bc1183a309c60d877d11c62cfc5f78a2b0a1a29bc19789970c5a1fba03ac0750bce308c61382b9056a03545f78a2b0c7a20345e0837714de2a2460b80d10b12306411d81a7158e30745f78c271566307c4268bbf1716243c4f085070fc21f4c04f864080eb179c6118c27145601d45cd8c1c80eb307415c82b500ea1a2415882b917de309c55988410b62035431e89e1056a2dc44068bc104f60d4c53787c30cd233143a38a7b150a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2430583310c3623e47bd80171f222d3c268889b0e263f9c38e8ffd0e522a442119079211617ec26e833f17ca17bc843907520be29d44708c7912c204742fb81850e8e39a208cc1191839051e2c4834307b617a45eb8409095230745cd811997761be4151800b15aa3acc37f8e5718362fbc6138ab31f122a8406a8841118e0ffc61489e11482277c2328881076a29f446f859b03c5013e15c802516560ad429888f7182e309c55980d118320a6c15380d5121e0b0c3c88119009e08ec0d38a2913c2277c2298c1d0f862b7c28385a10d1a22fa027cbbf182e2fbc613822505360ad415c82a705860d0455980d701b6009400f84a105621e1c08285890a7e2b841a185e9009e2f5c20484a8823309a45df829b056a0ae415382c301a230644878025184e2acc06b80d5131a139c0a38c27156608ec0d38a2913be114c3e18adf023218520a3c787020a162429f80010f861bb208cc95117e902f67e38f8913f6005c7ca84d112ca415405e408985c2307a03bc43f184900b62cb802c807b307c052803d050100b61ee85d6804f0d0c05f8bd6804b00944208c1c804b305c0128c2717de1b6c19c807701a2036c06b8c190b0224c40dc8088804b00946138bef0db614f429f84f700ee009c60f801f0942089415a82b105360a9c06a8263182e034406d80d71832160448981190e2a309460e8b9b0666159c4c8802d011225cc45e86470bae091440241199082307205ecc251f8e135c6694077984e01dc4a5802509ee14f4000810b0232009c60f853f13be1424515814717de277c08581190a122ae46138a2b12961b6c00f81f7167e02f460b4147982e2fbc55c86db056a0a6c00f80d101ae06e42c480e118321604053807114f62a144ed8913170a083457b84b9118a2084404407793be2fbc03b8001184e051c25f88c71839051e0718c191272307205ec08d037203842bd858115d2276a03bc001053601dc0388187182d01de2c48c16804f09a45df829b056a0ae415382c3004a14fc36d8c27003e12845f78027097e12f42c48c16804f009c51089e113be14f448684cb0f8611b434a82cf17da018c0a38c16809f1e444868bef0586009c5108ad3159a2b444f08a511482277c44189a70f8604cc1674025804a035c60b402785861302012c02717de009405d86db184e0ac407380e30b0201dc02787951839009e60c8c17004e009406d858103722fbc06a82e7184e28ac01688411839022622987ce809f168c1a9402d93ce27844404027804a02ec2c4807100ee08ec06d858103722fbc19e86db184e0ad4158829b003e0a9c06a88bd117222ec24b89e7177e294422982850b56191c14b8823009a306c1078745011228441d44025804a168c36d8561184e2fbc3ca8c1c804b309c11282b1003e009401384a1146a30940188b60804f307c4ad8a0b00ee02fc0714025804a009c60c8bef184e035460e88c7108227844ef8880804b007c25080250b01009e00f84a1004a1b6c61388bb055a22ec5f78c27003e009c25080250b01009e4678fc7044a007c250826d085e02bc45d88b91832009c7c48aa1153640145f78de10db609a461382b505620a6c15382b901aa0c24016801f14a222f460c80d5017a08ec03884530c8e0a5c60b804d09fe1e944e3402d928200b41de80630cb206ec0278c27177e17ac60e404f8872103c027824909ae09fc37c82a300161b6c6138fdb183e3aec60e828f07fe238c3ca88e70e02373472b8ad504c612e47598b350b3611940df909304dd0c264638c1c855b30942c0871484df03940f1426d97de309c4b98571118e3072013c0df182d0096013802484d3064460b42399816309a0b7c5130eb105a66f18c19182e056c136412395660eaa062c9d712e62dfa051cebb1d8501b61ee821f06421daa00bc7091f123e52007cc1d0146378413f8ad50c22395c15681690146378413f8ad50c22305c60c85731cae306c1f98dcd14fa37e46fb89470e9e031412a8c870d9e306448985c7091e2d4c30687f50fe6308c29e8df91bee05bc3a787530db2005c4738c9301961f6c3ab85b70ad2156c0e5800f00da2a8409184a10a7a042c00086c106fa24843ae830904de309a091c2310472312431f8c250a2e080c613876711ee15fc31a8269107e30d2036cc8704aa171c60c85bf16a6183436786d9091e16bc2db85690ab6244c03683af024618f400083870d0e1b04612837d025e148428b43f39836072c0518de104fe2b542b9801518450ab6734834d06a23732137c7670f2e21e20b4c0a31bc209fc56a8611182e395c00d801d02d203946e640a39cae306c0518de304fe2b54308826f045e13d440c426f8146378c13f8ad50c22305c0ad826c818b307c18e86fc8147308c0518bbb15aa003c60d8c1d1d463ab43248c1704a60574289863f1dca314c1378c85093e207c1f98343087603141568e6900c214f41d942ad953e2b543088e5718361d7c1a68bcb0d3213d44e989b5112a22dc62b840f09f2257461289c1143d028e6118c1d17762b547518ead0c92003c36785731836307c2a38c53093e3b9464382ad020a14c43c38e6911ee1484292853f0a722fb405141e5953615aa00ac00f03ca1dcc00a86c08ba3087c1cb8b368147309c12a891b0efe202c72b8c1b15aa0d3430884f51cf639f41208a310ba21c2c0518797139a) (q (ReplayFast.packedGroup 6 0x12c06881bb151229fc0888c25025a04a461181f1183506ee26a80ad0db22fbc60d82eb10820b3402580d109f6308c24f815107161b645f781bb0cf60f2a1c5c7c311020eec435838b184a289c1e943bb8776306c4e589a1119a26140e9852716ce24f41fe85d68777309439a812903e3074c293836b077607c2232c27f0df110ee7598eaf0c31107620e8edc863b307c75c862505e90a4e14989d310620c7221ccbef085f238c41985c3098e20ec5f7884d177e143c04c8ac11705108600586ff1d463ac220ecebb1d8d104e0058eb30dfd103660c8de302b60762204c3db0bb9100636d8683184d0fde00586ff07e73a8c75843e19d72307c00587010dfe18947528eb0856b0ad460d43cf96021e8a1d9c5b115650d762e9835c87631ab460d435d8f26284a122c9250b41026660e8099048a309a1a9c9ab1352128c3b042458dbe1b841fb8bef066620ec1d541a588e6172a08ac0230489026604c8c16816330640308c7081330ecc08a8c1d07622ef45df8c1f0db230640568b7116be168c06a850f0dbe1b840008c23016202641a9842f05ce33b46134099815a00b46128a7f129206942768431191202621a9cbbd07ea15c45df8c1f16d2168c2f3835d18360d4c20680810a090d7605687bd031e0eba1a9cc1f015a0d4c1ae43bd983e306405682eb0bce1b721d9c6d90766306208acbbf183e30741d886d918322ef45b480d50a1e00043ac8c2304a6045402e8c1b0c2610321d9c49f18450ec661384210eea30721d7ca1d02890dce6138a8b0eea2bac33f4353983e0bac0188280868f00a45f98b948143306406882eb01410ce636d89348613306c196852719850c1e36c832486030134025867085c3199c6688650859f187c503888f079d0a7e6138b9b156622fc11a8cf31519099e60e86810bb5092e60f8833121e1dfa0dec82901d906d660c80d1074e13620a1c2310ee2104a081c029096215da078c9451f121b9a05bc0b7183e094c6108c1d17de040c0788a43183503c608180f1016e307c1298c2117de307460b856d0ae609541bf8c27173628cc559864b0666239c46f81151832123c3068309009e114c3df863d11ee2a8454d87f709921e3c3394115943a05ba081c0b7183e094c6108c170db230640818c1b184e094c6108bef183a09545198a1d02dd040e05b8c1f04a6308436c8c1917de307412b8259182e095439b82ef098e143c000821f00ba1cea05bcc1d016e308408186df14b6050c5f7856d0ae609545df83f7013630845f7890d022a199c43689790601040e05b8c2117de09544bc897b06e61ed42298c27177e2e6c5598b8e816f02dc1298c1706fe06d428440b7983a096c12e8253182e15b42ba85650ae60954081821f19f227845df8791037a128c05b824b09ce3064068817b0bda1994554886910ca23c460d8c271566099a125cb670bca309c32d8ab31736298c5c741bd86fe1e020a2c49f0ba1040e12984e71832051434b849f183207ac08141459832127c0a280af03d6040a0a2cc19093e017460b80db0ada15d42b2857306fe10bc0a282e706960a7c5df879115e61fac613410380ba305c06d82530ada09541bf88e908e20afc0818148836b307c3c5823b0ada15d42b2857304ba30741678c1b07060b34437851b03a614fc2678bbf15fa08e417384a3068e1b0c2c4815d08020afc60c83b112b21a64444411586fe04e43e185cf0a6a1e440de40f18ada0dfc5338a5d1496295453280f114ba299460e8bbf04aa0e0c08a8c2681e3307c12c825704a6308460e8a43182e306c078856d04a6307412a85731486306c28d8c171842181c473857505c206d460c8913094e06c43e384cf184e22fc091809f0c8a2eb43c7830681e30c2460c815d0496144c6128bbd12f60fdc078430984aa2d4c2844307860e193a170c92f18490b3e4278c2685872eec56a42b591aa19f2158cc271732029a156c2a30df22eea153cab30e290a6e5da8d0910390a5e2e48a1684df0b6c471865e81d3126407483e508d509b619f85cd0645052e60c8495029509a63c5841c84933e2461180170e1a30e447c4245803a0cf435d42258a5a32620a8c15500ae0542106c5890023087c31f803f0021078e322869c837f309c559407787c2272c03b8bd68377278442a84830e4e29c20dccc2108fa158a0c3cc230686061a0d3c1d309b5061e1bb83b2830b39a431c868482db22cc64641479d4622ca08cc62b1952019a075c52b0a6630ca027c9e103610096147866b000600b200fcc1701a23064012801e807703ac30540259272307200fc03b003e305c06f8bef184e272c06a8ab3004a0ad415c8531194e29fc616896d09f605b460e403b803e305c06f8bef184e272c51a8c1f0b4a035452b8b991566009415a82b10572144453f896d09f61f3c1ee803b083615da00fcc1b184a013c60f82b9004a2cac7b982b50a6223dc849822509ae3f1c60b80d11bc2306406f900501b637341348c27003e12847ed82b1028e306c612804f057200945958f73056a14c447b9093044a135c7e38dcd003e305c06f80d118323784802826920d6309c7ed82b1054e069c08c8bbb0df20a8c0058ad51d661bfc5fc87071d76307c61284d71f8e395c60d8c2715663e242a6905509423f6c1ee8597007a080c60e8ea30116141c614885b1d5a206c7618a7d0692) (ReplayFast.packedGroup 6 0xd7c61241d988ca07621cacfad11350e367d6893687173eb4388401793f6005a1c4c9fb1f2d0db647c801686cb23e47cb43319db60cc21adcedb18a50c5618a8eb086a30c54759400b862a002a151c2a31d610d361518eb2866f0a8c00540e581ca17fa19ac0e50c150ca60728eae860f2eec2fc430197761be213fc27f0bf103d60e380f4855b27cc1ca42ab9152309a074c5c501d108b611687dc854f1604200429d860e3082134c7a704d10a5e1bc829680ef275c03b427792be1b52027c6d3009d07c62798c20834b0f640d241d793ae19a20e7cba50769053e2f88c268217042c0a741bb84aa0cd20d3c2530e4501061b6804081f303e4411416d8d8e308209dc2ef015e04ec32c4169867a0d920a9cc191bc6056c1c44147825e0e1a0a1c7a911d61202063c97913aa293a050c5bf0c1d019660d88e313d1011e55981588087010c6108841008e1ea45dd86f905463b946e6806500862fbc610406594320d6c2068421091a051a023c0431dca395c15482a300163a8c75886ff055632344598ad51775010e0218de104fe011c60c86f905460f847518eb1063a0d5464683311dce151c49c8ad480a72fc43154047818e010c60c81530b9217042e6814302a617340298c230dc6170405080431832054c02986e318be31f40638de104fe1be4151823b008e26644cf820100c9011e02385cd0b92035427d893108a62c944dd8890808f2b542098eb3008d028606b80db0086378413f86f9054630642c4800107b60cac2268c2708022e6c21082ab191a028456a8931098e114c3e24143984a272c087cc750832300a032c0910dca2b12029c15318fa031c0218de104fe05a4773810f059a069c61180431bc209fc063815302d2043c166804b0b9a170420b8c2508fe01940218de104fe031c0a98169021e149c166804b1dce31f437c82a300163064029893d051e24c46138ea3173617c4758889112961bfc4f082ab028605b20d3c6f9054620e44b384211cd20aac7388c8d091a02820b6c41d1919014e2e685c1082e309423f836b021e149c0258ee70b6a16f463e86f905460dd41cc88b109460cb41198c2700a62e6c2f88567114a22443598ad50e720f144b9841314760aac1c38c8d04ee02820b4c5cd0b8231f460c88411272244c14e8bb518361ce40488c250096021423f8c2302d21edc3da8453137622420b4c36b1836149c2cc803980ca00e41848c6e82a7308c0218de104fe1be4151836b10ce104c7598153003e3b9c1558c8d1d4622ca0a9c0431bc209fc60c81530086378413f86f905460dac4338eb30826306416681d30c56136c73489391cae0d3475188b306aa0cc44f883511b99054e60d8939021d051e15580a1191904a616681a6821f3b9c37c82a31caa28342098eb30556323475188b2808f0aac751816c8087051c094804700861b6c0338c228087010c37086df0e7a309a021c043021e17340a388e310821ea409487cd0fc60ec43be8c26828f04a40238bbb0df20a8c77383f70556323437c82a30db63a8c75888b3141a39540338c228253010c5dd86f91cd20c540948e69062a010c49c8de304fe1be40c2841302d210ec0e789391bc609fc37c818513e104a677383f7055632340c28eb31d4622ca087c047021e1b6c0f0851d0a7a308a087c043021e39a418a8043025224e46f1827f0df206142098eb3028e0d545a681688253074c1668e69062a034477384db07ee0aac646831d1d463ac2087ce69062a18e40ad8e550552061420981291272378c13f845908763abc1aa8331079a37341c440478086011c087812902a6228c72a8a0d0e1d054e0c28047021e0ab477380d10552395416681d307ee136c1558c8d07e60c72094c2ad1dce104c75982ab191a3a8c459410f8086309c59f8b9b0efa1ea44718bef021e213c66286e10dbe05f2087c0431272378c13f86f90546307c75d84210252074c0f08185021d04a6175804311c621040238c2717361df406883370d9a0ca417f81290f522cfc169899b0be104a616382530e2a309423f877d167e1ea447188850902204c5a8410f88b23acc5fc86d1039d011e0218c27167e2e6c3be80d1008e272c4ef89e1184a215c23f812911c60a743108301021d04a60218c2718fa2e6c02389df13c2215c0948ee702a6010c6138b9b008e277c4f08ea31dce03442238de304fe1be415183f71d620aac64688b3030a02c46114153983e050c4988de304fe1be415183f70556323418e8ea31d6104a659f80d104aa20e44208b25183e18b417582d30589011e2e085cd01a22244449899104aa307c75d8ee705d60f147518e5505520a8c1fb8eb117760aac7638a0d13c63232021c04315aa2eea021c0431dce395c15482a308263acc1558c8d1d4622ca021c043008d02867598bf8808f306c166804b01a2011c0a98c270aaa2d143f64047983e309c6118c1b059a074c06880a11836149c025893d06ea0dac23f80468143309451a404787320c2402340439082306c166804b01a204a461180a1008606ec61381d30a4e2f3c1b582a70c9a24f461288a506ea11fc45841bb98462fbc60d8c27056621040688b9b0ace2acc5198bcf112205644b9812d893e0ef2094c1bb03e2306c16680d1104a04a4096847503ad07c66128c1b10822f3c14d41d783ae17243648371071a11aa0ddcc1b059a))) (q (q (ReplayFast.packedGroup 6 0x7e416b81248267306c471829c80c708dc29e8063175211d44aa81330fee10d436c877504e219bc676875d14e5079682a8fdb09ae32e200ac163002609544058014817b14445e186db0e1500560b1864503ce058c0f2824b184614f460f86a10026018c15b853d03ea3dcc7ed8301066e3ae460f86250e02424c1bc837706fa4014751832105463b9418e8489191a0c1431780bd0ba20052182c689117d0ade2888bc30db616920fccfdb2126003c05e41f586d60adc28a41e7946a307a0f2c163183e1a8418288f70496191445f4163982e058c5778c2282c707940098c171846306450e8c1f04aa15cc5cd8bef18f612644ef83770642058a0f2cc1b11c61df459f855a802b005425e86c0839f097418641b189be15a20d1cc251f8e135c5ed41638ffa1fcc199816283372a140e7418787ba0596207838682c7143c3184161936a2c620afc4a307ad050e00f8740826714f458083cf1836255453f81328027050c0098c1718462bbc5808c1b079e17145f787f30951050e60f8013146904ce0b2815f026618ac4d241338c5626b45e140138026306c4718b3f0efa13fc59f86cd117d004e0098c1718462bbc00981cb182e308c2e2884117de1fcc30641258db20ccc32384b713b208c441e81b10ecd004e009853d1845026e4718b3f0901004e0c38133023e04940af801311c62cfc0a140138266308c6128c17002612f425f864502c5004e6e683011cae0c1c1a6831d026605846fc811f024215f4612856109ae3f6c7c48c23066e307c3128eb90e02004c8028fc7013615348358c1713863dcc383870d09a23a8c82a87131d5a3b0c4798bb318c6191460c8de3019a0cd47728c8f0c3e2fbc4b08c3721260d7a0c3cc1b11c62cfc3be855a8267308c0098c25182e061c25e84bf02c612fc36d81cb184a0f746118c1f10661b64125890f02661d9c47b8b3b166a14540f2837f0c7e024c5cd8bef0aae2b643a88a6f19b21d542714187984a308c60f8833182e018c5cd81870396308c344824b117d061e60c80cd093e32940c3815d17de31ec11d828308a5058e60c8ca502b904fe2c3857681b30de42aa80d914bd04f63cc81cf099104ce12585988027305c61283e518460de429e847300c6124452f818700261f9204dc09b182e308c60f8bef173621042588aef10c62acc04c8b1303ce2b642e5877d0eea12bc60d894b0b8a1fcc61f409b8bb62fbc2588c230696150c5cd8833182e072c0998aef0b2a17144868ab301362c4c36589df13c22b6409f8cac8267072c2e584b10ef2308c4e1845d0a862e6c4198c170a362acc09e86e50ef61dd40cd87fd188e306436c8c7b16e2114c415813f026619040fc413d8396308c2588ab30b961de44e18bef173619fc0d1816102ca058c0af89a9150a29ec2e984c903ea244409f813d0c82175c31d41f596162fbc23783ab02aa114a0d1c83303ea19fc2d086b5177e22fc57881a28bb7306c4718b3f0efa1b3427f88be88af127c22b872a83f308d40fc879c8baf033460c45d391be240c44c86ae8ba30c1c3988e568b9723dc182445d956620cc5cd8bef08b906de56c81f5036d0c6642d83188b8f2fbc2298a6c8b8b0ba4166801f04a60b1a2e1ca53005e1de22dfc95115c516c623987e506f2297a2d5ccb707f9079655081e48b53309c11a8b9b151916963858c1f184e1d9c3fb85a1046a335c3c487e70d1d16666138b9b0fed079639081e48b1703c47e744e58242139203ace7100e90b5e4bc89d505ad15ee1f5815c89833aec2604575894612ba2b6c84117de309c46381d78ace075a2b4c453173631ea2b0c84117de28ca2adcc1b0fce28b20a6c14d046513e663384f88aab0de424c42f786f20bda2a3cc79071914ce6138955155d13e675d8ec309f20cc2295c31307290a4e5b9829307f910ee7bd843a8983319c260451798ce32da27fc16302be19e221dc389087513e67518c6489ef0dbc3b144f595661e52279cbe5212617ba276c121024e1396098829e89b33b9c00f8ee489ab244c39b8e57060d132e4e58b8e8147307475188391d5a028a1cacc6312c60e52260cec307f912a661086d918750a06177890d0501129e18e8ea51165126629e851a86cb3dec1b2449794da0dfc4378c22891b056c2fe448784ba27b2241cb3f02f911f67be860088f32efc24343df87be2dba23acb0106f6306a236cc2101a2229a235c33518ca251c56d42c598420b1463e865e88cf16a42338c1a823b04746114459860e061472b444d8696167c24f8b76877739a41dd443b872a3e247c844218082087a015cc19015a00aa20fcc1900ba0c4220ec93918310a46052858b05220a02209c2db11c61392206c77d184d05563da89ce80ab30640aa805488032acc61341a38302068c3584307860e2ec435b8b170d490ff67518c1d16e60d6c3128ebb18c90fde11a876718610fce613895117b101d65d8893f04fd0076248801d067a01d21f0ca9b14f629da1edc60509722e2a1e9c22b044e107a042c739010a02421e6cc230c7e11e21e5cc2517521a7a05cca570e5602e2032cc1b167e0192187c34d17f1087661087b718750196316806484370184187421992aa29fc4d7421797d6086c10c8217043a12e4091427f84fe2ec435b8b171929036606c85808777119473886b7030a395c64a43b58652319c31c8e5686bf) (ReplayFast.packedGroup 6 0x16241748c1900aa093405685e700b6103c0808109036a10cc35e80c28193309c3b387f715b210dc6798cd90bc616a204dcbef184e032404d801302e603240e580250136078407c851d0a7a308a07cc0c9184e059c60f809b0d9a050c4208bef0ace009412983dd0aee0264559801317361df44718b3f1782066c45f80f915b20c7c3198b0b03da059c60f815f027907b60b582b5065e1ebc41689e10b8e085c4d841cb8d7a30920b9c4f5118e05c64ef89e10f5a2acc5cd8841167e0dcc118883b01f1059e6138ab30136004c5cd80c902b206c404c80f88287050c60b8025052e308a0a1cc2701922cfc3be8c2508b606fa08bc8f70a31032660d809b0192270c61140c9822e306c61180c9004a026c0f0814304a2093c3b9415f819200941298c2302870324012809b0286305a064cc230136210460f8bbf051a00940f08c270926146429085110ef203246118c2717de307c00a802504ba096c04d81e10ee503265f78a35184a0d0400a8013049613945cd8c7b121e2acc00f86890a0e22fc60b82cd019a08f414b82c705e60b7c09780c91482195c32a83c1015e059c1c389ab0aa6057a064cc2505e60b7c0978a6f02e6128425183d70aa615e44948ca3019211ec1cd81710275045e08b813c834b153c13e413d982e2bbc6114117984e307c01281e101362fbc00a8c191836305c066825b04ba1dcc611409b804a309c2e08b9b1082173427a88c7156627844ef813d0efa2cfc08b8373107608c428483630c5a1f9c04d413d9836308c01285c1184e0a7460f8c1715de124c2e485cd118e277c4f0884111020ccc46f813d0a12079a09ec0250b82309c14e8c1f10820a6c6128c17011a1734463897309ea2ee4559819b17360ae41ed813d014e2b6425186e50bd21da400840a99832308c05483cc8227127c030871e815302a410d40c990b219da043c3d912fa247a02fc2fb03d900965f7802500be1ea450c405f852a305c5778c22804b2104012805f01921b645f787571836309c5598b9b0336021c0e5848f066612a422987f50fb6231c091863d092e172c5768a9b0fd21aa425c40c9852a305c5778c22810f309c5f78029118e27844ef88410ac60a5460b8aef1845017e5f78c1700be309460d81cb004a021c15b8c22810f21040438c27004a00a427a8aed00be2acc5cd8295182e2b643728c23193616cc2dd8c2507b2306c0e5819f0b3e14dc1a5849102262dfc36c8917128616b41058441015e13f4290857f16660b8c16a8913197e016432c80c9062d021e02f8c2507b2306c0e58c27052a00942cf8c17183208ac17c80ad0936034c24a81a5044e00dc0a586c5053a055c220898b0afe021c105405f97de306c613895503962acc5cd8295004a14dc42084cb15da12bc47b8637096a12cc02f422b87b22712012cbef004a0b0c3d48a18804b2fbc6118025183618ac6138841058600a446389e113be158a012c2c30db200944718841064a0b0a0ccc00b0dfe3a8c18a40d98b421a32012d055182e0b0c60d8bef10821b643ab8c2705ae309426b8fc7033615345598ee51ee6395c154833709aa0d3437f848920d63f6c6118f8901b2401416c884117de0b0c01289e113be158a012cc1718460b0c60d8bef10821b643ab8c2705ae309414a81991bc203648028b9b15663e2482a84d71f8e066c2a68ee51ee6395c154833709aa0d3437f848920d63f6c10b8c7b024618f422b8ebb061e2eb454d8c8d0b3624741b68bb3166a13446318c290e161c4c7f3802510361c747fe822b0e522a44761842316e641e47bd908b1f2231e44708a7520be41d4843860309ba0c8c5f290930bdd0b6685f801509ea0ffc1878bb90b3632343868bb309a2318c3898fe70e3a3ff43948a91084641e4845909309dd03665cd884115662fbc60b82c30db21d5c16b8c250392036446389e113be158a06ccc1708e60dec01480d885af2acc36c8bef10820a6c4e582d712aa00a4017821711ee1de425783e102790b5e36c8841053600a401785c305ee308a161c295182e2bbc61142b787b2140c24883791956247a14ecbf30052005214acc2715662e6c60f8bef18f605644f089df0132222a146c53d184509666e68a0883372f9c0cd423d8a4a0b620ccc59707ba084428987550a7a072c2bd81990479095e613895517522f0c05e88870a9108ae13f83291b99045e6138b3f0f5e1ec40be405f8b3e308c08b834b0922017c18541f9984e2ea460887670f3507d6195876e83cf2a6c53d8a6e834f12ec5ff40a5814a110c1c3411388e60f641e9822b044e102c08981a683870a340e141c992e617ca0b0cec30652058463341a7803a08ca0b1cc251836012c0e4413390820a5208ecea30dd1008601180210239049608f81210af9006e09581310af9006600c801b0239004e0098125182e308c5778bef118e277c4f086470ff63352092c013183e2e6c559815880c71fec3238cd4802b2efc27a40138026005403181cb1836119c0b18bef034d018e00a8013184604d429e825704b2058c12a8c170ee62f0c36d856f097a16040318c250b62058c32290050026005412a816304a604cc009801504aa058c129812511c60a72092c013002a094c7728301066e3a8c15186ff184618ac7b9848904b2095c3b98c17026a09540b1853d178613ac36d858100c618bc16188b30cc6)) (q (ReplayFast.packedGroup 6 0x18e0318170806b0dac29a849f13da05cc28a80e3043e017401a8391077d082e551875a811f3e24047416b97de05aa0f8cb9b0e7a0fe2073c0e7183107b60e9845083cb2acc54941df9fb6135c43b41a39fb6068a0edc1db1705001600288b70559076e6838b8883af2e6c0eb89e6824b307c3c881250b36242456441d980f23b0a06cc791177e0d6406c896a808f2e6c02341d183a22b620e7c12b01b320e406c40b58a7a02d20e6ca2508a105060a0861e8397187c0a085fc813b16ac31c81411cae02720e3cc1f0d22227433241038af2160c08141c5983e20e45df827911d906d67ed84d711b503663c8891b01b106ce0d98a90827f15e409f41b389ae2f320d7cb4b123106463e1871a80bf14ec02f418b8b9a175203bc33d00ed039e073841e81eb0a8c07a416782ce2a420c4cbdf046505e660f891b0f22118432281ae82e707a418140eb8afe03ac28c4171860211620b5c9df0809058e55980fa82bf0d445fc4159862a0c7208ccc25012e110c21340fb973a20e45df84ca81270f1c5ee4065819209b201fc0fb002630840328c1b038e1704049803f0322308a082c1e710f9024e25e84bf012503ee0098c210b82004c6108bc1002601940828c1b18420b340f88c1f01f6071c0af883914fe308c0bc85311326309c47b82ef09a61dfc45f41059842306c0e381048127024c610410582e61ce44c982150a3903ee07d80131842019460d81c70b8212f425f83b902f2308a07dc0131842170461283dd002630840328c1b059a071c294815f03e2307c611810501ae03545df8839070603ec0c48c271736141c3b981790a6202ec0b182c90aee1484177857910b21f4c245818b194602bc13a40fb80ca306c0098c2118460e0c08280d7184a0f7416681c70b1e16142b2855313260b246138b9b0ee614c405d86890a420f5c097847b0946109456280fb0dca328410981c4820b004c6108c2300ca306c16681790581024e2c482bc80cb1af4009817102be01944bc809280cb004c61081e10b8204144c982ef184a0f740328171183e057c41c877f02321b6c25e84bf0aae053c61383b90b122e6c679877d0582104c3fb8a870c660bfc0ac86788233004c6108c2303c217040b8815f184e2acc29888f70efa2b144a58092820b308c0098c210b82096c12e85730209024e273844680cb004c0b88c1f184217040f0815f00ca264c17782f105e60b7c611800d0a7a0dac40681190b02309c5e1851503621b6c06b83f50efa148c160841301262ea42ef8b1b04ce0fdc17f87df09fe1a2c09d80af199e05aa049cc2508fe04bc0498427084a128c2d341b18a3e31ca032c0131842096c12e836f18460034032419181b60df40ef418b953e0cea0c4c5450311027604e8b7283130bcc24e414382860c1a0bcc5c104b6097408284bd041905de5928a3282e7308412e825b0b82078427b836f174e012c25e88af044207320b8cc2104a62d5a0b5c653105e19e20b3c8c910ed058e61081db04b6264a0afc0131832308417880d107e21704439825d0ae60414611415982f20d4a009c013184d050e49f868480c709fc49f80628217417c085413d9ff20d5a08bc4230e59042e211907a82133f9c38c40f99fce3ffa005c00b0e0103d619b86fe81e7002c37f40e5a17e1cca066d0bf0ded032685f86f481870bfc32d4065990e073a02fc59d00bd008e0798064803b008c00e40bb8b5e08f2058c2e1184102a61488c1e813b01e4072404f908e013a04dc3670811010607e810a801b0034020408f8a56308a03cc3070651018e0ec8bb080b71d9c2df823480ab045c45f4025876205ac425401582d61fe40d9823480271584008c0151272026c00984b110822fbc36d8417184a009460d8c17032212cc25a80110136004c25886db184e2e6c0ac4011983e02340088c22802b009404d8013096a12cc60c80e305e202a2009c013184a210404d829b005e305a009c0151272309c00a8c170c42210404d86db17362fbc0e4805b0026009460c80d100aa2e6c36d8159036215cc11b8c8280ab307c2b3806318320bc460f80ad00f203440f084bd0ae62f8402a82c680c70fe40b888c680b7009415c80151846016c49c80b080b710e460f401580b6306c420809b004a078414d8c17059a023c046801508fe149c39c804b012202143aa807103120dbc0c584c5098622c42ae809706ea308a00acc23004a026c5f7884100b60a6c60b808f013a309c7b980151d761b6c5cd81c90ace02341748fc7217e395c15483371836078429e801f052e401484980bb004a305c047805b0ada2fbc04d8841013a309c46389df13c21b6c5cd81c90ace00541748c1b059a078415984fd04c603d419e843f040610cc031881081771d045d78ea3049e0a8c008863f0dfe02ec2978515017a2f0c50585ad0a4a30a46f0828b103609fc17a8ead0e0e3b0c479836d09a2079421d8c8f066a373204ecc17011e2bbc611408f80b62fbc60f8015184d016e04d8c270ae612f425f85710aae00a460d802503c2305c2c48741059a307c19c805b0a4e058a02dc841004a026c25e84bf0b1215cc0148741183e033460c890f184e2e6c63d89e104962efc0f082cd058e004c2b8855709261b6c0cd8c230022023c14c8093013a12b406480af027615a42848aa11536189c2b58177166a0d4a02acc1f011a) (ReplayFast.packedGroup 6 0x1942e680f480cb14f46138ab30c3a053c60d40618e3a019201fc03f000e30944e580b5183e0ba45ce81e1184e2734559808918360b3403085cd112210640dd8a2680c3001c61389cd0112306c612895514fe272c62580b5183e07840098061184614f41bb808f04ad03d600389cd016a307c01f8007184a272c5778c03108a044a05ec845058502d601f8c27008d023e1bf8509178606fc11c4089984a272c583850903ed019e06880d5148a3062030c2e911e2036c20a405f8e3a318c06681df11a62a445b9806503b2420484188d11662206a02ccf8911a5014e6138b3f109e24c40be400d9fb6077421d826c800f05840f08013000e11fc00685c901be06a41b8873f0382136c60d81b105a20b2c61386bd029e2e6c49684a305fe017c1ec82c0801b00346114049984e2e6c4cc8743029e2e8a006c161184e0534046803f15662e6c0038061183207840068059059a18ac02980670b6a02d404880490e7202143728071081e2b6421083df16260d0c19585ad18a208a40524059800e0584613814d0a9a00fc5598b9b20aa010c1438ebb00c237842328c1900263b9c60d8e550d7a0fcc59f827f1f8e17d41a68bf9162632340b4885b016a09fc26b8fdb200a3b9c6818bc7170e28f4751885116e6005c0ee871d00ca2a4404781de800f001c14b8c22800f001c01f8c271566018460c80591f8e272c0874059984640140038161184e053426b8fdb0a9a00fc5598b9b09da41540308de108ca0a1c07a80131dce3dcc2448ebb05d230640f0853d017a0b3405a8e5704fe0d345fc8c8d06da077438e81c300b2001c0b08c2715662e6c14381e120d6067c044824f096a1a6c60a8862811341ac29e808d184e2e6c0f080130c7e022412a842d1122072451e8ad90eea114c11b88a51546064a044c08d0c7e0784174820d033e0f1430480db0b122a8c1ef83270312218a02cc0651522077c21d808904aa0ecc0e48ea310a22dcc767828f04be098402c81648113004c7738de108ca395c13f834d17f2323421d822f18320f1410d8df7163203dc044421b84f237320e1c53d011a0ba40f08ee710e22ebc4788255049e162475181c90c7e0d0c42885ad044a1454274852520d60a2c1314089844e022410740b5984e2acc05a419394021e04251866c817b309c5598c1b016b131c1594063984e306c59f8b9b05aa10b2003c007052e308a003c0611bc211940b080130b9a21c475182a3007e309c5598bc71736340c5c385a3049e0ffc5f48be3029a023426b8fdb0a9a13b482a828701ea3b9c7b984891d760ba40f0900500c63f1c35e89551836395c478827f01b616245fc885107be32346118f89014a0db45d9853d175e18fc05a83430a2a08945898a3d0b5a1494653828b04361b945b9871d11a6019454881df0a8e00842c680070e8a064c0e14063a00a308c0308de108ca058400985cd10e23a8c151824f007e309c5598bc71736340c5c3814d011a135c7ed854d09da415414380f51dce3dcc2448ebb05d230640f0853d175e18fc3b98515178602f440d82d511e2089429280db0b120f7c551834320d616b414582f5191a0db40ee871d00ca2a440ef843b16e621440318dcc85ab119475182a309ae3f6c82a80f509123aec60d8e550bea09fc51e8bf910a232341b681dd0e3a019454881df08760d6c19a8dcc8593272c41b42c38226211c6014287807e011c613426396e6098a133cc6304cd06de60f891b1319058660f803f008e309a0a8cde104fe058460c414d807e2e6c4eb81e5178e2232089c9cb16c9018601f8013036e306c45185cd00c2100422440619846034400982f1036e306c1e2853d00c22874089849f058602b44528151050e0532161c03f183e011c61341e597360792160c12f084d06de611803f184e011c60f8ab3098e2bbc009803f1736078415985cd178e11b445182db036d0ace5cd877d12622cfc22982b302f90ae6319869c836f309c3be845f167e18cc0db4275947e06ce13a871d18ba06cc03242b7908e27745c342079622081a105c36b0a6a082a032cbf7022e0192066c4d71fb6151c0ef8a9106c2317406642b3908e1d92156cbef118d09b638e826c80231e440088bed19a9098e394843b04c5009e207802684db1ca4131c1df01ca2a44156826c819b3f8c53c82b30316098a032c24d019a0192131cc450e5e03941318322856b2a447f18a7906c20aca004cbb900110ace622872f01ca0cfc131c0c904c6415446142ad81920a765fb824c8467063c11940f3828603ca14dc31501e50a661a880f28287050c1a8407580ea0d4214ac51707f90a467ed84d7184618a411040f59d4603d2073c2eb01cd05de0638176851b0d0c452421b8436088446983d107aa0a2c5b9422b88fa162a10ac2150c4608aa00dc021003625ba13ec9cb042509e61a4806309820ab477380111cd109d626b821484cf077c54841cf823e073a0a1c301028605c203ac3bb08ca01d2131d08d0d71033684580cc849b422c35c424ba0be1bc2120cf7d0711039684980e4847b424c379410990060422115c38b02110886401871284370e2c389421587161c5a03cc0790c31054e633861881e303c41c6409d842a027207ec1531832378c0ad8078804703f4011421580c60ed2109c41b07d908360cf854300b105ce73d8e7d04821762071cb250ed9)))) (q (q (ReplayFast.packedGroup 6 0x11c5fc8c8d06da3aec2a68e57192a03ac3778ea310a1040e0e98103049e05146114103984603fe2cf853506961a243c38a39033a2c4c270401b98ca006a075cf7306ca40142be905501f23e244694059801e062c01f8c1b17de074c12980bb07ba118c4f58993027e0bb402c80eb01fe308a02ccf73184e00fc0078bef1dce001c734818b183604a40688de107760a642448075011a3a8c4598c8d06da02ec1ee825303a6118c09f89eb13260bb454090550b2e15dc5bd854d1cae325460c8b9b1a06135c7ed900520d603f40e78ebb10a21bbc1b282210e3a1ca402c8fc714fe2554208868104fa27f42888c23035618fc1c382731682178207fc34b0b5903f607e8689184503f67b98e6907760a642448075116632341b690550a9a2acc72b8c951736135c7ed90050e161fdc518829506ca088438e872900b23f1c53f84d304fa0dfc288405989ae3f6c7b990050876077c5488bf7049a08f419f84f3210e230c53c8fe300b2317206cc13b028d003e01f80d9184e003c61289551752306c0e9818b184603de44386890db62a3206ccc1f01ee036461140f7984e011a07acc2514fe312c4aa8ba901fe03be55e823881b3309c0078c2512aa29fc5d4803f1836074c0c58d0316ea312c0178689047203fa007cc1f001e309c02340b391a603e2007cc23031600fc60d81d317de2da45ba8c2717d22f8c166800f016621bc1be8377064221d460c8cb08167307c41c8007038e074c2318689059a1e4465888bf1832034443a8a1d02da0afc20382bd04b60974554889905420ddc3c3824315c211e40ba87990992283c5028264801f062c01f8c1b03a62fbc2318b690176307c16683dd0f22003c437834b0b260df41bb8321193e0ee443a810305de069c60c8959015e24ac5b08187087a03bc1d6839d008a08fc03e80b301d5003e01f8c1b03a6062c5f7846309da309c2a6906b183e001c3c884d71fb600fc60d81d3031641547b98e690c4a3ae40058bef1dce12245b48b7510722e6c5f48be3059a395c80286890a0e03d401f8c1b03a6062c5ba8c271736141c344854d20d6307c003879109ae3f6c82a8f731cd2189475c800b17de3b9c2448b6917d22f8c802825b001e02dc12e863f0f0e3a8c1218ae1062a2c3418e8125191a0db41b282210e3a1ca407b8c1f14fe134c0fc80d9165e042207bcfc70876077c5488bf7049a08f419f84f3210e230c53c8fe318ba3e2446940f590ea30646f081cf01ea06dc1dd8075192a15f451882a1094e313c6468b7306da0d94110871d0e5203dc7e3843b03be2a445fb824d047a0cfc2799087118629e47f18c5d1f12234a07bc955043208e4284403f807e13b2071cb3f01c6215c316880e81c7038c118403f984e00fc07b80fd02932e6c5f7818b15662ef4063842d021e306406882eb0252052413781e508be18b459240fd9a06309c5cd80f71002135c7ed8bef1dce00fc59f877d000e18e40c58f73200a39a435e84351f8e252c0878c191bc603441758ea302920eec03a81291166308c72a8c8d089a373483580fc82931df40c58b7b04a609bc4de410f809e111a07bcbef17d22f8c01f8c270316022408780f6828b14d43c340f797362cfc3be8ab3177a031c4c085f5085a18cc40980f701a2035460c8a9f088e2afc2554089939a0222087d05517de3b9c6138b9b17d22f8c681803f167e1df40c59005000e2acc2a689810d7a10d42fa863310263f1c251894b161a2c2c611810f16162c344098633098e02345f48be317de1df40c58b7b04a60f742cb881f020203dc4f684470c8a2afc48080d101b6264c34e858105de26dc2bb865907f605ec1c7410f808e043c09480d1183224c43228abf164a1a745c389b715d62b9413d8460821f3dcc73481990912135c5cd8b3f0efa18e472a867d05521eac0c281430d4a2c945fc84f909822e1c1b68a3d001903f677380f309120db40ee86a51832378c07e815b05263a8c21d835d10ee08ac15a403f807e307c613877d107222740238b690cca0604636403f983e309c4278b9b1a062cfc01f80ff984a27345178a7f12aa1e0a01fcc27007d03d660f891b11ad00fe5cd8be917c6340c5f78c1f167e1df40c580471566016c319881318462f1456284a3007e03d407b80d11832139c029403f983e011c40f83dd177e001c3c88ab3107200fc60c80d1093e023c07b825d04b615642b2857306421e1c31f805d0a7e22bc57e80ff1086052423840f7967e1df433a845f0cfa119c20940f58a6a12c412e825b0f0e07b4233867c81e33b9c6468ea302b1006610a8fdb01f2018400c81668037151c00d80f081db2e7407a8ac101da043c47b80f681db29fc4bc894901d9040660c80e701a20bac4b8851307e227240808be0821f03d448d897911ca1e7c11a4109983e22743c881d3059a19d415f825504ba096c26681950efe18fc05785a3183223fc0a240f99fb6151c08480611522077c07c8fc518c103de233853081eb312422340b59fb6135c62a403f983e09a441c81c509ce073c0db8179007e111c2848899113e0a845a487d90fe2249461a82350e9a0ae2047c1eb03d201b2032c3bb1cd2306c72a8639192a313a01fc4c70a12307c41c891b088e06dc3cf8244800f308c01f80b5183e004c0d48c1b000e30943818c270db62f1201fcc23007e001c6128c2712aa) (q (ReplayFast.packedGroup 6 0x153426b9005009e041c3ba8845197a07c456c8a3d001a130473e8adb01161f543eb82030319013e5598b9b008e153426b900508a6279c5c6863d108e080c676808b15f213040274051919e272c05e404fa0d6003201fd05503a63aec5cd84d7200a0954127842d082e2e140e48ea30c7e3f1c42886ef001a41ac51e853515b21dd42298237114a2a8c016c345140215d2008c77d167e131c498801080373b9c0028ab3008e1534005800f1ee6401460d877d167e131c008897b12621eac3168c191bc60b4c23b815b01a20bac7e38063058900465598b9b08a6279c5c68847164a33b44a58a48800b002c00782530b2e0f742e0801b03a62f3c60c802d013224e461180051f8e272c0178a570aee09f42884005800e00b4005801b179e306449c809909da02ec0e982cd0b822acc12985971736023400f82c705da0b74002891307ba08dc4bd87b7124e191c2c083a9009a141c39a82470e920362002cdcd1f121534003800b011a094c1ee85970b822e6c559801b179e13b40168099183200142e084b1020500168359055200a135c7ed8f731cd237841dd829900ea003c0e98005066628a40e789e113be114c00885090f8608dc321853f054e0152002cbf90e0e24e472b8c951d760544751802106620db40ee871d0e522ecc166801f058e0b7417680a50666114c091863d0e56080c01f8231009e065c63181df15222fdc126823d064613cc84388c314f23f8c62e88d3191e2f54002403f83a60b341ee85c11566165c5cd808d1456252c1738ae9070a16b456c84af088215fc372868910ba1602016c00b000e39a400d8bcf1bc20eec14c8075183202ec0e9905507ba170455982530b2e2e6c2a6808d09ae3f6c0078f73200a3b9c09480511326118c24480d505de0bb42bb813f1d462a044598c8d06da00b43be8b3f07e624c418f84c70bea043c03c845511d62b945758c58805b395c64a802d1d460f742cb85771736308c0e780ff20d603f2016cebb10a21bbc1b2810320d603f408f812b009e19ac6118f890d1214c4469802d044215fc2a3871d0b5a077c39482e7152200fc51589cb12da14ca016c9d3136a05cc245802c80372e6c60d877d167e10d4263801b0132008c0d68983132e171a00dc007183640147ed800b0a9a17045598e691caa0aa431c86850d7a3f1c6e686a517362cfc3be84351296050c0a98f7301e61c1c263801b20aa135c0078ee7191a0db40ee871d013e01e45df8a3d1d761304394843b03be2a445fb824d047a0c8c2799087118629e47f1822b01660f742cb8c23021e02947c48197176d02ce60c8de30919027e59f89310f5618b460c82d312e101e6592895680e70064377405982a601e44da8895163100867348c950076032c235401982a22254627400b983e002c0238c268017307c5df8791107200640e982cd001e170400580d1057e26340ca8021089e2efc1c18c2717360eac0aa89e113be142422987c3198a190c42f80dc8043307c41c85c1059a074c06882bf08e202bc43a825b04ba15941d78c228017307c5df88390032003c60c81b709ce0e0c6138b9b171e277c005844f035e00440aa819b16921424082400b800e39a46f08c1909ce307c5df80190b82308c1c1800f1072074c6138b9b171e277c2238e57192a03ec7e3854d1ee6189475c800b00ea0eec253870720aa073c0e2857d09ae3f6c8028ee708c60084283836d14620774627871d16e610ec0ef8a91022e3e2401fcfc709ae3f6c4698c5d1fc629e4085824d047a0c8c2799087049604740d14021800e39a40784019983e20e460d800f098e2efc613877d167e2e6c5598b8f13c2277c22980e310ae18b433e881300b62274332818118d9003e2768019001e00fc60d8c27031600846128ba914fe25544e0831b07ce2fbc5f18be901ea04a459a80d100ce12142a08c19130e25fc3a581e280433dcc5f78ee7000e39a4007818b007e306c09480d11bc20eec14c84891cae325403a801918322a7c06d80d501ae309c5cd8be917c6074c802854d177a031c5598c23085a264c82a82ef0042062c01f8c1b03a62fbc6138b9b001e2acc00c8bbd085a264c177812901ae034460c8c23153e03545f48be316f6118c3448059039a07b4372811b1471016660c8a9f00b2013c0c681a10c8e1dd4280405995662ef445f809f0cba286c0394021808e079415b8ebb17f221145928777191a191c7e3836d1b9a3e240c6850d02a22ecc2be8ad90dde318c37288d3036641ac55189f70289006600c8131024e048414f401b97362acc56c4019984e00fc60d800f003200846128ba90316006c5f78ab320d604a406b80db1546040a00dcc270a9a0064612803f1836074c0078e5703163dcc80280071cd215f45f78d031dce04a46e680d120aa03d40b8814301e61a9447b848918463e24298870d005e011c75d8bf902a23234377801a804330945d489cb1001006e5d980b28033003c0c5803f1836309c5f7812901b62e6c0468ab3003241ac551810280333dcc613803f001e2fbc77380071cd2062c60d812901a237841dd8299091201d402c804717f232341b6854d1cae325480280eb023e04ac7c490551d462ecc75d84d710a21bbc469800d01f23f1c010801918ae006a075cf73184e00fc0078bef1dce001c734818b183604a40688de107760a64244807500b2) (ReplayFast.packedGroup 6 0x56c0088c1f006e0bac0688ab30002306c3be8b9b03ca112412a8847031609bc0ea8b3f018e0524071842b00b50046226906b00722acc0028c1b00222fa403340399bc6013c00b8dcd0bfa090414890550d7a01847e38266806f000460d8c19156600140088be900cd009e16d8c270efa2cf41008c2717361bec4f78b251259003605680368003018c77380270002062c01485bd0b6a308c00682af054a0014293804b01aa034460c8c2706d6011c0e98ab30072034460c80108073271c60f8fc7059a11fc01c8097088602a40eb855d108a211c2c4806f00e2012414289e509f6232c14480690a5a12841e14039800a149c02589c70dca001c73480d11bc2395c64a82cd03a6021406b80db0416153483583bb06d6011c0af8c8d1d762acc5cd862908fe010c80283750732415456c832d06122c3c04580030cd63e241248ea3052a319418983950c3e09d2006c0051846018c006847f059a012c29381d3010a0066104836b00720442006c001184e0034014818b0021003661180010052062c60c8c2717362acc0238c1f1792095412886b30eca159c4b980188003009c0e980050a4e018c6138c230a621874006800501a2074c559853f18320024166800100e2019c048400181a230640e980050a4e0dac559804b059a11fc2c48001065602fc45883c900ca021408c837480cf053c4a5898f00cb2e6c3be810f07e6053c1358ad9053e23ac4cd8abf03c5009e0028b9d1396309c6118ab300ca011c60f80270316224463a841904aa2f246018c18804f00146118c2700ca011c60f81d30a4e018c298861d0252074c002852706d62acc4e5804b059a11fc53f89550d7a02144e386e500e22b142c48989065622c40338093074a009a006c005001a04a40238c1e80c70014031806b18360b34025852703a608244e386e5184e01b45f18be9156630945ce839f1396200422d8a2f0f420a7c59a89951346081430b406d984e00140358c1b00c630944e58c231566019463a8419180501962e0806480d7018c6138c2512622c1c035406583a6118c5954063984a272c5ce8005183203440328c1b001a018a035c77d184a2e744e6848280cb1af46124063984e2acc0238c1f05d604a45ad83c4801b17040e984630019017e02e870480ab306425f84bd01ce160404a8be080a3097465240219d76008460f8e6902820b3a027cebb183e39a460d8e5500ca3254149404d9832307c2cb825301ce0e5c00d402d811e00b201fc5b9126500b6450806c801f0c8424388a0801b17042af4005801e0014612800d1396309c00589cd12aa306c0e9802d12f61424353873d047217040178852805b00b461380050016306c0e98c2514fe272c4aa89cd001a2e74007815506721424513850f03062aec2e081bd0d12308a016cc1f000a002c60d8c27139a30944e5800d001e294c16486e118322f3c353400d801e0014612800d005a309c4e6800b18360b340e9811300a2211460c8a2705d606ea016c00d000a309453f800f184e27344aa89cb001617040178c1b03a604a406a80e1144e214c077401b983203440968c18801b001460f8c25001e058c613400b8112309a002c00b000a1584613400b800a003c00584491566309a005c005001e1704005801b00161704002800f18360034613401b82522f3c06a83b71831003604f8176801700140078c1f107228cc6134005984e002c046800f000e00140238b9b1566003442083331322159c0e4845300460b340e9801b1566264419984530f6e25ec4f084f5177221040b5850f03362e6c00889130c8e08b40f381330752013425c84c9104e304c107401b8032308a006cab31736002c046800f0036003460c80d105d60f1412a824f0ace072402a8c2280333064068849f00aa093c1de400d801e006c5598b9b0016023400680d105d60f1412a824f0ace072402a8c22801b415400c8f73000e39a4002804703323b9c2448de100ea0eec5fc8c8d06da003c0088e57192a01447e3801b0a9a002c26b90050b3e159c835800d01461bba00ccc23000e3dcc007800b011a1534002804715663b9c00d8de1077639a40088e57192a01d45fc8c8d033212241b6803f20aa01447e381d31736135c802804f046e25ec36b81e7003225cc1ef889715862e345428aa1175a01ac260800d20d628f455181d08033013c11b80071ee6003c005808d0a9a00140238ab31dce006c6f083bb1cd2004472b8c9500ea2fe4646819909120db401f9055200a135c0288fc71fb6077438e84ed03a63aec5cd80a5003210ec00681df20d62a441a58aa3022e039419180c9049a042c53c8fe3045600b45878b1310362ccc0ce863f043e04340458c9080ab282c1a1815c805b2a8c29a8ad90dca27dc31f802d043d006675d86ef00323732027c4d7001e00140288fc71fb63dcc0038e69008e066477384891bc201d41dd8bf9191a0db40ee90550022395c75d8ab317364014027897303922e344228847164a2ee42848ced12961afc5748af91f12029c53d8a850fd241ac5d988ad1b9a3e7c02f404f801602947b980071cd2001402381991dce12246f0807507762fe4646836d001e004472b8c9509da415400d8ebb15662e6c2a684d7200a013c6e681510dde003483580550eea211456c8aed17150156559890108a628ac57c8b8c809f41545598b9b008e))) (q (q (ReplayFast.packedGroup 6 0x1f0c626880708e6332438d82ef004e305c05680d30296055c0068495010e16cc2dd802100662d8403f8083088204bc2bf80290a1615441d18c22805301ec0d24027818201dc61140218766309a00ecc271736307200dc9df13c2298461287c307260e0200ccc170006307200ac3791845004e5f789130806088a005cc1d0002305a004c1ff03e61982003c90d109a2efc5f78c1d182e000c0008283000e1c945c589df13c2114c3e1883510da02c2003c283177e309c39e89e103b5001660b800100263082001c00118422fbc61380011842000c60f883305060ccc5598bbf08a60eaa001c001184221040028c27175225540008c210336000c60c89130db22ac460d8c2300522fbc01789cb0ace1b2c3e3875714ae002c34480f70a36173c07a821300122acc15883dd123a15dc05b83e0800b005483580011842309c1998005184a0f740cd80031832244c36c8ab11836308c6f0802917de1b2c5cd84ed156608743e387571b9a114c091821718f6001c00c84bd097e16c431e8a9b0972132459a878f014e1c2c14f894b155606e200ccfc7184a135c7ed80011dca30840098e6900ea0eec72b8c9500b2323414c8355002e077475d8c270a9a0f742cb80a520aa306c0f785071d463dcc40d8021087608ac0ef81b51fc60d3c08b8bf7049a08f400884f3210e230c05a813d200a1bac00e808b063100566138c23000a00040018c1915660d2c2588c210666165c48986d91562306c0148bef173621bc10e87c7026a114c07f80ab017100160008c21184e2fbc5194003800230844208c23002a000461080190f52306c50e816f093e144c3da87b70f7202b42cb8c27000a09c44aa8ba9005a27344a687c319da1e5c1738277151a10c4644854b02ba16042258003046500160008c21184a2fbc00a8597015a00640008c210f52306c61180bb093e2d8450e83eb0b020f741088441087a1ee40b785130af6063c2078115074e015c0228005004e1b643a88b55026e006c11f807d07420e6c0148138805b05bc2cb83eb07ba160410880290889009e0228057093e02b40008c2111561cec17e82e5109208fc2bf8a22803300046108bef0002308400280990c75005661380010ac23082002c00118420bbc4898c23002a00140138c26800b144c2cb80ad093e001439d875900ae14141408081007e0e5c11d80011842165c140803f07de30940008c21184e27342848018804f005461289c114fe00046108915120a338c19980c7033616444e689551752143c280850906360fa432183e316162cd43bd8660802b308c0008c21122600540138c26802b144c2cb80ad093e00141ee8759022a0052013c0010ac2308200dc5b70a72129200cc09914a500560008c21121a306424f80ad0002308417782810a0a1cec01e808103f9004619f818b0645001e0008c21002639a472b8de1192a0eec60d8ee5000d002e4a788f4800f3aec03940058002308402e80cf0c25000600085c918460a5c612800703a600146138ba912aa03da002c00703a6308c0008297184a00142e48839177e0e0c4e58b9d01f62e1c1b48bef184e03d42318688800f001c60d8c2300020a5c00880a1001500466118001052e30944e58005177e20e44778c26800f306c0088c1b000e3062008c005040e309a003cc2300020a5c61280050b92001c4e581cf00220da401780ec802300146118001052e30944e58bbf107223bc613400580021724008800503a6308c1bc8c27002a00646128ba912aa03dc0178c25184e133c4e580f480330a5c00040158022308c1b48000800b001460d80110002308c1bc80150d7a309200ac00108e603a420e40118022272c0028b9d10822fbc4f340118002308c14b8c24800b307c00085c901be04a460d8c23052e1af46124001800221045f7800518460dac008842f18360054002800117de00442178c1b0a4e074c16680850096308c00f847f00310056612811301f61b6c4bb4011800a308c1b5800110822fbc0088113002a00bc4bb40158022272c000834710822fbc0898b9d183e0014611836b183624e43d488e3184e1584559877d009a254c02a81e9099e0052008cc1f000a308c000801f10822fbc612847f184e15845cd8ab30ace0724008893918360b34025852703a6021400c4011983e306400d80e7051a282a007c44d183d000600280630002306c61180110b8210340078035002217046118101004d003e60f88390f222efc6138ab3006e034402f80510b0200e404d800f005a104c4de4037984e2e6c60d8c1f081a30642738052806b00140318011184600d425e809a806b00dc60f8839000a018c0008c23002232c460c8bbd038e309c5598791005b017c19080d1183610342e0836b000e00b40478051006a0fc425f841315e625ac17784cf09fe118201bc00500c600442e08c23006e03441f5803908d100de60c8027984e2e6c00882530002306c0028063081a1704611847f07ba023401c8993006e0b7417688f70a46147c155812f094601242ab804f0b0210a411b8026809f12fc61084fd09e1012661380051566306c2e0836b15e60024033403983d607a40fa89ec806f309c55985c1000a0dac28a853f0012019a008c011008e309a008cc271dce001c73480011caa0aa460d86390d0a057c6468ebb183e0014611862900c6010c802854d006e) (ReplayFast.packedGroup 5 0x2402184d71fb63e240028e690332000c7b987070e1a07747728c8d1766318c0ef8011002a3072009cc171846001c61380170086003c0028e69001a066460f80310012135c24f8bef00723f1c7ed80031ee63e2406a801f01a61364660860d02e240142448b2906a22fe41d18c8d1f3a09245d981dd18c60122007cc270f6e00d460e400d984e009c60e4007800e308c6138bef183e031400686e10dbe011460e400d983e309c00b8bef184603140238009089a285431e800d183600a460e4003983a000c0048c23002e309c0218027001d000e60b8c230c52056c0048f89002e309c0028e6917de41ac02180391f8e135c60e8ea3003a00840008015006a00bc00d80271dca004c6e6802b00463aec0128c8d1bc600dc019803b1cae072c0014009983a309c00b8c2500822af45f7803d0a1e00244e6800d144d005e4208c1c802b305c5f79005003200540148c1a80073f6c00b81dd062628fc0014005800a3072024c1df0021000e00180cc808f000c0ed404580061a9a021c003057501060018714807f000c463403d8006010201cc8cf0007000c60e403784b2305a012cbf9183a00140b84011a0aa2a441a7906b184e41542a6801080370004772848900363dca004cc25173a000461088411836238c3d48c2717a6008c4aa89cb167e1df439e867b079621ec00481ab004900d60008c21005e0ccc2294019801a4012008c729053a004400c80e48067027460e401380263082017c003055900b60008c3a805700040fd40298002290a013c003008d006e0218c168023006c00840018002305a010cea3183a0014734829a803b3a8c60e80051cd20c5200dc0c900333074001c003182d005600a80191082307200cc00b184100565308a69001a306c60e800b000607ec61086df0d4e309a006c00d00163082006c01517de003460e88c7184d005660b80031839003600688411839003660b801b01a600640bf8a6112e602bc00a89cb13be30943e184730f7617241c9801305de243456b8c1f003a003460e401b9832006c00580128037210460e40198032210460e40198036308c60c8c170032272c0148012803300640108bef1a12009c5c24029852e3092013cc2717363072010cbef03b6309a00dc01917de005460b80d3092a007400d801d092a305c069801917de30740058841005200840138bef0dbe2784061875113f1009e0138b8513be0642014c01900163074420801d17de00344f3401b983e24344268bbf1712272c00d402790822fbc60b80d3092a0084201873d184d008617789130055003642080ad092a305c0698bef12e6272c4ef89d713c2298400986a3184a)) (q (ReplayFast.packedGroup 2 0xc3da87b708a6307401f40038006306436c8bef005a3072001c0091846005c6138bef0086127c018800d183e000c5b085671839000e0068c1f002e2fbc613800f0006330437080351839000e6118017001e004c0028bef001a307c734800b0c1a05c4188835117f20e8c7ce801717de309c00380391f8e) (ReplayFast.packedGroup 0 0x18c2100023072001cc2717de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8048008006000000080001000000000000810008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8048008006000000080001000000000000810008000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8048008006000000080001000000000000810008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 100, 107, 156, 175, 205, 206, 219, 231, 234, 243] 0x8048008006000000080001000000000000810008000000010000000000000 hsat ?_ (by rfl)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
