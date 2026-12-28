import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba354668c5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bd))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe45c1380)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x102a03) (leaf 0x14968b288)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x133e6027c)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0xff5f73ec)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x14c8e8)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xbbd702de)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13a8c4)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0xf1ddc256)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1566a5290)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd9dac248)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13e675282)) (leaf 0x1f63b4758ab))) (.fork (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x1776e75cc)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 18 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb2d5e2ba)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11c63126e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xea5cd252)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14ee9628c)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd259d338)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x140850)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xba1642a845) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x16c6d129c)) (leaf 0x7e0ec0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xc357f2fc)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12be50278)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12e82c)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x14224447889) (leaf 0x15deb4294)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdfdb824c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x105175) (leaf 0x144681286)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1b21642b819) (leaf 0x110619268)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x1be2844f897) (leaf 0x1857032aa)) (leaf 0x1be33c4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 5 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 79 [80, 75, 111] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c6a8d3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11862926c)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe75c7250)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14c69128a)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xced96242)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1025fd3f8)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1686c929a)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xbfd782ee)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b8c6)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xf5de4258)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x159eac556)) (leaf 0x2023fc7d8bf)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14167b4f4)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10d613424)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17e6f52a6)) (leaf 0xee1cc33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 48 4 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xb6d66234)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x139842)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xee5d5254)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x15269d28e)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xd5da4346)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13b66f4dc)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x132834)) (leaf 0x1a233c4784f)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x1508f0)) (leaf 0xde19c17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xc758723e)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0xfcdf225c)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x160eba296)) (leaf 0x73066)))) (.fork (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe25bd24e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x146685508)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1358ba)) (leaf 0x1ba35469855)) (.fork (.fork (leaf 0x1be27c4b88f) (leaf 0x18bf102ae)) (leaf 0x17a2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 46 3 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩,⟨⟨(up h 79 [75, 71, 111] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de39c678c7)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x116e2626c)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xe65c5250)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1458da)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x134e6227c)) (leaf 0x1ee39c71867))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x130830)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x1656c3584)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbdd742e6)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x125e44274)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xf3de0258)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x149862)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdbdb035e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x142854)) (leaf 0x1de3ac7186b))) (.fork (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10c611266)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x17a2844e88d) (leaf 0x17aeee2a4)) (leaf 0x1b23542c855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 78 [80, 70, 94] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [42, 44, 106, 108] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xb4d62234)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11e635270)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x12a8a4)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x15069928c)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd45a1246)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13a66d4d8)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0xea1742a845) (leaf 0x106605262)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x16f6d729e)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x11f80e)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12de54278)) (leaf 0x1131e3))) (.fork (.fork (.fork (leaf 0xba1342280d) (leaf 0xfb5ef3dc)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x16224446889) (leaf 0x15eeb6294)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x145683504)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x11161b268)) (leaf 0x3a43c86d0d61a630849052)) (.fork (.fork (leaf 0x13e26c4b88f) (leaf 0x1887092ac)) (leaf 0x17e2dc4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 1 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 48 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 27 6 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xb0d5a2b2)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11a62d26e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x129822)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x14d69328a)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0x1035ff3fc)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x1696cb594)) (leaf 0xbe15c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11e80c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x129e4c276)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xf7de825a)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x14a864)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12689c)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14267d4f8)) (leaf 0x1f63ac658ab))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x10e615428)) (leaf 0x1a233c48851)) (.fork (.fork (leaf 0x2f05009d1342504601c) (leaf 0x181efc2a8)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xb8d6a236)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12263d272)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x12b8a6)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1546a128e)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd7da8248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1418d2)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x1518f2)) (leaf 0xee1cc1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x120810)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13e84c)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xfe5f525e)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x161ebc576)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe35bf37c)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x106a0b) (leaf 0x148689288)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11462126a)) (leaf 0x3d06e0d51a43104a054)) (.fork (.fork (leaf 0x1be27c4781f) (leaf 0x2b5)) (leaf 0x1622bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(prev h 50 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 79 [71, 111, 15] (by decide)),(start h 2 (by decide))⟩,(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x63e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13683c)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1288a0)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x149e8c288)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13466127c)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0xffdf83ee)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x164ec2582)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xbcd722e2)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xea19422825) (leaf 0x125643274)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12c828)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1576a7290)) (leaf 0x2023e47b8e9)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xdb5af24a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13f677282)) (leaf 0x1da3ac6586b))) (.fork (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10ae0e41a)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x17a2744d88d) (leaf 0x1528f4)) (leaf 0xea1cc2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11a804)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1388c0)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xeb5cf252)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14f69752c)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x123816)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x139e6c280)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xea1642a845) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x14f86e)) (leaf 0x13e26c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xc4581300)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12ce52278)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xfadee25c)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x15e6b5294)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe05b924c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x144e82502)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x110e1a268)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x1be2844f88f) (leaf 0x15687c)) (leaf 0x1ba3544e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 45 4 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 42 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3ac728e3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13783e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe7dc8250)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14ce9228a)) (leaf 0x1de3ac678af)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x122814)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13766727e)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x102dfe3fa)) (leaf 0x1ba3346284d)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x168eca592)) (leaf 0xde13c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xc0d7a2f2)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x128e4a276)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12d8aa)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x15aeae292)) (leaf 0x2023fc778df)))) (.fork (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdd5b3364)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x141e7c4f6)) (leaf 0x1d638c6586b))) (.fork (.fork (.fork (leaf 0xc21642b819) (leaf 0x10de14426)) (leaf 0x1c234467891)) (.fork (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1548f8)) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 48 6 (by decide))⟩,(up h 127 [128, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb7d68236)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12163b272)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x15369f28e)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x124818)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13be704de)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xbe1642b847) (leaf 0x108e0a264)) (leaf 0x1be33c6384f)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x1736df2a0)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xc7d8830e)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x130e5a27a)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12f82e)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x1616bb574)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe2dbe37a)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1448d8)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x113e2026a)) (leaf 0x1ba3646a8c5)) (.fork (.fork (leaf 0x1be27c4b81f) (leaf 0x18ff1862e)) (leaf 0x17e2dc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(prev h 50 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩,⟨⟨(up h 79 [75, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c668cb)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11762744c)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe6dc6250)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x14be9028a)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xcdd94242)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13f84e)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x101dfc260)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x165ec4586)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x11d88a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x126e46274)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf4de2258)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x1596ab292)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdc5b1360)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x140e7a284)) (leaf 0x1f63bc7586b))) (.fork (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10ce12422)) (leaf 0x1a233c66851)) (.fork (.fork (leaf 0x17a2744681d) (leaf 0x1538f6)) (leaf 0xea1cc32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 3 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xb5d64234)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11f637270)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xed5d3254)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x15623445883) (leaf 0x14785e)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd55a3246)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13ae6e4da)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x107607262)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1706d929e)) (leaf 0x15a29416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xc658523e)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13d8ca)) (leaf 0x1d239452865))) (.fork (.fork (.fork (leaf 0x19a1342280d) (leaf 0xfbdf03de)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14b866)) (leaf 0x6d05a)))) (.fork (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12781e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x145e84506)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0xc21742d855) (leaf 0x111e1c268)) (leaf 0x1b235469855)) (.fork (.fork (leaf 0x17e27c4d88f) (leaf 0x15787e)) (leaf 0x1ee35c5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 42 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩,⟨⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb1d5c2b6)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11b62f26e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xe95cb252)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x14685c)) (leaf 0x1fe3bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x13866927e)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x103e003fe)) (leaf 0x1da3746684d)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x14e8ec)) (leaf 0xba16c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xc2d7e23c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x13c848)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf8dea25a)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x15d6b3294)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xdf5b724c)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x142e7e4fa)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0xf21642b819) (leaf 0x1348b8)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x14227c4d897) (leaf 0x1558fa)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 49 4 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0xb9d6c236)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12363f272)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xf0dda256)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1488e0)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd8daa248)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x13de74282)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0xee17c2b847) (leaf 0x109e0c416)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x176ee65ca)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc9d8c240)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x104169) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0xfedf63ea)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe3dc037e)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x148e8a288)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa3484a054)) (.fork (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b9)) (leaf 0x1f63ac5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩,(cycle h [85, 93, 117, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da394668c5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bf))) (.fork (.fork (leaf 0x10215d) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x128820)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x104a07) (leaf 0x14968b514)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x133e604be)) (leaf 0x1d239c53867))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0xffdf825e)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x164ec2298)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xbc5712e0)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x124e42274)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xf25dd256)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x156ea6290)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12589a)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ee76282)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10ae0e264)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x1ba2744d895) (leaf 0x152874)) (leaf 0xb215c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb355f2bc)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x138840)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xeadce252)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14f69728c)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd2d9e33a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1408d0)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x105603262)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x16ced229c)) (leaf 0xbe16c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc3d802fe)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x12c651278)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x12e8ac)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x16224447889) (leaf 0x15deb4566)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x144e82286)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x110619430)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x17e2844f88f) (leaf 0x185703604)) (leaf 0x17a2d44e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 4 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(up h 79 [80, 71, 95] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c728e3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x118e2a26c)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14c691520)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xcf597242)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x136e664ca)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0x102dfe260)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x168eca29a)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xc05792f0)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x128649276)) (leaf 0x2023846f8d1))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x12d82a)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x15a6ad292)) (leaf 0x2023fc7b8df)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdd5b324a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x141e7c284)) (leaf 0x1f63ac7186b))) (.fork (.fork (.fork (leaf 0xc21642b849) (leaf 0x10de14266)) (leaf 0x1a233c64851)) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x154878)) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 48 5 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x11b806)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1398c2)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xee5d53a8)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x152e9e28e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xd65a5348)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13be70280)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1328b4)) (leaf 0x1be33c6584f)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x172ede2a0)) (leaf 0x620bc1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc758730c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13065927a)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfcdf23e2)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x1616bb296)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x144858)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11361f26a)) (leaf 0x1ea354698c5)) (.fork (.fork (leaf 0x13e25c4781f) (leaf 0x18c7112ae)) (leaf 0x1ea3945a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨⟨(up h 79 [75, 71, 15] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee39c6b8c7)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11762726c)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe65c5388)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x14b68f28a)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xcd593242)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x134e624c2)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x1308b0)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x165ec4298)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11d80a)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x126645274)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf45e1258)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x1498e2)) (leaf 0x2023f47d8ed)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdc5b124a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1428d4)) (leaf 0x1f63bc758ab))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10ce12266)) (leaf 0x1a233c66891)) (.fork (.fork (leaf 0x1ba2f45089d) (leaf 0x153876)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 44 3 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xb5563234)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11ee36270)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xecdd2254)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x13623445883) (leaf 0x150e9a28c)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd4da2246)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13ae6e280)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x106e06262)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x16fed829e)) (leaf 0xda19416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x11f88e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13d84a)) (leaf 0x1d239462865))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0xfbdf025c)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x15eeb656a)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xe0dba372)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x145e84286)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11161b434)) (leaf 0x1141d3)) (.fork (.fork (leaf 0x1be27c4d897) (leaf 0x188f0a2ac)) (leaf 0x1be35c4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 42 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 27 6 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩,⟨⟨(up h 79 [77, 75, 111] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb155b2b4)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11ae2e26e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1298a2)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x14d693524)) (leaf 0x1de39c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x103e00260)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x14e86c)) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11e88c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12a64d276)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xf85e925a)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x14a8e4)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdedb624c)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x142e7e284)) (leaf 0x1f63ac6586b))) (.fork (.fork (.fork (leaf 0x1b21642b849) (leaf 0x134838)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15587a)) (leaf 0x17a2b44e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0xb956b236)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x122e3e272)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xf05d9256)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x148860)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd85a9248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13d673282)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0xee1642b847) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x176ee62a2)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x120890)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0xfedf625e)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x1626bd296)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe3dc024e)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x148689510)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x114621440)) (leaf 0x3d06c0d51a43104a054)) (.fork (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b7)) (leaf 0x1de3ac578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 50 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩,(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c678c7)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1368bc)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xe5dc4250)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x149e8c516)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x121812)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1346614c0)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x1005f93f0)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1656c3298)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbd5732e4)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x125643484)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12c8a8)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x157ea8290)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdbdb024a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13f6774ec)) (leaf 0x1da3ac5586b))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x133836)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x1ba2844e895) (leaf 0x17a6ed2a4)) (leaf 0xee1cc2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 40 7 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 78 [80, 74, 110] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xb4561234)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11de34270)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x12a824)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14fe9828c)) (leaf 0x2023c4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x123896)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13a66d280)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x105e04406)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x14f8ee)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc4d82302)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12d653278)) (leaf 0x3c43c8730e41c630851062))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0xfb5ef25c)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x14224446889) (leaf 0x15e6b5568)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x145683286)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x110e1a432)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x1be2fc5089f) (leaf 0x1568fc)) (leaf 0x1ea3545a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3ac738e3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1378be)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe7dc838e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14ce92522)) (leaf 0x1de39c678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x122894)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0x1035ff260)) (leaf 0x1da3346288d)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x1696cb29a)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xc157b2f4)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12964b276)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xf75e725a)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x15b6af292)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12681c)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14267d284)) (leaf 0x1d638c5586b))) (.fork (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10e615266)) (leaf 0x1e234467891)) (.fork (.fork (leaf 0x3705009d1342504601c) (leaf 0x1816fb2a8)) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 48 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb8569236)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121e3c272)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x12b826)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x153ea028e)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x124898)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x141852)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xee17c2c857) (leaf 0x10960b264)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x173ee02a0)) (leaf 0x1622bc1882f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xc8589310)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13165b27a)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12f8ae)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x161ebc296)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe35bf24e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x147e88288)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x17e27c4781f) (leaf 0x2b3)) (leaf 0x1ee39c5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 79 [71, 95, 15] (by decide)),(start h 1 (by decide))⟩,(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3ac668cb)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x117e2826c)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe6dc638a)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14be9051e)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xce595242)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13666527e)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0x1025fd260)) (leaf 0x1ba3446684d)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x14d86a)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xbf57723a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13b846)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf55e3258)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x159eac292)) (leaf 0x2023fc7d8df)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14167b284)) (leaf 0x1de3ac5586b))) (.fork (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10d613266)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17def42a6)) (leaf 0xde1ac33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 44 4 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 4 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xb6565234)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11fe38270)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xeddd4254)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x1478de)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xd5da4246)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13b66f280)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10760740c)) (leaf 0x1be344678c7)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x150870)) (leaf 0x7e0dc17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xc6d8623e)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12f65727a)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xfc5f13e0)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14b8e6)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x12789e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x146685286)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0xc21742d84d) (leaf 0x111e1c436)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0x1be27c4d81f) (leaf 0x1578fe)) (leaf 0x14227c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xb255d2b8)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11be3026e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe9dcc252)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1468dc)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xd1d9c336)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x10616d) (leaf 0x1386694d0)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x131832)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x16bed029c)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc357f23c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13c8c8)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf95eb25a)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x15d6b3564)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdf5b736c)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x102175) (leaf 0x1438d6)) (leaf 0x1d632c5586b))) (.fork (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10fe18268)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x14227c4b88f) (leaf 0x184f022aa)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 49 4 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 79 [80, 75, 71] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xba56d236)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13a844)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xf15db256)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x155ea4290)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd95ab248)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13de744e6)) (leaf 0x1da3ac7186b))) (.fork (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x10a60d264)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x17627c4d81b) (leaf 0x1776e72a2)) (leaf 0xee19c2b847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13365f4bc)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0xff5f725e)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14c868)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe45c124e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x148e8a512)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x114e22442)) (leaf 0x3706c0d51a43104a054)) (.fork (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2bb)) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 47 3 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩,⟨⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 77 [79, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩,(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x514527407d80fa030c05f42c3914a00e445342bd95362abc5588aa115462a543e08a8c856b15342d542b189e613c410342af80020544093811e855b13443b440cf8afe1bd437340ad8ece126406780ad021d0aa62fb876a84f713243b440cf8ece09ec067849882e3063c0b842a58dc61fec37542a385ae0a4c3b742a1858a1dca14dc65b0cba042a14bc19f0ed90a4e399876881671d8c1ff80b3051b1024087428b87ae1d82144c5890b16042a016c35d005a1d9a135c26b04da0432059c76307fe02cc1fd42858bf21daa13fc6730edd09f63168631021d09ee24a876684cf09a43d882668473062411c42798c4e188c0874277931e269213ac7e108090966300876a8183087412c40bb8ece03043d880ba82572ebc0958bb084c7088c16441d195e6074457a403980720e743b14261958a2b6a090cb3b02422cf212dcbcf04b5097e3e282c6825b04b45ec425b825a2f5a12cc2d50591082e07b820a81d303a412d8768826304c412c425b89e213aa12cc5570edd03763b2848301ba120205ec0bd0ec9095e3278359044909161d7837c84730b54161423796fe09bc5c042278b4620342d0412d97a604b45ea4225844a1d8a05ec0bd019e11fa112c3fb0fde0ff210cc2190ec103060608766816b02d4076810e84330f443f783ce841f1d9424087f908fd082e05c810a83f707ec3b5403380660e3c3b540bb81761d9a103c5cb0b8a043a102c3d50ec107f617882be83f318640fc419d8336067408341fb820617f40fcc61d021d07de1ec876083e70bcc15f41ed8bc617940854199857e06640cb810682071dac2fc81030bf907965fa8c0482bb057451e41e382ba28ea0eec15d147107660ae8a3683ab057451a411d823a25420e9c11d129d073e08e894c839b04744a541c3823a2522042c085128506fe0428940837b021449f41bb810a24f20dcc085127504f609e8924836f04f449141b1827a24820d7c13d123d06b609e891c8357002c48a41a382ee22fa0d0c1771179064e0bb88ba830705dc45c4181829e22720b6c16d111905fe0b6888a82df05bc43f417b82de21f20a3c86f02f6051c430417982f6217201dc75d007505c60c9810682d7127c218848482bb28c40008a32829b249c21b89288283225444b838d0ed104f648c81191235021649b893908961d9c0428770826f249c3d68928813f254c4aa80998132027c3b284670ecd04764a2811d128d0186482890311ae1e9c46c405f91da017c477400b801623fc47688ef026a002c0b9817711fe018445788bf119e002c0bb814f11fe018448088e511ce235c46c88cb117a05fc45641358f4a230a030c8ef11da22943cd88a6801706040308177118205cc4598171114605b4449813d026e05040a6815d026a002c6018c011045002e0058830826b04d441f415d82ba21220a6c14d10ad05060a08866826f04dc43b413d82d62212030c17702e6053c0b6816f11a6235446188bf115e22c445288a7113e223443f8061028e04f442f886110b6213c043884c80c321bc434886b00c205e20c0c17702e6053c47488eb11ae23640be88cf117e22c40bfc89d112a1e5c44b417d91b2235c3cf88c282f705ec4258111109905ee09e884e82f30fa43b14177916a046c45b4173829e05c4450414f82e605dc0a78147027a21c4439886b10be218442d884f010621320bbc16f110105ce0b6888e82e305c40b7816b110505c60b6889082df21e4001887a82db221c08b888882d704dc0a78874826f050409b8864828305340a08854829b05740a6884682bb05740b58c0117fe20820b5c00b105d057609a883c829f04dc0a38862826f050409b8852828305340a08844829b05340a78bff17fa207a0a7c00b1059053609a883a828f04dc09e8850826f050409b8842828305040a38bfd17f620720a3c00b1055050609a8838827b04dc420813d02822fe45fb88188283002c413413d826a20d209bc137027a2fec5fc881a827b002c4144137906e04d63ae883280171d64412400980121f64005412f80121f5c005412d80121f54005412b80121f4c005412180121f2c005400780121ef40054005800a1e3c003411d800a1e34003411b800a1e2c0034003800a1e24003400180021e1c001411980021e14001411780021e0c001411180021e04001410f8ebe1d6c3bd410d8eba1d643bc410b8eb61d7c3bb41078eb21d743ba41058ea2002a081c573000d04062b8800681ff15b400340f98ad6001a07bc53f000503ce22c800681db115c00340dd88aa001a06bc453000d033e2288006817b113c00340b98846000a05bc41f000502d61d4800681670e8400340b186ee000a057c375000502b61b88006814f0dbc00340a186d6001a04ac367000d024e1b0800681170d7c0034089865a000a043c32b0005020e194800280ff001c192800480f7001c191800480f3001c190800480ef001c18f800480e7001c18e800480db000c18b800080d7000c1888000809f0c1c004404d860a0022020c2ff001100fe17e8008806f0af4004403184320022017c147000900ae08d80008053021c002402780da0002011c06b0001008601f8004803f00c4002401d805e001200dc01f00010066002801d000d005e002801b000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2c1a1b3caef160d0d965788b0486c72bbc5824361958a2b721afcac715b50d7654e8ab286b72a7c5594357953e2ad21a4c1cd15110576500815c868f280c0ae434393b227b219ec9d713d90ce64ec89ee866f26bc4e2400b801626720e9c00b133506fe47981ac828f06fc0a388c8837f231446f412f97b604ba0dbcbdb17c1011e023898482f3011c4c1400b808e002c4c3416d82f225aa023c337036e074c0df804702da24ca19bc17912dd0cce0bc896c825f2f7c097412d97a204b20d0cbc103410cc65df81a085c72ef4171432f97760b8a095cb9902550cb65cb812a842f2e5410b42a39726085a0f1cb9103c5077659581dc83b32ca40ec4121964e04841518b34824304845a1432b959a0ca655d8327954a0b2e54782c5817e29ea0e6ca4d039906f652581bc837729240dd4213948a06ba05fc00704260b1452180bf14a50b161658a6084270b14537415d942605720c1ca11030505fe507817e83ab282c0bd4007864a07540038a0904262862003c007144d0c964f9832393be0b264e482c3936a098e4d18221931a070e4bc81b9813e25920d6c9090065027e0f2809f038606e449589070359027e04f895683cb23c40d1c8c511b500b642d802c83032164016412f834606040978bea830306045f941a383ca068c0978be8834706045f8412b82562eb40d18ba2825704ac5db4217842e2eac0d18ba0842f04ac5da41e383c62ea40d18b9e83c704ac5d941dd83ba0a8c59c41dd82422d1a0ecc1d905462cda0ecc1211689073e0e782a31665073e0908b40839b07340e780bf14b5073e1658a68839b0b1453b41bd837a073405f8a58839b0b2c53341bd858a29d20ddc1bb037a02fc52b41bd859629920ddc2c514e506be0d781bb017e29520ddc2cb14c506be1628a7082bb05740d78213144106be0038a2e8307078c0c18213143d060e0038a2c82ff07740bf8213143905fe0038a2a82f707640bd8213143505ee0038a2882f305e40e78047125e06f20bcc09f12b500ce01981cd037606bc4964033813e2562016c183058600cc0bf817b02f200b20ccc4390ed1046632782170ec501c63b982ef033101be08c822100e201ba122c77305aa098a11cc77303120b54164412784721dca08fc001024e087c08f409b8232026c040806e822f045c122425784ae1d8a074c0df01d105ae0b58764864312a406989051206103c20682b500ce1d820e4c1c70f7e072218fc1cb0f32071218ec76909a61f9c26842c7858e1dca18dc2c90ee50afe15f877286330b243b9426584ca1dc218bc4cf0ed10c5626687688627121c3b24005800a15ea0f5c1eb0ed90c461e88760861f0f3c3b0430d87a61d82185c11b07590c262ff876a860f17ec3b5403b807200ea182c001023d0c0e2fe876a8497092c3b741b383661daa128c2510edd093e127876e849b09343b7426984d21dc2055c0ab0ec902960528764815302a43b242ff823210a217ec47f0ec90bee240876485db19ec3b742eb89961da2174c6710edd0b06160877285b310043b14279822e0df20d8c4050ec5064e1fd876282df100c3b1413587fe1d8a004c009061d009601283470ec9011e0d88047121a243c482890300c204d4023890d00c2240c482890f081a1d8c47788f311ba05bc02988c2826b1d8403188ed11e623740b7804b9186012c3b6404785b2064c47788ed026a064c476827905b2011c0b788df118a060c161803302fe05ec016817910b21e4442d4279832623b416c876111b22374023816e826b235c46e813502dd011e02388c282c32bcc13c8af48147028c3b2415b82b6058408342e78ec2145c1c5820485cb2624251898a805b00b44364193832623da0d0c1a117910b8e0d08bc685b3064c47c403380662262161c2c311510b5e3b4838905a71da427984ce85a3276c27b89dc859f1da4278843109a50b36579861f15e90ad625580db021e00140864213942e045450a421193d2276c3dd89dc83fb2a842e68aa283cf1db43ce81ea8357081c15a810e82fb186c30b877e82ef07f43b9417388d211ac0854115822a14cc3b1414f81ce039408341418422084c3b1839b07f504f604a80a70b4104de0f3861f0ed5047623a84770215030e0888332810b11c4236810a80bf15fc37a85aa80bb1da426987f3099d016e21784ca801704dc166811d010a05b449a813d0282030c005814f02e605dc48a8903122e05f402e88c3120a240c44a889700b60f043b0405d913a22c402f88c3120a240c45288a700ba0f743b1405f917e22b445e88d111ca017c47d40c38186232c0d5806111c105060d580610282239447e800b122d0b3604f895e826f25cc4b882cd12c204dc4b142cd82da24c40df81d3036f027c4ae416d836e0b340c988fd02da050447342cd9226064c47b88ed11de244448287a91205064e0b688e311c205f40b7c147118d05b60a380c31199051e0c982cd059e05b40b7802d028d0b3e019889a859b0b0c455402d805a1d8c434835b10d500b6434802d10d5001e511800714490b2e52e800514bd0b16535858314d90a8e1518763165e085c59642a3965a193c59741a397361bf45ce41a18ee62f141518bc2825f2f940978be683032fb40048bee8283030c46881a3058605cc45740c38342030c019818081870b0c4564033912a1da444b814100661d8205fca510ee2) (ReplayFast.packedGroup 6 0x8444e389ce878308bc06040d993b610944ee40d581aa03643be407580ea10dc3b243a996022e1c58a8b7703b20c1e1db8b6484e309c43b8428d8a2e0e2c18842658826000c08641998102099203ac07503321dba12cc1fd155507ce3b980df03e5061e31b863f0ed606140f540d39312262c06980db021905be203828c8053028c01480a4826b1d8c09a87e902dd038e0c3813f01c500be017810c80c700cc0d0806311d907fe3b58259060d00b60168b7906ee10841d44181805a07fc0c08ab115862aac1e0436b805a0f621a4c02d07510cce0ff836a839f06040ff81ce83c700b40f1412183fe04820a6c14d066507561ea81d483770f540dd41bd87aa06f20b6c3d50691027e0a6816c804b00940a6809e808f053402340bf829a0f5401280be800f00940a683d5000d08860a680250441098e01283d5029a098a0bdc025029a0f540bd8abc858700940a682c28387053401281c28373053401281b88343053401281a0806705340128032866f002c19b41af829a0f5401281ae865b00b4196412b805a04aa198c02d0661085e0168216854700b4151436f83020dba1b6c18106d907660ff81d883bb07fc58d81dc884f06045a943b783022d521d8c3b70772042a098c55502621daa07cc3b108e203e2059c76300f20d3405944258a12141408744238ed212c4279805c828b05143b84303860e2004181415782a2055c083440d920a1034481404b9186012c1da8760828f1dac56581d1028d10865c48b6f16e50bee28f82fa883f2dfc2098b80880300940a681b904ee070c172897687af12dc3b441d384e61dc20bcc6f50dd5002e0a681d302f225d41d5841f001505e60bc800a87570fb44b04181969208d45a5414d924e06044938929075605343b443ab80ea1d920c0c76f033224a2016c771174e0eac2004025805a00943b0834503010f561ea83d70ed507fe58f8b1d03fe18fc3b0441f82da011a1ccc3990ed51076172896288371dac1c484198c620aa220ac77305de009a209c6bb0d72043a15cc2b905561b920c9c03907360712031c90500c6240a043c1430412072a041c0870106064a208c76108120cfc1ce830d8fc60c321cec39d0ec109663f28258881f0ab43f1831488171d8c087834f016502b63b3871506b2021405642d98ec6101c1c882d8880b0aac14344038b5216ac1a286fd0145045e1cb811688031c543b343158ed213c418a42ad8ed213c421982ac841f1d943828435041d0ffe37e85a487fb04a41fc43fb8b4a04042d1416b8eca11940b540ed85d603b418b43f982760c12050c0a701420c3a1fbc763073608921e1c2070786043a1e0cac115b22bac1e04313840e043c2a785aa82d71d9424f843102d61f7c18943f596e62e0a068c98901a2262a1f9c2e512ee0ad20a3cad300c32b9c57e4033828e018401940258302009401643f1931212b44c543ef96fe1aec5c043ed9312032c4c543eb95e6078457a43e996c22dca1f3c1b7025d0f964c484ab13150f8e4d989ba84fb2bcc13e8af487c30ae43b343df8b76201c2de43dd869e16ea1ecc77116de08dc1b88b77170e0ea21ebca3f026229020ffcb1d03fe2c7a1eaca3f0aaa29021e0c36906f60dac58a836d03b20f021e9c4ef07a501a61ea877080bf154c02f4067920a240c033806902190f5609f826687a713d43bf43d195d62c021e7cb0116290f2e024876c878f081c087855b0b810f0e2a785a687830dc45aa83a9075f2d941d6cb77170d04de09b810c87572e9415c8ba687530cb4151812d065e06dc12d812e8743037c1d087ed01d10e9e279810e874b13cc185415f82be05640a743838b4a20042d34279870609e21d1c7630c921d8c1cd835903250bb6024876c81e709fc07982ec874310f427884e8873f1bd42a985a3014216aa1cec33f08120a2a1ccc1f9021e1534184438f8ed6154c398828485271d8431b83410ec20e2c28f831081d310f407442478e6a0a4c3b5423b8476091c18c40ab8eca02943d580aa81f30cec06140ad8b6e16ec07c80ac846b1dcc11a8770871b0ac4103831588660c52071c1250609030609f8304804f03043b94023804e008c15f40e181c60384083438182520c1216dc2330462041a133c2670ee10a4e14982db0edd07fe0ff86390ed50df60b18165020d0dee5808b0303a22b9c1bccac915a50cae5ae8b7486532d745b841cf969e2c8c0e7432795f22c320d7c1af15d10c965678ae886472b3c5714301954e2af2003c00715210be653e8a90842729f454b41d583aa084a170c9e113e90b7e4f089fa859726dc4e542c9936e27420e1c1c31349027e04f8980858b259c4c042c3813e25ea15ac96712f5098e0d7832b15c906be0d7832915a106be0bd8327157d05ee05f82cb155102fe00382c51525001e05f817b035e001c52340bf817e29fa0bdc26302f60c94506426384c60c8c4fb426384420b244f1422184420b0c4e642218442098c4dc4221838608844d341c38372070c4c841b9813e06e44be409f8342027c4b442038952034c15a41e58e4219a20dfc2f905c106b618082de83470c041014147828e06fa019c14711e600cc0f2890a8343051c0d681a311e904ae09581a0866304ac198432d865a0cc21bbcb7d17190dd65bd8b8c86e72df45c5437196f62e2a1b7cb5716d50db65ab8b6886d72c640ee436995e2))) (q (q (ReplayFast.packedGroup 6 0xdc418383ad069106ae10381aa88e70cfc2d240cf846a033c3b7435583f20f1c0878207100e1534002411b96fe046c5c04337832e0f02064cad515ce0dbc19b8afc818703240858355018511b62a986f508d90c76218831c88db10cc33e42f985f20c02233c61d055d093e4ed84f713b903763b283410df603720bdc251049e091c0bd4443886a09ea1c1c97507061d9a02dc38b0e62016a17fc46d08860bfa222c77305de03040a782be87070b0c1c1438f87160e3a20cc6370aa6168a205caf303b62bd21c1c277083a070a1a6c637040e017a16cc2d908150d2e1c3841880f701fc03d816f03621f8416c40b382de02cc1a687eb03610cd61a5811d066a042a0d5c383067e06aa140c2810ed90ede1db830087a70cec18842818ee6064414042838b7a1f842e042818ee60a04072828286d71cc4117428385060ff2140c2810ee1045e25a811685030a043b981910ee60bbc15f435f8ba6043a19bc1d115910cbe27984f107a61744087428385060a04060877081470cbc12d404b87160a4c23980a2800f119c02588d70ec21d8c476840d000d06560ca833706bd00b619b81cd005a0dac22241c388ce012c0e1447f866e00b20c0c195066e0602200c4670096100223ec33706d50d2619b8348860306541804361832a0d82130c19504c100960258024876f012c23380068443012c233822084c70654233804b076e098a161c04b058506e602581b88067012c019427788ce09da005c467001626b44e241af832a119c02583b7035d04b619b812c84b70cdc12d447b832a2b0223cc467135511de23389a888eb065456144738c6e0d14188438f8c6e0e3a0e9c05d03a511ae16a818d08a1040605081f9021e0404184445184a2094c18c4413867e11441ef41fb81da07ea1d3c10308d5092e27883a683a70c5c18e8247049505ee03a82ea817f119c0ca804b017e0c04193817a8237074c08d841285bf279c4d982ca842b0b7c0bf4009842a0022193c32715190cde3b88bcb05ee2f32173c46713560cda108c9d5042108163b485c50b96081c1c2846b03ef08143ee81f6814f04f4053880f0b5102d626282e70622025405a446b85d602d418b44698ed6153422e4467933e0f5c4d042c18ee60b540c682c085431dcc15082be88cb08343b14463860e2dda0d0c2e103a9018e19181ce80a7012c0d080628097230c02580530ec511364de89cf089911862078a9888bb1dac31b845c88bf1dac0f581e70c721d8422ec38b0551116e022876c88b316142c3810a85431f3415041c9897212ec08541a1834200cc20688ee83331dc416d81430331026e16d809a821304240514035806a072206ccaaf057a2a84551844f1502174c06c845782fe27944fc41c983c2072222ac01916c1114e0a38018871b0b4c1c6417f876e05fa0eac3b703a9060e1db8182868f0edc1a3415d876e057205fc3b7017d001e1db800682f70edc0bd4451862e0bac187809301690ebe0e381c5023205142e043a3809201443b083b5074500860e5802103810d7e5408a9b057a0d5c561835f15ae0d8c575842d16020dc422083af06910bfe32e82fe87c727a410882d107c509c63b482b10639074e13881d30219113e55085d9154511364f389b1059511165ac8b6084cb074c13243a3874614b43b1424b849601d603a876884cb09c413241ff8ed618640ff43b7940e04245024047876e011c213897e808f011c4cb44279312262c4bb87b712e9065655c8195156d0ef61f08770877714b421340c987760ef408540c5819203143be443f8efe13d43958316886f1924213c0510ec50fde5808441060d07c63b68185041207c21eac963058a1d944c9899507da25d415a41f18eda052c0f8438d81da043a1b7cafd15fe0b3456f8322832b06543b641ff8aa207fa0f8c1f103d50d0e02480510ec203e43b143398ec619241fb426b86860ce44ed89dd13a61eec4e340a98ec623b40258032803f1dbc12780a90146007c135436d871a1da2199c33306dd07760ee836e837707741b6417f82fe06ea1dbc04713310dbe1db836e839b0edc5b3412182422be458941bd837a0f540e68a8a884b06f4543440f837a2a12090c121084d076658b81d887fb015421b43b580a60ed43b143e18e3e0f82084c3fd0ed21494084876087fb1d942908768877f014c1df876287430a6c21f406d80da1092181c3d70741062e0ac818b07f90b7631b8444816701dc059422f881e1da20a9c24705b903e62c380f881c7054c11780e2855f0c0c3b5418f843e063c09f82ae858b053416243fb8df60fea225c5530dea168a224c0510ed911161c58444888f0cfc2d444458aa61cc43014441962a076221fc10b010a110c25982fe8877015c0a744398ed2017c398838c886f015c08342ff885e0bfa07cc35301f108ae21b8770845308a4115810684f71da413d82ea886f1d0c18d821d0ee50cd619a80c2854b0a6c152442d86660db20e1c1b9038609dc1f6897480cf2e145b7832880cb2bf400cc4271622048200bc019002e2414481806700ca1d842068762879f0f3c0ec442b846e1dc2193caa10f822a8a0e7c327039d10a627387f509c9091e1238768884b07b413c427b8ffe09ea210c9c705a2273c4f242fb8eca0d0417d40638ec2236403143d985460ebe1db83ae80fb01f43b342cf8ed2147c167421193d6) (ReplayFast.packedGroup 6 0x5e45408481089a2c0413b84411312262c1f2830701b62ddc08d80fa82070fdc23e40b395a602ca080c76906121d841c586370206145c07681fb0202104a1a3c7610ed2145c258838d0b96104a19cc4b1073614ac14182b109cd0cd61b88ad306922bb41d440ed81da1da20e9c38b0a2e074a188c24708a10c261c484668117022c14042ff86da111a0edc0510ed901e63b68057088901de03b807881ab076c06a41d995fa076217bc0c903b10bae2128a9885d32bfc0ec40ed8716145c076421f840e0f1c1a883de82fb1fb4275413d8ec20cfc09e828a825f0e2c28b827a825b04b4097410587fa1db2061c4210901020e3b1839b0c92020c06140d78ec218dc19d81c881171db4024876d003e1d8431b80510ec6022c1eb87690e620b7411782eb03f1022e00f877101161db402887630ec21da416e8619031606341c58731073618dc2a986f5076a015c02a841105b607e4125843304f60afc10f81770a461d0c174817d01ae041427142eb80b210420bec7610c6e154c37a87690e62062c16e838b082207e4219827b0a3a05f435a846d05d208d4160405b8ed212e428b805a85c300cc15a42df95320a96557828483c3064416f417995322abc157836303c1022e04580490ed9022e3b8801f077a1d843b686370aa61bd43b4873107160b7430e82a50afe05e417083d706da0c541ef85ad011607e2170c7610ed2062c0c682ef057d0a961de86f5056e1d9c17084710afe0a9408b84490ec50b862bf849485bf0bbc15f42d98ec60d64296833883c32a54142848f15d60b620ebc76913620b4424440d583c2075c06a42c794f2080a132caed1601080e10981fd091d06f6101898883372dfc1328b808333066c1fc406b877201ac19a4011802200340cc407b80f61d8a04dc0e50022026a0c3c1870ed906de1a381bc82db0d1c0b6415d82ba05b2096c12d036d0abe23a8360851b11d456c428588ea2b5a023c04708f1060e4ff818284f3265423b425585ee1dc2080c1010ed505be0b78762816b130c05a421f889e1dca102c0450ed901b6035806c83ef086c0488291080907a611a866683c712cc17f411786fe045a0c5c38f0ed5029e0fb8760812b02540534147843e062a064c0c9028d075657e81d4832b27f44fc8183032904ce099830481672bb41e740798ec601e405941c9851a1d820c0c76f0dea154c13f413987260c2a093c277059103ee1bb835e80c301840ec40a187aa11da00fc3cb003d00d6556847a803f1dcc3b4877102721db40f4876f03c61d8431b851707160bbc00f83d70972049c1638247050a151c0e483b107a5007e09c87710eda07a43b781e305de06440c08763040a08340c882ef0ed21dbc0f187610c6e145c1c5823909420c6c15f857f0a9a091c07880fb05d60abc1c68075006a0cfc05083ff003d06063b086370ed2145c1c583b3073a07dc0c0831a840b1dc4177876902721db40f4876f03c61d8431b8517071608141eb84b9024e0b1c12382850a8e166c1d88310840b1dc409c876d03d21da43b781e30eca0a643b08517071605ec0e9825503220bbc3b781e30ec218dc1c582050ec218dc28b838b0432166c25042058ec6083418f802f0006092c2a6862d004e0c220f4c7610c6e1da428b838b077a1cc41d3838f0dea1dcc0c482ef010e15fc1f3865d0cb60ec4188833b03920a6c076820505c209e20f1c21d0ee504e609c877281531d9c4bb83ed017d010e05480530086235a09cc7710eda064409c81f3046208cc1fe412b96c20a8c5b9812b170604b40f1417f8072095a09cc76d027201243b041398ee21db41d7845501ca04e409f83fc82731da43b8876d075e11545b789b1171e039c07282d1138e064417789f1009201441fe84a501520c141ea81e908ee2c240e582df074e27e43b78b5b02fe08dc5dc813889430c6c11c8247050911560c882ef057d0ebe118823307f9064e18f81cb0326046411243a7871e1f2416e42e784722b22170c039075d09460c882ef057e0394249424d8ede09443d5824c83ab115423f40d581aa04320c0c24705aa0e9a09cc963013e011c23c89bf11ae014c1ea8477137608444fe8183084a0644173826b068e06f4028805707fa129411482cb05c2075454182bd153611d41ab836115062b7c0fe81390942060221fc43f0ed105d63b98191054104e60ba8138894b235c3b089630eca1d8c476840d0385128e3b980df054112865468a94893f07345bb449d80a21db2227c22905810d7e5c38348869f2a84551844f06bd04d61a78134893702a4029804311ad12664b187650ece25dc1f6848c84b3096423d4483952a123a0bcc23502f109b654681fd090500be12a825304da00ba0bcc21d02f21dba16ccb0115a6110457381dd00ca00b213ac9fd030505be16c816f04e9125e4c98476892b1b9440a86e0892701541fe849182ae0302101c2031315123e555847a891b0ad413b4195881e05fc0ca41ab8c6e06aa1f3c6e70ffa1baa171c2771379096e13b82ca80f70e4403d41e387ce078c171825a89172a0c54a44038c6e081c087854d0805122616581a0890f2aac23d8ad2890b2b7c4e983e313fa060c20789cf13ca0d6c54c89f9155e05fc23a8a8106c2120e54a818085bf26f44e38421139e0b7a240c9f902fd00be0e58021005d04e609c830480971d8428b804a875b)) (q (ReplayFast.packedGroup 6 0x12402884a4820702dc013877105561dcc5dc82b7138e26c43b283ed12c6010c16284971376273c4f8876905a2027c02389bf13a627a413a8421090210945468a9914f203640fe8a81152a123c146800b067a06dc1ab82af16121db45c781c515922b4c08482cd020504263b88b5b016e009c15582b713e21da416889c712c6027c02389b1137e274c4f482750eca0fb402182c5092e26ec2108481084a002c19e81b7151a2a641ab89cf14f203641578a8116121db456f817f00a206ba05bc771006a1dcc14b81850ed900d6584876d13e21da416889c712c6027c02389b1137e274c4f482750eca009c1f68043058a125c4dd842109021094005833d036e1dc415b8a8d15320d5c4e782ab171e007c1668773011602dc3b9808b006902de53c81fd1502036454a82af091e0a345dc81c506f2040a044c81108b9021655782ae800f009c3b882ab171e0adc546876507da258c24d82c5092e271c04f80471382274c1f1800b04d627c413a81b716121da44d889bb139e1084240842515320d5c00381090ede2d6439880850ee61db4003819f030a1dc2042ca790aa61bd42bf81fd1502036454a82af1772123c14681c7059a178c2f28365010a10b424c811b01fe2b545768b0108820c1c23f8b6100322bf41928ac90be2168c04481ed053602dc0c041c793e21d941f6896309360b1424b89c7013e011c4e089d307c609d43b489b1137610842408425001609ac0db82b7151a2a641ab89cf14f203641578a8105562e3c3b68b0915be080c08d804900a212920c2c05700aa0b6c24980e503c104263b481850e621dc43b9821d0eda001c0cf80270eca023c17781c70aa61bd42bf810900921db2084c761071618dc02f839f0b4617141a281e106320f5c124824302120e320e3c1fb0ed9061600389f10eca009c1f689630ee6126c1628497138e027c02389c113a60f8c13a8769136226ec2108481084a002c13581b70ee20adc5468a9906ae273c1558b8f0eda2c245ad803514f207f454080d9152a0abc247828d038e0b342f185e506ca02145dc81c5030a10b424c8ac91602046c569844101fe0c1c19281d4838f009c3b882b7138e1d941f6896309360b1424b89b11376273c4f88769013e011c4e089d307c609d42108481084a2a3454c803514f20364540800b04d606dc1ab82af16b61db41558b0915be05fc02881af971e129408d8bb9040505fe024876c806b071c3b640078eda01443b480270ee61dc415b808b04a21d8446b82ab003e0b345ad89f10eca0fb44b1849b058a125c4e3809f008e27044e983e304ea26c44dd842109021094005826b036e2a3454c835705a22c243b188ed094a0b64206811b12ee2a0c00382bd152a00d40bf82af051a2b541b28aed085a2c04220830704a6009c155801f059a2d6c3b482d113622e3c15b8a8d0eca0fb44e3896314f207f40d78afd00322d845dc847e84a71db404581c684a301243b6424d83420b443b4420394f2080c07f828d01922bac00c836906f62d842168441060e11fa0fdc773043a09420e3c7730ede0874128417f83fa0c020bcca7903fa2a0455782af04d9009e0138770825f082c09740ff951a07f417c40db81fe0aa202ec7690e620e2c28b838d00ba173c19740798aa618dc37a86e70b460cec14d402782fe1dcc14b802707c21d9c1778079052e1f3c3b681e101ce03941be83c1020901e623780fd00f1033e234834680731db401c81e0804f1dcc3b68027046608c41fe4027804e1dcc1eb81e10ed901e615080cf057d009e013876100921db201cc23307f9009e3b3876d07461dcc0138b590ede05fc1408b8f0eda00e4119823107f900e62bf82ef15be154c5dc829713e2078418d876901ce03941238b0901b61da41c5831b048e15fc37a85530c6e17b403c81a702ae017c1cf84390b461714158838d07920c2c01c839108ca071a06dcac908ba09440fd824d03fa1da416889c712c6027c02389b1137e274c4f4800b067a09d40db835d045e0e2c2bf86f50aa618dc4ba897f0ece1d9453c805f073e168c20785c504fa0e341e688d700a60ad413c80da804f1db401383a30ecd009e3b9821d05de1db40ba80e5004e05641fe402793e21dcc3b6802702fe0a043b489b112c6027c4ba897f02f201443b6417991da00cc15a8279043a0a5c1778b0903fa05d407282d1138e011c4df89d313d2002c19e8275036e2d6c11b8bb9171e2a340bc849314f105e64e389bb090a2dba0a8c2ef087605d2013c77305022e3c3b6817f052e25d43b381791022178c2f287690dea154c10e86370e6211742bf83a10582009c088833b04ba053c2d18151060905e610e876905a2271c4b1809f008e26c44df89d313d2002c19e89f104ea06dc398822f052e0bbc11c855308ba2b240ba80e515be2ee431b897f0afe07f4584849d11da00cc15a827913761084240842506b605e410e849282f307ec1268a79073e2a0413e8178849b021c54641fb845e154c3b4838b0c6e106c31682ff021d075e4dd8420835715fc0d5410396b61dbc1b28aed020505fe3b6817f07461d9a0e2c76f043a063416a802704a609320ccc76f043a11aa0acc1590331040e2168102830b1dcc10e8aed15a60bbc173417f8502007a08dc9c703ad03ee0c281a703960c7c0bf81c481b72a64557828515d609845b78363085a) (ReplayFast.packedGroup 6 0x1dc40978b090ee21dcc02b805505b6012446b8053029a014447681370ec6103401280270ed226c44dd812502360b4407f89bf138e274c4f483bb0686063408b8a79001609ac1da8b6f177227c43b78b59027600041d080b1074603dc1ac807b15be2e3c0d882ef03a201e409f840901f6107c565802e82771dc43b9805700aa0b6c0a780ce822f1da409b87710ee61db402b805500a20d0c16d8763022e1dcc069812f029e1dbc00083a082731dcc0c48078826f1d84024876c81ef1dcc11680cf01ca062417783190092014407b83bb07fa1d843b18337027e0d640d2819282672a340fe8482825f1dcc0c4841482371dcc06f811a824b1dcc04e811b0841048e3b8876d00ae015416d8772819f1dcc17780ce823f015402b83fd000f049400340c78ee203f406380d30ed904763b2834105f9046e3b982f1019d032e06584ad0ec9041e1c38106818f1db402a80570ee60b6c3b840ab8e0a10d417d401d8ece031c055801d017504260918132820f101c30e813882070cec22540cd89d60334271405980920164149404b8ec20a4c28f838b0fde012a080c7650682083a07fc0470936053204ec0df0ed226c40eb400382c2000c04e404382aa010a07bc773045a058c0b2814f01a503c62e583dc813f2b4c5768369085a0dc404f834881db006406dc1d115f9024e029809281b310040e1876481af0aa431c81ea81ab1dac31c8200800f05c400340d383c21dca068c3fd0ed9033e3b9825f057d02d60a480b4817305f4274409b84620562006c00d0135027605c8af2804f027401340cd87ae095415f40938706024a05ccaf507d604da05bc769070a0b4a013c027014102d609d811e815f1dcc0c884a2813f2e1c5bb830708820744580409d892e0b94050409392ea1d9c3b2896105ca1232045caff0031020e0ef80d480f31dcc17782db0635009e0a6876712ee25fc0134075937627541f1406b8ed2147c221405d83ce0ed43b0405b841200860a18020809b29e407f40379312262c069876505ca1d9c068803680971d8431b8341061d011631b8341044d010e04e8286806f0334086402f82da0652016c77116de08dc1fa4027804e0eac24b4027858a125c1f9827880231dc41778010803f27940c140078922041a002c57f004e001415b8770800b0ef4140802f000e007c01680370ede0ef437e83e70bca0a6c2f18083102200143b680450ec100de3b2802f0532007c01685e5077a0a0437e800707ce1da42588043077a001c00f802d006e1da2021c76101ae18dc28b838b041609c413d85f30b5500de3b68093008a1d8a016c7730eda06440164035881e0b7a016c765005e1dcc0458769077a001c25882810ee20bbc37e801f0eda0f9c11a81c50632091c1768100803f009c00f82b70ee1007e2bf802f077a001c3b98281003e0a5c37e83e7046a1dc41778319009a0afc1eb8769006e009c0218243005a06143b6402d853a0a7c0df80350096091c07b80af062a08143b0802d00fe06aa025c29b08b6035a01ac3bd07ce1da43b6804b046a0c6415f83d7016a02bc1238235084610e42f88153007e00d2025c29b0092035a021c3bd000e0a0401786fd003e0f9c07b8773052e08d43b882ef0632091c15f83d70ed2009c3b7823d00961d94017876f05320ef400387730502007c14b86fd07ce08d43b882ef063208f43b68247057e0f5c3b48027015e00d402184f109e606ac0228760809717a42f581e50096016c022876c80b71d8406b812e809708d41de876304ce07a40a280b9050602d41384043816a0c5a01ac0af077a1d8c13381450506172c2e280b50719001608e87690962145c1c58731062e13bc16b80ed00b60a240358495021e1d243a385510ab601742e080050c821acc21f402f877a001c140802f00f21d843b4838b0a2e1cc413d80750eda1dcc01387650dea15fc1f38771077e08d40f0808f01e2012a017c57f004e00bc15b8770805f1da43b8876d077a001c3b98281008601e406789c7171e2ee458480b703fa2a343b2802707da258c46b8053058a125c04f80471382274c1f1800b04d629e40b6835d05a212c43b0851707162dbc4d889bb0842060c2078a9901b208343b78297043a07840bd803508a200bc27884f3047e023c0788003080503665ad876f094a0b2c215821501b1033e14b80ce81b32b7c0bc40b7816e12743b140cf90221dc43b0838b0c6e1dbc1de821d03320c4406740d78ec20ee406b40b7877a001c05b84b10ed102de03c83bd000e1dcc14080430eda0a5c3b48761076618dc1de838b039210442cf85930b360f9c14182350ee200d4188819901b6092a041c11d0cba0a6c3b1852b010502d6286850b0571024e3078611067101e6024876c8087010c1e5876080870a040138771056e15fc3b9808b0ed20ef400384b10ede087400f8637006a145c1c584f109e60ac40bd83df04de0d5419f8093077e0f6a01ac1d30ed100b63b484b10ec2016c28b838b0c6e0ec418b80b504f5001e01387710556001c3b68b09006a02dc2bf8103005a179403c80490ec100b63b48bb9056e271c4d8876507da258c02182c5092e26ec4e789f105a2027c02389bf13a627a413a8421090210945468a9914f203640fe8a81152a123c146800b067a06dc1ab82af05562e3c56f8aeb06d20dec22081dd005a006406480ff0236)))) (q (q (ReplayFast.packedGroup 6 0x1cc43b0863703220bbc0c98087034e042c1a6418b8522062a0c1c76d037a1dcc3b587710273057c0c680e501ce015c1fe82db07f2082409c81a903d502c63b581a515962b4c0308adf15ce074422981a316b202c41018b6d0305069656f81d107a1054646b87610ec623b42068150822725dc3b387610ec610340c040eb85ea03ac0e0406395be018a00bc8d70ec2044c00b81a484171d8420682d1138e2b7c53c88d708a6032402589630151029e05383c2825704ac3b140f387da03ca053c0a70ec1081e1c284070749029e1c280a6837b00e43b840f78ec20d0428f80f7040d044e0d282e5049e258c0894137872a13cc21441038ece235c019897701fe26c44dd40f39362049a030cadf03a2018200bc9051206005c20b81bc812b154c39887610c6e0e2c37a8095020609fc079842f03f21164301844b067607b204ac761067e025409b410182021d92103c10f070a0862055c0ab0ec903b619280ec83c30744132419d83a20d92085c34b0ed5040e31b865b0cba042c22c810282671d843b1840d11da235c4dd80130265060e220836503ba0dc40f0408b95ce06bc174808a8303235c4768183030104a609483fc826b051c1fe412b881204d205ac05707fa067405a408b88c62e1c045812a83bf011c00541cf80a21db205fc8d70ec21d8c47680be8307235c0c1876080cf073c195806683472d840da81df16dd00de56f8ad315ce019404583eb08160c8c01b81c281ab068c06a40458aa61c1402240bf881a02fa0e1ca8d038508161ba8b6e814f101c0534203846e1dc2092c0330249079e17581e683bf0d94032842d16c20dd45b98b8903bd08064b080d8816702cc231400985760022089c0d908ad0026089800883af2a3423081fd010a1dc43b7823716b62dbc04f81d681ff03fc02941fb832e2d840968b73002a2e2415141f7971e0a8a0fac5270a621dfa00cc42d0031028e10b802481231dbc5ad823701210096051802483af0bac540817d152a10b4247837102fe075a0f4c4f10639079e0fe808483c3065c03281e083cb0dc40f241e1893e0782001cb6f0ee22e1c5c48b7f17020fbc5b98273000503fe1d580fe83bf065c0ef4025802a04b2009c01307560092016cb8716c2028c016812d042e00520f2c19703c32e1c0efc1df0259075e0cb844103ae04b20efc2a30029075e1ec801483ab2a340fe835c82432bf409041cd86522e120dac1cd16f106ce1838372835f2bb4581419f95d60d9a005c00b04d5065e5dc832c81472ee419840159772028a006c00d0ee5001e00a800682db01443b6414d833e1dca040c197010104ce0b6876281b30364029814c8087086c1558042804b009424b40db94f20752037c0e500dd00665ad876f17722b545768b0108820c1c23f8b610032036c0978ac8813f07f45468461010a2dbc3b7823716b62ee4540813302f2027c16681af025e2b22094c76b02520e040da81b280870a3c021403594f22a340fe803483ab2a0409941d38ee60624122417f95be05fa0cac76d03ea07aa0bfc37b02f22baa0becadf06ce0d8c57581d1159205fa0bcc179032a05f20e4c1910ed9071e3b6877303221dc417780fd02460afa0dfca8d03fa0eda086ca8d05d606fa00ec01d021907165418a9504b1070e0fe83b6837f07f415241b194f20b1c109817c8193032400c40638ed62b2c0e88062835f09840bf8365085a0cd2048cbb90759008e155822d012204fa006c02300190696093818482ff2a040bf419f85de087418c417f82ee05fa04fc76b1596027a0c9c77305de08b418c416d82da25d43b388ed0ec2235c20682c30325000e0018b60833300bc4d9807482c70df40fb40db82c6036a0c9c2e3131626243b188ed0642064a09fc295027d032656f80c880430bbc010417b810a06540bd412580a604944b1416d92ea05b20bfc2a502fe06561938a94815f1dcc17980ae83270b8c20e814c8317088c143405380a6125c13c8427023506163b482d108ad000e00c800315f9060e3b188ed081a0b0a0c0c25b07560542080c51f020101ae3b4838b0e6201aa009c013092e09e421382e082db05b44bf8279024a258c170408981121daa0a4c14d05c6258c172814912c102262a987310112062a012c16d004905fe558828482fb2ac4146417b95620aba0bccaaf051905de2128a9a823f103c08f4047808e26fa0b8c0471381002e023800a81b30364164415181b20b2a0a6c0d91379014e02982c48067014c0a6401380660b12003c013000d035e06b876a807301c401c87728103004c04040e181c21dca00ec01d0ec902363b681510ee501be046806e82b30e540ac4137826e1d820b6c033029900be4e382d1005d0316279810681830314052408185b60302037c08100dd0596110824c82c70c941b740db95961dac19280da82b30e24279861d061505261f68766828b1dcc0c88318827f0554143413b823207aa09bc30d051504963b3897505ca03fa070c0e102ed024e04982ca80e300540078773046201c208fc35706b60c9c54c40a1823e23b401980a101fa027208fc0510ed9046e02982b4822f081c2398312813b27c404e848081ff25fc24b40fb863e064c3b140f786820fea008c771056e0042058c77305de087411c40278ee21dcc013876d00ae015416d80cf01ca047a013c0270ed900be4e989e8804f) (q (ReplayFast.packedGroup 6 0x2c24220400380061d8401287650df600b43b681bd07ae1da43b080250eca147c3b980b7048e000c0c8814d0ee100b60d5876b025e1dc2012c76d003a0e8c00c81fd151a27c453c88d7006606f43b989b103be05741ae876901be011c0178275004a2c2407380e5003a000c0168035171e040c06181d6806b088c2bf8291012e0df41438437077a087c01a402d8ec21da400e802d09e6041c0ed8762806b1d9c0b18770805b1db40018025003a00b45c7801913e21da40de877301be235c01989b1008e00bc13a876b05aa07f45468a7903be05741ae83d7031a08ac09b810301862c240eb402d837a1dcc3b480df003a039407383d70eda1dac16a818d045604dc3b381630ee100963b4801d0ec20224001812f0ee1000e3b7801d037a1da41eb87610afe1bd40018731083206ac05b83c902b1000e3b78003004a1d92001c1db0eda007400c87730ec21da43b78089037a10dc4f880df11ae00cc4d88047005e09d45658035004a028406d8ad303c22c2422081fd151a29e40ef815d06ba1184042819d16b206ec4b182d1138e1d8c47682d9081a02a43b38977064a03b41f6826316c206d41028003014600b4039816100cd00b637a857f022e1f741e183b5025500963b680510ec21da428f876d003a10dc1a086f50afe1d8c1da812b014d00760de876907ae1d8401687650a3e009400e81e90ed604bc3b8401d805a1d943b4801d0096076c3b1401d837a1dcc53c8019151a27c43b480df11ae00cc4d88047005e09d4230802d12c2014c04e80db150205e40fe81df02ba0d740428045037a1dcc012876b05aa0624016876501ca039c3b082230eda076c1be876300b20072022cb8f161202c2012ca7900322a344f88769037a1dcc06f88d7006626c4023802f04ea1184016896100a6027406d8a8102fe07f40ef815d06ba02140be87610eca147c56f82d1138e0f5c3b78b59020201140dd89770ed62b2c08d818903a22b4c573806100be0fc415683ef04b6091c0d981a1009a0c8c0908b61036a2e1c01287710546064c5c7405f8ede1d8401687650032011453c8a8d13e21da40de877301be235c01989b1008e00bc13a846112c2014c04e80db150205e40fe81df02ba0d740428b0900be00b43b680190afe1dcc3b08765008a1dac0c487050ed202ac28f8341037a039407386cf03b60df43b1801d0c7e04ec1da80f1014d017e5c780b080bb127c10181e4805b05b453c8019151a27c43b481bd0ee6037c46b80331362011c017827508c204cc0618a8101b605fc0fe81df02ba0d74042817d0ec62b7c16889c707ae1d843b88b6f005a2e3c02f804b12c605440d0804d05ee077402e809080bf00b45c78a7900322a344f88769037a1dcc06f88d7006626c4023802f04ea118409980c31502036c0bc81fd03be05741ae8085161202c202ec73100bd00b63b9877105de2dbc53c8019151a27c43b481bd01be235c01989b1008e00bc13a84610266030c54080db02fe07f40ef815d06ba02140be876315be0b444e383d70ec208b402e804b12c605440d0804d05ee07743b68b09028a0324123849f06ea017c3b78b5b046e00b202fc6370ec615fc117844b069a017c03f82d70722081c31585c90a460f140b7862f03e901763b9877105de2dbc53c8019151a27c43b481bd01be235c01989b1008e00bc13a84610266030c54080db02fe07f40ef815d06ba02140be8adf05a2271c3b58acb03a62b4c5ac80610376118c1028b0908a62d845b98b8901460734031804d0342009c08940598c7e04a40c3404f87d60192018c7630a5a0e4403d825700b900863b2876707da25dc3b08763081a23b44b189f111ae26c40b2401d8afe1bec3b083410ed216942e580f6803300643b481830ec21d941da82928033006407e81bc803306f400c80df0ee5006600e87610ed200640c1838b0c6e0ed41ce401d83b61d8a00cc0590ed206f400e81830ee600c43b0801900421dbc1c58637073614b43b880e903f2081c087839908d20a5c027405983b61d8a027c247029900c63b081bd0ed2060c00c801d00421dbc3b980e50eda04d43b840218eda0e2c1eb873103c60c5402881f90ec60b7407c81ec803b1dc43b682090ee60bbc0a181910382072c01081bd02be039c00c81db03d6015c013803b006201e401e804f01a900660de801901be1dca00cc76d0ee2060c00e82cd161206f43b989f10ece235c019897701fe05c40cc8275013a29e454081770016057408f817b136202543b482d1138e01b45c783ed0ec201640288b5b12ee1da453c87630226012c0d08963058e06c405f8365003101660728089028e0ff200ec1bd0ee6057c3b380e501ce02543b4808f030608240c880f500b203bc02b83fd045204243b88767056e008403e801c812b1db40de87610ed21dcc3b7810b16121d840de8769030601b41eb877302be29e43b388d7006625dc07f809d150227c40b8819904ea05dc16889b1138e0fb43b7806b12c6046c12d81a103620b1c005815d023e05ec1c58731062a0252085c08902721dc204ac6f50aa62d645c7863715be05fc104819103b6110402e876311da02fc09e820b15aa09f457381a280db1d9c159808f037a1dcc07380e502b6062c3b8876d0ec206f41eb876903061dcc1c5876f0e620c5408581cf0ec60e6c1da806d0129042e0c185530ed2) (ReplayFast.packedGroup 5 0x940968015005e00d40cd804f07d100d65c481f6805f2e1c0fb4025971e065a010c261033d006e012876c80330dac3b4400f801e0202003c49d11da1d843b1840d11ae1da41688007136200bc22b80c713e1001e00c8769171e031c00d87730eda06343b3877100060bbc00680070ece1dcc3b6818d0ee20bbc006807107f9006e4f888d70066127447687610ec61034009817112ee0b0c0a4821105a226c4017801f0016011400d876d16121d9c5468b6f0ee21dac56482cd021a0d9401a88d70066127447687610ec61034009817112ee0b0c0a4821105a226c4017801f0016011400d810d06ca27c43b9876d16121d9c5468b6f0ee201ac3b2896300420fb40e28ad304ca0bbc0c8844103ba011c06f89c7037e0c94032805d16b2068a01ac76f16b608dc2168371032e02bc09689c7002a060415181a1170e0714059402f802625dc1618149006a1d9a00cc761093a1d8c3b482d111ae23b4206801312ee0b0c0a48767038e27c44d8802f0032080422b402f8ee21dcc3b3876d0ed20644177800d171e000c01780070eda1dcc0c8877105de003403883fc805f1d9c3b9876d03221dc4177800d0006012c56f88d70066127447687610ec61034009817112ee0b0c0a482110ece071c4f882750016011400d8ac9021a067c3b58a8d05d61dc43b9876d1362064417782d116122dbc035876512c600841f68a83038a05fc569844103ba011c06f89c7037e00dc0178323093e01745798af507d60dd45ac86310336022a025c76f031e0ff2003c0e700ae0ff416d8006808f1dc4006876d00e20ff2022c1b703a900d609383ab01b100be4bb8adf038e2b9c4f881d9038607741918121093e01741ba8b5903f5005e4d888d712c6014c4dd8765002e1da2016c097027d00960c783fc8027004c092401993e2006200ec0e307f9006e54681e6803303cc0c24003837a03f43b481bd0ee6037c00184f1003a0f5c3b080190eca0d0428f86fb059e10c40b580dd017a0dfc08e8767013205cc05c87710196000408a80bb0036053a00cc76d003a0e8c3b681bd0ed200643b980df01ce039400e8767004a00b45c78a79151a27c446b80331362011c017827512ee03fc04e81fd03be05741ae8771006a1dc43b08769003a00940978088806b2c2404f402d82c61dc2012c01903fa2a344f88a7911ae00cc0de87731362077c0ae835d0ed2037c023802f04ea1184042876712ee03fc04e80db150205e400e87610ede02240ce8b5907ae000c1b58acb15a607840dd83ef16de0dc401281bd0ee61da400e87610ede02241eb80030ee208bc123818d032500965c78197025a00541518b8708c6))) (q (q (ReplayFast.packedGroup 4 0xc00687730ee208b43b480e50ec21dac1c5849d05b20644001815505de1d8c1ac852d00d6078c3b2809700460a540168005054e04c40008119020a04ec0ca80d701de00ac0b480a501f600a4041400d8ede063c08240018ec212743b9819100060554018876306b214b41128397051202b400083fc80171db43b880070ece1dac3b980030ec2008c3b2804300d61dba003c76d0016001c00680fd004d00363b9877100e2034c11983fc80171db43b9877100161dbc1778003031e05d402b814e80171db43b08773093a1d8c3b4876b000e235c019840d11da004c0b8800b136201d4168806b12c6036400f804503722b243b882d915be2a345b78003032200944f88017021a0084584800d005e0f5c07380e501be00640ab89c70062024c1a781a10916121c57381af08820ccc00a801b16b100be3b9877100e2034c11983fc801b2c2446b80330ec212743b1840d11da004c0b8800b136201d43b482d10ed601ac4b180d9003e0114564800705b22b7c0dc8773032200944f88017021a00843b2877105de2a345b7800307da003401783d701ce037c00c8157138e00c412d834f0342122c2438ae7035e1104199801516b2063c1fe402f8ee61dc41778191001a01c41fe402581fa1dc43b982ef0392048c15f401595ce06bc2208463040a) (ReplayFast.packedGroup 3 0x2c10e8175047605340758005048209a2005c7710ee60bbc0008143032208240e0805b010e002c119823107f9002e24e800104121dcc0c8800302961dc417781f301a60c640738041007600f40d6819502a5001e0018771000e1dbc004c76d031e0232003c761000e1d94035876a800f1db400087710ece1dcc00180070ece1dac001876d0002015c047814b0ee61dc43b082ef002206441048039001207ac0ca80d100aa03bc0f7800f046201a403c806b02ce05a401f80c0800f1dbc03780b480031db400087710ee6001c1168003019e039400e40018eda002c3b88773000e08b406980e5032207cc1778145048e)) (q (ReplayFast.packedGroup 2 0x1da40f18731018a003c0ff85e70019003e3b0849d0ec600143b480070ed6031429680770ee61dc40878303007100363b5873102960e6c296881103da04441a9814108be0154098855105b6026c087824b01c210f406640058ed61d84035800480170ed43b040058eda1dc400081430ee60bbc3b581910412) (ReplayFast.packedGroup 1 0x80490ed90006001800103e200143b8876f0012000a002c00b093a1d8c3b0876b000a1db4003852d00021dcc3b8800300ee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400400a000008000000000000004000000008000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400400a000008000000000000004000000008000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400400a000008000000000000004000000008000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 87, 122, 183, 205, 207, 218, 230, 235, 242] 0x408400400a000008000000000000004000000008000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
