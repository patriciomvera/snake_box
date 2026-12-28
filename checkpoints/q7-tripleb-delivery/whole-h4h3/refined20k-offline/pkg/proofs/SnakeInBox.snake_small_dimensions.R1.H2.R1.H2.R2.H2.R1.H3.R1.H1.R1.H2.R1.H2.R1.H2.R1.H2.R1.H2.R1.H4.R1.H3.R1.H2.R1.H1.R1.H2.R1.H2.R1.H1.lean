import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1622b41882d)) (.fork (leaf 0xe21b43584d) (leaf 0x15687c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10ae0e41a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xd95ab248)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13e675282)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xba56d236)) (leaf 0x1021e43b869)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13a8c4)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xf25dd256)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x15aeae292)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec568ab)) (leaf 0x3c03886e0d81a028030)) (.fork (.fork (leaf 0x9611421803) (leaf 0x11562326a)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x128820)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x14968b514)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xca58d240)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x133e6027c)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xffdf83ee)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x14e8ec)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 25 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 11 6 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 60 [59, 64, 52] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 7 4 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 37 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x20238440861)) (.fork (leaf 0xe21bc3582f) (leaf 0x63e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x110619430)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xdf5b736c)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x144681286)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xc357f23c)) (leaf 0x2f43e83f07c0f61a82d03a)) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x12be50278)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xfadee25c)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1626bd296)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0xb255d2b8)) (leaf 0xf21d439865)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11c63126e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xeadce252)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x150e9a28c)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xd1d9c336)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x140850)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x105e04262)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1528f4)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 42 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 5 4 (by decide))⟩,(low h 61 [62, 63, 53, 45, 29, 125] (by decide))⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 21 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(prev h 0 5 (by decide))⟩,(up h 58 [57, 60, 50] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 16 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(prev h 9 5 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 24 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xbe15c27847)) (.fork (leaf 0xe21b43282d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10de14266)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xdc5b1360)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14167b4f4)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xbf57723a)) (leaf 0xfa1ec3583b)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13b8c6)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12d82a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x15e6b5568)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c6b8d3)) (leaf 0xf61cc31853)) (.fork (.fork (leaf 0xca13422843) (leaf 0x11862926c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe75c738c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x14ce92522)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xce595242)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x136e6627e)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x102dfe3fa)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1508f0)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 41 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 4 3 (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 49 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 57 [61, 49, 41] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 29 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 8 5 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 23 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be33c4f88f)) (leaf 0x108a0f)) (.fork (.fork (leaf 0x10b13f) (leaf 0x1358ba)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xe2dbe24e)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x146685508)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xc6d8623e)) (leaf 0x20220438861)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13065927a)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12f82e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x165ec4298)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb6565234)) (leaf 0x1ea1d432855)) (.fork (.fork (leaf 0xa212423809) (leaf 0x139842)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xee5d53a8)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1488e0)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd5da4246)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xae15429813) (leaf 0x13b66f4dc)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x108e0a264)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1548f8)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(conC h 3 (by decide))⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 6 4 (by decide))⟩,(up h 64 [56, 48, 128] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 1 6 (by decide))⟩,(up h 58 [50, 42, 122] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 17 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 10 6 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec1f83b)) (.fork (leaf 0xfa1b43582d) (leaf 0x15787e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10ce12266)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xdb5af24a)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x142854)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xbd5732e4)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0xb613425843) (leaf 0x125e44274)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf45e1258)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x15d6b3294)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba354668c5)) (leaf 0xea1cc29833)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x116e2626c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe65c5388)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x14be9028a)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x121812)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x134e6227c)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x101dfc260)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x14f8ee)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 12 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 3 6 (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 19 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 57 [58, 41, 25] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 29 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 37 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 23 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023e440879)) (leaf 0xfe1bc2782f)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11161b434)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xe0dba24c)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x145683504)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xc4d82302)) (leaf 0x1021fc3b86f)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12de54278)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xfbdf03de)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x10aa13) (leaf 0x164ec2298)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb4561234)) (leaf 0xea1cc32855)) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x11e635270)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xecdd2254)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x15369f28e)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x123896)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a66d4d8)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x107607262)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1538f6)) (leaf 0xee15c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 55 [63, 39, 23] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 27 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 13 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 42 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 5 7 (by decide))⟩,(up h 63 [64, 59, 55] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 21 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 51 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 1 2 (by decide))⟩,(up h 58 [57, 50, 42] (by decide))⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 17 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 46 5 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xb215c2a853)) (.fork (leaf 0x1da1b43284d) (leaf 0x2b9))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x134838)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xdd5b3364)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14267d4f8)) (leaf 0x1ea39471865)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xc157b2f4)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x129e4c276)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xf85e925a)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x160eba296)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee3cc738e3)) (leaf 0x3c83d0760e81cc29032)) (.fork (.fork (leaf 0xca15426845) (leaf 0x11a62d26e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1298a2)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1468dc)) (leaf 0x1161ed)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x122894)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x137e6827e)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x103e003fe)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x176ee62a2)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 12 7 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 41 6 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 4 7 (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 34 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 20 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 50 4 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 57 [58, 59, 61, 41, 25, 121] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 45 1 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 23 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be36c4f89b)) (leaf 0x1021c437869)) (.fork (.fork (leaf 0x1021041f821) (leaf 0x11462126a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe3dc024e)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x148689510)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xc8589310)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13e8cc)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xfedf63ea)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xe619431823) (leaf 0x168eca592)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xb8569236)) (leaf 0xfe1dc39837)) (.fork (.fork (leaf 0xb212422809) (leaf 0x12263d272)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xf05d9256)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x157ea8290)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x124898)) (leaf 0x16a25449815)) (.fork (.fork (leaf 0xe615429813) (leaf 0x1418d2)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x109e0c416)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1558fa)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 56 [55, 52, 64] (by decide))⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 14 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 43 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 6 7 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 52 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 59 [57, 63, 27] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 74 [73, 90, 10] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 40 1 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xf61cc1d833)) (.fork (leaf 0xda1ac3284d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1338b6)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12581a)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13f677282)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xbc5712e0)) (leaf 0x1021e434859)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x125643274)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12c8a8)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14a864)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2ec5a8b3)) (leaf 0xee1d439833)) (.fork (.fork (leaf 0x9611c21803) (leaf 0x13683c)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe5dc4250)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x149e8c516)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xcb58f240)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13466127c)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x130830)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x16ced229c)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 3 4 (by decide))⟩,(up h 60 [64, 52, 44] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 57 [58, 59, 25] (by decide))⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 15 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 7 6 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0xf61cc35863)) (leaf 0xfe1bc3582f)) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x110e1a432)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xe05b924c)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x144e82502)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc3d802fe)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12ce52278)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xfb5ef3dc)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x14c868)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xb355f2bc)) (leaf 0xfa1d439865)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1388c0)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12a824)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1478de)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xd2d9e33a)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xe214426811) (leaf 0x139e6c280)) (leaf 0x1151dd))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x106605262)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x17aeee2a4)) (leaf 0xbe15c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 55 [53, 63, 23] (by decide))⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 27 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 13 6 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 42 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 5 5 (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 21 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 0 7 (by decide))⟩,(up h 58 [57, 62, 50] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 9 7 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 39 3 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xf61ac2d84b)) (.fork (leaf 0xfa1b43282d) (leaf 0x2b5))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10e615266)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xdcdb2362)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x141e7c4f6)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xc05792f0)) (leaf 0xfe1ec3985b)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x128e4a276)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf75e725a)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x15eeb656a)) (leaf 0x2023f4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3ac728e3)) (leaf 0x3c83d0740e618829032)) (.fork (.fork (leaf 0xca13424845) (leaf 0x13783e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe7dc838e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14d693524)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xcf597242)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13766727e)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1035ff3fc)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x173ee02a0)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 41 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 4 5 (by decide))⟩,(up h 61 [63, 57, 45] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 34 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 49 7 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 57 [58, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 15 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 8 7 (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 23 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2dc4f897)) (leaf 0x10c16f)) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x113e2026a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xe35bf24e)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1448d8)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc758730c)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13165b27a)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xfe5f525e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xd619431823) (leaf 0x14d86a)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x11b806)) (leaf 0xf21dc39837)) (.fork (.fork (leaf 0xd212423809) (leaf 0x12163b272)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x12b826)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x156ea6290)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd65a5348)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13be704de)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x10960b414)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x181efc2a8)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(bitC h 54 0 5 (by decide))⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 59 [60, 57, 27] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 32 3 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 10 7 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xda19426845)) (.fork (leaf 0x1da1b43584d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x10d613266)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xdbdb035e)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x140e7a284)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x11d80a)) (leaf 0xfa1ec3985b)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x126e46274)) (leaf 0x3a43c86b0d41a630849052))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xf55e3258)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x15deb4566)) (leaf 0x2023e47a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de39c678c7)) (leaf 0xf61dc39833)) (.fork (.fork (leaf 0xca12422843) (leaf 0x11762744c)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe6dc638a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14c691520)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xcd593242)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13f84e)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1025fd3f8)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0xea19422825) (leaf 0x1706d929e)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 26 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 12 4 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 61 [62, 57, 45] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 33 7 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 19 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 49 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 57 [59, 61, 25] (by decide))⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 29 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 15 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 8 3 (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023fc4087f)) (leaf 0x2dc3b83f0700de1a83304e)) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x111e1c436)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12789e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xee15c23817) (leaf 0x145e84506)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x11f88e)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12f65727a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xfcdf225c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x10218428821) (leaf 0x1656c3298)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb5563234)) (leaf 0xf21d432855)) (.fork (.fork (leaf 0x109147) (leaf 0x11f637270)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xeddd4254)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1546a128e)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xd4da2246)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13ae6e4da)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x132834)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x17e6f52a6)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 55 [56, 53, 51, 63, 39, 119] (by decide))⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 21 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 1 4 (by decide))⟩,(up h 58 [60, 50, 42] (by decide))⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 17 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 46 7 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 10 4 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da1b42682d) (leaf 0x2bd))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x10fe18268)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xdedb624c)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x142e7e4fa)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x11e88c)) (leaf 0xf61cc2d83b)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13c848)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xf95eb25a)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x161ebc296)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xb155b2b4)) (leaf 0x3c83d0760e81cc31052)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11b62f26e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe9dcc252)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14fe9828c)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xd159b244)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13866927e)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1318b2)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1776e75cc)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 61 [57, 45, 29] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 20 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 0 3 (by decide))⟩,(low h 57 [58, 59, 61, 49, 41, 121] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3945a8a5)) (leaf 0x1021c437831)) (.fork (.fork (leaf 0x1021041e831) (leaf 0x114e2226a)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe45c124e)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x148e8a512)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x120890)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xde13c25847) (leaf 0x13365f27c)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xff5f73ec)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1696cb594)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb956b236)) (leaf 0xfe1dc2b837)) (.fork (.fork (leaf 0xd214424809) (leaf 0x12363f272)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xf15db256)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x159eac292)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xd85a9248)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13de74282)) (leaf 0x2023846e8d1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10a60d418)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1857032aa)) (leaf 0x7e0ec1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 56 [55, 64, 24] (by decide))⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 14 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 43 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 37 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 52 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 2 5 (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 11 4 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 40 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xee1cc1b833)) (.fork (leaf 0xfa1b435865) (leaf 0x1568fc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x133836)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd9dac248)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13ee76282)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xbbd702de)) (leaf 0x1021e43a869)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x124e42274)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12c828)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x15b6af292)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722dc5a8b3)) (leaf 0xf61dc3a873)) (.fork (.fork (leaf 0xa611421803) (leaf 0x115623444)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1288a0)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x149e8c288)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xcad8e240)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x133e604be)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1005f93f0)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x16c6d129c)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 11 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 3 3 (by decide))⟩,(up h 60 [58, 64, 52] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 57 [58, 59, 61] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 7 5 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 22 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 53 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xea1cc32863)) (leaf 0xe21bc2782f)) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x110e1a268)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xdfdb824c)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x144e82286)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc357f2fc)) (leaf 0x10817b)) (.fork (.fork (leaf 0xda17426845) (leaf 0x12c651278)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xfb5ef25c)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1626bd578)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb2d5e2ba)) (leaf 0xf21d439855)) (.fork (.fork (leaf 0xae12423843) (leaf 0x138840)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xeb5cf252)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14785e)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xd259d338)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1408d0)) (leaf 0x3b83f0700dd1a83304e05c))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x105e04406)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x17a6ed2a4)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 55 [56, 39, 23] (by decide))⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 13 5 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 60 0 3 (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 35 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 21 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 58 [57, 60, 42] (by decide))⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 9 6 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xa213c2684b)) (.fork (leaf 0xe21b42682d) (leaf 0x2b3))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x10de14426)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xdcdb224a)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x141e7c284)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xbfd782ee)) (leaf 0xfe1ec3986b)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x128649276)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12d8aa)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x15eeb6294)) (leaf 0x2023f47a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728e3)) (leaf 0x3c83d0760e618829032)) (.fork (.fork (leaf 0xca15422843) (leaf 0x118e2a26c)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe7dc8250)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x14d69328a)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xced96242)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0xe214427849) (leaf 0x136e664ca)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1035ff260)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1736df2a0)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 12 6 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 61 [63, 57, 53] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 34 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 49 7 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 57 [59, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 8 6 (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 23 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3545a895)) (leaf 0x10a16f)) (.fork (.fork (leaf 0x10ca17) (leaf 0x11361f26a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xe2dbe37a)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x144858)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc758723e)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x130e5a27a)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12f8ae)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xd619431843) (leaf 0x165ec4586)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xb6d66234)) (leaf 0xf21dc39857)) (.fork (.fork (leaf 0xb212423809) (leaf 0x1398c2)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xeedd63aa)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1566a5290)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xd5da4346)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13be70280)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x10960b264)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1816fb2a8)) (leaf 0xda19416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(bitC h 54 0 4 (by decide))⟩,⟨⟨(conC h 5 (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 14 4 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 6 5 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 1 7 (by decide))⟩,(up h 59 [60, 57, 43] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 17 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x20230440841)) (.fork (leaf 0xda1ac2682d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x10ce12422)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xdbdb024a)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1428d4)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xbdd742e6)) (leaf 0xfa1ec3986b)) (.fork (.fork (leaf 0xd613425843) (leaf 0x126645274)) (leaf 0x1e636c69853))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xf4de2258)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x15deb4294)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c678c7)) (leaf 0xf61dc39853)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11762726c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xe6dc6250)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x14c69128a)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x121892)) (leaf 0x15623445883)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x134e624c2)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1025fd260)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x16fed829e)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 12 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 3 7 (by decide))⟩,(up h 61 [62, 57, 53] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 19 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 57 [59, 61, 41] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 29 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 15 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 69 [70, 65, 85] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 37 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023f44087d)) (leaf 0x2dc3b83f0700de1a83302e)) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x111e1c268)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12781e)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x145e84286)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x11f80e)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13d8ca)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xfc5f13e0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x164ec2582)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xb4d62234)) (leaf 0x1ea1d439865)) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11ee36270)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xed5d3254)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x153ea028e)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xd45a1246)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13ae6e280)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x10760740c)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x17def42a6)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 55 [56, 53, 51, 63, 23, 119] (by decide))⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 21 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 1 3 (by decide))⟩,(up h 58 [57, 50, 122] (by decide))⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 17 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 46 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 10 3 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 24 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xea1cc2a853)) (.fork (leaf 0xfa1b42682d) (leaf 0x2bb))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1348b8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x12689c)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x142e7e284)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11e80c)) (leaf 0xf61cc3583b)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a64d276)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xf8dea25a)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1616bb296)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xb0d5a2b2)) (leaf 0x3c83d0760e81cc31032)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x11ae2e26e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe95cb252)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x14f69728c)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xd0d9a244)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xe214427811) (leaf 0x137e684ce)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x131832)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1776e72a2)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 41 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 61 [57, 53, 29] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 0 2 (by decide))⟩,(low h 57 [58, 59, 61, 49, 25, 121] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 16 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 9 3 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2d4568a5)) (leaf 0x1021c437851)) (.fork (.fork (leaf 0x1021041e839) (leaf 0x114621440)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe3dc037e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x148e8a288)) (leaf 0x1d638c5586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x120810)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x132e5e27c)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xff5f725e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1696cb29a)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xb8d6a236)) (leaf 0xee1cc2b837)) (.fork (.fork (leaf 0xb214424809) (leaf 0x122e3e272)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xf0dda256)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x149862)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xd7da8248)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13d673282)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10a60d264)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x184f022aa)) (leaf 0x7a0ec1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 56 [55, 64, 40] (by decide))⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 14 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 52 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 2 4 (by decide))⟩,(up h 59 [57, 43, 27] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 11 3 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 40 3 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc1c837)) (.fork (leaf 0xda1ac3282d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10c611266)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12589a)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13f6774ec)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xbcd722e2)) (leaf 0x1021e42c839)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x125643484)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xf3de0258)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14a8e4)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5b8b3)) (leaf 0xf61d439833)) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1368bc)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xe65c5250)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x14585a)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xcbd9031e)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1346614c0)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1308b0)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xd219422825) (leaf 0x14f86e)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 40 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 60 [64, 44, 28] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 57 [58, 61, 25] (by decide))⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 15 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 7 7 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 37 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023c440871)) (leaf 0xde1ac2782f)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11161b268)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe05b9370)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x145683286)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xc4581300)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12d653278)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xfbdf025c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x14c8e8)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x11a804)) (leaf 0xfa1d439855)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11de34270)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12a8a4)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x152e9e28e)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x123816)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13a66d280)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x106e06262)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x153876)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 55 [53, 39, 23] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 27 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 13 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 5 6 (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 21 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 58 [57, 62, 42] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 46 4 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c2884f)) (.fork (leaf 0xda1942682d) (leaf 0x2b7))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10e615428)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xdd5b324a)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14267d284)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xc0d7a2f2)) (leaf 0xfe1ec3983b)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12964b276)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf7de825a)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x14b866)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac738e3)) (leaf 0x3c83b0740e618829032)) (.fork (.fork (leaf 0xca15424845) (leaf 0x1378be)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x129822)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14685c)) (leaf 0x3d83f0780ed1c83305606c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x122814)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x1376674cc)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x103e00260)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1518f2)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 12 7 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 61 [63, 57, 29] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 34 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 57 [58, 59, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 23 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec4f89b)) (leaf 0x1021c43786d)) (.fork (.fork (leaf 0x1021041f831) (leaf 0x113e2043e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xe35bf37c)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x148689288)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0xc7d8830e)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xbe14427847) (leaf 0x13e84c)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xfedf625e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xe619431843) (leaf 0x168eca29a)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xb7d68236)) (leaf 0xfe1dc39857)) (.fork (.fork (leaf 0xa212422809) (leaf 0x121e3c272)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x12b8a6)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1576a7290)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x124818)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x141852)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x109e0c264)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x15587a)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 56 [55, 54, 64] (by decide))⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(prev h 6 6 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 2 2 (by decide))⟩,(up h 59 [57, 63, 43] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xea1942a845)) (.fork (leaf 0xe21b43284d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10d613424)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xdc5b124a)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14167b284)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11d88a)) (leaf 0xfa1ec3983b)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13b846)) (leaf 0x10f1d3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xf5de4258)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x15e6b5294)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c6a8d3)) (leaf 0x1e61dc39833)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x117e2826c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe75c7250)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14ce9228a)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xcdd94242)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13666527e)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x102dfe260)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x150870)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 12 5 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 61 [62, 57, 29] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 34 0 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 19 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 49 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 57 [59, 25, 121] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 29 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 8 4 (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 38 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3345688d)) (leaf 0x10716f)) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x13583a)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xe25bd24e)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x146685286)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xc658523e)) (leaf 0x2022043c871)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12fe5827a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xfcdf23e2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1656c3584)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb5d64234)) (leaf 0xfa1d432855)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11fe38270)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xee5d5254)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x148860)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xd55a3246)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13b66f280)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1328b4)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x154878)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(bitC h 54 0 3 (by decide))⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 64 [60, 56, 128] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 21 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 1 5 (by decide))⟩,(up h 58 [62, 50, 42] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 17 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 10 5 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf61cc2d853)) (.fork (leaf 0xe21bc3584f) (leaf 0x2bf))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x110619268)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xdf5b724c)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1438d6)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xc2d7e23c)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13c8c8)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12e8ac)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x161ebc576)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb1d5c2b6)) (leaf 0x1e83b0740e618829032)) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11be3026e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea5cd252)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x15069928c)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0xd1d9c244)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1386694d0)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x105603262)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x152874)) (leaf 0x420740c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 5 3 (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 0 4 (by decide))⟩,(low h 57 [58, 59, 61, 49, 41, 25] (by decide))⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(inc h 9 5 (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 24 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee39c5b8a7)) (leaf 0x1021c436869)) (.fork (.fork (leaf 0x8e11421803) (leaf 0x114e22442)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xe45c1380)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x14968b288)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xc9d8c240)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13365f4bc)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xffdf825e)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xda19431845) (leaf 0x14e86c)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb9d6c236)) (leaf 0x1ee1dc2b837)) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a844)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xf1ddc256)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x15a6ad292)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xd8daa248)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13de744e6)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10ae0e264)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x185703604)) (leaf 0xde1ac1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 56 [54, 52, 64] (by decide))⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 14 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 37 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 59 [43, 27, 123] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 11 5 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11643db435f8e161eda03fc33100fe0cda1aec7070e1203f21adc77d0f5100b63d782b1005a1ecc1ee83d5010a018407f43598136027c07d43578cde19c4080434d974a1cb45d343478e221ed2197c4190e9a1eba196c14504fd0b1e17782c686572f9c23f8be885872f7c5f082c30eea1ec2194c7f7030d0c9e387870d01f90c964e589e086431bc4369431d8a0216b218dc1fb0f590c661f587c0862b2f3c0978bd085771eb410d82ba861b0ec422e430b96660d1459a4305974a2e9c39a873702010c0608086050d4101f603e87a485ff2c1458d42f996de04b45b842dd97d60b7217bc5b10f550b961d8845485830b045fa42dd85822fca162c2c50f610b46234845c84bf097c16842d38b6a16c2168c60b0f650b1e2348456858b0c4c407831485872f7c2388be085832fbc0988bf085771eb40da81f88317062c3d342b78de21b2a151c6570cb21f0a150c6190f6907f60fe87ac848b09143d841f983f21eb2148c1310911080e10187ac8517115c3db4285850e0a0407d406580ca13f43d8426f852209ba0e0c1bf036a06f40e087ab01f61e242d380010aaa03f213fc203100a07f213ec343067e03fa0c2c1850f4d09ee2f585ed0f8509e6325884d0c9d09de32d8655020109d63b0864884e31a941384273860e0c2407d4245848a1a7c138c6a7020109be14580fa84d71eac23d80770391097623d8452848f0c0c18080fa848b1ec434d80ef0d3d090e02f80ca84830be417b80fa830319dc0c0423f85920b3c07f423d982230820a9c15314f908ee0a98a7a8473054c53c423782a629da11ac15314e9035e06b898e845b035c4c6422b81ae262a113c0d71311089606b8986827304e44c04221827225fa10ec13912f9086609c897a841704e44bc413b8276258a0fac13b12c107ae09d895e83cf04ec4ae41e18276256a0edc177120107660bb88fe83ab05dc47e41cb82ee23ea0e2c0d511bd057e0af88ce8357057c466416182c223020bec161117d04f6458817d027a228a0d4c17d113d06363cf826a8307097430687b283031bac363417985fe03ea0bac11309ee1a042784157951e1864548415394e20004539413f83021e9a016c7af055200b4158407d8a1a01f43d5413b92ae04544ac413992ea25dc095c7a702561eac2ab87b4826f25943fa8966826b26444c9815d0f4d035e4c181191309002e005893d1255002e0c180d702ee240c0a088f502ea23940af88d5027204dc09d813f02a604d40058c1f183a2192005c00b10e504d609a888082a7054c445413f827e226209dc13b115104de09b88b88273055c46340d782ee050406a815f02c2245c48c8907120223c447988e911c2233c4608179027a04e445088a3113a224406b888e82f322c445681788307246c494417d82fa2234088888e82fb04e444841798a5a1e920bbc8f7022e23e20a0c0d502ea238a06ac17702f2050409e8139116622d445688a11146227444880d5111d05e60b088c282ef057c468417582ea05840ab88c482eb057c46941619176000c45e415f9192044c4654157826e050445b4137827604dc453413b827e04ec44b413f82a604fc444415382a6055c60e8c1b10c5055e005887082a704d443f4141826e04f44524137827604dc44a413b827e04ec443413f827e050460d8c1910c10506005886e827f04d443e413d826e04e44494137827604dc442413b827604f460c8c1710bd04f6005886c827704d443d4139826e220c09c813b182a304c42d413b801621a209cc13510ed04de09b8139182e305442e4139801621aa09bc879026b1e7c43a400b8f36219a004c009105a002a099c0091056002a098c0091052002a097c009104e002a096c0091042002a003c0091016002a002c0050fa6001a08cc0050fa2001a08bc0050f9e001a001c0050f9a001a000c0010f96000a08ac0010f92000a089c0010f8e000a088c0010f8a000a080c7a10f3a1efa07fc79f0f361ef207ec79d0f421eea07dc79b0f3e1ee207cc793001503de3c6800a81eb1bf400540f38df6002a078c61d000d03be30d800681db180400140eb8ab2001a074c5470005039e288800681cb143c00340e389de000a070c4ed0005037e275800681bb139c00340db899e000a06cc4cb0005035e264800281ab131c00140c9800e131400240bd800e130c00240b9800e130400240b1800e12fc00240af800e12f400240ad800612ec00040ab800612e400040a9800612dc00040a7800612d400040a5800612cc0004099801212c400540978956002204ac4a90011024e25380088123121c004408f89020022046c43d0011022e21d800881130eb4004408784fe0012042c27d0009020e13d8004810309dc002407f84e6001203dc271000901e6123800080eb08ec004407384720022037c237001101b609f800480cf04ec00240618272001202cc1370009015e09a800480a704cc002405182320002027c1150001013604680048097022c002404981120012023c0870009011604280048087020c002403f80ae000201ec051000900e60278004805b0134002402580960012011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8de546823684572a2c11542279512089a206ca850439055e003843d081a2a0c0ab8a92881b1034550443d95562ab20a9ca5302a50866528821883cf293c0f342359496072a003c4cb046a001c524843d14b1001e0038a66899728cc22eca1d08b7281c21bc9f10827277c200c9c9044b26d4105c135134107864a381a8826b0fec09a8225041625a44a281e0826b04d44ca43fb925e0e5e484891c82fb22740be423d913605f20edc23d03b6100460341db83b6303a11ec23d072e1004602439783b6303218ac315179a0e5c5e24315862a2f521f5c3eb17960e5c5e143eb862a2f4a1edc3db08122db21edc2f916f108ee11d840916d508ee17c8b76847308e42048b6684730be45b94237846e08e40ab8a9a84731034554423795562ad2115c22b046e055c54c4237881a2a9a115caab1565089e113822b02ae2a5a115c40d1549089e5558ab0843b087411381571529089e2068aa2843b2aac557415382a6087421e8a60843b001c53742198476086421e8a5e8433001c53641e78472079c21e8a5c83cf001c53541cb846e072c21e8a5a8397001c53441ab835608ac0b0896d043906ae09a8998835306a4113821903ce25aa0d4c135132d05f60e583eb07f606ac0be81a908250f262a887a8875700dc3d142a796b22d5c1538b5707122d62153c6d90f6103362d985b70b7216d41e486110202138432583ab07b5032e3d787a3006a033406582a70fbe075a1cdcb33166a0e6c21b43e18e961cf21dec00107c10c1e18383bc861b1edc234830c858f1edc1778469058e201422e42f1858e1eda02dc11300be0bc402d422f843e08ba0bac5210b0605d218dc6c910721b420ffc7ad06361ff40ff44578f6e116c40f845689931edc22e880508ad131e22d87b688a7114c3db44c588ba1eda261c5af0f5513062d587aa897f163c3d444bd8b1a1ea225dc5930f5112e62d687aa894b16a43d5430f861e1ec2098c1310f1d04ce09984a4819f033c3d144b78bba1eb225ac5d90f5912ce08b851287ab1a743d84249800209221d7c6390f5d046e1ea87b2822b045408d431186221ec2189c3130f610c5e18b87b0825b04b41d744b18232156a257c11300b512b606587a2895703343d140d181a21e8a154c2a90f5d009e0888026830f061c3d34441854e1eba1eec3dd0f650f4e1e987b287b30f643d943d787ae1eca097c12f088101560018054839b07343d541cf839e1eaa0e8c1d10f550abe15787ae85570aac3d744a98c661eba253c6370f5d002600487988947177c3d644a18e361eca249c7710f6d115622a87b6891707fc3d6420184021eb213fc27f0f59122629e87a4890f044c27844858a721e92241c53f0f49120629d87a48537176c3d641eb8bae1eb20eac009095905860f581d5129a246c3d2892b1262247c0b089050a3e241a0eac1d512550a5614a829b01f511f61da80fa88d700f407f4413882622ba0eac1d512690b0e1618be488cf0b0c5f143fb87f6236a1f5c3eb11d5116639e83270c4e1342228c6350f5d11365e387631791112e50c85bb1435111e59986a9166910fe37687a481031ebc1548081055510f652b821f14a910ee5138a291432286c5068807140910e6570865d15c510de35987c28863169c3d542ad855a1eba217c51d0bad10663b387b485631ebc15887d705590d0627287a4831306243d340d38f46034c3eb80ce867b109c0a483fc85bf157c2b380fc843f087c2fd87a4843f1eb410f87ab0bfe1e920fdc7ad04120c6a0ecc7ad041207ec0e2c1bf037a03ea0bbc5690ad603f20a0c11109a104ee3d787430c750146028807901f504e63d585530b6a16aa09bc6810cfa03f206bc341067a1f0206acae105be2b8a059c6cb109e1b1a005c1370832035c09c815f12e604ec0ec81c5001603540a0817712a6255448d842f120a250446b80b30f4510be46f88f3085e241c4a188e90a4e1e92217c90111de23fc48a8925125624e20e2c1c5121e246c49141d992360764492893b0016255220cc135133904de4d789ad083204dc4cf441982be25bc110822d03eb04d44cd415f83ea10640ea893b02be0764493441992a2075449a892a83ab057c48d892282c304f4485415f827a0714488413d83aa1064217815f02c2104c09e442f87f6237220cc3eb11d9104e3d288ab09ca22b2003ca63000e2992206ca9d000a2a7a204c7a516c61bdc5b2439788120e5c3d98bc10ea22efa204c7af177e10745e04397977e0cbc5e042c385862f841ad8bde85871ecc1618be1072e2f7a161c2c30f6d100660081331805076e6048009181507660e2891503b60fac0a088f0838b076420083fb038910061f588ee87f7235c3d488d900ca1e8a09ac991026a1eb42b6899282af055c3da43eb91ce01f447443e795b62bbc5788ae115c62b5440b8acc87cb04041f1c11701fd0f86133829504910f7e2db85b504ed0eee000828907750f6e33487c28793192432884e10756040433087c2877b13dc27c87a30f6211a41bd8253061d0eae32f83aa8777094412443ad974a0f945d343ab8cca0402173c2e7074f19743d743a58d321ec21d1c5890f51075e17482e101fd07263d581d1039201c407f81dd03ae1f021d0c7af00660ba4155439d9432286c2e487a887372ccc59a830b0d721ec20bcc2fb02f1074e0e987aa872f11ac1ad87b2870b)) (q (ReplayFast.packedGroup 6 0x1332272c44d09c90b0e22682c289cf113427343eb889a0faa204c44d081114d62e785348a67173c299423b854e08ea1edc2a716aa0f6a31ac5cf16fd097e2e78b808307060c12f87b08c6705540ac80fa8c5f10ec4f689f68b87171c2e1810081a303443ea80ce84db2b841368ae286a31cec25a434986920d443e0406580ca1ea22e2c289051e03ea1d1c7a909f617141d143df8f622c2c18583de8c5b1eb40ad862984360802313c2cb059a1f02311c6eb0da5134e26e84d30281187e55b8ac08c3b11345cf85f70a7a139c20485d18582119c16e861c894b129442184308aff15fc3d444eb8b6e1404260400b8b9a13ac00585df1361002e0d5800a8b9f16445bd45cd92ca17344b2812312cd17363d983c912cd113622687b482fb05f43d145c18b9a1ec42e085d10f5d0a9e3d182a70b9e1eba30ecbff03b5186e28b8505090d18660a7860487030e041c587c08aeb063c2ba460f87220dd2306c5eb0b2603fa305c37b06e9182628b851b01f91816014802681bb122406e848489271edc3c284928c071d4419787b280bb01ac02e41518f5a08240a881fc8c0313843d245b196022c6459585b085ab0b5407f406980d201722ffc3ff0f8116fe3d6821b0b7d17ee5cf853d0b5217de5d78b97173506964e281a5138d11b60b9816e852311b414844bf88de04ca1efcb13164e2cea18ec7a9097a20ec25f423d8f5609dc1ef831c827b246c09e417d847a00dc0be45ed828a17722f5c7b100c60d0c16245df938a065c4e3435596660d5459a45dd81fe152c2edc02f02dd17660fa822c8baf27bc4fb40eb897203ac21841b385320a4c07d41b1836206cc07d45d589c2192a2e9c7ad041205140fe45d194fe097c54045cf96ae0e345ac45cd94fe060c54045b99432170c50d45b18a4e13642988b4f0a6608ec2d845b38b6616e22cac7ab0b6a165209dc7af0c0e04ea2e5c4e304f1172603284ac8217250c4a08105021603fa2dcc5b90f8512be5958b3e80bb017425745c194fe096c54045bf82b607e22dec0410b1116c629b8b810b5216be5c785ad973a2eb22d5c6170ec219422d4c4e508120b0423381f505ba08b22d3c2990526071226ac4511092129a245c4f7090d0c063d681f90ff6122a138c4d5028109163d8824504e213ec18045a58dfe1eca2d1c407067916862838486883f107c1fe42078f5a081c10a827e86b71dfc1ad87b08b3f19ac33387c28b3b09e43da459b85ee1eaa2ccc45308f61eaa050c09d014203ea12dc18304b61ec2205c7af081600d415441cd839a1fdc0e74597837606e429f45958aa6130a0cfc1b5033d05be0b487f302dd164e3d88257067e0c5a26fc2770b7e137a2b0c10f021a1f022aec1eb108212da1dec5610aba03f2134c249077a09a432444d789ae05022c8c7110f690abe155880d055d106620c84270b1d0b4e3d5855305a5163e08082770c2219422c6c7ab05ee1ed223ec5e50ac6178217bc5010b6e0bdc41f84b8833f028c23841998332067c13e41d38f5607443f481d286531e9c194818487670ecc23e458b8f62156c2a580630589093e12782488b1300a40508147004d15d6090816c8adb1edc23d84530acb06ec0dc80fa8abf094c124455b831e064c13e4559828a052c0f545578412084c25b455184a203ec08f83b9037204a609481148a9f05943fc81668a97063c0c980fe8a931ebc12c8417055111c610d8209028a08121adc35b08e21eca2a3c515090d0e361c686e10f6114fe14e829f01f5137e15185bd04ed0e2626f86d907121ec226fc6dd0f5d060e0c186090f5d136659f8b4106162c9c5848b1289a32e245cc423996fa2d6c11c44cf966e2d22266c1cb1651132e5878b2888bb2c3c591445b95ce2bf221ecabd15a1103655e8ad6846b08d42064437943e28d2209ca1f147510060f08a0887f727cc50443e593e6283a09ac13513c10ea64d189bc872f268c4db4315843a137c59c421d8396136459241cb8396134458841cb82ae133c57f4157800e13345744007800e10f4569400782ae072c10e8007150d055e0ab8abe83970c540e584cb14990c56112845d146d0896105845b1441082e0f08437141507860f0841313e9078609a840113c504d609a8225139904d609a820b137104d60f08135134909b617486630cda0b841f242338f2219d2118c233046106a61d4826c827b04f449881a907f625220f0c13d03c20e5c49942c3862a0b0a273c31509cd139627284e68a7b2e8c5d9453b97422eca29ccba3176114de5d08bb08a6b2e0c5ca453397062e4a298cb5307b5149e5988b448a4b2cbc5a2451396622d0a288cb2f1685143e5828b1c8a1b2b74579450395be2bca27ecadf15e913e611b8ac882a729040a944f59486054a278ca17145513be50a8a2a89db285c516400b80162762275c00b13ad04f6275813d121913ae484892083b72fe40ed422d97ee076a110cbf917f907d65fb8bfc82bf057c4e041ab82be26fa005c15f0016270a0b0c1ab134d057e27581f5045a08840b0815f12e113ae0d589aa89d306ac4d441db97f6076a160cbed05810b0e5ee82c289cf2f6c161446797b2119a18acbbd062913965dd831487d72ee41f54409976e0faa1edcb6107b508ee5af823a85f32d7417c840916d10be617c8b7489bf2c8426ccb0d09a32bec267cae5099b2b3c21ec1571575) (ReplayFast.packedGroup 6 0x102a047c7b30f6e1184262808f07b9055e37e86430b0e001c22d85bb02ad174619584e70ba1137637886ca84e31374138470787f6104e20981e688fb00d41cfc11f02cf105c0b3405980b2074a041c5f50aee11f201ec04b007a020a0eac39f03a91c163d78417088116ee3438acc86570cac3da8be70f162fa2195c32b0f550806509820083371c2c3db41998332066c06b41e38b76078c3d5470382961e9a094c11f02511bf64ed81b713b918be3d58a05142218ba37dc7b708d20bd422a44538f6e0bf423d83858f6e0e14229438d871a1eba01cc03901fd1be63278b9c8def1edc1d882f18f6e11ec17846ef886e08d2036c7b304b211a41ee405380a601b40e946e79432077c50d46e5824205aa31cc6390b0f241428f89068a8b27e45068544836f06dc2c387ac8dc71bc432946e18abe2b62172c46907620b9440184c48b5f1a842d746b781f601dc198438590460e121eac5810b0603f21d2c7b1074a213c1ea46a38a161a8a2d8c34f0d6e16c236fc037006a0eba36ecae103ae2b8a36ccaef07ce2b8457186b31582198c33286c383ce288c51c46bf95c21a9c57146038c121a52024c30f00920c5a17cc6af05f217342e0817d062a2d320f3c6af03cd08d6357823484331abc10c44f58d5e13d20a9c6af02a5001e357800682af1abc0ab436d86d20db419845b18b6203fa20ec603083a1eba131c263049111365cb87b50c6a2e74226853d171616a45c3834d1759011619d80450661180613c86010b1d1af6378851d0dae1b2a2ebca270402112c2eb46b9865e1c5c2c8811a8b87170c3d4462d8f5a18b43f685be8b7316e43d446b395c219b45714545944a27b41fd44d197522eac1a68b8709a10b565d28ba70e6e151206acae115c6035416a46b187121b5c205406180c20f721abcae106ae2b8a330c38f0cc11abe52382131489057e0af89b31375190e57c8af705e61a0c3d84545974a190c5d345438ec21ed2250c853094103a62a185450201038e07180e901f90dde1ba837f06ee1f02121c7a301f6028412146ad8f5e101412882a88b0f161c3d445158a2a146407e46ab832a06443e0449f893e056c10246a9838a1a6c08a4535933e0ea44e789d10bbe26c41cb40098f0e0022299c21f043612e2278cb3b167a111c58f845c83472ea41f5419b8336068c13e44ed8bea07aa26fc4f109da286450d8a11140a201c50143db8dae19fc36942f78f560bdc13c827709be154c26187250e46192212fc3db04bd089e1ed853283cf079c11341ab8356274a0afc15f13a9097e12f85348c6b097c5c8423785f22cdc5a6422b8456170411b8aca8b3308ac563455f84562b1217cc2f90c6908ee5a8823a8427084c3d143b3852a03ec1d9855e89d713ac3d5419f893a067a2c2c5850f6e161c2bb85988a8f160c27b854685a31c2c3db86ff0e220b443d9457f8d1215fa353c66303ae19b42d8464387de190a0fcc1f90f59186604f861889ff15ec27984ff090d135626a87ae8abb15743d642af855e1eba1d4c4e907511a9610f85f504fd129625287aa8d432d3c11d469f8b221c2c22a467982b2009e02080268837106c09944938f6e19e43b9857d09251a7605580fc8d370edc1dc80fa815702ac05383268a6314c4299469195722b02171c2e30d221f0234ccb3b0d2f18d45a582f8834f27140d389c6839b07343d5401f803e007408587a28d2b1bc436346938bea1e92348cae105ce2b8a171cae315c20b8c345c4390f5d1a1e570881715c5133e26782388ceb02cc17787b08ce31f0421181950309131e3db8455103a131a337c5230a420c9a1adc35b0f51034606887a28107020c07f466b8f56280c2258a0d144516be204825f0b5d19a6342868901f917fe28e86688877100c2ff4201945210ec5018a0c83f308043f681f88cd31a1c37686c68abf099c176855e8ccf03ec1ac802686332e945d383ad0631199650c85c3143506be1048168835b06b40d787c08c870fb43da80ff0e6a190a330c3830f81197e59f8bad169e2e7411d864f84be2e3a323c7b104ae0c42189c3890dae0c4a322c7ad0a46191219ac70b0f69096e19b88110669060e12d81830f5d0c463d883170fc20c42322c0a9014a19143d6406580ca1e8a322c5e5077a12d2321c003020119063d787b304b200b231fc3890dae0c3a31ec20f01ad17a63d185e9005e12aa1e4c5e50bd205a2091c12307921eca28fc51f0f4916865668aeb15da10e455c843c8aff145c2d041b78afe06dc3d54047895a011c255460b8f5a127c0518150883f0ffc20f425d8f6e06d412e448385d6028c1cc860a80af059c02b816889031e942408835090518ee04380fe80b701dc02d42e58f6e11a41724639827a24aa2fdc4e309ad173e378851d0d8d16c608c8100889b11342fd42a7889a0a9c2e78af116062bac2d841618b9a26cc3d3899f0bbe05844dd89ce8b5311342d44531854e14c211cc5cf054e08e217cc2a705f113a62e684e8846b170411a42278b82089a115c5c1045513e62e084f8835717340d546378b9a05820afc5cd02bd072e0be85c10b9a072c59140078b9a17040be8006880317340be8400841717340be820a843b05f42e085cd0439055e0be85cd0b82055c57e422582fa17341128a34826b17340be8134827b17340be813c83c317340be81e1141d13362e685c102fa))) (q (q (ReplayFast.packedGroup 6 0xd9451142b386fa0aca30dc7a71366177c0ab45cf8f5e105c104872b08fa17122e6c9431282186c08545b18d2a145c28d832687bb0e443e043d78f660f743f983d68a2b138c17b437f882a11941bf8211026507f62bb81fc8253050c09444ed806a105c1be85c5056511b60dd826a83fb145427640738f6a01cc387870d0f4a182437883f8829f169c2c484350b4901be3d68209029e00a40b7806f03f91186151864a886f166c2ca8100886720d409c442d8f161e0c1f141e5828a079423643e38f6e0bf41c240d5823203521b2c44b1409077e21b823483532e945d3830507de0fb41f14093800a03a2039c7b50e1601ca045c6110b9901fe50c8a1b03be1aba039c0730f561ebc2a187b708f6118417e87a3006a0df431684170e0a1cac2d8808b051e0a242e7809306ca10b421981a900fe01dc2e2869b03721e9a316c7b50dfe1eca0dcc1430371173e3db82fd08a601462b681bb00a1151e3db81b5093a0e12230c4610b9e1e92230c7b700e61eac3d6874d05fa12742c8825c812b2e7430e853d17162e1c1a6862c80e71ed43858073012a11843d48577085e1e92230c7af08c21e8c2a180730a8e1ea43a884170e560df43da83710cde1e943d787a3006a1c0c2bb85f50856155c0bb80570c2a032c2e047518f6a1bfc3d945478f5e1e8c230837d006a16c43da84170dfe1eca230c0730b9e1e92217c5f5085d0a9e0c88546812b1ebc3d180350f6e1ed4104875105fa0df415380a309561bfc3d984170e0a1cac0458089051e0a240e28385012a0bf434f84650f4e0514230475180e6173c3d2444782e60812180c3990506111a039c7b50e1601ca022c2a1008901ce3d687af0f6e1d3417e849d0ea2105c3d180a306fa00d4104872b09561c141478289011602240e28385060202542398073062a106c3e04753814600d42e98173035d1d463da86ff0f651bee34d86fa886f0cec21b474d8f6a1c3438786030f4910d60df81bd038a1a6c3a643d9828a00d4104843503f10f4e1ec882307a51d3e5d685a884db2e945d3873707de09b22c3cae115c61acc2c3474d848e0d2239ccb9d0476193a037c17300dd15364cf87a71366177c2a647358412059a399c7ad06b207ea2d0c71d0d0e1682398c7ad014607ea349cad50da5043e4a1810f12810d4e349851f014607aa1a5cb33166a0d2c1a987c0811b2b3421c808c82cf00d40b3472f947a0862395c7af006a133a35bc9cf0e3116c62d882a889ef215439e417982f21ada215c4f708551b4e575871c8d9f00d40d7461b823203a22d8c2b508810ae615c82bf056115361cb83248a5b010c026825a896300dc01a84a8886b05cc0b4442b8af6186a0d6cb33166a19341a9834b03590fee2968ba68663154c395854d0b6a12c20c6c32513f101fe03f83310542063219dc32507f508be5998b3506aa08ba153c49d0e161eda118c437046a10f435f845a845f1aec2d8409787f61bba037c0970a8601ba046cad5054d01be046806f085608bc118843483cf28e40f340458676011431d46b584ce0cc2358cb2b0a4e136429886a10a6e193c5ce862d975a10242e8434984ce0922035c34900d60ce22d6c5370c9e16b42d4452d87da0fbc07f4467962a2c9c2788467167509a6134852d0f4a181628e86f107f114b629687a488c3118418a858d8d56151e10781688a5b09a43d183f70e12173a283c51501fa11362718140837306e4094444785fa0df40518374883317943d443f98dae1b4a1b0c7790eee1f0a16ecb9d0a7a0b72169c5070a8d09a622387b50f460fcc1f883f707f20fd42a187ad089a08243d38421084a18b43d587a50d621bc439782070ba607ec35287a902fe06dc0de858d0c0a10640e2824705a609a435a852d0f660d84367472f8146147c36746b58dfe1ed2336c43d08b5106637884188c5b1eb40da862c82631ad40984419884e106427082790cda09dc15844198202106430882b10b9b198c2e0436185fa1c441bb8361072217343e0472d8af215ec07e44cf8f5e0df4154444d8e161ed2223c7b50e161eda10ec7b705ea0b920f1ca1903c6286a0bec17d043a2c7c22384ce85bb2e5c5c6844d17362ebc16e47298f5a158c25a4723843e07e237ec1b7036a12d2367c6f10d9d068e29b864f03451abe0f180fe8c9b0d5407f834f96660d3c59a41a3973a2e2c5d68b9b03461742295c52b0201190e39887330f85180619387b48bb309dc30045cd88ca04ca2e0c64d106219422c3c66302011346267817d08cf0c2c58442dd87d6139c23382c105ba1762226c7b5172e2e6c268432b88ce0b7218ac46108ca1f0217cc32b089908e632186fd0b0e0be20bec6430b0e1bf435782390b8205f42e6831516911876195861c854f190c19582a68b530cac2d4445b8c86116a287c6430a1d0bfe32182fe8397190c2c386fd0d5e072a003c5870dfa001a200c5870dfa1002105c5870dfa082a10ec6430dfa161c357821c844b161c37e8224826b161c37e8134827b161c09e43258dfa0c920f0c6fd0b0e0782005c6fd001627a450044cd8c861bf42c386af09990b0619582c085bb0cac16e471d8c862c0238dc6fd13cd1c6637e89e48e2f190c581452b8c22163c418864c8a5314a429586488e2b1bd4389c4e30c911c463db846108e6131222ac7b7098a200c22a4115823e0452384c7af06fa) (ReplayFast.packedGroup 6 0xdda061cb470d42097c0a889b3042a05cc2a6816f012e16a406d869701b2250408785610186134206cc63501b20b720a8c7a30f4a1bc40a844d1862a04ca245c7a70f461e9437887ad07e20f6401a81e502a110f614f85da8803005c00d85dc87db2bbc21742f98f6e19fc03741cb8dde112c3d440d983961342037c26900dd032e3d4840101b102be17c87af0dae2adc05783f5176a28c43d687a70bbe280c3d5899f0c6e057c00587a913da112c27c89fb09de19dc340867f14220b0458f87b717ae289c4d9849d0c721cbc4dd854d0abe1adc2a2809703ce2b0c1f38adb08ce13f421780cb06bb10ac59584d90a4e2d1c350825f0f662e1c327861d17161a5c06d8b9709162e945d383ed07de1e8c51885df133e042c495891b02ad0be605787ad09f219fc3db849d015e080c37f87b484071e9c27c867f0f6e1ecc20b87ad100a080c3d1422188722ae2101c7ad028a082436787a502e61bc43ac820281b3112c37740cb8e86181c25480d906b902be51887a70bbe267c31c83a90d6e1eac501863702be27f450885d70e5e1d9c33e854d0a8a079c2cc809715860f9c00584df04562b6c27e842f0f5226cc33f8bd70f6e19dc58f873b176a1eb40a287b501961ed437f80af0f4e1ecc20b87530f45032e3d78ab708ce10ac595852709b21bfc3d98b87044e08845a386c101961f7417c87a281972e5c3da87ab0f5a05142d480db0f4608ec104873101461d8c065864f0f4a1a940f285d9173a00bc058853d03521d3a17cc7ad0e62169c21a42218f5e2adc233842b0cee2c7c595852709b2089c5cb867f17ae1e9c50187ab0d42193c17c8b9d0d2e14f43a78677163e036c3d4844b13da1e8c5d28ba707de0fb455b8a310bbe267c085892b1236055a057c7ab14061e9c39d8767146218e42a68097176a177c4cf83a90d6e15140f38ac30c6e057c4fe8a110bae1cbc2cc83e715b6002c26f822b09fa10bc05786ff0f6902be5a3867f0f6e1e9c05787a70f6608843d140af8f66105c33f8bd70cee2c7c3d68145159a2b54057843d15721e94378808d0f46064c36742218fba105c3d6814d07b206fc1428434815f2e1c3d98b970f6a192c2158b2b0a4e1364110408d970e1ecc5cb87b5011a2e945d381a90e6e02bc2c747678e7601ba3b1c7ad0146174a3a9c7ad028a1d4a1ecc3d90f59032e0db80cb0e6202ca0a8c60b02a21d6628f80b28bb317642cd87a4886b186421a47578d8a07aa39cc09715851c7614983488d73116413c45a9959a10e4336404f809e1ae2136c9f70cd5088629886a10c9e0be45ce86970a7a036c2d4845b04da2eb204bca03012e1eaa0edc22103b51c6e28e871c8bb70a7438d449f853a0dc40e2849e8b57089c59385370b5506b632681ad0bb51c6e3d681c50e611c6610c822a856700d4159471784ee14aa384c6f10bea166c2c743218a3a0c822c7c2770b1e138413c4703967608ea1abc59915b1035606a83568df71bcc00446b384d201ba358c3e5029d08b63d7828d0e1107d60fa822c8d5319ac0f340e9928603a44a04643827a0e5a314cad90c472bbc20945b18f5a051431444ad806a0df42564561928615844a045ab8b522cec287c73917591426369864b0d6610f433286ee812f1ea44f6844b012d13e61fa806e89eb2adc233449387ea01ba245c42b0d6111fe5968b3e88cf103421c86d28027005400986a8845713d4115415382a608aa218c4f509f10b060a984f884430b0411041f5858207d2217c7170a1d10ae38b8b1888271c5c58b41ab83561c6a0afc15f0e35086651f821887f7274438c43d38f6a1e2c23f87aa86ff1bec3db424184821eda0fec1fd0f590d9621787ac85cb0b943db42b98d0210aa0dcc3b90371038e246837e81b7119c1ef40cb81b6038a037c7b500de19bc06542358e0608d2065c0cb057201ca184c3d30f650ae636b862284ff05dc39e409392862504049810a84c3190c5d3418184c20922065c06f0f6a19bc039806f0f4e1e8c0c087af0f6a1bfc3d98417006a133c15c870b0f6e1ea42c88543019606e42e28113064e1c543d240cb8f661ebc01a818106fa1ed43d5857704fe15ac1a982e101961bac2d542e18426082425a40cb8e0a1ebc1708417008e032c2a5812102c909fe30085090915050e0a3814301f50896112823484e70fec5d241c1861209cc34d81b882ff288c209414f86ca1512037c7b500e61e9c2d887a300de05fc3d6821b041205140cf814f04fd05fe38587b680df01cc3d5806f09261ea20a7c7a50a3e1b32037c7b500e61eac3c487ad0f4608242d887a7028a1e94285806f029e127405187310d4a06dc21885550f4a1ed43868608829f1b5c18d406f8f6a1d5c2d880730f561e8c3d387a50a161eb40a286cd093a1ea439881b709161ed410480a30d4a174c0bf854300de07040a787148eaf1bfc3d946cd8dae1bb4366424188d2090422a47558f5615542bc84c08b631ed42d8870b0f6d16c62d887af0f5a1e9c0a287b5093a1e8c10480a3006a1cc413f81e50dfe1eca3a8c6eb0b551c5630b87148b631ed42d887a48e9b11a4263471d8dda0fe2192c32507c91c0e4f682248d5f1bb430486cc8d2b1bfc3d9428185020d220b5c16d0faa05aa0b0c1610e31135601b84d48a6b14d438c464b95da1c72316c54b02d50c0624e8300829b08240a6847c86cb)) (q (ReplayFast.packedGroup 6 0x1e9a0a7c5f5034904d614f849e804f05dc28340118022009a076c135029d01be076806e812f0d4c3d34013812e1e8a007c00f0025090625687a2833717e437d412988c21eb202ec303037e026c02e40af84220be203cc2990b79014605787ac804319ec169401b8036005c08e401d8042007408e4015802a1c2c3da4015802a0dbc22987b30dfe1ed2011c2110c7900561b7836b06e200540888023051e1ebc3d287b50f4e0144168870b0f6d014615d870b0f6d0056094836f06d60144000801505260a2403c87af0336090438587b4848309743d687a50de214743da86ff0e1e1ecc12087b10c0a1a0409b817709c606c2168c70f076a1ec423d82d0876b04dc30241b188b216720cdc7610f6901461b7836b00a21c2c3da405180a21eda094c7a706de0dc414e829f03360a7c14e836f06d604a42c8856c83371eb40d885be825304a42cb819b0f6904a63d383bd07b61ecc1da812887b71c043da43bd851a1ebc1b8853f0f4a1bc428e83db0f62016c3d140338f5e00cc1de44d189ea1eba1dec2cf055d040606e810082630ef409844c38762168a25fc7b106f6017c18744b58ec21c52251c6770e350676194818900760672249c0310881122e28e86f10165118614d884503d5113642b873c888f17d43b286fa886b1edc17e854688170c2c59f414f829e079a08dc0fb04a6046a012c02501fd100602f80fa8393049c0e4402d809200b21fbc7ab0bea12921fac7a70292109c1a942f987160be21f9c8570e790cb63d682090659009e319802687e31b2c3d180630625085627487a7136626ec10a43e793ee18bc50985d687bb1bac30b864883d3084c0db81e909690cbe07e860909ad0786197874b02d9053e31c84e913761adc4fc81e1029e1ea21eccbad073f10242e84383940a0892130c26117490d7655b85a885b70b6c09741a58aee156208ec9c5138e1e9c0d2811c807305bc02b803884fb09f41884353832600ec19442fb84fa156c37242f9882a12fa16ec5710ade12a2030c061023504fe10f813e8107147404142bf85f61c720cec12701fd05ee114817a824b142c3d5411d833a03fa009c11d024a004a15ec6f1016509a6050837d06e90866376851d0d8d04fe095813e842b177c35b420589a603f2101c4770f810756084805482f711dc0ea415186821212098c5e507aa12d208ac9ed13ee1ac43d440af896a20dc251408f94460862046c4170d2901ae057806b0a8602341fa81150f4604c43d787b3082e01ac047836f0e55023e057808e82631eac3d48543011a15dc09880af00d619f4340817702a212741b287a482a3150c04686bd0f4904c6057867f0f6d02be27c806b80d619dc35940738abe18a2035c06b0a8602340578073083a03b4037c68102ee1cf2035c7a30a860234057806f00d6045633e8681021f05dc27b4097806a0df4255406b8f4a1ea4037809700de19dc3d2806b0f69025e04787af0e560a2401a8543011a1eac2fa87a7012e1ea42bb87b300de19f4340851d02ee155c2ac81eb073e05442e7408f8a8602343d2884f0a3a1372035c09700de1a0c0578543011a1eac2bb876f0f66043c07185f50f4e19f4340851d0df61b040bb83530aae15641a3873d0eae0c9c2ba808f0e8e04441388515084610a41cc871d038a10b4102843702f60854002811506ee17b407d82bd00d5043e3d585f50cfa1a04427851d0df605dc365873d064e1ba43a3873f04e21ea42d985770bc2178c3e187770f02130c21b8721026102be1f880af0f661bfc3da40af821e025c1d887a7015e09a434187110f5e109421087ff07ee1e8c205803507060e3c2c687c082a3082436781bf06b2111a087c7a9021e1e9c2138543011a1eac2bb82690f6a19f434086c10d8a05dc3d285f50df6030c2f0870f0b2a178c2f381370f02138c230410f8a86023435e87a481871eac2bb8708815f19fc134409783361ed2046c7a705f202bc3d6808d093612742498bb50cfe19dc5eb8b1f09ee025c05787ad05f2023424d849d09ee080a04bc7af156e28c42ef899f0c720ea435b87ab140618dc0af89fd1422175c39787a913da27dc33581e70b322b041f3800b09be08ac56d84fd085e112c4d9854d012e119c1ae408d811a1ecc37f87b4811b1e8c03782f90d061e9c3d68145011a1f7415f8619086a07ec0fc809b02f61a6c08a83490e6502363d380af0f6a01bc0618681021e2d1c3d286f10f5a19dc58f867f17ae18e40a88a310bbe267c1d486b70f56280c31b815f13fa28442eb872f0f5227b44fb866b03ce166400584df04562b3456c84fd0f4a1bc43d68145041203645da87b50dfe10e4577842f05ba28c42ef899f07521adc3d58a030c6e057c4fe8a110bae1cbc3d489ed13ee19ac0f38599159a2b643d287ad028a105c3a986cf168e064c2a6873901190b7630f808c82a31ebc20b83d9006a07942e9851f0165043e3d287ad028a1b14398876303ca0c9c01b844c81b3006420040c387e21e9c3d681450f4608242ba87ab084e1004326892b1462177c4cf82f90c720ea435b8a030c6e057c4fe8a110bae1cbc3d489ed13ee19ac0f385990016137c1158acd15b213f448d83f707e61094210806f0d0628342258b970cfe19dc5eb8711163e122c3d78ab708721b64560842f15aa1444369842b1656136406187ad01c6182c051821507ba) (ReplayFast.packedGroup 6 0x1eac01982ab01fe0b2c16681c8810f021c1eb404b80960b122a6cb970a99156e12c84690091017e3d8838700be01ea2a8cac1082515260c6854880a3052c0a2805083571ebc00a872b0b1206ac2a84485876e1212209c38d0825153629b854c85531d6c3a0873c823f1ebc20b80810552094407d811f0c590cce13783fc862f1ec412c8469062d01ee3d8825908d20c3a01ec03d00f60cca2acc38906f61b4210ec4990439153632f839e8a9328340f345478d761afa101cb130996080c5a0823b044e10621f2ca2f0f4e177c0b0818d07ca079a278c40701790f763b083dc88e714741bd838909b9118e0c9803b00a91156239846309910ce6234845486670ccc40e833888bf1ec420380bd08bd0c0e2348302840713c410140098ebe0022105c20b0f45151636e868a885f0fb41f4842e8a6b1ebc07f823f05d70df417541df872e077a209c62308260fa62dd8ad48593004407d42b18f5e0b24158429183ba0fa414842ad8f5e0b2412a82ac87f7126c1d883fc86930d241fd89b3072d07562a581d501fd079e4f681e70f51149e19d89b30c85079e36181e70896281419d443f88ea11e431342eb80620aba04ac635012905463d882eb0c1903c621f815081df03bc07884a689f30d2c31744e98dd61a2436344d380da018431d413d827a0fec4d9864288b7002c1a584df08661522209caf1082510ae578842a885f2bc4217443d95de10aa003c00708b50ea62cc84f8871b166456d43538abe13e20f3ca2503cd057e0af89fa8697057c4fe400b82be002a1a4c639075104f609e83a8835f05140d74335850a0d22176c815087909d63088274853b0cd437b4287853a0d2a125c4d30f5905ee214817a819306d41a94011850e0042007c155001d02c605880c88357044c1934115835618e4274815f0a6a0e342a68527022a1c620d5c7a7035615643db854515720bb42b1874b036a092c238849b07e61ed2176c7a501061eaa10ac6d7026e0c820d5c7a50c720854517863909d2057c0d5857703c617942b18050851f035c12d41ab871a151a0a9ca2f136606ac3d58a03051e18e40a9821505d9156638587b483c726cc0d58161071a28bc0a9872f03c6149a2a3c1530a8e1cba2a4c72f02a50bb6176872e8a8f27f431745458a8a26cc0d54545801627b44fd84df08620f9c31c82148a5704f4274452793fa27e410044338f56280c225833685630954158438d801627f426f4171882e05c2176c9fd1422175a127c2ed049d0a3e50187ab001613bc26f844b13de27ea121c28f04850906219818a8417082412041cb8416072a1aec35d0f5d090e1bd8289006a090a069c7a301a60e34067438385461f0c3ae86508397072c1c142db88460b6a08dc7b308d202f40a3869b02350cfe3d8833f0c8d11463d784a708a2060c31f44f1899613c2291c2f90242153a256c9b30356002c0b089fd09be18e42a689f904021cbc115850d085e2bbc56c8599022a079a13ec7b105de09f2112c6ef044a16e4256420396161ec42658202857715dc2f182ba8a2b1eac2bb85f50b3514262d086d288371edc17e849909890e3e1c782110835141e3c486a28a070a3424c83fc83d7147c12581ea819303242e144198c9e1062254c1830951063e3d38145031d016602c87aa839f1eac0388043039d13f60c787a689f313f428185bb15b10bce31c85350a9a0bca27bc6f10c2a192227ac0fb048e1ad21cbc639072d125624684950f810f0e1e183c702d509b63d68a3104da079a26bc9bb0d6d0bce3d489ed022a079c17981b5145d03e63d880d7062103ce07c80f301ee1f0a18dc68305fa0c6a17cc4ab01020be2269c1b50b6105ee24a817a894312843d9434b8f5e0df435640398956011c01c41ad8696083c0d644b788d21c2c3db433d8f5a17d425b43379422289a026cacd08721a4a021c043009a0cda15dc5ef0bc1093e133824e831f049c0c78188849707cc3d986ff0f69040627082ba81cb1e9428585f5067a1bb4072810081d71eac2fa850b01d50606125818087731b2c42886c883e707cc26987b7076e0ee41ac87a289a71c2c3da44ad8dce024a235c74d0f6d07de3a5837083e711ac3d881f703e612b43db8469098d12b638587b480b3049c02c449f8f5e0e1c01a8548890b094c15f4263831e05ba126c24d04c511ae3d180a309161e92230c7b108bf11a430641af81fe152c01781ae84bb2b54369825d15c50f964f683e503c718e42a6400383c6000a20ccb9d07b314e41ec43f789361eb428e855c87b71e9c2ad818886931a6c07d824704a20d22001c44b0cca1eac00186e701fd08f61fb87230949062e2cd8595047a14aa061c7ab018617d42ca4011813e00ac00841898f4e06243ee818a877b1eb41b8c56308990dae38682df08990d4e3d681b70832014219ec7a50a161bb42fa851d09110c0e0e2845e85f3011c23582ae84db06d43d489ed04d904ce106813285e71eac501844b0e0d0a7e14f87b485a7108421287c085a30a5419e42bb8cb609e214fc5210a460c9a0b8c18f024205c202dc05b01f50a6632d85d48527107422684050d2904963d2821f04360494242425d8da614243318ae084070c2c59d40b5816a02ec18740e988e6080a05ec121031e05aa05cc0bd017203a43d241ab835627140af8637133e20044e341a58f620bcc346419d833a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d844cf863712360d241a5803f061610e455b85df145e2b342d88bd7176a2c7c3d289b3095a0e5c288818d04021cbc37089ed07ca2b0456a86d308562cac59f8227172e24ac378829900fa2c2c1ef823b0c9e02545ce82370a7a11741cf835d175a072c05c830480fb1bc428e870f0ec20ed405281110ad6138c0d8406f8b8615a41b240579432286c05885c70e2d00fe01287af0f6a1d843d8870f0f4a14743788605076a1a04088856b09c61ae2012c5b10f6e015c17e87b50ec2105c00981b90f4600540128259093e0acc32e87a50b820a8401f86f104f100fe1a084e30b120c9c089869b077603ea012cb090f6228bc4cf863706920d2c3d189ed07ce1cbc01a87b500ae16c43db8013002a04541be84170bbe11ec5668bd7163e1c3c0378a050f4a24ac4d98397044a0f94561850906ae0ea42cc842f16561494012807d172e020401f83b480fb2b343d187b50b621edc00980570f621c3c23d801500de1e944cf891b13660e5c1f285df145e281449589ed044a142458f863706920d2c1f3872f1612166459584d9022a0ea41ab8ac3085e149401a837d0ec2105c5eb8bb5172e00fc10a8ab9055e022c00185cd003e036c22e823b04be025411b823916662cd41aa8546804b1c3c00a807d00ee01c40ba80250296050c2268001049a18c401340258de2147401a801506fa105c05e8025022215ac2718141010a047a012c70f042a0092042c62b04f100fe378851d16121ec43b08bb5014a02a42b584e302821c4c087871f04f218ac06f82a1170e2e9c1d0822f06da00fa037c7a3006a0df420b85770f4a147417d814f0b86084c12680810b4101b637e829680af2d1c3da899f0c6e177c5178013159a16c45eb8bb5163e1e8c08a834913da0d2c1f389f70e5e01b41858057140a01bc58587a5125626cc1cb822503ce2b0c28483570752166421783df1656144434b840b0d42097c5cb809480df122c3d240578f4601b41c385b10f6e11a41778035082e015c24587a480af164c2c580570f4901b63d8848b0f49004e00987ab01061e92023c5630e92113201cc66f0e51004e3da806f0b621edc3da81530026011c01c87af08d20bf403687a480df1bfc3d9406d8ec21eac2bb80c3068e0f4c26440398f46028c104837b028a11f401a808d04b2090c01c82b30dfe02141a3806c808f16c400987b5008e267c18585df17ae01bc4f68b1f0f5e10e45668a2f14061eac2258637001613bc55b82c10a1a0d241a584330e5e1b841f685110dfe2e1c585862316562cfc1138bb513ee1aa45608ad50da60f7c11d864f0c3a2e2c11b845d03be0d72037c7b5008e1ebc3d585770f4a1c3c2e140478b621ed40098153008e01bc37f87b280df1e8c01a83790f6e0bf43d5841708d20cfc2c587a500af17d42bb82fb0a3a0f22023c0570f4a004c3da81530f561c3c02340578f6a1bfc3d940478bea1e8c2bb82fb0b861474109849f0a9211f4121403f963e2c4c26c85aa807b03643d78355069e1934117854b017a196c0b7841d09a9004e00987af0f621ed43b087ab0aee1c3c3d285f503361bc4302821500de138c3a382f68027054c2d887b70b761e8c05187b50e1e08243b0808d028a00d402b837d008e06bc3d2801304161ec43d585770de21bfc3d98255007a085406187250e2500f61048057010211042e78367007e00f22e1c2150ad60d922dec2130f4600d41be8417049a02040a185a085130a2412645bb8f621ed43d585770f4a0d9415c856b064d054e3d5815301061e920a9c5b10f6e16ec3da85bd0f5e1bfc3d9846905de054c0a287610f46082406c87a50a2a122c37884730b1e046430645bd82a616f43da45bf828a082411845bd8b621edc0a287a304121bfc3d9823109161e922ddc7b109161e920a9ca2f133e18dc3d58161069610cc39785bb0616054c2258a030b622f5c5da85bd0dfe1ed22decb87136628bc2ef899f168e2b3458f839713da0f9419d83a906ae1bbc561850915aa10bc2158511165614c459f86a10c9e18745c5869707be122c3d245bb8f62122c3d241df9366077a2cccacd06ae16622dcc0710686096a2d9c0110f620e1c1778335099f003c230405b80f212140dc856500b5118e11f846301fd093601a841704a2133a0d5c39904ca09340bc40258f5e06ac00a837d006a0abc040802487b32e7416a83d888332e5c20c45b18e161ed2284cac315aa14220b8c209006a05c22d6c07d09e914b63d580710a5a13d40dd81cc85f31e8c01a837d04a2048405082f88b53162c0b745238f461ebc1be8035002a148a2d0c7a306fa00d420b847d014200e22cec1830dbd02c650d80b11431151600b80190a8902de05b816e8b33188c11085508b1b0c343b083d3018515c655b84d1081a10aa19ec35d08b90bee28e833c84631ec41778387006a105c18b80d905f5007e4d9891b072e186c19d801f017208c22b7c6a117ae16b20b3c3cf02cd089648d83970f460cec112405b8142016a2b6c6ff0f69157e3a283bc8a431ebc01a838704b2127c4098704879315241e443258cd20c92274c52109d107060e0838487f304dc1fc44ff8f561e0c0c5432589fe03f20f3c32503cd15760f084b08a9305140a58128898728142a442eb8f5e0a0c16782ea87af01e40e042ab8ac604a214bc70b068e0bc20e4c2970932130a019c7af082e) (ReplayFast.packedGroup 6 0x14742f2806c804b122c3d8402380061eac2bb85e50071000e3da80230f460094009821b0b621edc23d80030f620bbc2dc818f005e1bfc3d9402f84121ec41778469067e17b2011c7b500461bfc3d940238f6a1bfc517899f0c6e05843d1803309f21cbc00980250f4a16c43db80030f62016c290851d00a228140f182ef08d20cfc5a387b513660c2c58585df17ae2ed458f8b8712360e5c26183a905fe1444298802302961524226821f0bf217c420e8747005e06e4093812108da046a017c261021600fc595854c8047267c31b81610696177c4d98397031a080439787b105de11ec2dc8469067e152c02d8b4706162c7c01189431282042c08680bd09fa104420a82290ac2035c1484023807e2cac59f86a1005e2e941d682730786025c06c83110852008a028c6e90daa1b2a01fcb0b0bbe104c5618235125500ce00980250f4a16c43db80030f6214741778469067e11ec2dc85770bea053c2ab85dd017a13f42088415042e08a40e3828e805f2e1c20c4027963e029200cc3cb07821312001c003004a16c43db87a50f46067c24540038f4a16c43db80470f6a1e94001848a800f1ebc20b82b1017a00d4231823f0bba031415740038dfe1e8c0098079004a16c43db83990f4a147401f847b0f6606e4019807700e211340018ab70c621c3c013860480071e9428e80250b621edc23d801307321e8c03c87b3037200fc019807700e204a42fc85f1089a1d1c39f839b002a01d402d8b09145e267c31b816109f21cbc0f185df1366246c1cb84c307520bfc2968b87140a2f5c5da8b1f0aa22b040468b2b167e089c03f80190a8a042c5cb89ed005e1604495823508ce2c4c5938b3b0476025411b845d000e0e740018761076a184427182a30dc500be3d1803f145e1ecc5c380130b621edc012805b161211ec1cc8079037214b43d2851d0066267c4d9891b072e005403a807700e204a410f85f90be211343a3873f073605842ef84c315822c7c31b84f90e5e15445958b3f03c60ea417f808d044e01fc017817b083a02445028051014e147417085690ad601c41fc81750a5e155a053c44d083a16c43db8013004a005403c81b900ea152c02d8b0902f60e644d9847b0bbe267c5eb8bb502ca04844f680ff02162e5c053847b0376159427a869b04ce092449581c3078e08d450c8ba508ce055c10140a787c60d8c1b985e9020e04241a38457078a0b6c18a40278cfa009a03fca05004a177c2d88bd7176a2c7c139807f13da0cec377846716262c9c59d823b0c9e14e41cf8bad172e2e72048c54b0f6e13f40ce816b0bba03fc3ee842302c6083c0f4834708ae0c54047c2d703a901de08985ad02e901d61cc847b04ca06ac1db817880e315ac19340338f6e11ec1cc8079037214b4071801502f61ebc126803506fa105c2b280750562152410f8032808701c402181cc80eb00543d78417055a1edc0dc817b073211ec19a852d00ee06ec2a5825b039a0f8c0b48075012212341b18627055d00fe3d28025007e16c43db87a3033e122a01fc7b50f4a0ae401f8326804b1ed401286ff0f65009601286ff170d00960538b4701521ec41858b1f0b621edc3d18025028a08241188ab71616267c31b87ab0f4a05841a584330896280c2ef89b3072e0634506808f05de02c40bf855116562cfc350800b09de10c41a982ff0a222e5c28a8bd7176a14c423985eb0c9e0f62058c99f13660e5c2ef89ed067502a6053848b0f49029e01287a300261e942d887b7093a0c0403c80a70f5e1eac15c851d0bea15dc3b086f10e1e0fe42b584e308b209c437186110e4a10da053c7b70f6211a417781450412036403c848506f607140a8846b06fe15d41df84be814b13640428b2a811b2c7c292851116560c2c5848550810b10f41f4842a804b009437f87b2807f029c054856b03f900963d287ab0f4617d42bb80130b621edc28e83650a92155c0468a2f133e18dc3d287ab12360d241a584330e5e116c2ef857713660e5c0c686a9075217d428e85490f46155c1b2892b0a2a004c2d88bd70f6e2ed458f803f0f622c2c118830b05de0bfc55b8511158215445958b3f014a1ec41778469067e08c406c85df133e2c7c1bd81510bd6162c2d48119024203540f080850da60f7c11d825f004a1bfc5c34025976a2e5c01240a5968e1a8412f80a508e617aa052c7b105de11a419f82310bbe267c58f80d50a9617740b781190242078404286d307be1a5c5cb8094811b1ebc11882b902ee0004245808b8f461ebc01a84170b420a0c1be8080810b00dc55b8a030f5610340658277128202fc228403f8ad61eac15c8326804b2c7c16a80d5007d004e2d88013004a1ed43d2807d8f6e06d423d86ff0f6610d424582970f61011e17e82ef09161ec2012c025008e1ebc0fb87b4808f009400985b1008e1ec43da87a50ac61edc06486ff0f6616441784047808e1ecc37f87b4808f1e8c3da80250ac616c43db807d0ec20f842f2801308f600e41b8866f068e011c38781b70b0615dc386829b064e087c04282fd002a0df41b484570f4a073c1ad86f1004e17e42f884e304f20eac2b982af0d4e0e8c2cf408589161e9203ec07d0f661bfc3da407d804a17942d887b7002611ec3da87a509160f8c0db8038807f14dc369839f07be143a012c0250f661bfc3da4025804a1ebc3da86ff170e)) (q (ReplayFast.packedGroup 6 0x1402d85ff04321a243428177089a107402b87a500061ec42b687b30066148402d87b504321a243428177028e01d202bc0bd0bba03fc0d787d5041e08440f4803b0252015c145821f08f211d4046405b8ada1ecc3d887b506be00cc02d800480af03fc01d808e800b00443d8856d0f6600cc3da80030f5615dc3c487a50a3a1bb42fa850b01d612e4078805d029213c4213805903261224072800501fe018c082851d004615dc3da856d0f66000c1af8057039201c202bc35f0392015a02ec7ab0f4a17d4001851d0066142c3da87890aee12e407586ed0f6215b43d98521096e0d7c011806d009a1224072806100c6041402e86890d0a05dc0f5804b01a60dec1dc40618f6a000c30980110a3a008c0a780610dda15b43d9854b01fe05bc0908543006a00dc0f0870d01de09fc344850680e30ee40f980d280db0bd433a404d8f621ecc12b807080671ed438587b500061e9425a83dd06821edc01980d10f6e1ed43d8856d0f66000c026836f0b121c3419383d500da15fa068c4e9064d00ce3da80030a3a1d84008856d0f661eac0198023029e08c43d7404b80961ec2030c51d0ada1ecc011814f01b1012e031804b01a10046008870b0f6901763d885590bd5004600187a50dda147403080110ada1ecc3d887b701be042424d86c70d121a1402e81b70539042606f80610f6e15b43d987b105de0b9206fc7a501061eaa06dc2d90259032e04e80ca80ff02540fa402d84de00b203dc7b1070e01ea030c7b10f6e0bbc2b687b30f621ed40fb87af070e158c3db8003062e01fc29087b30f5e09641c384690c2e1d8437586510b220a4c03084d303ae124a061c031059e1102027c5370c46030a008c56d0f661ec43d2804f0022020c3d5404f8f6a1ec43db82f506f615b43d9846903ee158c3d7825900fe017c02787af05261644320404f86de1714226804f0d3d02965c580a481ab144425785310add032e06281f48193094c18840c588120252061c09d095e076c2d78094814b2e1c05285f7081202540fa82c3172e14ea05ccacd0a1a08841a940b7967608da058c6350a7102a631a8b9e814f193c29c40a58c9e2e7a005c00b09dd02765eb84e4812f2f5c273409597ae0caa048c065090d023633887a6808f0a14023405986520162043c14502e101fe2ad87b080fb0bbc22a402f892200ba008c21d0f6d0036006801080ef0ba41d340758dea1d8430b83270a32138c22c86528043000c01084b5064d01ce01084b5064d01c6043864680671bd408087ab0aee1e24019406f8f5e06e412680a080db044c0dc830701f5019e04e80790f620bd41bd81b908d21a6c05081b30302094c05a8049061e152c05b40398f5e2adc01c405d8c8a04c202bc05706c901660c381850256087c25240578a3a1bb42b4856b0cd21b1a029c1c10f6d01363db82f50671000e2c88002808f093c16440038f6a1bfc00140338bea062a017c40308de0e2c09940138f66018430640038f6a1c2c3d9802f00261edc0da8003093607cc23887a2805f1eac01780830f4900be3d187ab0aee000c00987b709361ecc0ad84f1080e00bc3d987a30f4a122c0018407002608240ad804700061edc0e486f10f560ae42fa8013053e101c2bb815b0dae0c8433e80330f5615dc00180130f6e126c09a87b503de1d8421680c280670fec3da81770066111c2f082bb0f02179c38782a30b960852023c7af045a1cd40a6828d05f100be3d885bf005e11ac17787af00ba1ed40de87a505a21632021c38906f60ada01fcab70f5e2b3421c807280271ed438580128067150c21380c280271ed400986ff0f65004e3db8003076200cc3d28013008e1612009c7a50a3a004c2f2872880671e9400187b7002600cc3d5803f00061edc3d28499091500fe3d8829d0ac60322019c577006500e6560804c806717d41fb4013802615b43d940138026000c3d280330f6e004c3d882ef0f4611a419f8003029213c43d284990a3a0adc1c485eb0bba008c3d5829d0e7607a2019c7b70f620bbc17287ab0762161439d8364804715dc2fa85568027000c0a487a3080e1e943da80230f56004c01a82a70066122c01a87b7037211ec20383b102920bf424c8503051a114c20d8761084210940dd8315072209a414383bb04a20a84276865d0b8100ce3db80030f4a072424540138f4a122c00187b700461eac23d87a50f5e00cc01c801316122b3421c8a2f156e267c31b800b13da057c26f82c10a1a0bfc1d881490f6a101c3b08a050f4613c45cb8bd7163e0bf407184530b0a0bcc2cb8ac107fa1bc40268421084a0a6458981ad00ae2c9c288833716761cbc37080270476097c00181490bbe267c3d18a2f163e14744d983510dfe084c5c380d903520e5c0d1833b046e1bbc19e40398932122a019c0030f6e072424587a480471e94011848b000605243d18407006a0a9c2bb87b707620bf424c80e30a060a341be871105a6183c03782fb013a16f2011c7a50f5e15dc03740138f6e0bbc18640038f6a16c4009800300461eac03e87a4804b004419a402381061e92009c7b50006008c2af80250026008c3d187a500061474155821f03ee1ebc2af87b3077a10742d887b70ac60324041847b07320bf400a82eb00860ac407f812700b2014c13581d30612019c12881430311009600187a50b6200943d987b70ac6) (ReplayFast.packedGroup 6 0x2eb437c86a1095e154435489ed13ed005e00d8ab706a60bfc01680170a2614c429b809d03b602542048bad0df21a842578b1f0dda019a017c7af00be16cc1c3825900760b3c0188069062e103c0cc80f9020e015200bc7b108d20bbc00b402d956e154435489ed13ed006e3d8846905de000c3d685b3070e096401d82cf00620c5c0cc805900aa108c08380f8802f2e945d382d5060a0fbc00b85eb09b609f41c484a8802727144e381a10035002e3da800b0dfe1eca004c5fd0de60022005c00300e61ec43d689ed02be10cc50187ab0896002c518872f045600143da80ab05de0c2c58587a508d60b1c2348b97037a06fc01283d3067e01c43d78ab7168e0d4c17f8013170e007458f85110a6200b404f81ed03e20d641d9825306220d0c08e802f0f6206dc275812b07b500be16a8537009100b60098b8700061eb43d8846b037a00140df8071168e2c2c03989ed02be10cc50187ab0896002c518872f0456009455b835305fe0c2c3d287b501560b1c3d7801d163e1444298874b08ee2e5c234807d05de00b43d880030f5a00940de81bf00e22d1c55b82ef08d20cfc1e981b7172e0c2c58587b500e61e940ad8633176a094c188832306862c7c08e85110a62010429b809d03ea02542048bad0df21a84257855104da26cc26b402d840e00bc001820708ee0f4c0db87b108d21eac17787a50f5a16dc2cd86a5005a083421180e901f2035c1c0839504a60b140e280c7018219e415a812c805f00cc00d853700920a5401783b3083e19e407480f901ae0e0401b839503060b1425380bf01b501263d8830b16162ed404e81f5012a10245d686f90d4212bc2a8826d1366135a00ec1b70f6211a4177850b06460c4412981c5022201d4193401b8f620bbc00d801d034e0e04230403380661ec2020cba705aa1c842754033875a0b541c085ea805b06dc3d884690f560bbc10f88350d4a1304106812b027e0624020819901920712009c6ff0f6900163da87ab01561ec400180730f4a28c43d68761005a126c24e8b470de21bfc3d9870d058e18243018b9707a61b2c01986ff0f661ec417783890bd60f4c23487610e1a2e1c3788bb514061eac225800b06162c2c03d8259062e0194191834513da2c7c0af84330e5e08ac05c82ff0a2214c4002857b0e5a014c16f8049034a138c15482930d1e09e413a8013046603d403b8672800b2b34045808d15721b8400240338f5e04043a586db00a601440c5836b0be617f441a80e1019a04e4260858f0e4e02341c180f7063900b63da802d0dfe1eca016c7a50de21ec400187ad0f6a1d8403e87ab01560bbc23582c708d206dc0de81bf07a611dc3868609010a1e943da87ab01561c3430486ff170e1ec400187ad058e0f4c23581bf037a06dc5cb8469161601cc4f6815f0866280c225800b14621cbc11580b905fe1d84177830b00f60e1c18b806500c60c8c1a2831f163e00cc2888b470a6202345a387b104b22e1c3788acd16161b2c0458ab90dc200b400240858f5e04043a5818b0be617f441a81390b1e16dc27587270ca21c4c29486590cae1a7427984b3063a0d1407b80f3062209ec0c1825309760d6431986cb05ba081c042873c811b1eac28085b70b3613ac25987270a51022e37887ab0202189436d818b0ca217f441a8727019a1302042c02f05de0dec29f860f010a0b4c1fd402d976a10140164033814600ca042c3ff08760e441bb4025837e06f4012408388921eb40df81bd100a028c1be85c5040e183c18a40818b8a183a03fc7ad100a2d1c2988537013a07d404a8409175a1be4350847f16261b4c56a834904da2b0203ac517015a19a43578091062501ce295892a80e306cc241404981560b7c024406f8f56154c09c81b7047901b63d5851f0c121a942aa84a480d3030c3d740678d8e00842b3866880c3056c0ae844c809f0fac027405d81320e4c1bb405b852a168a02bc51b0bf5014e2bd85790e5a0b7c271832e809f025c03f404b8dea146c271812480931824102403386fa17141ba40238f5a05540de81f880431d2c1f94015887a021421c869080232e340fa80a90bee0312003cb870149001635f82d5009d000e00287a50916001400187a509461ebc28e856d0f660df40088417006a0a243da835f0e1600540dc80e300de02041578021059a01e41eb82cb01f615940348535024e001c008800500061e94251856d0f661ebc20b837d006a1ed41af80150102067c01083d7051201e42b2806f037203ec0348535024e147404182ab043e09aa003c523000e008c1078549087e087c02981d103ba1252008c00500061e9425187af0a3a15b43d987ab0aee020c2fa814f0aae0a2404580730f6900162c887b500221ec42b687b3000600cc3d2851d0dda01240a4835f039201b400283b9002e0e2422f4005809200440a480330f6215b43d984f100061e94376851d000a11a4036804d07ea03fa024c0030f4a1bb428e87b10ada1ecc01985210f6a0d7c234806d00ae016c02480570f621e9428e80030dda00442b687b300661ed41af806d000a0dec033804a80b70d0c1f84049800a000c3da835f0ada1ecc02b87b10f4a147437680330a4201b4234805b028e06e43d8846906f601241298565014201a40a1405b86860fc202bc56d00221ecc3d880030f6a0d7c23487a50a3a1bb4019806d009a))) (q (q (ReplayFast.packedGroup 6 0xae41118207146201cc4cf892b027a116c1a584330e5e2adc1a989ed13ee1aa4560838d085e1c4422585df098a0f4c5cb859504ee04ec5c38019140624ac19d89b30c85006637784d10ae20064025860080332c7c0138019168e169c02e807901c61aac0ec816f0b3a0afa00cc01d041202bc0388019163e03541d6831905aa0e040818063019d00763508b090df22c4c00e40218ec22e945d3830506320fbc32d84e1072a0114371401d964e006a00cc7ab0cee1b34386850b00d9002e00187ad000a1e9400580a30dae147c26e400b803a1e9437880050dae000c00087ad0412092c3d5814503f60bcc0048ab7146201cc4cf892b027a0d2c219872f159a1b8401c8015158227b40db86a5065a10e422d835307da112c50185df01b200f428987b50ec2166c080858f001606a400983d3163e009c16384c51612003c5898b870042089c38180a700522ed4203801907fa0bb45a38699171602a42fb804f17522e5c5cd4029800e02dc22e835d0dde0cec4d98642803b16943da40198412051403581e502e6060c1e6855c801f181c00c8743079e003a00dc5130d3214c45c5853b17362ebc0654009800a1e9436b86f100121a0c17e86d08013000c3d68029000a1b5c3d28009003a028c28f84dc801300a400d80088053001436b87a50636000c3d6800d000200ac04d87b500521bfc3d9402b80061eb40068001006a0014104814503f6076401282810f66060c152877b0e86153c09184a10f6900a60a6833480470f1439a401d86b61e9400180010f5a051437880350412092c3d58207065a07ec3528223036e1ed43b0859b0b1e16942da87110e6a05bc0918195097a19842e440098f4a000c3d681450de2001436b820904961eac26384c5036e0f4c3da876100120404005818b0a0213ec2db821f0be61a943aa87630da2147c09b84e3090209e407385410c4219641b083a480371e9437880050dae0bbc00187ad0412092c3d58145098e13140db83d30f6a1d84080818b043e1a943b1851f09b9001600187ad0f6a000400287af0b7e1bfc3d940058b22001438587b4801f12c42a7400580061eb43da87b10036000c3d687b100fa00143da80010886007400786ff0f6500760018a3100e600044cf892b027a0d2c23d84330e5e116c00284430f5a12745a3849b176a2e5c3da87b105de0c2c5858209028a177c3d280b90de20bfc08086ff12361ecc5c3804d01b216fc0d4803f0a2614c429b809d03b602542048bad0df21a84257847f163e2c4c3a880390caa26cc2e680ec80370b1c37f87b2801f1eb43d882ef0412051406c85bf0036003c1038191003a05bc12980bb099e0d62007c7b105de0cfc0a2820901b2123c24b80f90702035c12985a908c20b14014800f0801006e06c87b105de108c2088195017a006c0b7846104fa04bc01b838903060b9c1d74005800a1c2c3da401d81b21ec41778022800b000c3d6800500021ed401586ff0f6500163da870b0f6a001437f87b2800b000c3d687b100fa2c2c51880730002267c495813d0696082412584330e5e116c0ff82f307520bfc18581bf000a06f40238ab70aa201c45a387b50f4a06dc3d581450d4a166c1968223040e2e5c17782c700b600cc5da86ff170e035458f870f0039001600180010f5a1ed43d887a5000a147c01787b50f4a000c3d680050de20404104824b0f5605141e9802d089e15f40fc821f0ec2062a017c02d008600bc04f87b105de08240a28469067e0c0c2d48253016900be38087b2805b000c3d680010f6a00ac37f87b28057027c3d882ef0412051406c846908d607141298023816a098c13e400580061eb4104824b0f561ed40a287a503fe1a9437881b70202008c00187ad0412092c0ff87b50f4a1eac0a286a50de20404002402380461d8427f402380061eb43d887b5058e1692010c7ab0896280c265866d0a4e1bba00dc0d9078609f200bc06d01b9002e08080170b1d00160db83d30ec2062a000c0030f5a00143da87a50002127437880b30e1e002a000c00300021eb40da821b0f6a07e40ac80610e8a1ecc385847b0f5a06d410d8023048e0e12000c0010f6a1bfc3d940138f56142c3c4806e80031ed438687a50f6a00143d5801b0f5e000c3d6800101560c0430482bc80031ed405580050f4a000c3d686f100261ed43868001000a1e943da80ab0c120af2000c00100061eb4051820903fd00063da870d0f5600043d287b5000a02ac30482bc8003000c3d681bf037a1e943da800500361ebc37882b90ec202ac17e85c5004200041db83bb0d3a0a843894021837e06f40e28633022200ac07e8667068213da00dc2b90e1a0b7c02b869c802f09043d54013893a02cc005c70d0c1100162c880050f661bfc3da400580061eb43d8800508f61ed438582c6800b1ed438587b5000a1bfc3d9400580061eb4005848f092e00143d882ef08d200bc00187ad0f6201f4005849700260b1c1e98b97093a2d1c24d8bb5091e00143da87ab01560c2c58580730f4a28c43a580210dfe01841b5870d0ace2e1c08985170a0a15ec4d984d70696116c219872f002e000c51880730f5a1ec403e80131366135c1a584330e5e116c16383d3172e11a43d582ef06162c2c3d281170b6e13ac19280410a6604ac58f818903320c4412c8ab706a60bfc28885310a6e02740ed80950812) (ReplayFast.packedGroup 4 0x40a280090f5e053420b803503f60cb40f281bf06662ed45188073133e24ac09e82090496116c1a584330e5e2ae41a989ed13ee1aa4560838d085e0364043864d159a280c2ef816f1366190c19d825d002a144c3d582230f4a1a943da8195054e1c44330800b00061eb4000820900121ebc01a814502de065420b82a7065a088c38886610e6a059c1e884c5071e110407480890955002e5c3800f0f56112c501864306761bbc0db859b15721ebc1e984450b2a2e5c1c780930b0e03a43368081162a2d1c005400f858e131458484650046020c1718ba5172e01fa005c47f00161a8437c801a8017246c266400980121c2c3da4009801200143d286d70635002600485a50f69002600187ad000a00243d280a30a3e1b5c26e40098002000c3d6814503f606dc3d2820904961eac352800b065a1ed42cd81bd037e016c5da80050dae088c1038a3100e6267c495813d08b60d2c219872f00122adc1a989ed13ee1aa4560838d085e1c4406c8687007a1bc400c835b08ca11a42228b09001e188c5c3801d0dae1eac33b80130e1a1e2428580170489007658f8b97004203545a385a700f20e641bb81d90822065415f83cd02d9006600480030f5a00040a28005041200f40fd81b70f4a092c3d586a500160cb43da859b037a06fc02d8bb50dae)) (q (ReplayFast.packedGroup 3 0x16443da80030f5a000424e80050f4a1bc405985170a360c9a000c0010e161ed2000c0010f661bfc3da400180121ebc00187ad000208240a68007004a00340ff809b0669001e3d280030f5a001437880070146147c0594007959a000c3d28001001228c43d682090496267c495813d13da27dc3548073069610cc3978ab915820e3422d8353085e1ed40a287af006a05bc0cb80d9010e193420b814d0f56112c50180050bbe0cb40fd86a503ca06dc0df89b30b36190c19d825d002a144c1998bb500160bf41778b471612246c00f8b13099611fc381869904be001c1a683310162024c2c3809d02fa0042005c0030f5a) (ReplayFast.packedGroup 0 0x1ea43d187a700021edc38587b48003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080808008400000040001000000000000040008000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080808008400000040001000000000000040008000000010200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080808008400000040001000000000000040008000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 87, 102, 156, 174, 202, 207, 219, 227, 235, 250] 0x400080808008400000040001000000000000040008000000010200040000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)
